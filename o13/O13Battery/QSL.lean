module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section


/-!
# Scalar Quantum Speed Limits (Margolus–Levitin and Mandelstam–Tamm)

This file proves the elementary discrete-spectrum versions of the
Margolus–Levitin and Mandelstam–Tamm bounds used in our proof of Open Quantum
Problem O13.
-/

namespace O13Battery

open Real Finset

/-- Elementary trigonometric inequality underlying the Margolus–Levitin bound:
for all `x ≥ 0`, `cos x ≥ 1 - (2 / π) * (x + sin x)`. -/
theorem cos_ge_margolus_levitin {x : ℝ} (hx : 0 ≤ x) :
    1 - (2 / Real.pi) * (x + Real.sin x) ≤ Real.cos x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Case 1: x ≥ π
  by_cases h1 : Real.pi ≤ x
  · have hmono : Monotone (fun t : ℝ => t + Real.sin t) := by
      apply monotone_of_deriv_nonneg
      · exact differentiable_id.add Real.differentiable_sin
      · intro t
        have hd : HasDerivAt (fun s : ℝ => s + Real.sin s) (1 + Real.cos t) t :=
          (hasDerivAt_id t).fun_add (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        linarith [Real.neg_one_le_cos t]
    have hxs : Real.pi ≤ x + Real.sin x := by
      have := hmono h1
      simpa [Real.sin_pi] using this
    have h2 : 2 ≤ (2 / Real.pi) * (x + Real.sin x) := by
      calc (2 : ℝ) = (2 / Real.pi) * Real.pi := by field_simp
        _ ≤ (2 / Real.pi) * (x + Real.sin x) :=
            mul_le_mul_of_nonneg_left hxs (by positivity)
    linarith [Real.neg_one_le_cos x]
  · push Not at h1
    -- Case 2: 0 ≤ x ≤ π / 2
    by_cases h2 : x ≤ Real.pi / 2
    · set f : ℝ → ℝ := fun t => Real.cos t - 1 + (2 / Real.pi) * (t + Real.sin t)
      have hderiv : deriv f = fun s => -Real.sin s + (2 / Real.pi) * (1 + Real.cos s) := by
        ext s
        have hd1 : HasDerivAt (fun r => Real.cos r - 1) (-Real.sin s) s := by
          have := (Real.hasDerivAt_cos s).fun_sub (hasDerivAt_const s (1 : ℝ))
          simpa using this
        have hd2 : HasDerivAt (fun r => (2 / Real.pi) * (r + Real.sin r))
            ((2 / Real.pi) * (1 + Real.cos s)) s :=
          ((hasDerivAt_id s).fun_add (Real.hasDerivAt_sin s)).const_mul (2 / Real.pi)
        exact (hd1.fun_add hd2).deriv
      have hconc : ConcaveOn ℝ (Set.Icc 0 (Real.pi / 2)) f := by
        apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
        · exact ((Real.continuous_cos.sub continuous_const).add
            (continuous_const.mul (continuous_id.add Real.continuous_sin))).continuousOn
        · intro t _
          exact ((Real.differentiableAt_cos.sub (differentiableAt_const 1)).add
            ((differentiableAt_const _).mul (differentiableAt_id.add Real.differentiableAt_sin))).differentiableWithinAt
        · intro t _
          rw [hderiv]
          exact ((Real.differentiableAt_sin.neg).add
            ((differentiableAt_const _).mul ((differentiableAt_const 1).add Real.differentiableAt_cos))).differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 ≤ t := le_of_lt ht.1
          have htp : t ≤ Real.pi / 2 := le_of_lt ht.2
          have hderiv2 : deriv (deriv f) t = -Real.cos t - (2 / Real.pi) * Real.sin t := by
            rw [hderiv]
            have hd1 : HasDerivAt (fun s => -Real.sin s) (-Real.cos t) t :=
              (Real.hasDerivAt_sin t).neg
            have hd2 : HasDerivAt (fun s => (2 / Real.pi) * (1 + Real.cos s))
                ((2 / Real.pi) * (0 + -Real.sin t)) t :=
              ((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_cos t)).const_mul (2 / Real.pi)
            have := (hd1.fun_add hd2).deriv
            linarith
          change deriv (deriv f) t ≤ 0
          rw [hderiv2]
          have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith, htp⟩
          have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
          have h2pi : 0 ≤ 2 / Real.pi := by positivity
          nlinarith
      set a : ℝ := x / (Real.pi / 2)
      have ha0 : 0 ≤ a := div_nonneg hx (by positivity)
      have ha1 : a ≤ 1 := (div_le_one (by positivity)).2 h2
      have hx_eq : (1 - a) * 0 + a * (Real.pi / 2) = x := by
        dsimp only [a]; field_simp; ring
      have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
      have hp_mem : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
      have hval := hconc.2 h0_mem hp_mem (by linarith : 0 ≤ 1 - a) ha0 (by ring : (1 - a) + a = 1)
      simp only [smul_eq_mul, hx_eq] at hval
      have hf0 : f 0 = 0 := by simp [f]
      have hfp : 0 ≤ f (Real.pi / 2) := by
        simp only [f, Real.cos_pi_div_two, Real.sin_pi_div_two]
        have : (2 / Real.pi) * (Real.pi / 2 + 1) = 1 + 2 / Real.pi := by field_simp
        linarith [show (0 : ℝ) ≤ 2 / Real.pi by positivity]
      have hfx : 0 ≤ f x := by nlinarith
      dsimp only [f] at hfx
      linarith
    · -- Case 3: π / 2 < x < π
      push Not at h2
      set u : ℝ := Real.pi - x
      have hu0 : 0 ≤ u := by linarith
      have hup : u ≤ Real.pi / 2 := by linarith
      set k : ℝ → ℝ := fun s => 1 - Real.cos s + (2 / Real.pi) * (Real.sin s - s)
      have hk_mono : MonotoneOn k (Set.Icc 0 (Real.pi / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact ((continuous_const.sub Real.continuous_cos).add
            (continuous_const.mul (Real.continuous_sin.sub continuous_id))).continuousOn
        · intro s _
          exact (((differentiableAt_const 1).sub Real.differentiableAt_cos).add
            ((differentiableAt_const _).mul (Real.differentiableAt_sin.sub differentiableAt_id))).differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs0 : 0 ≤ s := le_of_lt hs.1
          have hsp : s ≤ Real.pi / 2 := le_of_lt hs.2
          have hdk : HasDerivAt k (Real.sin s + (2 / Real.pi) * (Real.cos s - 1)) s := by
            have hd1 : HasDerivAt (fun r => 1 - Real.cos r) (0 - -Real.sin s) s :=
              (hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)
            have hd1' : HasDerivAt (fun r => 1 - Real.cos r) (Real.sin s) s := by
              convert hd1 using 1; ring
            have hd2 : HasDerivAt (fun r => (2 / Real.pi) * (Real.sin r - r))
                ((2 / Real.pi) * (Real.cos s - 1)) s :=
              ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_id s)).const_mul (2 / Real.pi)
            exact hd1'.fun_add hd2
          rw [hdk.deriv]
          have hsin_eq : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
            have := Real.sin_two_mul (s / 2)
            rwa [show 2 * (s / 2) = s by ring] at this
          have hcos_eq : 1 - Real.cos s = 2 * Real.sin (s / 2) ^ 2 := by
            have := Real.cos_two_mul' (s / 2)
            rw [show 2 * (s / 2) = s by ring] at this
            have hsc := Real.sin_sq_add_cos_sq (s / 2)
            linarith
          have hfactor : Real.sin s + (2 / Real.pi) * (Real.cos s - 1) =
              2 * Real.sin (s / 2) * (Real.cos (s / 2) - (2 / Real.pi) * Real.sin (s / 2)) := by
            rw [hsin_eq, show Real.cos s - 1 = -(1 - Real.cos s) by ring, hcos_eq]
            ring
          rw [hfactor]
          have hs2_nn : 0 ≤ Real.sin (s / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          have hsc_le : Real.sin (s / 2) ≤ Real.cos (s / 2) := by
            rw [← Real.cos_pi_div_two_sub]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
          have h2pi_lt : 2 / Real.pi ≤ 1 := by
            rw [div_le_one hpi]
            exact Real.two_le_pi
          have hdiff : 0 ≤ Real.cos (s / 2) - (2 / Real.pi) * Real.sin (s / 2) := by
            nlinarith
          nlinarith
      have hku : 0 ≤ k u := by
        have hk0 : k 0 = 0 := by simp [k]
        rw [← hk0]
        exact hk_mono ⟨le_rfl, by positivity⟩ ⟨hu0, hup⟩ hu0
      have hrel : Real.cos x - (1 - (2 / Real.pi) * (x + Real.sin x)) = k u := by
        have hx_u : x = Real.pi - u := by linarith
        rw [hx_u, Real.cos_pi_sub, Real.sin_pi_sub]
        dsimp only [k]
        field_simp
        ring
      linarith

private lemma cexp_neg_I_mul (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) = (Real.cos r : ℂ) - (Real.sin r : ℂ) * Complex.I := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Discrete-spectrum Margolus–Levitin bound: if `q` is a probability distribution on a finite
index set `ι`, `ω ≥ 0` are nonnegative energies, and `∑ qᵢ e^{-i ωᵢ T} = 0` for `T > 0`,
then the mean energy `∑ qᵢ ωᵢ` is at least `π / (2 T)`. -/
theorem margolus_levitin_discrete {ι : Type*} [Fintype ι]
    (q ω : ι → ℝ) (T : ℝ) (hT : 0 < T)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (hω_nn : ∀ i, 0 ≤ ω i)
    (horth : ∑ i, (q i : ℂ) * Complex.exp (-Complex.I * (ω i : ℂ) * (T : ℂ)) = 0) :
    Real.pi / (2 * T) ≤ ∑ i, q i * ω i := by
  have hexp_eq : ∀ i, Complex.exp (-Complex.I * (ω i : ℂ) * (T : ℂ)) =
      (Real.cos (ω i * T) : ℂ) - (Real.sin (ω i * T) : ℂ) * Complex.I := by
    intro i
    have : -Complex.I * (ω i : ℂ) * (T : ℂ) = -Complex.I * ((ω i * T : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, cexp_neg_I_mul]
  have hre : ∑ i, q i * Real.cos (ω i * T) = 0 := by
    have h0 := congrArg Complex.re horth
    rw [Complex.re_sum, Complex.zero_re] at h0
    rw [← h0]
    apply Finset.sum_congr rfl; intro i _
    rw [hexp_eq i]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him : ∑ i, q i * Real.sin (ω i * T) = 0 := by
    have h0 := congrArg Complex.im horth
    rw [Complex.im_sum, Complex.zero_im] at h0
    have hneg : ∑ i, -(q i * Real.sin (ω i * T)) = 0 := by
      rw [← h0]
      apply Finset.sum_congr rfl; intro i _
      rw [hexp_eq i]
      simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    simpa [Finset.sum_neg_distrib] using hneg
  have hsum : ∑ i, q i * (1 - (2 / Real.pi) * (ω i * T + Real.sin (ω i * T))) ≤
      ∑ i, q i * Real.cos (ω i * T) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (cos_ge_margolus_levitin (mul_nonneg (hω_nn i) (le_of_lt hT))) (hq_nn i)
  rw [hre] at hsum
  have hexpand : ∑ i, q i * (1 - (2 / Real.pi) * (ω i * T + Real.sin (ω i * T))) =
      (∑ i, q i) - (2 / Real.pi) * (T * (∑ i, q i * ω i) + ∑ i, q i * Real.sin (ω i * T)) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpand, hq_sum, him, add_zero] at hsum
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_le_iff₀ (by positivity : 0 < 2 * T)]
  have hmul : 1 ≤ (2 / Real.pi) * (T * ∑ i, q i * ω i) := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hpi)
  have hsimp : Real.pi * ((2 / Real.pi) * (T * ∑ i, q i * ω i)) = (∑ i, q i * ω i) * (2 * T) := by
    field_simp
  linarith

/-- Discrete-spectrum Mandelstam–Tamm bound: if `q` is a probability distribution on a finite
index set `ι`, `ω` are real energies with mean `μ = ∑ qᵢ ωᵢ`, and `∑ qᵢ e^{-i ωᵢ T} = 0`
for `T > 0`, then the energy variance `∑ qᵢ (ωᵢ - μ)²` is at least `(π / (2 T))²`. -/
theorem mandelstam_tamm_discrete {ι : Type*} [Fintype ι]
    (q ω : ι → ℝ) (T : ℝ) (hT : 0 < T)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1)
    (horth : ∑ i, (q i : ℂ) * Complex.exp (-Complex.I * (ω i : ℂ) * (T : ℂ)) = 0) :
    (Real.pi / (2 * T)) ^ 2 ≤ ∑ i, q i * (ω i - ∑ j, q j * ω j) ^ 2 := by
  set μ : ℝ := ∑ j, q j * ω j
  set V : ℝ := ∑ i, q i * (ω i - μ) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun i _ => mul_nonneg (hq_nn i) (sq_nonneg _))
  set σ : ℝ := Real.sqrt V
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg V
  have hσ_sq : σ ^ 2 = V := Real.sq_sqrt hV_nn
  set a : ℝ → ℂ := fun t => ∑ i, (q i : ℂ) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))
  set p : ℝ → ℝ := fun t => Complex.normSq (a t)
  have ha_deriv : ∀ t : ℝ, HasDerivAt a
      (∑ i, (q i : ℂ) * (-Complex.I * (ω i : ℂ)) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))) t := by
    intro t
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (ω i : ℂ) * (s : ℂ)) (-Complex.I * (ω i : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (-Complex.I * (ω i : ℂ))
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (ω i : ℂ) * (s : ℂ)))
        (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) * (-Complex.I * (ω i : ℂ))) t :=
      hlin.cexp
    have hmul : HasDerivAt (fun s : ℝ => (q i : ℂ) * Complex.exp (-Complex.I * (ω i : ℂ) * (s : ℂ)))
        ((q i : ℂ) * (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) * (-Complex.I * (ω i : ℂ)))) t :=
      hexp.const_mul (q i : ℂ)
    have hmul_eq : (q i : ℂ) * (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) * (-Complex.I * (ω i : ℂ))) =
        (q i : ℂ) * (-Complex.I * (ω i : ℂ)) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) := by ring
    rwa [hmul_eq] at hmul
  have hp_bound : ∀ t : ℝ, |deriv p t| ≤ 2 * σ * Real.sqrt (p t * (1 - p t)) := by
    intro t
    set a' : ℂ := ∑ i, (q i : ℂ) * (-Complex.I * (ω i : ℂ)) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))
    have hp_d : HasDerivAt p (2 * (starRingEnd ℂ (a t) * a').re) t := by
      have hre : HasDerivAt (fun s => (a s).re) a'.re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ha_deriv t)
      have him : HasDerivAt (fun s => (a s).im) a'.im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ha_deriv t)
      have hsq : HasDerivAt (fun s => (a s).re * (a s).re + (a s).im * (a s).im)
          ((a'.re * (a t).re + (a t).re * a'.re) + (a'.im * (a t).im + (a t).im * a'.im)) t :=
        (hre.mul hre).fun_add (him.mul him)
      convert hsq using 1
      · ext s; simp [p, Complex.normSq_apply]
      · simp [Complex.mul_re]; ring
    rw [hp_d.deriv]
    set b : ℂ := ∑ i, (q i : ℂ) * ((ω i - μ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t)
    have hre_eq : (starRingEnd ℂ (a t) * a').re = (starRingEnd ℂ (a t) * (-Complex.I * b)).re := by
      have hb_eq : -Complex.I * b = a' + Complex.I * (μ : ℂ) * a t := by
        have hzero : ∑ i, (q i : ℂ) * ((ω i - μ : ℝ) : ℂ) = 0 := by
          have : ∑ i, q i * (ω i - μ) = 0 := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul, μ]
            ring
          exact_mod_cast this
        simp only [b, a', a, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        have : ∑ i, -Complex.I * ((q i : ℂ) * ((ω i - μ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t)) =
            ∑ i, ((q i : ℂ) * (-Complex.I * (ω i : ℂ)) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) +
              Complex.I * (μ : ℂ) * ((q i : ℂ) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)))) +
            (Complex.I * a t) * (∑ i, (q i : ℂ) * ((ω i - μ : ℝ) : ℂ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; push_cast; ring
        rw [this, hzero, mul_zero, add_zero]
      rw [hb_eq, mul_add]
      have hpure : (starRingEnd ℂ (a t) * (Complex.I * (μ : ℂ) * a t)).re = 0 := by
        have : starRingEnd ℂ (a t) * (Complex.I * (μ : ℂ) * a t) =
            Complex.I * ((μ * Complex.normSq (a t) : ℝ) : ℂ) := by
          rw [show starRingEnd ℂ (a t) * (Complex.I * (μ : ℂ) * a t) =
              Complex.I * (μ : ℂ) * (starRingEnd ℂ (a t) * a t) by ring]
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
          push_cast; ring
        rw [this]; simp
      simp [hpure]
    rw [hre_eq]
    have hstep1 : |2 * (starRingEnd ℂ (a t) * (-Complex.I * b)).re| ≤ 2 * ‖a t‖ * ‖b‖ := by
      have h1 : |(starRingEnd ℂ (a t) * (-Complex.I * b)).re| ≤ ‖starRingEnd ℂ (a t) * (-Complex.I * b)‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖starRingEnd ℂ (a t) * (-Complex.I * b)‖ = ‖a t‖ * ‖b‖ := by simp
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      linarith
    have h1mp : ∑ i, q i * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖ ^ 2 = 1 - p t := by
      have hexp_norm : ∀ i, ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))‖ ^ 2 = 1 := by
        intro i
        have : -Complex.I * (ω i : ℂ) * (t : ℂ) = ((-ω i * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]; norm_num
      have hsq_exp : ∀ i, ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖ ^ 2 =
          1 + p t - 2 * (starRingEnd ℂ (a t) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))).re := by
        intro i
        set z := Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))
        have hz : Complex.normSq z = 1 := by
          rw [← Complex.sq_norm]; exact hexp_norm i
        rw [Complex.sq_norm]
        simp only [p, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im] at hz ⊢
        linarith
      simp_rw [hsq_exp]
      have hsum_re : ∑ i, q i * (starRingEnd ℂ (a t) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))).re = p t := by
        have h1 : (starRingEnd ℂ (a t) * a t).re = p t := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]
        rw [← h1]
        have h2 : starRingEnd ℂ (a t) * a t =
            ∑ i, (q i : ℂ) * (starRingEnd ℂ (a t) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))) := by
          simp only [a, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [h2, Complex.re_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Complex.re_ofReal_mul]
      calc ∑ i, q i * (1 + p t - 2 * (starRingEnd ℂ (a t) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))).re)
          = (1 + p t) * (∑ i, q i) - 2 * (∑ i, q i * (starRingEnd ℂ (a t) * Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ))).re) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
        _ = (1 + p t) * 1 - 2 * p t := by rw [hq_sum, hsum_re]
        _ = 1 - p t := by ring
    have h1mp_nn : 0 ≤ 1 - p t := by
      rw [← h1mp]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq_nn i) (sq_nonneg _))
    have hb_le : ‖b‖ ≤ σ * Real.sqrt (1 - p t) := by
      have htri : ‖b‖ ≤ ∑ i, (Real.sqrt (q i) * |ω i - μ|) *
          (Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖) := by
        calc ‖b‖ ≤ ∑ i, ‖(q i : ℂ) * ((ω i - μ : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t)‖ := norm_sum_le _ _
          _ = ∑ i, (Real.sqrt (q i) * |ω i - μ|) *
                (Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖) := by
              apply Finset.sum_congr rfl; intro i _
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hq_nn i)]
              have hsq : Real.sqrt (q i) * Real.sqrt (q i) = q i := Real.mul_self_sqrt (hq_nn i)
              calc q i * |ω i - μ| * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖
                  = (Real.sqrt (q i) * Real.sqrt (q i)) * |ω i - μ| *
                      ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖ := by rw [hsq]
                _ = (Real.sqrt (q i) * |ω i - μ|) *
                      (Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖) := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => Real.sqrt (q i) * |ω i - μ|)
        (fun i => Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖)
      have hsum1 : ∑ i, (Real.sqrt (q i) * |ω i - μ|) ^ 2 = V := by
        apply Finset.sum_congr rfl; intro i _
        rw [mul_pow, Real.sq_sqrt (hq_nn i), sq_abs]
      have hsum2 : ∑ i, (Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖) ^ 2 = 1 - p t := by
        rw [← h1mp]; apply Finset.sum_congr rfl; intro i _
        rw [mul_pow, Real.sq_sqrt (hq_nn i)]
      rw [hsum1, hsum2] at hcs
      have hsq_le : ‖b‖ ^ 2 ≤ (σ * Real.sqrt (1 - p t)) ^ 2 := by
        calc ‖b‖ ^ 2 ≤ (∑ i, (Real.sqrt (q i) * |ω i - μ|) *
                (Real.sqrt (q i) * ‖Complex.exp (-Complex.I * (ω i : ℂ) * (t : ℂ)) - a t‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ V * (1 - p t) := hcs
          _ = (σ * Real.sqrt (1 - p t)) ^ 2 := by rw [mul_pow, hσ_sq, Real.sq_sqrt h1mp_nn]
      exact le_of_sq_le_sq hsq_le (mul_nonneg hσ_nn (Real.sqrt_nonneg _))
    have hnorm_a : ‖a t‖ = Real.sqrt (p t) := by
      rw [← Real.sqrt_sq (norm_nonneg (a t)), Complex.sq_norm]
    calc |2 * (starRingEnd ℂ (a t) * (-Complex.I * b)).re|
        ≤ 2 * ‖a t‖ * ‖b‖ := hstep1
      _ ≤ 2 * Real.sqrt (p t) * (σ * Real.sqrt (1 - p t)) := by
          rw [hnorm_a]; exact mul_le_mul_of_nonneg_left hb_le (by positivity)
      _ = 2 * σ * Real.sqrt (p t * (1 - p t)) := by
          rw [Real.sqrt_mul (Complex.normSq_nonneg _)]; ring
  have hp0 : p 0 = 1 := by
    have ha0 : a 0 = 1 := by
      simp only [a, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact_mod_cast hq_sum
    simp [p, ha0]
  have hpT : p T = 0 := by
    have haT : a T = 0 := horth
    simp [p, haT]
  have hp_cont : Continuous p := by
    have ha_cont : Continuous a := continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    exact Complex.continuous_normSq.comp ha_cont
  have hp_diff : Differentiable ℝ p := by
    intro t
    have hre : DifferentiableAt ℝ (fun s => (a s).re) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ha_deriv t)).differentiableAt
    have him : DifferentiableAt ℝ (fun s => (a s).im) t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ha_deriv t)).differentiableAt
    exact ((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => by
      simp [p, Complex.normSq_apply]))
  have hpi_le : Real.pi ≤ 2 * σ * T := by
    by_contra hlt
    push Not at hlt
    have htend : Filter.Tendsto (fun ε : ℝ => Real.arccos (2 * ε - 1) - Real.arccos (1 - 2 * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
      have h1 : Filter.Tendsto (fun ε : ℝ => Real.arccos (2 * ε - 1)) (nhds 0) (nhds Real.pi) := by
        have hc : Continuous (fun ε : ℝ => Real.arccos (2 * ε - 1)) := by fun_prop
        simpa [Real.arccos_neg_one] using hc.tendsto 0
      have h2 : Filter.Tendsto (fun ε : ℝ => Real.arccos (1 - 2 * ε)) (nhds 0) (nhds 0) := by
        have hc : Continuous (fun ε : ℝ => Real.arccos (1 - 2 * ε)) := by fun_prop
        simpa [Real.arccos_one] using hc.tendsto 0
      have := (h1.sub h2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have hev1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        2 * σ * T < Real.arccos (2 * ε - 1) - Real.arccos (1 - 2 * ε) :=
      htend.eventually (lt_mem_nhds hlt)
    have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < 1 / 4 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨ε, hgap, hε0, hε4⟩ := (hev1.and hev2).exists
    set S2 : Set ℝ := {t ∈ Set.Icc 0 T | p t ≤ ε}
    have hS2_ne : S2.Nonempty := ⟨T, ⟨le_of_lt hT, le_rfl⟩, by linarith⟩
    have hS2_closed : IsClosed S2 :=
      isClosed_Icc.inter (isClosed_le hp_cont continuous_const)
    have hS2_bdd : BddBelow S2 := ⟨0, fun t ht => ht.1.1⟩
    set t2 : ℝ := sInf S2
    have ht2_mem : t2 ∈ S2 := hS2_closed.csInf_mem hS2_ne hS2_bdd
    have ht2_pos : 0 < t2 := by
      by_contra hle; push Not at hle
      have ht2_0 : t2 = 0 := le_antisymm hle ht2_mem.1.1
      have : p 0 ≤ ε := ht2_0 ▸ ht2_mem.2
      linarith
    have hpt2_eq : p t2 = ε := by
      by_contra hne
      have hlt2 : p t2 < ε := lt_of_le_of_ne ht2_mem.2 hne
      have hev := hp_cont.continuousAt.eventually (gt_mem_nhds hlt2)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set s := max 0 (t2 - δ / 2)
      have hs_lt : s < t2 := max_lt ht2_pos (by linarith)
      have hs_mem : s ∈ S2 := by
        refine ⟨⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht2_mem.1.2⟩, le_of_lt (hball ?_)⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (0 : ℝ) (t2 - δ / 2)]
      linarith [csInf_le hS2_bdd hs_mem]
    set S1 : Set ℝ := {t ∈ Set.Icc 0 t2 | 1 - ε ≤ p t}
    have hS1_ne : S1.Nonempty := ⟨0, ⟨le_rfl, le_of_lt ht2_pos⟩, by linarith⟩
    have hS1_closed : IsClosed S1 :=
      isClosed_Icc.inter (isClosed_le continuous_const hp_cont)
    have hS1_bdd : BddAbove S1 := ⟨t2, fun t ht => ht.1.2⟩
    set t1 : ℝ := sSup S1
    have ht1_mem : t1 ∈ S1 := hS1_closed.csSup_mem hS1_ne hS1_bdd
    have ht1_lt_t2 : t1 < t2 := by
      by_contra hge; push Not at hge
      have : t1 = t2 := le_antisymm ht1_mem.1.2 hge
      have : 1 - ε ≤ p t2 := this ▸ ht1_mem.2
      linarith
    have hpt1_eq : p t1 = 1 - ε := by
      by_contra hne
      have hgt1 : 1 - ε < p t1 := lt_of_le_of_ne ht1_mem.2 (Ne.symm hne)
      have hev := hp_cont.continuousAt.eventually (lt_mem_nhds hgt1)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      set s := min t2 (t1 + δ / 2)
      have hs_gt : t1 < s := lt_min ht1_lt_t2 (by linarith)
      have hs_mem : s ∈ S1 := by
        refine ⟨⟨le_trans ht1_mem.1.1 (le_of_lt hs_gt), min_le_left _ _⟩, le_of_lt (hball ?_)⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right t2 (t1 + δ / 2)]
      linarith [le_csSup hS1_bdd hs_mem]
    have hopen : ∀ t ∈ Set.Ioo t1 t2, ε < p t ∧ p t < 1 - ε := by
      intro t ⟨ht1, ht2⟩
      constructor
      · by_contra hle; push Not at hle
        have : t ∈ S2 := ⟨⟨le_trans ht1_mem.1.1 (le_of_lt ht1), le_trans (le_of_lt ht2) ht2_mem.1.2⟩, hle⟩
        linarith [csInf_le hS2_bdd this]
      · by_contra hge; push Not at hge
        have : t ∈ S1 := ⟨⟨le_trans ht1_mem.1.1 (le_of_lt ht1), le_of_lt ht2⟩, hge⟩
        linarith [le_csSup hS1_bdd this]
    set g : ℝ → ℝ := fun t => Real.arccos (2 * p t - 1)
    have hg_cont : ContinuousOn g (Set.Icc t1 t2) :=
      (Real.continuous_arccos.comp ((continuous_const.mul hp_cont).sub continuous_const)).continuousOn
    have hg_diff : ∀ t ∈ Set.Ioo t1 t2, HasDerivAt g (-(2 * deriv p t) / Real.sqrt (1 - (2 * p t - 1) ^ 2)) t := by
      intro t ht
      obtain ⟨hlo, hhi⟩ := hopen t ht
      have hinner : HasDerivAt (fun s => 2 * p s - 1) (2 * deriv p t) t := by
        have h1 : HasDerivAt (fun s => 2 * p s) (2 * deriv p t) t :=
          (hp_diff t).hasDerivAt.const_mul 2
        have h2 := h1.fun_sub (hasDerivAt_const t (1 : ℝ))
        simpa using h2
      have hne1 : 2 * p t - 1 ≠ -1 := by linarith
      have hne2 : 2 * p t - 1 ≠ 1 := by linarith
      have hcomp := (Real.hasDerivAt_arccos hne1 hne2).comp t hinner
      have hcomp_eq : -(1 / Real.sqrt (1 - (2 * p t - 1) ^ 2)) * (2 * deriv p t) =
          -(2 * deriv p t) / Real.sqrt (1 - (2 * p t - 1) ^ 2) := by ring
      rwa [hcomp_eq] at hcomp
    obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_slope g
      (fun t => -(2 * deriv p t) / Real.sqrt (1 - (2 * p t - 1) ^ 2))
      ht1_lt_t2 hg_cont hg_diff
    obtain ⟨hlo, hhi⟩ := hopen c hc
    have hsqrt_eq : Real.sqrt (1 - (2 * p c - 1) ^ 2) = 2 * Real.sqrt (p c * (1 - p c)) := by
      have h1 : 1 - (2 * p c - 1) ^ 2 = 4 * (p c * (1 - p c)) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hpos_sq : 0 < Real.sqrt (p c * (1 - p c)) :=
      Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
    have hg_slope_le : (g t2 - g t1) / (t2 - t1) ≤ 2 * σ := by
      rw [← hderiv_c, hsqrt_eq]
      have hnum : -(2 * deriv p c) ≤ 2 * (2 * σ * Real.sqrt (p c * (1 - p c))) := by
        have := (abs_le.1 (hp_bound c)).1
        linarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hgt : g t2 - g t1 ≤ 2 * σ * (t2 - t1) := by
      rwa [div_le_iff₀ (sub_pos.2 ht1_lt_t2)] at hg_slope_le
    have hgt_T : g t2 - g t1 ≤ 2 * σ * T := by
      have hdt : t2 - t1 ≤ T := by linarith [ht1_mem.1.1, ht2_mem.1.2]
      nlinarith
    have hgt_eq : g t2 - g t1 = Real.arccos (2 * ε - 1) - Real.arccos (1 - 2 * ε) := by
      simp only [g, hpt2_eq, hpt1_eq]; ring_nf
    linarith
  have hdiv : Real.pi / (2 * T) ≤ σ := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * T)]
    linarith
  calc (Real.pi / (2 * T)) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = V := hσ_sq

end O13Battery
