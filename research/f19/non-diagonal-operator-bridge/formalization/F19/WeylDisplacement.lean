import F19.FockBargmann
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Bargmann–Fock Isometry and Unitary Weyl Displacement Operator

This module constructs:
1. The Gaussian Bargmann measure `gaussMeasure` on `ℝ × ℝ` with density `(1/π) exp(-(u² + v²))`.
2. Orthonormality of the Bargmann monomials `e_n(u, v) = (u + i v)^n / √(n!)` in `Lp ℂ 2 gaussMeasure`.
3. The isometric Bargmann transform `bargmannIso : FockSpace →ₗᵢ[ℂ] Lp ℂ 2 gaussMeasure`,
   identifying `⟪φ, ψ⟫_ℂ` with the Gaussian planar integral of `conj(F_φ) * F_ψ`.
4. Totality of coherent states in `FockSpace`.
5. The unitary Weyl displacement operator `weylDisplacement (α : ℂ) : FockSpace ≃ₗᵢ[ℂ] FockSpace`,
   with exact Weyl composition law, Bargmann shift identity, and Husimi displacement covariance.
-/

noncomputable section

open MeasureTheory Complex Real Filter Topology
open scoped InnerProductSpace BigOperators

namespace F19

/-- Gaussian density `(1/π) exp(-(u² + v²))` on `ℝ × ℝ`. -/
def gaussDensity (p : ℝ × ℝ) : ℝ :=
  (1 / Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))

lemma gaussDensity_pos (p : ℝ × ℝ) : 0 < gaussDensity p := by
  unfold gaussDensity; positivity

lemma gaussDensity_nonneg (p : ℝ × ℝ) : 0 ≤ gaussDensity p :=
  (gaussDensity_pos p).le

lemma gaussDensity_measurable : Measurable gaussDensity := by
  unfold gaussDensity
  exact measurable_const.mul (Real.measurable_exp.comp
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)).neg)

/-- Gaussian Bargmann measure `dμ(u, v) = (1/π) exp(-(u² + v²)) du dv` on `ℝ × ℝ`. -/
def gaussMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity (fun p => ENNReal.ofReal (gaussDensity p))

/-- Integrability of `r^k * exp(-r²)` on `(0, ∞)` for every `k : ℕ`. -/
lemma integrableOn_pow_mul_exp_neg_sq (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Set.Ioi 0) volume := by
  have hcont : Continuous (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_pow 2).neg)
  have hlim : Tendsto (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2) / 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
    have h1 : Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Tendsto (fun r : ℝ => (2 : ℝ) ^ k * ((r ^ 2 / 2) ^ k * Real.exp (-(r ^ 2 / 2)))) atTop (𝓝 0) := by
      simpa using (h1.comp hsq).const_mul ((2 : ℝ) ^ k)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (by positivity)]
    have hrk : r ^ k ≤ r ^ (2 * k) := by
      have h1r : (1 : ℝ) ≤ r ^ k := one_le_pow₀ hr
      have : r ^ k * 1 ≤ r ^ k * r ^ k := mul_le_mul_of_nonneg_left h1r (by positivity)
      simpa [← pow_add, two_mul] using this
    have hr2 : (2 : ℝ) ^ k * ((r ^ 2 / 2) ^ k * Real.exp (-(r ^ 2 / 2))) =
        r ^ (2 * k) * Real.exp (-(r ^ 2) / 2) := by
      rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity), ← pow_mul, mul_comm 2 k, neg_div]
    rw [hr2]
    exact mul_le_mul_of_nonneg_right hrk (Real.exp_nonneg _)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num)
  have hM0 : ∃ C : ℝ, ∀ r ≥ 0, r ^ k * Real.exp (-(r ^ 2) / 2) ≤ C := by
    have hbd : BddAbove ((fun r : ℝ => r ^ k * Real.exp (-(r ^ 2) / 2)) '' Set.Icc 0 (max M 0)) :=
      isCompact_Icc.bddAbove_image
        ((continuous_pow k).mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).continuousOn
    obtain ⟨C₀, hC₀⟩ := hbd
    refine ⟨max C₀ 1, fun r hr => ?_⟩
    by_cases hle : r ≤ max M 0
    · exact le_trans (hC₀ ⟨r, ⟨hr, hle⟩, rfl⟩) (le_max_left _ _)
    · have hgt : M ≤ r := le_trans (le_max_left _ _) (le_of_not_ge hle)
      have hd := hM r hgt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact le_trans hd.le (le_max_right _ _)
  obtain ⟨C, hC⟩ := hM0
  have hgauss : IntegrableOn (fun r : ℝ => C * Real.exp (-(1 / 2 : ℝ) * r ^ 2)) (Set.Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).integrableOn
  refine hgauss.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.exp_nonneg _))]
  have hsplit : Real.exp (-(r ^ 2)) = Real.exp (-(r ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC r hr.le) (Real.exp_nonneg _)

/-- Standard radial Gamma integral `∫_{r > 0} r^(2n + 1) exp(-r²) dr = n! / 2`. -/
lemma integral_rpow_odd_exp_neg_sq (n : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n + 1) * Real.exp (-(r ^ 2)) = (Nat.factorial n : ℝ) / 2 := by
  induction n with
  | zero =>
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun r : ℝ => -(1 / 2 : ℝ) * Real.exp (-(r ^ 2))) (x * Real.exp (-(x ^ 2))) x := by
      intro x
      have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * x)) x := by
        have hp := (hasDerivAt_pow 2 x).fun_neg
        rwa [show -((2 : ℕ) * x ^ (2 - 1)) = -(2 * x) by norm_num] at hp
      have h2 := (h1.exp).const_mul (-(1 / 2 : ℝ))
      rwa [show -(1 / 2 : ℝ) * (Real.exp (-(x ^ 2)) * -(2 * x)) = x * Real.exp (-(x ^ 2)) by ring] at h2
    have htend : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hexp : Tendsto (fun r : ℝ => Real.exp (-(r ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
      simpa using hexp.const_mul (-(1 / 2 : ℝ))
    have hint : IntegrableOn (fun r : ℝ => r * Real.exp (-(r ^ 2))) (Set.Ioi 0) volume := by
      simpa using integrableOn_pow_mul_exp_neg_sq 1
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint htend
    simpa using hval
  | succ k ih =>
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun r : ℝ => -(1 / 2 : ℝ) * r ^ (2 * k + 2) * Real.exp (-(r ^ 2)))
          (x ^ (2 * (k + 1) + 1) * Real.exp (-(x ^ 2)) -
            ((k + 1 : ℕ) : ℝ) * (x ^ (2 * k + 1) * Real.exp (-(x ^ 2)))) x := by
      intro x
      have hpow : HasDerivAt (fun r : ℝ => r ^ (2 * k + 2)) ((2 * k + 2 : ℕ) * x ^ (2 * k + 1)) x := by
        simpa using hasDerivAt_pow (2 * k + 2) x
      have hexp : HasDerivAt (fun r : ℝ => Real.exp (-(r ^ 2))) (-(2 * x) * Real.exp (-(x ^ 2))) x := by
        have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2)) (-(2 * x)) x := by
          have hp := (hasDerivAt_pow 2 x).fun_neg
          rwa [show -((2 : ℕ) * x ^ (2 - 1)) = -(2 * x) by norm_num] at hp
        simpa [mul_comm] using h1.exp
      have hprod := (hpow.const_mul (-(1 / 2 : ℝ))).mul hexp
      rwa [show -(1 / 2 : ℝ) * ((2 * k + 2 : ℕ) * x ^ (2 * k + 1)) * Real.exp (-(x ^ 2)) +
          -(1 / 2 : ℝ) * x ^ (2 * k + 2) * (-(2 * x) * Real.exp (-(x ^ 2))) =
          x ^ (2 * (k + 1) + 1) * Real.exp (-(x ^ 2)) -
          ((k + 1 : ℕ) : ℝ) * (x ^ (2 * k + 1) * Real.exp (-(x ^ 2))) by push_cast; ring] at hprod
    have htend : Tendsto (fun r : ℝ => -(1 / 2 : ℝ) * r ^ (2 * k + 2) * Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hpow_exp : Tendsto (fun t : ℝ => t ^ (k + 1) * Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
      have hcomp := hpow_exp.comp hsq
      have heq : (fun r : ℝ => -(1 / 2 : ℝ) * r ^ (2 * k + 2) * Real.exp (-(r ^ 2))) =
          fun r => -(1 / 2 : ℝ) * ((r ^ 2) ^ (k + 1) * Real.exp (-(r ^ 2))) := by
        ext r; rw [← pow_mul]; ring_nf
      rw [heq]
      simpa using hcomp.const_mul (-(1 / 2 : ℝ))
    have hint1 := integrableOn_pow_mul_exp_neg_sq (2 * (k + 1) + 1)
    have hint2 := (integrableOn_pow_mul_exp_neg_sq (2 * k + 1)).const_mul ((k + 1 : ℕ) : ℝ)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) (hint1.sub hint2) htend
    simp only [zero_pow (by omega : 2 * k + 2 ≠ 0), mul_zero, zero_mul, sub_zero] at hftc
    rw [integral_sub hint1 hint2, integral_const_mul, ih] at hftc
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    linarith

/-- Angular orthogonality `∫ θ in (-π)..π, exp(i * (n - m) * θ) dθ = if m = n then 2π else 0`. -/
lemma integral_exp_I_mul_sub (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one, ↓reduceIte]
    push_cast; ring
  · simp only [hmn, ↓reduceIte]
    have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      intro h
      have hz : (n : ℤ) - (m : ℤ) = 0 := by exact_mod_cast h
      exact hmn (by omega)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ => Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (t : ℂ)) /
          (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I))
          (Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (t : ℂ))
          (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I)
      have h2 := (h1.cexp).div_const (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hne] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have heq : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (Real.pi : ℂ) =
          ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) +
            ((n : ℤ) - (m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add]
      have hper : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
        rw [show ((n : ℤ) - (m : ℤ) : ℂ) = (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) by push_cast; rfl]
        exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - (m : ℤ))
      rw [hper, mul_one]
    rw [heq, sub_self]

/-- The `n`-th Bargmann monomial function `e_n(u, v) = (u + i v)^n / √(n!)` on `ℝ × ℝ`. -/
def bargmannMonomialFun (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ n / (Real.sqrt (Nat.factorial n) : ℂ)

lemma bargmannMonomialFun_continuous (n : ℕ) : Continuous (bargmannMonomialFun n) := by
  unfold bargmannMonomialFun
  exact (((Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).pow n).div_const _

/-- Key Bargmann monomial orthogonality integral on `ℝ × ℝ` with Gaussian weight. -/
theorem bargmannMonomial_integral_inner (m n : ℕ) :
    ∫ p : ℝ × ℝ, (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmannMonomialFun m p) * bargmannMonomialFun n p) =
      if m = n then (1 : ℂ) else 0 := by
  rw [← integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  have hfactor : ∀ p : ℝ × ℝ,
      p.1 • ((gaussDensity (polarCoord.symm p) : ℂ) *
        (starRingEnd ℂ (bargmannMonomialFun m (polarCoord.symm p)) *
          bargmannMonomialFun n (polarCoord.symm p))) =
      ((1 / ((Real.pi : ℂ) * (Real.sqrt (Nat.factorial m) : ℂ) * (Real.sqrt (Nat.factorial n) : ℂ))) *
        ((p.1 ^ (m + n + 1) * Real.exp (-(p.1 ^ 2)) : ℝ) : ℂ)) *
      Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
    intro ⟨r, θ⟩
    simp only [polarCoord_symm_apply, gaussDensity, bargmannMonomialFun, Complex.real_smul]
    have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg r]
    have hz : ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I =
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, mul_add]
      push_cast; ring
    have hconj_e : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    rw [hcs, hz]
    simp only [map_div₀, map_pow, map_mul, Complex.conj_ofReal, hconj_e, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_mul : Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hpow_r : (r : ℂ) * ((r : ℂ) ^ m * (r : ℂ) ^ n) = (r : ℂ) ^ (m + n + 1) := by
      rw [pow_succ, pow_add]; ring
    rw [Complex.ofReal_pow]
    calc (r : ℂ) * ((1 / (Real.pi : ℂ) * (Real.exp (-(r ^ 2)) : ℂ)) *
          ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I)) / (Real.sqrt (Nat.factorial m) : ℂ) *
            ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) / (Real.sqrt (Nat.factorial n) : ℂ))))
        = (1 / ((Real.pi : ℂ) * (Real.sqrt (Nat.factorial m) : ℂ) * (Real.sqrt (Nat.factorial n) : ℂ)) *
            ((r : ℂ) * ((r : ℂ) ^ m * (r : ℂ) ^ n) * (Real.exp (-(r ^ 2)) : ℂ))) *
          (Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) := by ring
      _ = (1 / ((Real.pi : ℂ) * (Real.sqrt (Nat.factorial m) : ℂ) * (Real.sqrt (Nat.factorial n) : ℂ)) *
            ((r : ℂ) ^ (m + n + 1) * (Real.exp (-(r ^ 2)) : ℂ))) *
          Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
          rw [hpow_r, hexp_mul]
  simp_rw [hfactor]
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod_mul
    (f := fun r : ℝ => (1 / (Real.pi * Real.sqrt (Nat.factorial m) * Real.sqrt (Nat.factorial n)) : ℂ) *
      ((r ^ (m + n + 1) * Real.exp (-(r ^ 2)) : ℝ) : ℂ))
    (g := fun θ : ℝ => Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ)))]
  have hang : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
      if m = n then (2 * Real.pi : ℂ) else 0 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact integral_exp_I_mul_sub m n
  rw [hang]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    rw [integral_const_mul, show (∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + m + 1) * Real.exp (-(a ^ 2)) : ℝ) : ℂ)) = ((∫ a in Set.Ioi (0 : ℝ), a ^ (m + m + 1) * Real.exp (-(a ^ 2)) : ℝ) : ℂ) from (Complex.ofRealCLM.integral_comp_comm (integrableOn_pow_mul_exp_neg_sq (m + m + 1))), show m + m + 1 = 2 * m + 1 by omega,
        integral_rpow_odd_exp_neg_sq m]
    have hsq : ((Real.sqrt (Nat.factorial m) : ℂ)) * ((Real.sqrt (Nat.factorial m) : ℂ)) =
        (Nat.factorial m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsq_ne : (Real.sqrt (Nat.factorial m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m)))
    push_cast
    field_simp [hpi, hsq_ne]
    rw [show (Real.sqrt (Nat.factorial m) : ℂ) ^ 2 = (Nat.factorial m : ℂ) by
      rw [sq, hsq]]
  · simp [hmn]


lemma integral_gaussMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) :
    ∫ p : ℝ × ℝ, f p ∂gaussMeasure = ∫ p : ℝ × ℝ, gaussDensity p • f p := by
  unfold gaussMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (gaussDensity_measurable.ennreal_ofReal)
    (ae_of_all _ (fun p => ENNReal.ofReal_lt_top))]
  congr 1; ext p
  rw [ENNReal.toReal_ofReal (gaussDensity_nonneg p)]

lemma bargmannMonomial_memLp (n : ℕ) : MemLp (bargmannMonomialFun n) 2 gaussMeasure := by
  rw [memLp_two_iff_integrable_sq_norm (bargmannMonomialFun_continuous n).aestronglyMeasurable]
  unfold gaussMeasure
  rw [integrable_withDensity_iff (gaussDensity_measurable.ennreal_ofReal)
    (ae_of_all _ (fun p => ENNReal.ofReal_lt_top))]
  have heq : (fun p : ℝ × ℝ => ‖bargmannMonomialFun n p‖ ^ 2 * (ENNReal.ofReal (gaussDensity p)).toReal) =
      fun p : ℝ × ℝ => (gaussDensity p * (1 / (Nat.factorial n : ℝ))) * (p.1 ^ 2 + p.2 ^ 2) ^ n := by
    ext p
    rw [ENNReal.toReal_ofReal (gaussDensity_nonneg p)]
    unfold bargmannMonomialFun
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
    have hnorm : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
    rw [hnorm]; ring
  rw [heq]
  -- Cartesian product bound: (x² + y²)^n ≤ 2^n (x^(2n) + y^(2n)), integrable on ℝ × ℝ
  have hint_1d : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) volume := by
    intro k
    have hpos : IntegrableOn (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) (Set.Ioi 0) volume :=
      integrableOn_pow_mul_exp_neg_sq (2 * k)
    have hneg : IntegrableOn (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) (Set.Iio 0) volume := by
      have h := hpos.comp_neg
      have hset : -(Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext x; simp
      rw [hset] at h
      refine h.congr_fun (fun x _ => ?_) measurableSet_Iio
      have hev : (-x) ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
      simp [hev]
    have hboth : IntegrableOn (fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2))) (Set.Iio 0 ∪ Set.Ioi 0) volume :=
      hneg.union hpos
    rw [← integrableOn_univ]
    refine hboth.congr_set_ae ?_
    have hdiff : (Set.univ : Set ℝ) \ (Set.Iio 0 ∪ Set.Ioi 0) = {0} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Set.mem_singleton_iff, true_and, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
    exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨by simp, by rw [hdiff]; simp⟩)
  have h0 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume := by
    simpa using hint_1d 0
  have hprod1 : Integrable (fun p : ℝ × ℝ => (p.1 ^ (2 * n) * Real.exp (-(p.1 ^ 2))) * Real.exp (-(p.2 ^ 2))) volume := by
    rw [Measure.volume_eq_prod]; exact (hint_1d n).mul_prod h0
  have hprod2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2)) * (p.2 ^ (2 * n) * Real.exp (-(p.2 ^ 2)))) volume := by
    rw [Measure.volume_eq_prod]; exact h0.mul_prod (hint_1d n)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (2 ^ n / (Real.pi * (Nat.factorial n : ℝ))) *
        ((p.1 ^ (2 * n) * Real.exp (-(p.1 ^ 2))) * Real.exp (-(p.2 ^ 2)) +
          Real.exp (-(p.1 ^ 2)) * (p.2 ^ (2 * n) * Real.exp (-(p.2 ^ 2))))) volume :=
    (hprod1.add hprod2).const_mul _
  have hcont : Continuous (fun p : ℝ × ℝ => (gaussDensity p * (1 / (Nat.factorial n : ℝ))) * (p.1 ^ 2 + p.2 ^ 2) ^ n) := by
    unfold gaussDensity
    exact (((continuous_const.mul (Real.continuous_exp.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)).neg)).mul continuous_const).mul
      (((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow n))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (by unfold gaussDensity; positivity)]
  have hxy : (p.1 ^ 2 + p.2 ^ 2) ^ n ≤ 2 ^ n * (p.1 ^ (2 * n) + p.2 ^ (2 * n)) := by
    have hmax : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * max (p.1 ^ 2) (p.2 ^ 2) := by
      linarith [le_max_left (p.1 ^ 2) (p.2 ^ 2), le_max_right (p.1 ^ 2) (p.2 ^ 2)]
    calc (p.1 ^ 2 + p.2 ^ 2) ^ n
        ≤ (2 * max (p.1 ^ 2) (p.2 ^ 2)) ^ n := pow_le_pow_left₀ (by positivity) hmax n
      _ = 2 ^ n * (max (p.1 ^ 2) (p.2 ^ 2)) ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * (p.1 ^ (2 * n) + p.2 ^ (2 * n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total (p.1 ^ 2) (p.2 ^ 2) with h | h
          · rw [max_eq_right h, ← pow_mul]; linarith [show 0 ≤ p.1 ^ (2 * n) by rw [pow_mul]; positivity]
          · rw [max_eq_left h, ← pow_mul]; linarith [show 0 ≤ p.2 ^ (2 * n) by rw [pow_mul]; positivity]
  have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) = Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold gaussDensity
  rw [hexp]
  have hnn : 0 ≤ (1 / Real.pi * (Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))) * (1 / (Nat.factorial n : ℝ))) := by positivity
  calc 1 / Real.pi * (Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))) * (1 / (Nat.factorial n : ℝ)) * (p.1 ^ 2 + p.2 ^ 2) ^ n
      ≤ 1 / Real.pi * (Real.exp (-(p.1 ^ 2)) * Real.exp (-(p.2 ^ 2))) * (1 / (Nat.factorial n : ℝ)) * (2 ^ n * (p.1 ^ (2 * n) + p.2 ^ (2 * n))) :=
        mul_le_mul_of_nonneg_left hxy hnn
    _ = 2 ^ n / (Real.pi * (Nat.factorial n : ℝ)) *
          ((p.1 ^ (2 * n) * Real.exp (-(p.1 ^ 2))) * Real.exp (-(p.2 ^ 2)) +
            Real.exp (-(p.1 ^ 2)) * (p.2 ^ (2 * n) * Real.exp (-(p.2 ^ 2)))) := by ring

/-- The `n`-th Bargmann monomial as an element of `Lp ℂ 2 gaussMeasure`. -/
def bargmannMonomial (n : ℕ) : Lp ℂ 2 gaussMeasure :=
  (bargmannMonomial_memLp n).toLp (bargmannMonomialFun n)

lemma bargmannMonomial_inner (m n : ℕ) :
    ⟪bargmannMonomial m, bargmannMonomial n⟫_ℂ = if m = n then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun p : ℝ × ℝ => ⟪(bargmannMonomial m : ℝ × ℝ → ℂ) p, (bargmannMonomial n : ℝ × ℝ → ℂ) p⟫_ℂ)
      =ᵐ[gaussMeasure]
      (fun p : ℝ × ℝ => starRingEnd ℂ (bargmannMonomialFun m p) * bargmannMonomialFun n p) := by
    filter_upwards [(bargmannMonomial_memLp m).coeFn_toLp, (bargmannMonomial_memLp n).coeFn_toLp]
      with p hpm hpn
    unfold bargmannMonomial
    rw [hpm, hpn, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, integral_gaussMeasure_eq]
  simpa only [Complex.real_smul] using bargmannMonomial_integral_inner m n

lemma bargmannMonomial_orthonormal : Orthonormal ℂ bargmannMonomial := by
  rw [orthonormal_iff_ite]
  exact bargmannMonomial_inner

lemma orthonormal_norm_sq_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {e : ℕ → E} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : ⟪c a • e a, ∑ i ∈ s, c i • e i⟫_ℂ = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [inner_smul_left, inner_smul_right, he.2 (ne_of_mem_of_not_mem hi ha).symm, mul_zero, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero, norm_smul, he.1 a, mul_one, ih]

/-- Partial sums of an orthonormal series in a complete inner product space are Cauchy. -/
lemma summable_smul_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {e : ℕ → E} (he : Orthonormal ℂ e) (ψ : FockSpace) :
    Summable (fun n : ℕ => (ψ : ℕ → ℂ) n • e n) := by
  have hnorm_sq : Summable (fun n : ℕ => ‖(ψ : ℕ → ℂ) n‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp ψ.2
    refine h.congr (fun n => ?_)
    have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
    rw [h2, Real.rpow_two]
  rw [summable_iff_cauchySeq_finset]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨t₀, ht₀⟩ := (summable_iff_vanishing_norm.mp hnorm_sq) (ε ^ 2) hε2
  refine ⟨t₀, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have hsub : (∑ i ∈ s, (ψ : ℕ → ℂ) i • e i) - (∑ i ∈ t, (ψ : ℕ → ℂ) i • e i) =
      ∑ i ∈ s ∪ t, (if i ∈ s then (ψ : ℕ → ℂ) i else 0) • e i -
      ∑ i ∈ s ∪ t, (if i ∈ t then (ψ : ℕ → ℂ) i else 0) • e i := by
    congr 1
    · symm; rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi => by simp [hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [hi])
    · symm; rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi => by simp [hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  rw [hsub, ← Finset.sum_sub_distrib]
  have hterm : ∀ i, (if i ∈ s then (ψ : ℕ → ℂ) i else 0) • e i - (if i ∈ t then (ψ : ℕ → ℂ) i else 0) • e i =
      ((if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)) • e i := by
    intro i; rw [sub_smul]
  simp_rw [hterm]
  have hpyth := orthonormal_norm_sq_sum he (s ∪ t) (fun i => (if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0))
  have hlt : ‖∑ i ∈ s ∪ t, ((if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)) • e i‖ ^ 2 < ε ^ 2 := by
    rw [hpyth]
    let d := (s \ t) ∪ (t \ s)
    have hdisj : Disjoint d t₀ := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_right ht Finset.sdiff_disjoint,
             Finset.disjoint_of_subset_right hs Finset.sdiff_disjoint⟩
    have hle : (∑ i ∈ s ∪ t, ‖(if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)‖ ^ 2) =
        ∑ i ∈ d, ‖(ψ : ℕ → ℂ) i‖ ^ 2 := by
      calc ∑ i ∈ s ∪ t, ‖(if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)‖ ^ 2
          = ∑ i ∈ (s ∪ t).filter (fun i => i ∈ d), ‖(if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)‖ ^ 2 := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i hi hnot
            simp only [Finset.mem_filter, hi, true_and, d, Finset.mem_union, Finset.mem_sdiff] at hnot
            by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp_all
        _ = ∑ i ∈ d, ‖(ψ : ℕ → ℂ) i‖ ^ 2 := by
            have hfeq : (s ∪ t).filter (fun i => i ∈ d) = d := by
              ext i; simp only [Finset.mem_filter, d, Finset.mem_union, Finset.mem_sdiff]
              tauto
            rw [hfeq]
            apply Finset.sum_congr rfl
            intro i hi
            simp only [d, Finset.mem_union, Finset.mem_sdiff] at hi
            rcases hi with ⟨his, hit⟩ | ⟨hit, his⟩
            · simp [his, hit]
            · simp [his, hit]
    have hlt_d := ht₀ d hdisj
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hlt_d
    exact lt_of_eq_of_lt hle hlt_d
  nlinarith [norm_nonneg (∑ i ∈ s ∪ t, ((if i ∈ s then (ψ : ℕ → ℂ) i else 0) - (if i ∈ t then (ψ : ℕ → ℂ) i else 0)) • e i)]

/-- The Bargmann–Fock linear isometry `FockSpace →ₗᵢ[ℂ] Lp ℂ 2 gaussMeasure`. -/
def bargmannIso : FockSpace →ₗᵢ[ℂ] Lp ℂ 2 gaussMeasure where
  toFun ψ := ∑' n : ℕ, (ψ : ℕ → ℂ) n • bargmannMonomial n
  map_add' φ ψ := by
    have h1 := summable_smul_orthonormal bargmannMonomial_orthonormal φ
    have h2 := summable_smul_orthonormal bargmannMonomial_orthonormal ψ
    have heq : (fun n : ℕ => ((φ + ψ : FockSpace) : ℕ → ℂ) n • bargmannMonomial n) =
        fun n => (φ : ℕ → ℂ) n • bargmannMonomial n + (ψ : ℕ → ℂ) n • bargmannMonomial n := by
      ext n; simp [add_smul]
    rw [heq, h1.tsum_add h2]
  map_smul' c ψ := by
    have heq : (fun n : ℕ => ((c • ψ : FockSpace) : ℕ → ℂ) n • bargmannMonomial n) =
        fun n => c • ((ψ : ℕ → ℂ) n • bargmannMonomial n) := by
      ext n; simp [smul_smul]
    rw [heq, (summable_smul_orthonormal bargmannMonomial_orthonormal ψ).tsum_const_smul c]; rfl
  norm_map' ψ := by
    have hsum := (summable_smul_orthonormal bargmannMonomial_orthonormal ψ).hasSum
    have htend : Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n‖ ^ 2)
        atTop (𝓝 (‖∑' n : ℕ, (ψ : ℕ → ℂ) n • bargmannMonomial n‖ ^ 2)) :=
      ((hsum.tendsto_sum_nat).norm).pow 2
    have hpyth : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n‖ ^ 2 =
        ∑ n ∈ Finset.range N, ‖(ψ : ℕ → ℂ) n‖ ^ 2 :=
      fun N => orthonormal_norm_sq_sum bargmannMonomial_orthonormal (Finset.range N) (fun n => (ψ : ℕ → ℂ) n)
    simp_rw [hpyth] at htend
    have hnorm_sq : HasSum (fun n : ℕ => ‖(ψ : ℕ → ℂ) n‖ ^ 2) (‖ψ‖ ^ 2) := by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hl := lp.norm_rpow_eq_tsum h2 ψ
      have hs := (memℓp_gen_iff h2).mp ψ.2
      have ht : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
      rw [ht, Real.rpow_two] at hl
      have hs' : Summable (fun n : ℕ => ‖(ψ : ℕ → ℂ) n‖ ^ 2) := by
        refine hs.congr (fun n => ?_); rw [ht, Real.rpow_two]
      rw [hl]
      simpa only [Real.rpow_two] using hs'.hasSum
    have heq : ‖∑' n : ℕ, (ψ : ℕ → ℂ) n • bargmannMonomial n‖ ^ 2 = ‖ψ‖ ^ 2 :=
      tendsto_nhds_unique htend hnorm_sq.tendsto_sum_nat
    change ‖∑' n : ℕ, (ψ : ℕ → ℂ) n • bargmannMonomial n‖ = ‖ψ‖
    nlinarith [norm_nonneg (∑' n : ℕ, (ψ : ℕ → ℂ) n • bargmannMonomial n), norm_nonneg ψ]

lemma bargmannIso_fockState (n : ℕ) : bargmannIso (fockState n) = bargmannMonomial n := by
  change ∑' k : ℕ, (fockState n : ℕ → ℂ) k • bargmannMonomial k = bargmannMonomial n
  have hterm : ∀ k : ℕ, (fockState n : ℕ → ℂ) k • bargmannMonomial k =
      if k = n then bargmannMonomial n else 0 := by
    intro k
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  simp_rw [hterm, tsum_ite_eq]

/-- Pointwise a.e. identification: `(bargmannIso ψ)(u, v) = F_ψ(u + i v)` for `gaussMeasure`-a.e. `(u, v)`. -/
theorem bargmannIso_apply_ae (ψ : FockSpace) :
    (bargmannIso ψ : ℝ × ℝ → ℂ) =ᵐ[gaussMeasure]
      (fun p : ℝ × ℝ => bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  have hsum := (summable_smul_orthonormal bargmannMonomial_orthonormal ψ).hasSum.tendsto_sum_nat
  have hinm : TendstoInMeasure gaussMeasure
      (fun N : ℕ => ((∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n : Lp ℂ 2 gaussMeasure) : ℝ × ℝ → ℂ))
      atTop (bargmannIso ψ : ℝ × ℝ → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun N => (Lp.aestronglyMeasurable _)) (Lp.aestronglyMeasurable _) ?_
    have hnorm : Tendsto (fun N : ℕ => ‖(∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n) - bargmannIso ψ‖)
        atTop (𝓝 0) := by
      have hsub := hsum.sub (tendsto_const_nhds (x := bargmannIso ψ))
      change Tendsto (fun N : ℕ => ‖(∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n) - bargmannIso ψ‖) atTop (𝓝 0)
      simpa [bargmannIso] using hsub.norm
    have heq : ∀ N : ℕ, eLpNorm (((∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n : Lp ℂ 2 gaussMeasure) : ℝ × ℝ → ℂ) -
        (bargmannIso ψ : ℝ × ℝ → ℂ)) 2 gaussMeasure =
        ENNReal.ofReal ‖(∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n) - bargmannIso ψ‖ := by
      intro N
      have hsub := Lp.coeFn_sub (∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n) (bargmannIso ψ)
      rw [eLpNorm_congr_ae hsub.symm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [heq]
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
    rw [ENNReal.ofReal_zero] at h0
    exact h0
  obtain ⟨ns, hns_mono, hns_ae⟩ := hinm.exists_seq_tendsto_ae
  have hsum_ae : ∀ N : ℕ,
      ((∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n • bargmannMonomial n : Lp ℂ 2 gaussMeasure) : ℝ × ℝ → ℂ) =ᵐ[gaussMeasure]
      (fun p : ℝ × ℝ => ∑ n ∈ Finset.range N, (ψ : ℕ → ℂ) n * bargmannMonomialFun n p) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 gaussMeasure
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range k, (ψ : ℕ → ℂ) n • bargmannMonomial n)
          ((ψ : ℕ → ℂ) k • bargmannMonomial k),
        ih,
        Lp.coeFn_smul ((ψ : ℕ → ℂ) k) (bargmannMonomial k),
        (bargmannMonomial_memLp k).coeFn_toLp] with p hadd hih hsmul hmon
      change ((∑ n ∈ Finset.range k, (ψ : ℕ → ℂ) n • bargmannMonomial n +
          (ψ : ℕ → ℂ) k • bargmannMonomial k : Lp ℂ 2 gaussMeasure) : ℝ × ℝ → ℂ) p = _
      rw [hadd, Pi.add_apply, hih, hsmul, Pi.smul_apply, smul_eq_mul]
      unfold bargmannMonomial
      rw [hmon]
  have hall_ae : ∀ᵐ p ∂gaussMeasure, ∀ j : ℕ,
      ((∑ n ∈ Finset.range (ns j), (ψ : ℕ → ℂ) n • bargmannMonomial n : Lp ℂ 2 gaussMeasure) : ℝ × ℝ → ℂ) p =
      ∑ n ∈ Finset.range (ns j), (ψ : ℕ → ℂ) n * bargmannMonomialFun n p :=
    ae_all_iff.mpr (fun j => hsum_ae (ns j))
  filter_upwards [hns_ae, hall_ae] with p hp_lim hp_eq
  have hlim1 : Tendsto (fun j : ℕ => ∑ n ∈ Finset.range (ns j), (ψ : ℕ → ℂ) n * bargmannMonomialFun n p)
      atTop (𝓝 ((bargmannIso ψ : ℝ × ℝ → ℂ) p)) := by
    simpa only [← hp_eq] using hp_lim
  have hlim2 : Tendsto (fun j : ℕ => ∑ n ∈ Finset.range (ns j), (ψ : ℕ → ℂ) n * bargmannMonomialFun n p)
      atTop (𝓝 (bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) := by
    have hpt := (bargmann_summable ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).hasSum.tendsto_sum_nat
    have hcomp := hpt.comp hns_mono.tendsto_atTop
    refine hcomp.congr (fun j => ?_)
    apply Finset.sum_congr rfl
    intro n _
    simp only [bargmannMonomialFun, mul_div_assoc]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Exact Bargmann–Fock inner product formula for ALL `φ, ψ ∈ ℓ²(ℕ, ℂ)`. -/
theorem inner_eq_bargmann_integral (φ ψ : FockSpace) :
    ⟪φ, ψ⟫_ℂ = ∫ p : ℝ × ℝ, (gaussDensity p : ℂ) *
      (starRingEnd ℂ (bargmann φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
  rw [← bargmannIso.inner_map_map φ ψ, MeasureTheory.L2.inner_def]
  have hae : (fun p : ℝ × ℝ => ⟪(bargmannIso φ : ℝ × ℝ → ℂ) p, (bargmannIso ψ : ℝ × ℝ → ℂ) p⟫_ℂ)
      =ᵐ[gaussMeasure]
      (fun p : ℝ × ℝ => starRingEnd ℂ (bargmann φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        bargmann ψ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
    filter_upwards [bargmannIso_apply_ae φ, bargmannIso_apply_ae ψ] with p hφ hψ
    rw [hφ, hψ, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, integral_gaussMeasure_eq]
  simp only [Complex.real_smul]

/-- Totality of coherent states in `FockSpace`: if `⟨α | ψ⟩ = 0` for all `α ∈ ℂ`, then `ψ = 0`. -/
theorem coherentState_total (ψ : FockSpace)
    (h : ∀ α : ℂ, ⟪coherentState α, ψ⟫_ℂ = 0) : ψ = 0 := by
  have hF : ∀ z : ℂ, bargmann ψ z = 0 := by
    intro z
    have h0 := h (starRingEnd ℂ z)
    rw [inner_coherentState_eq_bargmann, starRingEnd_self_apply] at h0
    have hexp_ne : (Real.exp (-(‖(starRingEnd ℂ) z‖ ^ 2 / 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    exact (mul_eq_zero.mp h0).resolve_left hexp_ne
  have hiso0 : bargmannIso ψ = 0 := by
    apply Lp.ext
    filter_upwards [bargmannIso_apply_ae ψ, Lp.coeFn_zero ℂ 2 gaussMeasure] with p hp hz
    rw [hp, hF, hz, Pi.zero_apply]
  exact bargmannIso.injective (by rw [hiso0, map_zero])


/-! ### Section 5: Bargmann Shift and Unitary Weyl Displacement Operator -/

/-- Weyl composition phase `exp((α * conj β - conj α * β) / 2)`. -/
def weylPhase (α β : ℂ) : ℂ :=
  Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2)

lemma norm_weylPhase (α β : ℂ) : ‖weylPhase α β‖ = 1 := by
  unfold weylPhase
  rw [Complex.norm_exp]
  have hre : ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2).re = 0 := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [hre, Real.exp_zero]

/-- Shift factor `exp(-|α|²/2) * exp(α * (u + i v))` for Bargmann displacement. -/
def shiftFactor (α : ℂ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))

/-- Phase-space shift `(u, v) ↦ (u - Re α, v + Im α)` corresponding to `z ↦ z - conj α`. -/
def shiftCoord (α : ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - α.re, p.2 + α.im)

lemma shiftCoord_add_eq (α : ℂ) (p : ℝ × ℝ) :
    shiftCoord α p = p + (-α.re, α.im) := by
  ext <;> simp [shiftCoord, sub_eq_add_neg]

lemma shiftCoord_complex (α : ℂ) (p : ℝ × ℝ) :
    ((shiftCoord α p).1 : ℂ) + ((shiftCoord α p).2 : ℂ) * Complex.I =
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - starRingEnd ℂ α := by
  apply Complex.ext <;> simp [shiftCoord]

/-- Key Gaussian weight identity: `|shiftFactor α p|² * gaussDensity p = gaussDensity (shiftCoord α p)`. -/
lemma norm_sq_shiftFactor_mul_gaussDensity (α : ℂ) (p : ℝ × ℝ) :
    ‖shiftFactor α p‖ ^ 2 * gaussDensity p = gaussDensity (shiftCoord α p) := by
  unfold shiftFactor gaussDensity shiftCoord
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp,
      mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hnorm : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : (α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)).re = α.re * p.1 - α.im * p.2 := by
    simp [Complex.mul_re]
  rw [hnorm, hre]
  calc Real.exp ((2 : ℕ) * -((α.re ^ 2 + α.im ^ 2) / 2)) *
        Real.exp ((2 : ℕ) * (α.re * p.1 - α.im * p.2)) *
        (1 / Real.pi * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))
      = 1 / Real.pi * (Real.exp ((2 : ℕ) * -((α.re ^ 2 + α.im ^ 2) / 2)) *
          Real.exp ((2 : ℕ) * (α.re * p.1 - α.im * p.2)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) := by ring
    _ = 1 / Real.pi * Real.exp (-((p.1 - α.re) ^ 2 + (p.2 + α.im) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2; push_cast; ring

/-- Pointwise Bargmann shift action `(T_α f)(z) = exp(-|α|²/2 + α z) * f(z - conj α)`. -/
def shiftFun (α : ℂ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  shiftFactor α p * f (shiftCoord α p)

lemma shiftFun_neg_cancel (α : ℂ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    shiftFun (-α) (shiftFun α f) p = f p := by
  unfold shiftFun shiftFactor shiftCoord
  have hcoord : (p.1 - (-α).re - α.re, p.2 + (-α).im + α.im) = p := by
    ext <;> simp
  rw [hcoord, norm_neg]
  have hmul : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) *
      Complex.exp (-α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
      ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) *
        Complex.exp (α * (((p.1 - (-α).re : ℝ) : ℂ) + ((p.2 + (-α).im : ℝ) : ℂ) * Complex.I))) = 1 := by
    have hnorm : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * starRingEnd ℂ α := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hexp_real : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) =
        Complex.exp (-(α * starRingEnd ℂ α)) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
      congr 1
      rw [show -(‖α‖ ^ 2 / 2) + -(‖α‖ ^ 2 / 2) = -(‖α‖ ^ 2) by ring, Complex.ofReal_neg, hnorm]
    have harg : (((p.1 - (-α).re : ℝ) : ℂ) + ((p.2 + (-α).im : ℝ) : ℂ) * Complex.I) =
        ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) + starRingEnd ℂ α := by
      apply Complex.ext <;> simp
    rw [harg]
    calc (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (-α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) + starRingEnd ℂ α)))
        = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ)) *
          (Complex.exp (-α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            Complex.exp (α * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) + starRingEnd ℂ α))) := by ring
      _ = Complex.exp (-(α * starRingEnd ℂ α)) *
          Complex.exp (-α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
            α * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) + starRingEnd ℂ α)) := by
          rw [hexp_real, ← Complex.exp_add]
      _ = Complex.exp 0 := by rw [← Complex.exp_add]; congr 1; ring
      _ = 1 := Complex.exp_zero
  rw [← mul_assoc, hmul, one_mul]

lemma gaussMeasure_equiv_volume : gaussMeasure ≪ volume ∧ volume ≪ gaussMeasure := by
  refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk (fun s hs hgs => ?_)⟩
  unfold gaussMeasure at hgs
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff (gaussDensity_measurable.ennreal_ofReal)] at hgs
  have h0 : ∀ᵐ p ∂(volume.restrict s), False := by
    filter_upwards [hgs] with p hp
    exact (ENNReal.ofReal_pos.mpr (gaussDensity_pos p)).ne' hp
  rw [ae_iff] at h0
  have hset : {a : ℝ × ℝ | ¬False} = Set.univ := by ext; simp
  rw [hset, Measure.restrict_apply_univ] at h0
  exact h0

lemma shiftFun_aestronglyMeasurable (α : ℂ) {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f gaussMeasure) :
    AEStronglyMeasurable (shiftFun α f) gaussMeasure := by
  have hsf_cont : Continuous (shiftFactor α) := by
    unfold shiftFactor
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
  have hmp : MeasurePreserving (shiftCoord α) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    have heq : shiftCoord α = fun p : ℝ × ℝ => p + (-α.re, α.im) := funext (shiftCoord_add_eq α)
    rw [heq]; exact measurePreserving_add_right volume (-α.re, α.im)
  have hf_vol : AEStronglyMeasurable f volume := hf.mono_ac gaussMeasure_equiv_volume.2
  have hcomp_vol : AEStronglyMeasurable (fun p => f (shiftCoord α p)) volume :=
    hf_vol.comp_measurePreserving hmp
  exact hsf_cont.aestronglyMeasurable.mul (hcomp_vol.mono_ac gaussMeasure_equiv_volume.1)

lemma shiftFun_eLpNorm_eq (α : ℂ) {f : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f gaussMeasure) :
    eLpNorm (shiftFun α f) 2 gaussMeasure = eLpNorm f 2 gaussMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1
  unfold gaussMeasure
  have hmf : AEMeasurable (fun p : ℝ × ℝ => ‖f p‖ₑ ^ (2 : ENNReal).toReal) volume :=
    ((hf.mono_ac gaussMeasure_equiv_volume.2).enorm).pow_const _
  have hmsf : AEMeasurable (fun p : ℝ × ℝ => ‖shiftFun α f p‖ₑ ^ (2 : ENNReal).toReal) volume :=
    (((shiftFun_aestronglyMeasurable α hf).mono_ac gaussMeasure_equiv_volume.2).enorm).pow_const _
  rw [lintegral_withDensity_eq_lintegral_mul₀ (gaussDensity_measurable.ennreal_ofReal.aemeasurable) hmsf,
      lintegral_withDensity_eq_lintegral_mul₀ (gaussDensity_measurable.ennreal_ofReal.aemeasurable) hmf]
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  simp_rw [h2, ENNReal.rpow_two]
  have hterm : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (gaussDensity p) * ‖shiftFun α f p‖ₑ ^ 2 =
      ENNReal.ofReal (gaussDensity (shiftCoord α p)) * ‖f (shiftCoord α p)‖ₑ ^ 2 := by
    intro p
    unfold shiftFun
    rw [enorm_mul, mul_pow, ← mul_assoc, mul_comm (ENNReal.ofReal (gaussDensity p))]
    congr 1
    rw [← enorm_pow, ← ofReal_norm, norm_pow,
        ← ENNReal.ofReal_mul (sq_nonneg _), norm_sq_shiftFactor_mul_gaussDensity]
  calc ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussDensity p) * ‖shiftFun α f p‖ₑ ^ 2
      = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussDensity (p + (-α.re, α.im))) * ‖f (p + (-α.re, α.im))‖ₑ ^ 2 := by
          apply lintegral_congr
          intro p; rw [hterm p, shiftCoord_add_eq]
    _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussDensity p) * ‖f p‖ₑ ^ 2 :=
          lintegral_add_right_eq_self
            (fun p : ℝ × ℝ => ENNReal.ofReal (gaussDensity p) * ‖f p‖ₑ ^ 2) (-α.re, α.im)

lemma shiftFun_memLp (α : ℂ) {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 gaussMeasure) :
    MemLp (shiftFun α f) 2 gaussMeasure := by
  refine ⟨shiftFun_aestronglyMeasurable α hf.aestronglyMeasurable, ?_⟩
  rw [shiftFun_eLpNorm_eq α hf.aestronglyMeasurable]
  exact hf.eLpNorm_lt_top

lemma shiftFun_ae_congr (α : ℂ) {f g : ℝ × ℝ → ℂ} (hfg : f =ᵐ[gaussMeasure] g) :
    shiftFun α f =ᵐ[gaussMeasure] shiftFun α g := by
  have hvol_ac : gaussMeasure ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol_ac' : volume ≪ gaussMeasure := by
    refine Measure.AbsolutelyContinuous.mk (fun s hs hgs => ?_)
    unfold gaussMeasure at hgs
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff (gaussDensity_measurable.ennreal_ofReal)] at hgs
    have h0 : ∀ᵐ p ∂(volume.restrict s), False := by
      filter_upwards [hgs] with p hp
      exact (ENNReal.ofReal_pos.mpr (gaussDensity_pos p)).ne' hp
    rw [ae_iff] at h0
    have hset : {a : ℝ × ℝ | ¬False} = Set.univ := by ext; simp
    rw [hset, Measure.restrict_apply_univ] at h0
    exact h0
  have hfg_vol : f =ᵐ[volume] g := hvol_ac' hfg
  have hmp : MeasurePreserving (shiftCoord α) (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    have heq : shiftCoord α = fun p : ℝ × ℝ => p + (-α.re, α.im) := funext (shiftCoord_add_eq α)
    rw [heq]; exact measurePreserving_add_right volume (-α.re, α.im)
  have hcomp : (fun p => f (shiftCoord α p)) =ᵐ[volume] (fun p => g (shiftCoord α p)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hfg_vol
  filter_upwards [hvol_ac hcomp] with p hp
  unfold shiftFun
  rw [hp]

/-- Unitary Bargmann shift `Lp ℂ 2 gaussMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 gaussMeasure`. -/
def bargmannShift (α : ℂ) : Lp ℂ 2 gaussMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 gaussMeasure where
  toFun F := (shiftFun_memLp α (Lp.memLp F)).toLp (shiftFun α F)
  invFun F := (shiftFun_memLp (-α) (Lp.memLp F)).toLp (shiftFun (-α) F)
  left_inv F := by
    apply Lp.ext
    filter_upwards [(shiftFun_memLp (-α) (Lp.memLp _)).coeFn_toLp,
      shiftFun_ae_congr (-α) (shiftFun_memLp α (Lp.memLp F)).coeFn_toLp] with p h1 h2
    rw [h1, h2, shiftFun_neg_cancel]
  right_inv F := by
    apply Lp.ext
    filter_upwards [(shiftFun_memLp α (Lp.memLp _)).coeFn_toLp,
      shiftFun_ae_congr α (shiftFun_memLp (-α) (Lp.memLp F)).coeFn_toLp] with p h1 h2
    rw [h1, h2]
    have hneg : shiftFun α (shiftFun (-α) F) p = F p := by
      simpa [neg_neg] using shiftFun_neg_cancel (-α) F p
    exact hneg
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(shiftFun_memLp α (Lp.memLp (F + G))).coeFn_toLp,
      Lp.coeFn_add ((shiftFun_memLp α (Lp.memLp F)).toLp (shiftFun α F))
        ((shiftFun_memLp α (Lp.memLp G)).toLp (shiftFun α G)),
      (shiftFun_memLp α (Lp.memLp F)).coeFn_toLp,
      (shiftFun_memLp α (Lp.memLp G)).coeFn_toLp,
      shiftFun_ae_congr α (Lp.coeFn_add F G)] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]
    simp [shiftFun, mul_add]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(shiftFun_memLp α (Lp.memLp (c • F))).coeFn_toLp,
      Lp.coeFn_smul c ((shiftFun_memLp α (Lp.memLp F)).toLp (shiftFun α F)),
      (shiftFun_memLp α (Lp.memLp F)).coeFn_toLp,
      shiftFun_ae_congr α (Lp.coeFn_smul c F)] with p h1 h2 h3 h4
    change _ = (c • (shiftFun_memLp α (Lp.memLp F)).toLp (shiftFun α F) : Lp ℂ 2 gaussMeasure) p
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
    simp [shiftFun]; ring
  norm_map' F := by
    change ‖(shiftFun_memLp α (Lp.memLp F)).toLp (shiftFun α F)‖ = ‖F‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (shiftFun_memLp α (Lp.memLp F)).coeFn_toLp,
        shiftFun_eLpNorm_eq α (Lp.aestronglyMeasurable F)]

lemma bargmannShift_coherentState (α β : ℂ) :
    bargmannShift α (bargmannIso (coherentState β)) =
      bargmannIso (weylPhase α β • coherentState (α + β)) := by
  apply Lp.ext
  filter_upwards [(shiftFun_memLp α (Lp.memLp _)).coeFn_toLp,
    shiftFun_ae_congr α (bargmannIso_apply_ae (coherentState β)),
    bargmannIso_apply_ae (weylPhase α β • coherentState (α + β))] with p h1 h2 h3
  change ((shiftFun_memLp α (Lp.memLp (bargmannIso (coherentState β)))).toLp
    (shiftFun α (bargmannIso (coherentState β))) : ℝ × ℝ → ℂ) p = _
  rw [h1, h2, h3, bargmann_smul, bargmann_coherentState]
  unfold shiftFun shiftFactor weylPhase
  dsimp only
  rw [shiftCoord_complex, bargmann_coherentState]
  have hnorm_add : (‖α + β‖ ^ 2 : ℂ) = (‖α‖ ^ 2 : ℂ) + (‖β‖ ^ 2 : ℂ) + α * starRingEnd ℂ β + starRingEnd ℂ α * β := by
    have h := Complex.mul_conj (α + β)
    have h1 := Complex.mul_conj α
    have h2 := Complex.mul_conj β
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h h1 h2
    rw [← h, ← h1, ← h2, map_add]; ring
  have hexp_lhs : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) =
      Complex.exp (((-(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]; congr 2
  have hexp_rhs : (Real.exp (-(‖α + β‖ ^ 2 / 2)) : ℂ) = Complex.exp (-(‖α + β‖ ^ 2 : ℂ) / 2) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  calc (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
        ((Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) * Complex.exp (β * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - starRingEnd ℂ α)))
      = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ)) *
        (Complex.exp (α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          Complex.exp (β * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - starRingEnd ℂ α))) := by ring
    _ = Complex.exp (((-(‖α‖ ^ 2 / 2) - ‖β‖ ^ 2 / 2 : ℝ) : ℂ) +
          α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) +
          β * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - starRingEnd ℂ α)) := by
        rw [hexp_lhs, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    _ = Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2 +
          (-(‖α + β‖ ^ 2 : ℂ) / 2) + (α + β) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
        congr 1; rw [hnorm_add]; push_cast; ring
    _ = Complex.exp ((α * starRingEnd ℂ β - starRingEnd ℂ α * β) / 2) *
        ((Real.exp (-(‖α + β‖ ^ 2 / 2)) : ℂ) * Complex.exp ((α + β) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))) := by
        rw [Complex.exp_add, Complex.exp_add, ← hexp_rhs]; ring

/-- `bargmannShift α` maps the closed Bargmann subspace `bargmannIso.range` into itself. -/
theorem bargmannShift_mem_range (α : ℂ) (ψ : FockSpace) :
    ∃ φ : FockSpace, bargmannIso φ = bargmannShift α (bargmannIso ψ) := by
  let K : Submodule ℂ FockSpace := Submodule.span ℂ (Set.range coherentState)
  have hK_dense : K.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    exact coherentState_total x (fun β => hx (coherentState β) (Submodule.subset_span ⟨β, rfl⟩))
  -- Preimage of the closed set (Set.range bargmannIso) under the continuous map (bargmannShift α ∘ bargmannIso)
  let S : Set FockSpace := (fun x => bargmannShift α (bargmannIso x)) ⁻¹' (Set.range bargmannIso)
  have hclosed_range : IsClosed (Set.range bargmannIso) :=
    bargmannIso.isometry.isClosedEmbedding.isClosed_range
  have hclosed_S : IsClosed S :=
    hclosed_range.preimage ((bargmannShift α).continuous.comp bargmannIso.continuous)
  have hK_sub : (K : Set FockSpace) ⊆ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨β, rfl⟩
      exact ⟨weylPhase α β • coherentState (α + β), (bargmannShift_coherentState α β).symm⟩
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩
      exact ⟨φ₁ + φ₂, by simp [hφ₁, hφ₂]⟩
    · rintro c x _ ⟨φ, hφ⟩
      exact ⟨c • φ, by simp [hφ]⟩
  have hcl_sub : (K.topologicalClosure : Set FockSpace) ⊆ S :=
    closure_minimal hK_sub hclosed_S
  have hmem : ψ ∈ S := hcl_sub (by rw [hK_dense]; trivial)
  exact hmem

/-- Unitary Weyl displacement operator `D(α) : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` defined via Bargmann pullback. -/
def weylDisplacementFun (α : ℂ) (ψ : FockSpace) : FockSpace :=
  Classical.choose (bargmannShift_mem_range α ψ)

lemma bargmannIso_weylDisplacementFun (α : ℂ) (ψ : FockSpace) :
    bargmannIso (weylDisplacementFun α ψ) = bargmannShift α (bargmannIso ψ) :=
  Classical.choose_spec (bargmannShift_mem_range α ψ)

def weylDisplacement (α : ℂ) : FockSpace ≃ₗᵢ[ℂ] FockSpace where
  toFun := weylDisplacementFun α
  invFun := weylDisplacementFun (-α)
  left_inv ψ := by
    apply bargmannIso.injective
    rw [bargmannIso_weylDisplacementFun, bargmannIso_weylDisplacementFun]
    exact (bargmannShift α).left_inv (bargmannIso ψ)
  right_inv ψ := by
    apply bargmannIso.injective
    rw [bargmannIso_weylDisplacementFun, bargmannIso_weylDisplacementFun]
    exact (bargmannShift α).right_inv (bargmannIso ψ)
  map_add' φ ψ := by
    apply bargmannIso.injective
    simp only [bargmannIso_weylDisplacementFun, map_add]
  map_smul' c ψ := by
    apply bargmannIso.injective
    simp only [bargmannIso_weylDisplacementFun, map_smul, RingHom.id_apply]
  norm_map' ψ := by
    change ‖weylDisplacementFun α ψ‖ = ‖ψ‖
    rw [← bargmannIso.norm_map (weylDisplacementFun α ψ), bargmannIso_weylDisplacementFun,
        (bargmannShift α).norm_map, bargmannIso.norm_map]

lemma bargmannIso_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    bargmannIso (weylDisplacement α ψ) = bargmannShift α (bargmannIso ψ) :=
  bargmannIso_weylDisplacementFun α ψ

lemma weylDisplacement_symm (α : ℂ) : (weylDisplacement α).symm = weylDisplacement (-α) := by ext ψ; rfl

/-- Exact Weyl displacement action on coherent states: `D(α)|β⟩ = exp((α conj β - conj α β)/2) |α + β⟩`. -/
theorem weylDisplacement_coherentState (α β : ℂ) :
    weylDisplacement α (coherentState β) = weylPhase α β • coherentState (α + β) := by
  apply bargmannIso.injective
  rw [bargmannIso_weylDisplacement, bargmannShift_coherentState]

/-- Exact Weyl composition law: `D(α) D(β) = exp((α conj β - conj α β)/2) D(α + β)`. -/
theorem weylDisplacement_mul (α β : ℂ) (ψ : FockSpace) :
    weylDisplacement α (weylDisplacement β ψ) = weylPhase α β • weylDisplacement (α + β) ψ := by
  -- Both sides agree on all coherent states and are continuous linear maps, hence equal on FockSpace
  have hcoh : ∀ γ : ℂ, ⟪coherentState γ, weylDisplacement α (weylDisplacement β ψ)⟫_ℂ =
      ⟪coherentState γ, weylPhase α β • weylDisplacement (α + β) ψ⟫_ℂ := by
    intro γ
    have h1 : ⟪coherentState γ, weylDisplacement α (weylDisplacement β ψ)⟫_ℂ =
        ⟪weylDisplacement (-β) (weylDisplacement (-α) (coherentState γ)), ψ⟫_ℂ := by
      rw [← (weylDisplacement (-α)).inner_map_map, ← weylDisplacement_symm,
          LinearIsometryEquiv.symm_apply_apply,
          ← (weylDisplacement (-β)).inner_map_map, ← weylDisplacement_symm,
          LinearIsometryEquiv.symm_apply_apply]
    have h2 : ⟪coherentState γ, weylPhase α β • weylDisplacement (α + β) ψ⟫_ℂ =
        weylPhase α β * ⟪weylDisplacement (-(α + β)) (coherentState γ), ψ⟫_ℂ := by
      rw [inner_smul_right, ← (weylDisplacement (-(α + β))).inner_map_map, ← weylDisplacement_symm,
          LinearIsometryEquiv.symm_apply_apply]
    rw [h1, h2, weylDisplacement_coherentState, map_smul, weylDisplacement_coherentState,
        weylDisplacement_coherentState, smul_smul, inner_smul_left, inner_smul_left]
    rw [show -β + (-α + γ) = -(α + β) + γ by ring, ← mul_assoc]
    congr 1
    unfold weylPhase
    rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_sub, map_mul, map_add, map_neg, starRingEnd_self_apply, map_ofNat]
    ring
  have hsub : weylDisplacement α (weylDisplacement β ψ) - weylPhase α β • weylDisplacement (α + β) ψ = 0 := by
    apply coherentState_total
    intro γ
    rw [inner_sub_right, hcoh γ, sub_self]
  exact sub_eq_zero.mp hsub

/-- Exact pointwise Bargmann shift identity for ALL `ψ ∈ ℓ²(ℕ, ℂ)` and ALL `z ∈ ℂ`. -/
theorem bargmann_weylDisplacement (α : ℂ) (ψ : FockSpace) (z : ℂ) :
    bargmann (weylDisplacement α ψ) z =
      (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * z) * bargmann ψ (z - starRingEnd ℂ α) := by
  let β := starRingEnd ℂ z
  have hinner : ⟪coherentState β, weylDisplacement α ψ⟫_ℂ =
      ⟪weylDisplacement (-α) (coherentState β), ψ⟫_ℂ := by
    rw [← (weylDisplacement (-α)).inner_map_map, ← weylDisplacement_symm,
        LinearIsometryEquiv.symm_apply_apply]
  rw [inner_coherentState_eq_bargmann, weylDisplacement_coherentState, inner_smul_left,
      inner_coherentState_eq_bargmann] at hinner
  have hβz : starRingEnd ℂ β = z := starRingEnd_self_apply z
  have hshift : starRingEnd ℂ (-α + β) = z - starRingEnd ℂ α := by
    rw [map_add, map_neg, hβz]; ring
  rw [hβz, hshift] at hinner
  have hexp_ne : (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  apply mul_left_cancel₀ hexp_ne
  rw [hinner]
  have hnorm_add : (‖-α + β‖ ^ 2 : ℂ) = (‖α‖ ^ 2 : ℂ) + (‖β‖ ^ 2 : ℂ) - α * starRingEnd ℂ β - starRingEnd ℂ α * β := by
    have h := Complex.mul_conj (-α + β)
    have h1 := Complex.mul_conj α
    have h2 := Complex.mul_conj β
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h h1 h2
    rw [← h, ← h1, ← h2, map_add, map_neg]; ring
  have hphase : starRingEnd ℂ (weylPhase (-α) β) =
      Complex.exp ((α * z - starRingEnd ℂ α * β) / 2) := by
    unfold weylPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_sub, map_mul, map_neg, starRingEnd_self_apply, map_ofNat, hβz]
    ring
  rw [hphase]
  have h1 : (Real.exp (-(‖-α + β‖ ^ 2 / 2)) : ℂ) = Complex.exp (-(‖-α + β‖ ^ 2 : ℂ) / 2) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) =
      Complex.exp (-(‖β‖ ^ 2 : ℂ) / 2 - (‖α‖ ^ 2 : ℂ) / 2) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]; push_cast; congr 1; ring
  calc Complex.exp ((α * z - starRingEnd ℂ α * β) / 2) *
        ((Real.exp (-(‖-α + β‖ ^ 2 / 2)) : ℂ) * bargmann ψ (z - starRingEnd ℂ α))
      = (Complex.exp ((α * z - starRingEnd ℂ α * β) / 2) * Complex.exp (-(‖-α + β‖ ^ 2 : ℂ) / 2)) *
        bargmann ψ (z - starRingEnd ℂ α) := by rw [h1]; ring
    _ = Complex.exp (-(‖β‖ ^ 2 : ℂ) / 2 - (‖α‖ ^ 2 : ℂ) / 2 + α * z) *
        bargmann ψ (z - starRingEnd ℂ α) := by
        rw [← Complex.exp_add]; congr 2; rw [hnorm_add, hβz]; ring
    _ = (Real.exp (-(‖β‖ ^ 2 / 2)) : ℂ) *
        ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * z) * bargmann ψ (z - starRingEnd ℂ α)) := by
        rw [Complex.exp_add, ← h2]; ring

/-- Exact Husimi Q-function displacement covariance: `Q_{D(α)ψ}(r) = Q_ψ(r - r_α)`. -/
theorem husimiQ_weylDisplacement (α : ℂ) (ψ : FockSpace) (r : ℝ × ℝ) :
    husimiQ (weylDisplacement α ψ) r =
      husimiQ ψ (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im) := by
  unfold husimiQ
  congr 1
  have hinner : ⟪coherentState (phaseToComplex r), weylDisplacement α ψ⟫_ℂ =
      ⟪weylDisplacement (-α) (coherentState (phaseToComplex r)), ψ⟫_ℂ := by
    rw [← (weylDisplacement (-α)).inner_map_map, ← weylDisplacement_symm,
        LinearIsometryEquiv.symm_apply_apply]
  rw [hinner, weylDisplacement_coherentState, inner_smul_left, norm_mul,
      RCLike.norm_conj, norm_weylPhase, one_mul]
  congr 2
  have hphase_eq : -α + phaseToComplex r = phaseToComplex (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im) := by
    unfold phaseToComplex
    have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      field_simp [hs]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.div_ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        add_zero, zero_add]
      field_simp [hs]; ring
  rw [hphase_eq]

/-- Exact Husimi area and F19 bound invariance under Weyl displacement `D(α)`. -/
theorem husimiArea_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    husimiArea (weylDisplacement α ψ) = husimiArea ψ := by
  unfold husimiArea
  simp_rw [husimiQ_weylDisplacement]
  have heq : (fun r : ℝ × ℝ => Real.sqrt (husimiQ ψ (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im))) =
      fun r : ℝ × ℝ => Real.sqrt (husimiQ ψ (r + (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im)))) := by
    ext ⟨x, y⟩; simp only [Prod.mk_add_mk, sub_eq_add_neg]
  rw [heq]
  exact integral_add_right_eq_self (fun r : ℝ × ℝ => Real.sqrt (husimiQ ψ r))
    (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im))

theorem husimiBound_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    husimiBound (weylDisplacement α ψ) = husimiBound ψ := by
  unfold husimiBound
  rw [husimiArea_weylDisplacement]

end F19

#print axioms F19.bargmannMonomial_integral_inner
#print axioms F19.bargmannMonomial_orthonormal
#print axioms F19.bargmannIso_apply_ae
#print axioms F19.inner_eq_bargmann_integral
#print axioms F19.coherentState_total
#print axioms F19.weylDisplacement_coherentState
#print axioms F19.weylDisplacement_mul
#print axioms F19.bargmann_weylDisplacement
#print axioms F19.husimiQ_weylDisplacement
#print axioms F19.husimiArea_weylDisplacement
#print axioms F19.husimiBound_weylDisplacement
