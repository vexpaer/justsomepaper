import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Sharp F19 Inequality for Squeezed Single-Photon Fock States

This module proves the sharp F19 inequality (with constant `1` and strict inequality)
for all squeezed single-photon Fock states `S(r)|1⟩` (`r ∈ ℝ`), an infinite-Fock-support,
non-Gaussian family with arbitrarily large squeezing parameter `r`.

## Main results

* `F19.squeezedOnePhotonFactor_ge_one`: for all `r : ℝ`, the squeezing Husimi factor
  `K(r) = (2π)⁻¹ ∫_{0}^{2π} √(e^r cos²θ + e^{-r} sin²θ) dθ` satisfies `1 ≤ K(r)`.
* `F19.squeezedOnePhotonFactor_gt_one`: for all `r ≠ 0`, `1 < K(r)`.
* `F19.onePhotonWignerNorm_eq`: the exact single-photon Wigner L¹ norm
  `A₁ = ∫ u in Ioi 0, e^{-u} |1 - 2u| = 4 / √e - 1`.
* `F19.onePhotonWignerNorm_lt_pi_div_two`: `A₁ < π / 2`.
* `F19.squeezedOnePhoton_sharp_f19`: for all `r : ℝ`,
  `A₁ < (H_sq1 r)^2`, where `H_sq1 r = √(π / 2) * K(r)`.
-/

noncomputable section

open MeasureTheory Set Real

namespace F19

/-- Angular squeezing factor `K(r) = (2π)⁻¹ ∫_{0}^{2π} √(e^r cos²θ + e^{-r} sin²θ) dθ`
    arising from the exact Bargmann coordinate change `x = √(cosh r) e^{r/2} u`,
    `y = √(cosh r) e^{-r/2} v` in the Husimi 1/2-norm of `S(r)|1⟩`. -/
def squeezedOnePhotonFactor (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.sqrt (Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2)

/-- Husimi 1/2-norm `H(S(r)|1⟩) = √(π / 2) * K(r)`. -/
def squeezedOnePhotonHusimi (r : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * squeezedOnePhotonFactor r

/-- Exact single-photon Wigner L¹ norm `A₁ = ∫_{0}^{∞} e^{-u} |1 - 2u| du`. -/
def onePhotonWignerNorm : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) * |1 - 2 * u|

/-- Pointwise integrand `f_r(θ) = √(e^r cos²θ + e^{-r} sin²θ)`. -/
private def sqIntegrand (r θ : ℝ) : ℝ :=
  Real.sqrt (Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2)

private lemma sqIntegrand_arg_pos (r θ : ℝ) :
    0 < Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2 := by
  have h1 : 0 < Real.exp r := Real.exp_pos r
  have h2 : 0 < Real.exp (-r) := Real.exp_pos (-r)
  have hc := sq_nonneg (Real.cos θ)
  have hs := sq_nonneg (Real.sin θ)
  have hsum : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  by_cases hcz : (Real.cos θ) ^ 2 = 0
  · have hsz : (Real.sin θ) ^ 2 = 1 := by linarith
    rw [hcz, hsz]; positivity
  · have hcp : 0 < (Real.cos θ) ^ 2 := lt_of_le_of_ne hc (Ne.symm hcz)
    positivity

private lemma sqIntegrand_continuous (r : ℝ) : Continuous (sqIntegrand r) := by
  unfold sqIntegrand
  fun_prop

/-- Key algebraic identity for pairing `θ` with `θ + π/2`:
    `(e^r cos²θ + e^{-r} sin²θ)(e^r sin²θ + e^{-r} cos²θ)
      = 1 + (e^r - e^{-r})² cos²θ sin²θ`. -/
private lemma sq_pairing_product (r θ : ℝ) :
    (Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2) *
    (Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2) =
    1 + (Real.exp r - Real.exp (-r)) ^ 2 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by
  have hexp : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcs2 : ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) ^ 2 = 1 := by rw [hcs]; norm_num
  calc
    (Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2) *
        (Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2)
      = (Real.exp r * Real.exp (-r)) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) ^ 2 +
        (Real.exp r - Real.exp (-r)) ^ 2 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by ring
    _ = 1 + (Real.exp r - Real.exp (-r)) ^ 2 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by
        rw [hexp, hcs2, one_mul]

/-- Pointwise AM-GM pairing bound:
    `f_r(θ) + f_r(θ + π/2) ≥ 2`. -/
private lemma sqIntegrand_pair_ge_two (r θ : ℝ) :
    2 ≤ sqIntegrand r θ + sqIntegrand r (θ + Real.pi / 2) := by
  have h1 : sqIntegrand r (θ + Real.pi / 2) =
      Real.sqrt (Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2) := by
    unfold sqIntegrand
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  rw [h1]
  unfold sqIntegrand
  set A := Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2
  set B := Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2
  have hA : 0 ≤ A := le_of_lt (sqIntegrand_arg_pos r θ)
  have hAB : 1 ≤ A * B := by
    rw [sq_pairing_product r θ]
    have : 0 ≤ (Real.exp r - Real.exp (-r)) ^ 2 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by
      positivity
    linarith
  have hsqrtAB : 1 ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hAB
  have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
  have hsum_sq : 4 ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have h2 : (Real.sqrt A + Real.sqrt B) ^ 2 =
        (Real.sqrt A - Real.sqrt B) ^ 2 + 4 * (Real.sqrt A * Real.sqrt B) := by ring
    linarith
  nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]

private lemma sqIntegrand_pair_gt_two {r θ : ℝ} (hr : r ≠ 0)
    (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    2 < sqIntegrand r θ + sqIntegrand r (θ + Real.pi / 2) := by
  have h1 : sqIntegrand r (θ + Real.pi / 2) =
      Real.sqrt (Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2) := by
    unfold sqIntegrand
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  rw [h1]
  unfold sqIntegrand
  set A := Real.exp r * (Real.cos θ) ^ 2 + Real.exp (-r) * (Real.sin θ) ^ 2
  set B := Real.exp r * (Real.sin θ) ^ 2 + Real.exp (-r) * (Real.cos θ) ^ 2
  have hA : 0 ≤ A := le_of_lt (sqIntegrand_arg_pos r θ)
  have hexp_ne : Real.exp r - Real.exp (-r) ≠ 0 := by
    intro h
    have : Real.exp r = Real.exp (-r) := sub_eq_zero.mp h
    have : r = -r := Real.exp_injective this
    exact hr (by linarith)
  have hAB : 1 < A * B := by
    rw [sq_pairing_product r θ]
    have : 0 < (Real.exp r - Real.exp (-r)) ^ 2 * (Real.cos θ) ^ 2 * (Real.sin θ) ^ 2 := by
      positivity
    linarith
  have hsqrtAB : 1 < Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (A * B) := Real.sqrt_lt_sqrt zero_le_one hAB
  have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
  have hsum_sq : 4 < (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have h2 : (Real.sqrt A + Real.sqrt B) ^ 2 =
        (Real.sqrt A - Real.sqrt B) ^ 2 + 4 * (Real.sqrt A * Real.sqrt B) := by ring
    linarith
  nlinarith [Real.sqrt_nonneg A, Real.sqrt_nonneg B]

/-- Periodicity of `sqIntegrand r` with period `2π`. -/
private lemma sqIntegrand_periodic (r : ℝ) : Function.Periodic (sqIntegrand r) (2 * Real.pi) := by
  intro θ
  unfold sqIntegrand
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Shifted integral equals unshifted integral by `2π`-periodicity. -/
private lemma integral_sqIntegrand_shift (r : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r (θ + Real.pi / 2) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r θ := by
  have hc := sqIntegrand_continuous r
  rw [intervalIntegral.integral_comp_add_right (sqIntegrand r) (Real.pi / 2)]
  rw [zero_add]
  have h1 : ∫ x in (Real.pi / 2)..(2 * Real.pi + Real.pi / 2), sqIntegrand r x =
      (∫ x in (Real.pi / 2)..(2 * Real.pi), sqIntegrand r x) +
      (∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / 2), sqIntegrand r x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h2 : ∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / 2), sqIntegrand r x =
      ∫ x in (0 : ℝ)..(Real.pi / 2), sqIntegrand r x := by
    have hshift := intervalIntegral.integral_comp_add_right (sqIntegrand r) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hper : (fun x => sqIntegrand r (x + 2 * Real.pi)) = sqIntegrand r := by
      funext x; exact sqIntegrand_periodic r x
    rw [hper, zero_add, add_comm (Real.pi / 2)] at hshift
    exact hshift.symm
  have h3 : (∫ x in (0 : ℝ)..(Real.pi / 2), sqIntegrand r x) +
      (∫ x in (Real.pi / 2)..(2 * Real.pi), sqIntegrand r x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), sqIntegrand r x :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [h1, h2, add_comm, h3]

/-- For all `r : ℝ`, the squeezing Husimi factor satisfies `1 ≤ K(r)`. -/
theorem squeezedOnePhotonFactor_ge_one (r : ℝ) : 1 ≤ squeezedOnePhotonFactor r := by
  unfold squeezedOnePhotonFactor
  change 1 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r θ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint1 : IntervalIntegrable (sqIntegrand r) volume 0 (2 * Real.pi) :=
    (sqIntegrand_continuous r).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => sqIntegrand r (θ + Real.pi / 2)) volume 0 (2 * Real.pi) :=
    ((sqIntegrand_continuous r).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hsum :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (sqIntegrand r θ + sqIntegrand r (θ + Real.pi / 2)) := by
    apply intervalIntegral.integral_mono_on (le_of_lt hpi) intervalIntegrable_const (hint1.add hint2)
    intro θ _
    exact sqIntegrand_pair_ge_two r θ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hint1 hint2, integral_sqIntegrand_shift r] at hsum
  have hI : 2 * Real.pi ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r θ := by linarith
  rw [inv_mul_eq_div, one_le_div hpi]
  exact hI

/-- For all `r ≠ 0`, the squeezing Husimi factor satisfies strict inequality `1 < K(r)`. -/
theorem squeezedOnePhotonFactor_gt_one {r : ℝ} (hr : r ≠ 0) : 1 < squeezedOnePhotonFactor r := by
  unfold squeezedOnePhotonFactor
  change 1 < (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r θ
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous (fun θ => sqIntegrand r θ + sqIntegrand r (θ + Real.pi / 2)) :=
    (sqIntegrand_continuous r).add ((sqIntegrand_continuous r).comp (continuous_id.add continuous_const))
  have hint1 : IntervalIntegrable (sqIntegrand r) volume 0 (2 * Real.pi) :=
    (sqIntegrand_continuous r).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => sqIntegrand r (θ + Real.pi / 2)) volume 0 (2 * Real.pi) :=
    ((sqIntegrand_continuous r).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hstrict :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) <
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (sqIntegrand r θ + sqIntegrand r (θ + Real.pi / 2)) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
      continuousOn_const hcont.continuousOn
      (fun θ _ => sqIntegrand_pair_ge_two r θ)
    refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    apply sqIntegrand_pair_gt_two hr
    · rw [Real.cos_pi_div_four]; positivity
    · rw [Real.sin_pi_div_four]; positivity
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hint1 hint2, integral_sqIntegrand_shift r] at hstrict
  have hI : 2 * Real.pi < ∫ θ in (0 : ℝ)..(2 * Real.pi), sqIntegrand r θ := by linarith
  rw [inv_mul_eq_div, one_lt_div hpi]
  exact hI

/-- Exact evaluation of `∫_{0}^{∞} e^{-u} |1 - 2u| du = 4 * exp(-1/2) - 1`. -/
theorem onePhotonWignerNorm_eq :
    onePhotonWignerNorm = 4 * Real.exp (-(1 / 2 : ℝ)) - 1 := by
  unfold onePhotonWignerNorm
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (1 / 2 : ℝ) ∪ Ioi (1 / 2 : ℝ) := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hu; by_cases h : u ≤ 1 / 2; exact Or.inl ⟨hu, h⟩; exact Or.inr (by linarith)
    · rintro (⟨hu, _⟩ | hu); exact hu; linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2 : ℝ)) (Ioi (1 / 2 : ℝ)) := by
    rw [Set.disjoint_left]; intro u hu1 hu2; simp only [mem_Ioc, mem_Ioi] at hu1 hu2; linarith
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (1 / 2 : ℝ)) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (1 / 2 : ℝ)
  have hint_uexp : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi (1 / 2 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Ioi (1 / 2 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)).const_mul 2
    refine hdom.mono' (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [mem_Ioi] at hu
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
    have h2 : u ≤ 2 * Real.exp (u / 2) := by linarith
    have h3 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    calc u * Real.exp (-u)
        ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * u) := by rw [mul_assoc, h3]
  have hint_right : IntegrableOn (fun u : ℝ => Real.exp (-u) * |1 - 2 * u|) (Ioi (1 / 2 : ℝ)) volume := by
    have h2 : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-u)) - Real.exp (-u)) (Ioi (1 / 2 : ℝ)) volume :=
      (hint_uexp.const_mul 2).sub hint_exp
    refine h2.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hu
    dsimp only
    rw [abs_of_neg (by linarith : 1 - 2 * u < 0)]
    ring
  have hint_left : IntegrableOn (fun u : ℝ => Real.exp (-u) * |1 - 2 * u|) (Ioc (0 : ℝ) (1 / 2 : ℝ)) volume :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-u) * |1 - 2 * u|).integrableOn_Ioc
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have hL : ∫ u in Ioc (0 : ℝ) (1 / 2 : ℝ), Real.exp (-u) * |1 - 2 * u| =
      2 * Real.exp (-(1 / 2 : ℝ)) - 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-u) * |1 - 2 * u| =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-u) * (1 - 2 * u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      dsimp only
      rw [abs_of_nonneg (by linarith [hu.2])]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => (2 * x + 1) * Real.exp (-x)) (Real.exp (-u) * (1 - 2 * u)) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).add_const 1
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_neg u).exp
      have hd := hd1.mul hd2
      have heq : 2 * Real.exp (-u) + (2 * u + 1) * (Real.exp (-u) * -1) = Real.exp (-u) * (1 - 2 * u) := by ring
      rwa [heq] at hd
    have hint_c : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * (1 - 2 * x)) volume 0 (1 / 2) :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-x) * (1 - 2 * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    norm_num
  have hR : ∫ u in Ioi (1 / 2 : ℝ), Real.exp (-u) * |1 - 2 * u| =
      2 * Real.exp (-(1 / 2 : ℝ)) := by
    have hcongr : ∫ u in Ioi (1 / 2 : ℝ), Real.exp (-u) * |1 - 2 * u| =
        ∫ u in Ioi (1 / 2 : ℝ), Real.exp (-u) * (2 * u - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      simp only [mem_Ioi] at hu
      rw [abs_of_neg (by linarith : 1 - 2 * u < 0)]
      ring
    rw [hcongr]
    have hderiv : ∀ u ∈ Ici (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => -(2 * x + 1) * Real.exp (-x)) (Real.exp (-u) * (2 * u - 1)) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => -(2 * x + 1)) (-2) u := by
        have h0 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 u := by
          simpa using ((hasDerivAt_id u).const_mul 2).add_const 1
        exact h0.neg
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_neg u).exp
      have hd := hd1.mul hd2
      have heq : -2 * Real.exp (-u) + -(2 * u + 1) * (Real.exp (-u) * -1) = Real.exp (-u) * (2 * u - 1) := by ring
      rwa [heq] at hd
    have htend : Filter.Tendsto (fun x : ℝ => -(2 * x + 1) * Real.exp (-x)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x * Real.exp (-x)) Filter.atTop (nhds 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        simpa using this
      have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have h3 : Filter.Tendsto (fun x : ℝ => (-2) * (x * Real.exp (-x)) - Real.exp (-x)) Filter.atTop (nhds 0) := by
        simpa using (h1.const_mul (-2)).sub h2
      exact h3.congr (fun x => by ring)
    have hint_f : IntegrableOn (fun u : ℝ => Real.exp (-u) * (2 * u - 1)) (Ioi (1 / 2 : ℝ)) volume := by
      refine hint_right.congr_fun (fun u hu => ?_) measurableSet_Ioi
      simp only [mem_Ioi] at hu
      dsimp only
      rw [abs_of_neg (by linarith : 1 - 2 * u < 0)]
      ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f htend]
    norm_num
  rw [hL, hR]
  ring

/-- Strict numerical gap `A₁ = 4 e^{-1/2} - 1 < π / 2`. -/
theorem onePhotonWignerNorm_lt_pi_div_two : onePhotonWignerNorm < Real.pi / 2 := by
  rw [onePhotonWignerNorm_eq]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he : (2.71 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hsq : Real.exp (-(1 / 2 : ℝ)) < 16 / 25 := by
    have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    have hmul : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = (Real.exp 1)⁻¹ := by
      rw [sq, ← Real.exp_add]
      norm_num [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (16 / 25 : ℝ) ^ 2 := by
      have h1 : (25 / 16 : ℝ) ^ 2 < Real.exp 1 := by norm_num at *; linarith
      rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      nlinarith
    nlinarith
  linarith

/-- **Sharp F19 inequality for all squeezed single-photon Fock states `S(r)|1⟩`**:
    for every squeezing parameter `r : ℝ`, `A₁ < H(S(r)|1⟩)²`. -/
theorem squeezedOnePhoton_sharp_f19 (r : ℝ) :
    onePhotonWignerNorm < (squeezedOnePhotonHusimi r) ^ 2 := by
  unfold squeezedOnePhotonHusimi
  have hK : 1 ≤ squeezedOnePhotonFactor r := squeezedOnePhotonFactor_ge_one r
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  calc onePhotonWignerNorm
      < Real.pi / 2 := onePhotonWignerNorm_lt_pi_div_two
    _ = (Real.sqrt (Real.pi / 2)) ^ 2 := (Real.sq_sqrt hpi).symm
    _ ≤ (Real.sqrt (Real.pi / 2) * squeezedOnePhotonFactor r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpi]
      have hK2 : 1 ≤ (squeezedOnePhotonFactor r) ^ 2 := by nlinarith
      nlinarith

/-- Strictly larger Husimi 1/2-norm under any nonzero squeezing `r ≠ 0`. -/
theorem squeezedOnePhoton_husimi_strict_gain {r : ℝ} (hr : r ≠ 0) :
    squeezedOnePhotonHusimi 0 < squeezedOnePhotonHusimi r := by
  unfold squeezedOnePhotonHusimi
  have h0 : squeezedOnePhotonFactor 0 = 1 := by
    unfold squeezedOnePhotonFactor
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : ∀ θ : ℝ, Real.sqrt (Real.exp 0 * (Real.cos θ) ^ 2 + Real.exp (-0) * (Real.sin θ) ^ 2) = 1 := by
      intro θ
      simp [Real.cos_sq_add_sin_sq]
    simp_rw [h1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, inv_mul_cancel₀ (ne_of_gt hpi)]
  rw [h0, mul_one]
  have hK : 1 < squeezedOnePhotonFactor r := squeezedOnePhotonFactor_gt_one hr
  have hsqrt : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  nlinarith

#print axioms squeezedOnePhotonFactor_ge_one
#print axioms squeezedOnePhotonFactor_gt_one
#print axioms onePhotonWignerNorm_eq
#print axioms squeezedOnePhoton_sharp_f19
#print axioms squeezedOnePhoton_husimi_strict_gain

end F19
