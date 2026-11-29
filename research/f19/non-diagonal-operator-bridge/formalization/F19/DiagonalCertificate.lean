import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
# Fourth-Moment Diagonal Certificate (Ported from `vexpaer/f19-wigner-phase-area`)

This module ports the certified fourth-moment Laguerre bound (`A_n^8 ≤ π^4 P(n) / 1728`)
and Gamma lower bound (`B_n^8 ≥ π^4 (n + 1/2)^4 / 16`) from the prior phase-invariant
baseline repository `https://github.com/vexpaer/f19-wigner-phase-area` (`F19/Algebra.lean`,
Lean 4.19.0) to Lean 4.33.1 / Mathlib v4.33.1, and instantiates the eighth-moment
certificates `F19.radialFock_eighth_bound` and `F19.radialHusimi_eighth_lower` for
the actual Laguerre radial kernel `radialFock n t = exp (-t) * laguerre n (2 * t)`.
-/

/-! Algebraic certificates. The analytic inputs are explicit hypotheses. -/
namespace F19

def momentPoly (n : ℝ) : ℝ :=
  70*n^4 + 140*n^3 + 170*n^2 + 100*n + 24

theorem moment_coefficients (n : ℝ) :
    (n*(n-1))^2 + (4*n^2)^2 + (6*n^2+6*n+2)^2 +
      (4*(n+1)^2)^2 + ((n+1)*(n+2))^2 = momentPoly n := by
  unfold momentPoly
  ring

theorem moment_gap (n : ℝ) (hn : 1 ≤ n) :
    momentPoly n < 108*(n+1/2)^4 := by
  have hx : 0 ≤ n-1 := by linarith
  have h : 0 < 38*(n-1)^4 + 228*(n-1)^3 + 448*(n-1)^2 +
      318*(n-1) + (171/4 : ℝ) := by positivity
  have he : 108*(n+1/2)^4 - momentPoly n =
      38*(n-1)^4 + 228*(n-1)^3 + 448*(n-1)^2 +
      318*(n-1) + (171/4 : ℝ) := by
    unfold momentPoly
    ring
  linarith

theorem gamma_ratio_gap (n : ℝ) :
    (n+1)^2*(n+5/2) - (n+2)^2*(n+1/2) = 1/2 := by ring

theorem fock_comparison (n A B : ℝ) (hn : 1 ≤ n)
    (hB0 : 0 ≤ B)
    (hA : A^8 ≤ Real.pi^4 * momentPoly n / 1728)
    (hB : Real.pi^4 * (n+1/2)^4 / 16 ≤ B^8) : A < B := by
  have hp : 0 < Real.pi^4 := pow_pos Real.pi_pos 4
  have hg := moment_gap n hn
  have hm := mul_lt_mul_of_pos_left hg hp
  have hgap : Real.pi^4 * momentPoly n / 1728 <
      Real.pi^4 * (n+1/2)^4 / 16 := by
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 1728)).2
    calc
      Real.pi^4 * momentPoly n < Real.pi^4 * (108*(n+1/2)^4) := hm
      _ = Real.pi^4 * (n+1/2)^4 / 16 * 1728 := by ring
  have hab : A^8 < B^8 := lt_of_le_of_lt hA (lt_of_lt_of_le hgap hB)
  by_contra! h
  have hpow : B^8 ≤ A^8 := by gcongr
  exact (not_lt_of_ge hpow) hab

#print axioms moment_coefficients
#print axioms moment_gap
#print axioms gamma_ratio_gap
#print axioms fock_comparison

end F19


namespace F19

noncomputable def gammaRatio (n : ℝ) : ℝ :=
  Real.Gamma ((n+2)/2) / Real.Gamma ((n+1)/2)

theorem gammaRatio_pos (n : ℝ) (hn : 0 ≤ n) : 0 < gammaRatio n := by
  unfold gammaRatio
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))

/- Gamma log-convexity at two adjacent half-integers. -/
theorem gamma_midpoint_sq (x : ℝ) (hx : 0 < x) :
    Real.Gamma (x+1)^2 ≤ Real.Gamma (x+1/2) * Real.Gamma (x+3/2) := by
  have hs : 0 < x+1/2 := by linarith
  have ht : 0 < x+3/2 := by linarith
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := x+1/2) (t := x+3/2) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    hs ht (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2 : ℝ)*(x+1/2)+1/2*(x+3/2) = x+1 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hp : 0 ≤ Real.Gamma (x+1) :=
    (Real.Gamma_pos_of_pos (by linarith)).le
  have hh : Real.Gamma (x+1)^2 ≤
      (Real.sqrt (Real.Gamma (x+1/2)) * Real.sqrt (Real.Gamma (x+3/2)))^2 := by
    gcongr
  rw [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
    Real.sq_sqrt (Real.Gamma_pos_of_pos ht).le] at hh
  exact hh

theorem gammaRatio_lower (n : ℝ) (hn : 0 ≤ n) :
    (n+1)^2 / (2*(n+2)) ≤ gammaRatio n ^ 2 := by
  let x : ℝ := (n+1)/2
  have hx : 0 < x := by dsimp [x]; linarith
  have hx' : 0 < x+1/2 := by linarith
  have hg : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have h := gamma_midpoint_sq x hx
  rw [show x+3/2 = (x+1/2)+1 by ring,
    Real.Gamma_add_one hx'.ne', Real.Gamma_add_one hx.ne'] at h
  have hd : 0 < 2*(n+2) := by linarith
  have hh : (n+1)^2 * Real.Gamma x ^ 2 ≤
      (2*(n+2)) * Real.Gamma (x+1/2)^2 := by
    dsimp [x] at *
    nlinarith only [h]
  unfold gammaRatio
  rw [show (n+2)/2 = x+1/2 by dsimp [x]; ring,
    show (n+1)/2 = x by rfl, div_pow]
  apply (le_div_iff₀ (pow_pos hg 2)).2
  calc
    (n+1)^2 / (2*(n+2)) * Real.Gamma x ^ 2 =
        ((n+1)^2 * Real.Gamma x ^ 2) / (2*(n+2)) := by ring
    _ ≤ Real.Gamma (x+1/2)^2 := (div_le_iff₀ hd).2 (by nlinarith only [hh])

theorem gammaRatio_step (n : ℝ) (hn : 0 ≤ n) :
    gammaRatio (n+2) = ((n+2)/(n+1)) * gammaRatio n := by
  have h1 : 0 < (n+1)/2 := by linarith
  have h2 : 0 < (n+2)/2 := by linarith
  have hg := Real.Gamma_pos_of_pos h1
  unfold gammaRatio
  rw [show (n+2+2)/2 = (n+2)/2+1 by ring,
      show (n+2+1)/2 = (n+1)/2+1 by ring,
      Real.Gamma_add_one h2.ne', Real.Gamma_add_one h1.ne']
  field_simp [h1.ne', hg.ne', show n+1 ≠ 0 by linarith]
  <;> ring

/- A finite shift is enough; no asymptotic Gamma estimate is needed. -/
def shiftNum (n : ℝ) : ℝ := ((n+1)*(n+3)*(n+5)*(n+7))^2
def shiftDen (n : ℝ) : ℝ := (n+8)*((n+2)*(n+4)*(n+6))^2

theorem gammaRatio_shift_lower (n : ℝ) (hn : 1 ≤ n) :
    shiftNum n / shiftDen n ≤ 2 * gammaRatio n ^ 2 := by
  have h0 : 0 ≤ n := by linarith
  have h1 : 0 ≤ n+2 := by linarith
  have h2 : 0 ≤ n+4 := by linarith
  have h3 : 0 ≤ n+6 := by linarith
  have he : gammaRatio (n+6) =
      ((n+6)/(n+5))*((n+4)/(n+3))*((n+2)/(n+1))*gammaRatio n := by
    have e4 := gammaRatio_step (n+4) h2
    rw [show n+4+2 = n+6 by ring, show n+4+1 = n+5 by ring] at e4
    have e2 := gammaRatio_step (n+2) h1
    rw [show n+2+2 = n+4 by ring, show n+2+1 = n+3 by ring] at e2
    rw [e4, e2, gammaRatio_step n h0]
    ring
  have hl := gammaRatio_lower (n+6) h3
  rw [he] at hl
  have hp : 0 < ((n+6)/(n+5))*((n+4)/(n+3))*((n+2)/(n+1)) := by positivity
  have heq : shiftNum n / shiftDen n =
      2 * ((n+6+1)^2 / (2*(n+6+2))) /
        (((n+6)/(n+5))*((n+4)/(n+3))*((n+2)/(n+1)))^2 := by
    unfold shiftNum shiftDen
    field_simp [show n+1 ≠ 0 by linarith, show n+2 ≠ 0 by linarith,
      show n+3 ≠ 0 by linarith, show n+4 ≠ 0 by linarith,
      show n+5 ≠ 0 by linarith, show n+6 ≠ 0 by linarith,
      show n+8 ≠ 0 by linarith, hp.ne']
    <;> ring
  rw [heq]
  apply (div_le_iff₀ (pow_pos hp 2)).2
  rw [mul_pow] at hl
  nlinarith only [hl]

set_option maxHeartbeats 4000000 in
theorem shifted_poly_gap (n : ℝ) (hn : 1 ≤ n) :
    momentPoly n * shiftDen n ^ 4 < 108 * shiftNum n ^ 4 := by
  let x : ℝ := n-1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have he : 108 * shiftNum n ^ 4 - momentPoly n * shiftDen n ^ 4 =
    38*x^32 + 5940*x^31 + 446850*x^30 + 21544740*x^29 +
    748060722*x^28 + 19925053956*x^27 + 423485879394*x^26 +
    7376060745684*x^25 + 107298661697946*x^24 + 1321944040877796*x^23 +
    13939121972500362*x^22 + 126797624772593364*x^21 +
    1001022674234300826*x^20 + 6889086949304768436*x^19 +
    41460008535029771082*x^18 + 218636787374014669956*x^17 +
    1011290504081527437894*x^16 + 4102980566948319381084*x^15 +
    14587739243423820885382*x^14 + 45362953319451427171116*x^13 +
    123006227929380041617494*x^12 + 289612505870838933208524*x^11 +
    588695607836589748480614*x^10 + 1025387160392392988094396*x^9 +
    1515490607621005698010590*x^8 + 1876313814294250299314700*x^7 +
    1913006553974704584137070*x^6 + 1569101399583245302427100*x^5 +
    1001722257930360707382366*x^4 + 473673165383798386109820*x^3 +
    152998700982392717658990*x^2 + 28986479375862271473900*x +
    2203477203979083439368 := by
    dsimp [x, shiftNum, shiftDen, momentPoly]
    ring
  have hp : 0 < 108 * shiftNum n ^ 4 - momentPoly n * shiftDen n ^ 4 := by
    rw [he]
    positivity
  linarith

theorem gamma_moment_gap (n : ℝ) (hn : 1 ≤ n) :
    momentPoly n < 1728 * gammaRatio n ^ 8 := by
  have h0 : 0 ≤ n := by linarith
  have hd : 0 < shiftDen n := by unfold shiftDen; positivity
  have hnum : 0 ≤ shiftNum n := by unfold shiftNum; positivity
  have h := shifted_poly_gap n hn
  have hl : momentPoly n < 108*(shiftNum n/shiftDen n)^4 := by
    rw [div_pow, ← mul_div_assoc]
    exact (lt_div_iff₀ (pow_pos hd 4)).2 h
  have hp : 0 ≤ shiftNum n / shiftDen n := div_nonneg hnum hd.le
  have hshift := gammaRatio_shift_lower n hn
  have hh : (shiftNum n / shiftDen n)^4 ≤ (2*gammaRatio n ^ 2)^4 := by
    gcongr
  calc
    momentPoly n < 108*(shiftNum n/shiftDen n)^4 := hl
    _ ≤ 108*(2*gammaRatio n^2)^4 := by gcongr
    _ = 1728*gammaRatio n^8 := by ring

theorem fock_comparison_gamma (n A : ℝ) (hn : 1 ≤ n)
    (hA : A^8 ≤ Real.pi^4 * momentPoly n / 1728) :
    A < Real.sqrt Real.pi * gammaRatio n := by
  have hB : 0 ≤ Real.sqrt Real.pi * gammaRatio n :=
    mul_nonneg (Real.sqrt_nonneg _) (gammaRatio_pos n (by linarith)).le
  have hp : 0 < Real.pi^4 := pow_pos Real.pi_pos 4
  have h := mul_lt_mul_of_pos_left (gamma_moment_gap n hn) hp
  have he : (Real.sqrt Real.pi * gammaRatio n)^8 = Real.pi^4 * gammaRatio n^8 := by
    rw [mul_pow]
    have hs : (Real.sqrt Real.pi)^8 = Real.pi^4 := by
      calc
        (Real.sqrt Real.pi)^8 = ((Real.sqrt Real.pi)^2)^4 := by ring
        _ = Real.pi^4 := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hs]
  have hab : A^8 < (Real.sqrt Real.pi * gammaRatio n)^8 := by
    rw [he]
    linarith only [hA, h]
  by_contra! hcontra
  have hpow : (Real.sqrt Real.pi * gammaRatio n)^8 ≤ A^8 := by gcongr
  exact (not_lt_of_ge hpow) hab

#print axioms gamma_midpoint_sq
#print axioms gammaRatio_lower
#print axioms gammaRatio_step
#print axioms gammaRatio_shift_lower
#print axioms shifted_poly_gap
#print axioms gamma_moment_gap
#print axioms fock_comparison_gamma

end F19


namespace F19

open MeasureTheory Set

theorem husimi_gamma_integral (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ)/2)) =
      Real.Gamma ((n : ℝ)/2+1) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  rw [Real.Gamma_eq_integral (show 0 < (n : ℝ)/2+1 by linarith)]
  simp only [add_sub_cancel_right]

theorem gammaRatio_factorial (n : ℕ) :
    (2 : ℝ)^n * Real.Gamma ((n : ℝ)/2+1)^2 / (n.factorial : ℝ) =
      Real.sqrt Real.pi * gammaRatio (n : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hs : 0 < ((n : ℝ)+1)/2 := by linarith
  have h := Real.Gamma_mul_Gamma_add_half_of_pos hs
  rw [show ((n : ℝ)+1)/2+1/2 = (n : ℝ)/2+1 by ring,
    show 2*(((n : ℝ)+1)/2) = (n : ℝ)+1 by ring] at h
  rw [show 1-((n : ℝ)+1) = -(n : ℝ) by ring,
    Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hg : Real.Gamma (((n : ℝ)+1)/2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hs).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have ht : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold gammaRatio
  rw [show ((n : ℝ)+2)/2 = (n : ℝ)/2+1 by ring]
  field_simp [ht] at h
  rw [show ((n : ℝ)+2)/2 = (n : ℝ)/2+1 by ring] at h
  rw [← mul_div_assoc, div_eq_div_iff hf hg]
  linear_combination Real.Gamma ((n : ℝ)/2+1) * h

theorem fock_comparison_factorial (n : ℕ) (A : ℝ) (hn : 1 ≤ n)
    (hA : A^8 ≤ Real.pi^4 * momentPoly (n : ℝ) / 1728) :
    A < (2 : ℝ)^n * Real.Gamma ((n : ℝ)/2+1)^2 / (n.factorial : ℝ) := by
  rw [gammaRatio_factorial]
  exact fock_comparison_gamma (n : ℝ) A (by exact_mod_cast hn) hA

#print axioms husimi_gamma_integral
#print axioms gammaRatio_factorial
#print axioms fock_comparison_factorial

end F19


namespace F19

open MeasureTheory

theorem integral_cauchy_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hb : 0 < ∫ x, g x ^ 2 ∂μ) :
    (∫ x, f x * g x ∂μ)^2 ≤
      (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let A := ∫ x, f x ^ 2 ∂μ
  let B := ∫ x, g x ^ 2 ∂μ
  let C := ∫ x, f x * g x ∂μ
  let k := C / B
  have hb' : 0 < B := hb
  have hfg' : Integrable (fun x => (2*k)*(f x*g x)) μ := hfg.const_mul _
  have hgg' : Integrable (fun x => k^2*(g x^2)) μ := hg.const_mul _
  have he : (∫ x, (f x-k*g x)^2 ∂μ) = A-2*k*C+k^2*B := by
    calc
      _ = ∫ x, f x^2 - (2*k)*(f x*g x) + k^2*(g x^2) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = A-2*k*C+k^2*B := by
        have hsub : Integrable (fun x => f x^2 - (2*k)*(f x*g x)) μ := hf.sub hfg'
        rw [integral_add hsub hgg', integral_sub hf hfg',
          integral_const_mul, integral_const_mul]
  have hnon : 0 ≤ A-2*k*C+k^2*B := by
    rw [← he]
    exact integral_nonneg (fun x => sq_nonneg (f x-k*g x))
  have hk : k*B = C := by
    dsimp [k]
    exact div_mul_cancel₀ _ hb'.ne'
  have hh := mul_nonneg hnon hb'.le
  have heq : (A-2*k*C+k^2*B)*B = A*B-C^2 := by
    rw [← hk]
    ring
  rw [heq] at hh
  change C^2 ≤ A*B
  linarith

theorem optimized_moment_bound (n A a : ℝ) (ha : 0 < a)
    (hscale : a^4 = 6*momentPoly n/32)
    (hCS : A^2 ≤ (1/2+momentPoly n/(32*a^4))*(Real.pi*a/(2*Real.sqrt 2))) :
    A^8 ≤ Real.pi^4 * momentPoly n / 1728 := by
  have ha4 : 0 < a^4 := pow_pos ha 4
  have hfrac : momentPoly n / (32*a^4) = 1/6 := by
    apply (div_eq_iff (by positivity : (32*a^4 : ℝ) ≠ 0)).2
    linarith only [hscale]
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hA : A^2 ≤ Real.pi*a/(3*Real.sqrt 2) := by
    rw [hfrac] at hCS
    calc
      A^2 ≤ (1/2+1/6)*(Real.pi*a/(2*Real.sqrt 2)) := hCS
      _ = Real.pi*a/(3*Real.sqrt 2) := by
        field_simp [hs.ne']
        <;> ring
  have hp : (A^2)^4 ≤ (Real.pi*a/(3*Real.sqrt 2))^4 := by
    have hnon : 0 ≤ A^2 := sq_nonneg _
    gcongr
  have hs4 : (Real.sqrt (2 : ℝ))^4 = 4 := by
    calc
      _ = ((Real.sqrt (2 : ℝ))^2)^2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have he : (Real.pi*a/(3*Real.sqrt 2))^4 =
      Real.pi^4 * momentPoly n / 1728 := by
    rw [div_pow, mul_pow, mul_pow, hs4, hscale]
    ring
  rw [he] at hp
  calc
    A^8 = (A^2)^4 := by ring
    _ ≤ Real.pi^4 * momentPoly n / 1728 := hp

#print axioms integral_cauchy_sq
#print axioms optimized_moment_bound

end F19


namespace F19

open MeasureTheory Set

theorem weighted_cauchy_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f w : α → ℝ) (hw : ∀ x, 0 < w x)
    (hf : Integrable (fun x => |f x|) μ)
    (hfw : Integrable (fun x => f x ^ 2 * w x) μ)
    (hi : Integrable (fun x => (w x)⁻¹) μ)
    (hb : 0 < ∫ x, (w x)⁻¹ ∂μ) :
    (∫ x, |f x| ∂μ)^2 ≤
      (∫ x, f x ^ 2 * w x ∂μ) * (∫ x, (w x)⁻¹ ∂μ) := by
  let F : α → ℝ := fun x => |f x| * Real.sqrt (w x)
  let G : α → ℝ := fun x => (Real.sqrt (w x))⁻¹
  have eF : (fun x => F x ^ 2) = (fun x => f x ^ 2 * w x) := by
    funext x
    dsimp [F]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw x).le]
  have eG : (fun x => G x ^ 2) = (fun x => (w x)⁻¹) := by
    funext x
    dsimp [G]
    rw [inv_pow, Real.sq_sqrt (hw x).le]
  have eFG : (fun x => F x * G x) = (fun x => |f x|) := by
    funext x
    dsimp [F,G]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (hw x)).ne', mul_one]
  have hF : Integrable (fun x => F x ^ 2) μ := by rw [eF]; exact hfw
  have hG : Integrable (fun x => G x ^ 2) μ := by rw [eG]; exact hi
  have hFG : Integrable (fun x => F x * G x) μ := by rw [eFG]; exact hf
  have hB : 0 < ∫ x, G x ^ 2 ∂μ := by rw [eG]; exact hb
  have h := integral_cauchy_sq μ F G hF hG hFG hB
  rw [eFG, eF, eG] at h
  exact h

noncomputable def quarticWeight (a t : ℝ) : ℝ := 1 + (t/a)^4

theorem quarticWeight_pos (a t : ℝ) : 0 < quarticWeight a t := by
  unfold quarticWeight
  positivity

theorem radial_moment_comparison (n : ℕ) (f : ℝ → ℝ) (a : ℝ)
    (hn : 1 ≤ n) (ha : 0 < a)
    (hscale : a^4 = 6*momentPoly (n : ℝ)/32)
    (hf : IntegrableOn (fun t => |f t|) (Ioi (0 : ℝ)))
    (h2 : IntegrableOn (fun t => f t ^ 2) (Ioi (0 : ℝ)))
    (h4 : IntegrableOn (fun t => t^4 * f t ^ 2) (Ioi (0 : ℝ)))
    (hi : IntegrableOn (fun t => (quarticWeight a t)⁻¹) (Ioi (0 : ℝ)))
    (hm2 : (∫ t in Ioi (0 : ℝ), f t ^ 2) = 1/2)
    (hm4 : (∫ t in Ioi (0 : ℝ), t^4 * f t ^ 2) = momentPoly (n : ℝ)/32)
    (hwi : (∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹) =
      Real.pi*a/(2*Real.sqrt 2)) :
    (∫ t in Ioi (0 : ℝ), |f t|) <
      (2 : ℝ)^n * Real.Gamma ((n : ℝ)/2+1)^2 / (n.factorial : ℝ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have eqw : (fun t => f t ^ 2 * quarticWeight a t) =
      (fun t => f t ^ 2 + (a^4)⁻¹ * (t^4 * f t ^ 2)) := by
    funext t
    unfold quarticWeight
    rw [div_pow, div_eq_mul_inv]
    ring
  have h2' : Integrable (fun t => f t ^ 2) μ := h2
  have h4' : Integrable (fun t => (a^4)⁻¹ * (t^4 * f t ^ 2)) μ :=
    h4.const_mul _
  have hw : Integrable (fun t => f t ^ 2 * quarticWeight a t) μ := by
    rw [eqw]
    exact h2'.add h4'
  have hB : 0 < ∫ t, (quarticWeight a t)⁻¹ ∂μ := by
    change 0 < ∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹
    rw [hwi]
    positivity
  have hW : (∫ t, f t ^ 2 * quarticWeight a t ∂μ) =
      1/2+momentPoly (n : ℝ)/(32*a^4) := by
    rw [eqw, integral_add h2' h4', integral_const_mul]
    change (∫ t in Ioi (0 : ℝ), f t ^ 2) +
      (a^4)⁻¹ * (∫ t in Ioi (0 : ℝ), t^4 * f t ^ 2) = _
    rw [hm2, hm4]
    ring
  have h := weighted_cauchy_sq μ f (quarticWeight a) (quarticWeight_pos a) hf hw hi hB
  rw [hW] at h
  change (∫ t in Ioi (0 : ℝ), |f t|)^2 ≤
    (1/2+momentPoly (n : ℝ)/(32*a^4)) *
      (∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹) at h
  rw [hwi] at h
  exact fock_comparison_factorial n _ hn
    (optimized_moment_bound (n : ℝ) _ a ha hscale h)

#print axioms weighted_cauchy_sq
#print axioms radial_moment_comparison

end F19


namespace F19

open MeasureTheory Set Filter
open scoped Topology

noncomputable def quarticPrimitive (x : ℝ) : ℝ :=
  (Real.log ((x+1)^2+1) - Real.log ((x-1)^2+1))/4 +
    (Real.arctan (x+1)+Real.arctan (x-1))/2

theorem quarticPrimitive_deriv (x : ℝ) :
    HasDerivAt quarticPrimitive (4/(x^4+4)) x := by
  have hp : 0 < (x+1)^2+1 := by positivity
  have hq : 0 < (x-1)^2+1 := by positivity
  have hd : 0 < x^4+4 := by positivity
  have h1 : HasDerivAt (fun y : ℝ => (y+1)^2+1) (2*(x+1)) x := by
    have hd1 := (((hasDerivAt_id x).add_const 1).pow 2).add_const 1
    have heq : (2 : ℝ) * (x + 1) ^ (2 - 1) * 1 = 2 * (x + 1) := by ring
    simpa [id_eq, heq] using hd1
  have h2 : HasDerivAt (fun y : ℝ => (y-1)^2+1) (2*(x-1)) x := by
    have hd2 := (((hasDerivAt_id x).sub_const 1).pow 2).add_const 1
    have heq : (2 : ℝ) * (x - 1) ^ (2 - 1) * 1 = 2 * (x - 1) := by ring
    simpa [id_eq, heq] using hd2
  have h3 : HasDerivAt (fun y : ℝ => Real.arctan (y+1)) (1/(1+(x+1)^2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x+1)).comp x ((hasDerivAt_id x).add_const 1)
  have h4 : HasDerivAt (fun y : ℝ => Real.arctan (y-1)) (1/(1+(x-1)^2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x-1)).comp x ((hasDerivAt_id x).sub_const 1)
  unfold quarticPrimitive
  have hsum := (((h1.log hp.ne').sub (h2.log hq.ne')).div_const 4).add ((h3.add h4).div_const 2)
  have hp' : 0 < 1+(x+1)^2 := by positivity
  have hq' : 0 < 1+(x-1)^2 := by positivity
  have hval : (2 * (x + 1) / ((x + 1) ^ 2 + 1) - 2 * (x - 1) / ((x - 1) ^ 2 + 1)) / 4 +
      (1 / (1 + (x + 1) ^ 2) + 1 / (1 + (x - 1) ^ 2)) / 2 = 4 / (x ^ 4 + 4) := by
    field_simp [hp.ne', hq.ne', hp'.ne', hq'.ne', hd.ne']
    ring
  rw [hval] at hsum
  exact hsum

theorem quarticPrimitive_zero : quarticPrimitive 0 = 0 := by
  unfold quarticPrimitive
  norm_num [Real.arctan_neg]

theorem quarticPrimitive_limit :
    Tendsto quarticPrimitive atTop (𝓝 (Real.pi/2)) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hp : Tendsto (fun x : ℝ => (1+x⁻¹)^2+x⁻¹^2) atTop (𝓝 1) := by
    simpa using ((hone.add hi).pow 2).add (hi.pow 2)
  have hq : Tendsto (fun x : ℝ => (1-x⁻¹)^2+x⁻¹^2) atTop (𝓝 1) := by
    simpa using ((hone.sub hi).pow 2).add (hi.pow 2)
  have hratio : Tendsto (fun x : ℝ => ((x+1)^2+1)/((x-1)^2+1)) atTop (𝓝 1) := by
    have h := hp.div hq one_ne_zero
    simp only [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hq' : 0 < (1-x⁻¹)^2+x⁻¹^2 := by positivity
    have hq'' : 0 < (x-1)^2+1 := by positivity
    dsimp only [Pi.div_apply]
    field_simp [hx.ne', hq'.ne', hq''.ne']
  have hlog : Tendsto (fun x : ℝ => Real.log ((x+1)^2+1) -
      Real.log ((x-1)^2+1)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (show (1 : ℝ) ≠ 0 by norm_num)).tendsto.comp hratio
    simp only [Real.log_one] at h
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    exact Real.log_div (by positivity) (by positivity)
  have hatan : Tendsto Real.arctan atTop (𝓝 (Real.pi/2)) :=
    tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have h1 := hatan.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  have h2 : Tendsto (fun x : ℝ => Real.arctan (x-1)) atTop (𝓝 (Real.pi/2)) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      hatan.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
  have h1' : Tendsto (fun x : ℝ => Real.arctan (x+1)) atTop (𝓝 (Real.pi/2)) := h1
  unfold quarticPrimitive
  have hsum := (hlog.div_const 4).add ((h1'.add h2).div_const 2)
  have hlim : (0 : ℝ) / 4 + (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 := by ring
  rw [hlim] at hsum
  exact hsum

noncomputable def scaledQuarticPrimitive (a t : ℝ) : ℝ :=
  (a/Real.sqrt 2) * quarticPrimitive ((Real.sqrt 2/a)*t)

theorem scaledQuarticPrimitive_deriv (a t : ℝ) (ha : 0 < a) :
    HasDerivAt (scaledQuarticPrimitive a) (quarticWeight a t)⁻¹ t := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs4 : (Real.sqrt (2 : ℝ))^4 = 4 := by
    calc
      _ = ((Real.sqrt (2 : ℝ))^2)^2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  unfold scaledQuarticPrimitive
  have hcomp : HasDerivAt (fun y : ℝ => (a / Real.sqrt 2) * quarticPrimitive ((Real.sqrt 2 / a) * y))
      ((a / Real.sqrt 2) * (4 / (((Real.sqrt 2 / a) * t) ^ 4 + 4) * ((Real.sqrt 2 / a) * 1))) t :=
    ((quarticPrimitive_deriv ((Real.sqrt 2/a)*t)).comp t
      ((hasDerivAt_id t).const_mul (Real.sqrt 2/a))).const_mul (a/Real.sqrt 2)
  have he : ((Real.sqrt 2/a)*t)^4+4 = 4*quarticWeight a t := by
    unfold quarticWeight
    rw [mul_pow, div_pow, hs4, div_pow]
    ring
  have hw := quarticWeight_pos a t
  have hval : (a / Real.sqrt 2) * (4 / (((Real.sqrt 2 / a) * t) ^ 4 + 4) * ((Real.sqrt 2 / a) * 1)) =
      (quarticWeight a t)⁻¹ := by
    rw [he]
    field_simp [ha.ne', hs.ne', hw.ne']
  rwa [hval] at hcomp

theorem scaledQuarticPrimitive_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (scaledQuarticPrimitive a) atTop (𝓝 (Real.pi*a/(2*Real.sqrt 2))) := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlin : Tendsto (fun t : ℝ => (Real.sqrt 2/a)*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (div_pos hs ha)).2 tendsto_id
  unfold scaledQuarticPrimitive
  have hlim : Tendsto (fun t : ℝ => (a / Real.sqrt 2) * quarticPrimitive ((Real.sqrt 2 / a) * t))
      atTop (𝓝 ((a / Real.sqrt 2) * (Real.pi / 2))) :=
    (quarticPrimitive_limit.comp hlin).const_mul (a / Real.sqrt 2)
  have heq : (a / Real.sqrt 2) * (Real.pi / 2) = Real.pi * a / (2 * Real.sqrt 2) := by ring
  rwa [heq] at hlim

theorem quarticWeight_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => (quarticWeight a t)⁻¹) (Ioi (0 : ℝ)) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ => scaledQuarticPrimitive_deriv a t ha)
    (fun t _ => (inv_pos.mpr (quarticWeight_pos a t)).le)
    (scaledQuarticPrimitive_limit a ha)

theorem quarticWeight_integral (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹) =
      Real.pi*a/(2*Real.sqrt 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ))
    (fun t _ => scaledQuarticPrimitive_deriv a t ha)
    (fun t _ => (inv_pos.mpr (quarticWeight_pos a t)).le)
    (scaledQuarticPrimitive_limit a ha)
  simpa [scaledQuarticPrimitive, quarticPrimitive_zero] using h

#print axioms quarticPrimitive_deriv
#print axioms quarticPrimitive_limit
#print axioms quarticWeight_integrable
#print axioms quarticWeight_integral

end F19


namespace F19

open MeasureTheory Set Polynomial
open scoped BigOperators Polynomial

noncomputable def laguerre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1 : ℝ)^j * (n.choose j : ℝ) / (j.factorial : ℝ) * x^j

theorem signed_binomial_moment (n k : ℕ) :
    (∑ j ∈ Finset.range (n+1), (-1 : ℝ)^j * (n.choose j : ℝ) *
      ((k+j).choose k : ℝ)) = (-1 : ℝ)^n * (k.choose n : ℝ) := by
  have ep : (∑ j ∈ Finset.range (n+1),
      Polynomial.C ((-1 : ℝ)^j * (n.choose j : ℝ)) *
        ((Polynomial.X : ℝ[X])+1)^(k+j)) =
      Polynomial.C ((-1 : ℝ)^n) *
        ((Polynomial.X : ℝ[X])^n * (Polynomial.X+1)^k) := by
    calc
      _ = ((Polynomial.X : ℝ[X])+1)^k *
          (∑ j ∈ Finset.range (n+1),
            (-((Polynomial.X : ℝ[X])+1))^j * (1 : ℝ[X])^(n-j) *
              (n.choose j : ℝ[X])) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [show -((Polynomial.X : ℝ[X])+1) =
            Polynomial.C (-1 : ℝ)*(Polynomial.X+1) by simp]
        rw [mul_pow, pow_add, one_pow, mul_one, map_mul, map_pow]
        simp only [map_neg, map_one, map_natCast]
        ring
      _ = ((Polynomial.X : ℝ[X])+1)^k * (-((Polynomial.X : ℝ[X])+1)+1)^n := by
        rw [add_pow (-((Polynomial.X : ℝ[X])+1)) 1 n]
      _ = _ := by
        rw [show -((Polynomial.X : ℝ[X])+1)+1 = -Polynomial.X by ring,
          show -(Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ)*Polynomial.X by simp,
          mul_pow, map_pow]
        ring
  have hc := congrArg (fun p : ℝ[X] => p.coeff k) ep
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow_mul'] at hc
  rw [hc]
  by_cases h : n ≤ k
  · simp [h, Nat.choose_symm h]
  · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem exp_monomial_integrable (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)*x^k) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (k : ℝ)) (b := (1 : ℝ)) (by
      have hk : 0 ≤ (k : ℝ) := by positivity
      linarith) (by norm_num) one_pos
  simpa [Real.rpow_natCast, Real.rpow_one, mul_comm] using h

theorem exp_monomial_integral (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^k) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show 0 < (k : ℝ)+1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa [Real.rpow_natCast] using h.symm

theorem laguerre_monomial_integrable (n k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x) (Ioi (0 : ℝ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have he : (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x) =
      (fun x => ∑ j ∈ Finset.range (n+1),
        ((-1 : ℝ)^j*(n.choose j : ℝ)/(j.factorial : ℝ)) *
          (Real.exp (-x)*x^(k+j))) := by
    funext x
    unfold laguerre
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  rw [he]
  change Integrable _ μ
  exact integrable_finsetSum _ (fun j _ => (exp_monomial_integrable (k+j)).const_mul _)

theorem laguerre_monomial_integral (n k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^k*laguerre n x) =
      (-1 : ℝ)^n * (k.factorial : ℝ) * (k.choose n : ℝ) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have he : (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x) =
      (fun x => ∑ j ∈ Finset.range (n+1),
        ((-1 : ℝ)^j*(n.choose j : ℝ)/(j.factorial : ℝ)) *
          (Real.exp (-x)*x^(k+j))) := by
    funext x
    unfold laguerre
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  change (∫ x, Real.exp (-x)*x^k*laguerre n x ∂μ) = _
  rw [he, integral_finsetSum]
  · simp_rw [integral_const_mul]
    change (∑ j ∈ Finset.range (n+1),
      (-1 : ℝ)^j*(n.choose j : ℝ)/(j.factorial : ℝ) *
        (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^(k+j))) = _
    simp_rw [exp_monomial_integral]
    calc
      _ = (k.factorial : ℝ) * (∑ j ∈ Finset.range (n+1),
          (-1 : ℝ)^j * (n.choose j : ℝ) * ((k+j).choose k : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.cast_add_choose ℝ]
        have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hg : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp [hf,hg]
        <;> ring
      _ = _ := by rw [signed_binomial_moment]; ring
  · intro j hj
    exact (exp_monomial_integrable (k+j)).const_mul _

#print axioms signed_binomial_moment
#print axioms exp_monomial_integrable
#print axioms exp_monomial_integral
#print axioms laguerre_monomial_integrable
#print axioms laguerre_monomial_integral

end F19


namespace F19

open MeasureTheory Set
open scoped BigOperators

theorem laguerre_product_integrable (n m k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x*laguerre m x)
      (Ioi (0 : ℝ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have he : (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x*laguerre m x) =
      (fun x => ∑ j ∈ Finset.range (m+1),
        ((-1 : ℝ)^j*(m.choose j : ℝ)/(j.factorial : ℝ)) *
          (Real.exp (-x)*x^(k+j)*laguerre n x)) := by
    funext x
    change _ * (∑ j ∈ Finset.range (m+1), (-1 : ℝ)^j * (m.choose j : ℝ) / (j.factorial : ℝ) * x^j) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  rw [he]
  change Integrable _ μ
  exact integrable_finsetSum _ (fun j _ => (laguerre_monomial_integrable n (k+j)).const_mul _)

theorem laguerre_product_integral (n m k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^k*laguerre n x*laguerre m x) =
      ∑ j ∈ Finset.range (m+1),
        ((-1 : ℝ)^j*(m.choose j : ℝ)/(j.factorial : ℝ)) *
          ((-1 : ℝ)^n*((k+j).factorial : ℝ)*((k+j).choose n : ℝ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have he : (fun x : ℝ => Real.exp (-x)*x^k*laguerre n x*laguerre m x) =
      (fun x => ∑ j ∈ Finset.range (m+1),
        ((-1 : ℝ)^j*(m.choose j : ℝ)/(j.factorial : ℝ)) *
          (Real.exp (-x)*x^(k+j)*laguerre n x)) := by
    funext x
    change _ * (∑ j ∈ Finset.range (m+1), (-1 : ℝ)^j * (m.choose j : ℝ) / (j.factorial : ℝ) * x^j) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_add]
    ring
  change (∫ x, Real.exp (-x)*x^k*laguerre n x*laguerre m x ∂μ) = _
  rw [he, integral_finsetSum]
  · simp_rw [integral_const_mul]
    change (∑ j ∈ Finset.range (m+1),
      ((-1 : ℝ)^j*(m.choose j : ℝ)/(j.factorial : ℝ)) *
        (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^(k+j)*laguerre n x)) = _
    simp_rw [laguerre_monomial_integral]
  · intro j hj
    exact (laguerre_monomial_integrable n (k+j)).const_mul _

theorem laguerre_norm_integral (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*laguerre n x*laguerre n x) = 1 := by
  have h := laguerre_product_integral n n 0
  simp only [pow_zero, mul_one, zero_add] at h
  rw [h, Finset.sum_eq_single n]
  · simp only [Nat.choose_self, Nat.cast_one, mul_one]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hpow : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ)^n / (n.factorial : ℝ) * ((-1 : ℝ)^n * (n.factorial : ℝ)) =
          (-1 : ℝ)^n * (-1 : ℝ)^n := by
        field_simp [hf]
        <;> ring
      _ = 1 := hpow
  · intro j hj hjn
    have hj' : j < n := by have := Finset.mem_range.mp hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']
  · simp

theorem laguerre_orthogonal_of_lt (n m : ℕ) (hm : m < n) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*laguerre n x*laguerre m x) = 0 := by
  have h := laguerre_product_integral n m 0
  simp only [pow_zero, mul_one, zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < n := by have := Finset.mem_range.mp hj; omega
  simp [Nat.choose_eq_zero_of_lt hj']

theorem laguerre_orthogonality (n m : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*laguerre n x*laguerre m x) =
      if n = m then 1 else 0 := by
  by_cases h : n = m
  · subst m
    simp [laguerre_norm_integral]
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have he : (fun x : ℝ => Real.exp (-x)*laguerre n x*laguerre m x) =
          (fun x => Real.exp (-x)*laguerre m x*laguerre n x) := by
        funext x
        ring
      rw [he]
      exact laguerre_orthogonal_of_lt m n hlt
    · exact laguerre_orthogonal_of_lt n m hgt

#print axioms laguerre_product_integrable
#print axioms laguerre_product_integral
#print axioms laguerre_norm_integral
#print axioms laguerre_orthogonality

end F19


namespace F19

open MeasureTheory Set
open scoped BigOperators

noncomputable def risingFour (x : ℝ) : ℝ := (x+1)*(x+2)*(x+3)*(x+4)

theorem factorial_add_four (j : ℕ) :
    ((j+4).factorial : ℝ) = (j.factorial : ℝ)*risingFour (j : ℝ) := by
  unfold risingFour
  norm_num [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  <;> ring

theorem fourth_moment_term (m i : ℕ) (hi : i < 5) :
    ((-1 : ℝ)^(m+i)*((m+4).choose (m+i) : ℝ)/((m+i).factorial : ℝ)) *
      ((-1 : ℝ)^(m+4)*((4+(m+i)).factorial : ℝ)*((4+(m+i)).choose (m+4) : ℝ)) =
    (-1 : ℝ)^i * (risingFour ((m+i : ℕ) : ℝ))^2 /
      (((4-i).factorial : ℝ)*(i.factorial : ℝ)) := by
  have hi' : i ≤ 4 := by omega
  have h1 : m+i ≤ m+4 := by omega
  have h2 : m+4 ≤ m+i+4 := by omega
  rw [show 4+(m+i) = m+i+4 by omega]
  rw [← Nat.choose_symm h1, show m+4-(m+i) = 4-i by omega,
    ← Nat.choose_symm h2, show m+i+4-(m+4) = i by omega]
  rw [Nat.cast_choose ℝ (show 4-i ≤ m+4 by omega),
    Nat.cast_choose ℝ (show i ≤ m+i+4 by omega),
    show m+4-(4-i)=m+i by omega, show m+i+4-i=m+4 by omega,
    factorial_add_four (m+i)]
  have hsign : (-1 : ℝ)^(m+i)*(-1 : ℝ)^(m+4) = (-1 : ℝ)^i := by
    rw [pow_add, pow_add]
    norm_num
    have hm : (-1 : ℝ)^m * (-1 : ℝ)^m = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = ((-1 : ℝ)^m*(-1 : ℝ)^m)*(-1 : ℝ)^i := by ring
      _ = _ := by rw [hm, one_mul]
  have hf (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  calc
    _ = ((-1 : ℝ)^(m+i)*(-1 : ℝ)^(m+4)) *
        (risingFour ((m+i : ℕ) : ℝ))^2 /
        (((4-i).factorial : ℝ)*(i.factorial : ℝ)) := by
      field_simp [hf]
      <;> ring
    _ = _ := by rw [hsign]

set_option maxHeartbeats 4000000 in
theorem laguerre_fourth_moment (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x)*x^4*laguerre n x*laguerre n x) =
      momentPoly (n : ℝ) := by
  rw [laguerre_product_integral]
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [momentPoly, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  · let m := n-4
    have hnm : n = m+4 := by dsimp [m]; omega
    rw [hnm]
    change (∑ j ∈ Finset.range (m+5),
      ((-1 : ℝ)^j*((m+4).choose j : ℝ)/(j.factorial : ℝ)) *
        ((-1 : ℝ)^(m+4)*((4+j).factorial : ℝ)*((4+j).choose (m+4) : ℝ))) =
      momentPoly ((m+4 : ℕ) : ℝ)
    rw [Finset.sum_range_add]
    have hz : (∑ j ∈ Finset.range m,
      ((-1 : ℝ)^j*((m+4).choose j : ℝ)/(j.factorial : ℝ)) *
        ((-1 : ℝ)^(m+4)*((4+j).factorial : ℝ)*((4+j).choose (m+4) : ℝ))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : 4+j < m+4 := by have := Finset.mem_range.mp hj; omega
      simp [Nat.choose_eq_zero_of_lt hj']
    rw [hz, zero_add]
    calc
      _ = ∑ i ∈ Finset.range 5, (-1 : ℝ)^i * (risingFour ((m+i : ℕ) : ℝ))^2 /
          (((4-i).factorial : ℝ)*(i.factorial : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact fourth_moment_term m i (Finset.mem_range.mp hi)
      _ = _ := by
        norm_num [Finset.sum_range_succ, risingFour, momentPoly, Nat.factorial, Nat.cast_add]
        <;> ring

#print axioms factorial_add_four
#print axioms fourth_moment_term
#print axioms laguerre_fourth_moment

end F19


namespace F19

open MeasureTheory Set
open scoped BigOperators

noncomputable def radialFock (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t)*laguerre n (2*t)

theorem radialFock_integrable (n : ℕ) :
    IntegrableOn (radialFock n) (Ioi (0 : ℝ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have he : radialFock n = (fun t => ∑ j ∈ Finset.range (n+1),
    ((-1 : ℝ)^j*(n.choose j : ℝ)/(j.factorial : ℝ)*(2 : ℝ)^j) *
      (Real.exp (-t)*t^j)) := by
    funext t
    unfold radialFock laguerre
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_pow]
    ring
  rw [he]
  change Integrable _ μ
  exact integrable_finsetSum _ (fun j _ => (exp_monomial_integrable j).const_mul _)

theorem radialFock_sq (n : ℕ) (t : ℝ) :
    radialFock n t ^ 2 =
      Real.exp (-(2*t))*laguerre n (2*t)*laguerre n (2*t) := by
  unfold radialFock
  rw [mul_pow, pow_two (Real.exp (-t)), ← Real.exp_add]
  rw [show -t + -t = -(2*t) by ring]
  ring

theorem radialFock_norm (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), radialFock n t ^ 2) = 1/2 := by
  simp_rw [radialFock_sq]
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.exp (-x)*laguerre n x*laguerre n x)
    (0 : ℝ) (by norm_num : 0 < (2 : ℝ))
  simp only [mul_zero, smul_eq_mul, laguerre_norm_integral] at h
  simpa using h

theorem radialFock_fourth (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), t^4*radialFock n t ^ 2) =
      momentPoly (n : ℝ)/32 := by
  have he : (fun t => t^4*radialFock n t ^ 2) =
      (fun t => (1/16 : ℝ)*(Real.exp (-(2*t))*(2*t)^4*
        laguerre n (2*t)*laguerre n (2*t))) := by
    funext t
    rw [radialFock_sq]
    ring
  rw [he, integral_const_mul]
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.exp (-x)*x^4*laguerre n x*laguerre n x)
    (0 : ℝ) (by norm_num : 0 < (2 : ℝ))
  simp only [mul_zero, smul_eq_mul, laguerre_fourth_moment] at h
  rw [h]
  ring

theorem momentPoly_pos_nat (n : ℕ) : 0 < momentPoly (n : ℝ) := by
  unfold momentPoly
  positivity

theorem radialFock_strict (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in Ioi (0 : ℝ), |radialFock n t|) <
      (2 : ℝ)^n * Real.Gamma ((n : ℝ)/2+1)^2 / (n.factorial : ℝ) := by
  let c := 6*momentPoly (n : ℝ)/32
  have hc : 0 < c := by dsimp [c]; have := momentPoly_pos_nat n; positivity
  let a := Real.sqrt (Real.sqrt c)
  have ha : 0 < a := Real.sqrt_pos.2 (Real.sqrt_pos.2 hc)
  have hscale : a^4 = c := by
    dsimp [a]
    calc
      _ = ((Real.sqrt (Real.sqrt c))^2)^2 := by ring
      _ = c := by rw [Real.sq_sqrt (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  have h2 : IntegrableOn (fun t => radialFock n t^2) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [radialFock_norm]
    norm_num
  have h4 : IntegrableOn (fun t => t^4*radialFock n t^2) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [radialFock_fourth]
    exact (div_pos (momentPoly_pos_nat n) (by norm_num)).ne'
  have hf : IntegrableOn (fun t => |radialFock n t|) (Ioi (0 : ℝ)) :=
    (radialFock_integrable n).norm
  exact radial_moment_comparison n (radialFock n) a hn ha hscale
    hf h2 h4 (quarticWeight_integrable a ha) (radialFock_norm n)
    (radialFock_fourth n) (quarticWeight_integral a ha)


/-- Concrete fourth-moment certificate for the actual Laguerre radial kernel `radialFock n t = e^{-t} L_n(2t)`:
    `(∫_0^∞ |e^{-t} L_n(2t)| dt)^8 ≤ π^4 * momentPoly n / 1728`. -/
theorem radialFock_eighth_bound (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), |radialFock n t|) ^ 8 ≤
      Real.pi ^ 4 * momentPoly (n : ℝ) / 1728 := by
  let c := 6 * momentPoly (n : ℝ) / 32
  have hc : 0 < c := by dsimp [c]; have := momentPoly_pos_nat n; positivity
  let a := Real.sqrt (Real.sqrt c)
  have ha : 0 < a := Real.sqrt_pos.2 (Real.sqrt_pos.2 hc)
  have hscale : a ^ 4 = 6 * momentPoly (n : ℝ) / 32 := by
    dsimp [a, c]
    calc _ = ((Real.sqrt (Real.sqrt (6 * momentPoly (n : ℝ) / 32))) ^ 2) ^ 2 := by ring
      _ = 6 * momentPoly (n : ℝ) / 32 := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hc.le]
  have h2 : IntegrableOn (fun t => radialFock n t ^ 2) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [radialFock_norm]
    norm_num
  have h4 : IntegrableOn (fun t => t ^ 4 * radialFock n t ^ 2) (Ioi (0 : ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [radialFock_fourth]
    exact (div_pos (momentPoly_pos_nat n) (by norm_num)).ne'
  have hf : IntegrableOn (fun t => |radialFock n t|) (Ioi (0 : ℝ)) :=
    (radialFock_integrable n).norm
  let μ := volume.restrict (Ioi (0 : ℝ))
  have eqw : (fun t => radialFock n t ^ 2 * quarticWeight a t) =
      (fun t => radialFock n t ^ 2 + (a ^ 4)⁻¹ * (t ^ 4 * radialFock n t ^ 2)) := by
    funext t; unfold quarticWeight; rw [div_pow, div_eq_mul_inv]; ring
  have hw : Integrable (fun t => radialFock n t ^ 2 * quarticWeight a t) μ := by
    rw [eqw]; exact h2.add (h4.const_mul _)
  have hB : 0 < ∫ t, (quarticWeight a t)⁻¹ ∂μ := by
    change 0 < ∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹
    rw [quarticWeight_integral a ha]; positivity
  have hW : (∫ t, radialFock n t ^ 2 * quarticWeight a t ∂μ) =
      1 / 2 + momentPoly (n : ℝ) / (32 * a ^ 4) := by
    rw [eqw, integral_add h2 (h4.const_mul _), integral_const_mul]
    change (∫ t in Ioi (0 : ℝ), radialFock n t ^ 2) +
      (a ^ 4)⁻¹ * (∫ t in Ioi (0 : ℝ), t ^ 4 * radialFock n t ^ 2) = _
    rw [radialFock_norm n, radialFock_fourth n]; ring
  have hcs := weighted_cauchy_sq μ (radialFock n) (quarticWeight a) (quarticWeight_pos a)
    hf hw (quarticWeight_integrable a ha) hB
  rw [hW] at hcs
  change (∫ t in Ioi (0 : ℝ), |radialFock n t|) ^ 2 ≤
    (1 / 2 + momentPoly (n : ℝ) / (32 * a ^ 4)) * (∫ t in Ioi (0 : ℝ), (quarticWeight a t)⁻¹) at hcs
  rw [quarticWeight_integral a ha] at hcs
  exact optimized_moment_bound (n : ℝ) (∫ t in Ioi (0 : ℝ), |radialFock n t|) a ha hscale hcs

/-- Sharp lower bound `(n + 1/2) ≤ 2 * gammaRatio n ^ 2` for all `n : ℕ`,
    proved via two-step monotonicity of `2 * gammaRatio(n + 2k)^2 / (n + 2k + 1/2)` and its limit `1`. -/
theorem two_mul_gammaRatio_sq_ge (n : ℕ) :
    (n : ℝ) + 1 / 2 ≤ 2 * gammaRatio (n : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun k => 2 * gammaRatio ((n + 2 * k : ℕ) : ℝ) ^ 2 / (((n + 2 * k : ℕ) : ℝ) + 1 / 2)
  have hstep : ∀ k : ℕ, f (k + 1) ≤ f k := by
    intro k
    dsimp only [f]
    have hcast : ((n + 2 * (k + 1) : ℕ) : ℝ) = ((n + 2 * k : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hcast, gammaRatio_step ((n + 2 * k : ℕ) : ℝ) (Nat.cast_nonneg _), mul_pow, div_pow]
    set x : ℝ := ((n + 2 * k : ℕ) : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hgr : 0 ≤ gammaRatio x ^ 2 := sq_nonneg _
    have hfrac : (x + 2) ^ 2 / (x + 1) ^ 2 / (x + 2 + 1 / 2) ≤ 1 / (x + 1 / 2) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 2 * ((x + 2) ^ 2 / (x + 1) ^ 2 * gammaRatio x ^ 2) / (x + 2 + 1 / 2)
        = (2 * gammaRatio x ^ 2) * ((x + 2) ^ 2 / (x + 1) ^ 2 / (x + 2 + 1 / 2)) := by ring
      _ ≤ (2 * gammaRatio x ^ 2) * (1 / (x + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 * gammaRatio x ^ 2 / (x + 1 / 2) := by ring
  have hant : Antitone f := antitone_nat_of_succ_le hstep
  have hlow : ∀ k : ℕ, (((n + 2 * k : ℕ) : ℝ) + 1) ^ 2 /
      ((((n + 2 * k : ℕ) : ℝ) + 2) * (((n + 2 * k : ℕ) : ℝ) + 1 / 2)) ≤ f k := by
    intro k
    dsimp only [f]
    have hgl := gammaRatio_lower ((n + 2 * k : ℕ) : ℝ) (Nat.cast_nonneg _)
    set x : ℝ := ((n + 2 * k : ℕ) : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have h2 : (x + 1) ^ 2 / (x + 2) ≤ 2 * gammaRatio x ^ 2 := by
      have : 2 * ((x + 1) ^ 2 / (2 * (x + 2))) = (x + 1) ^ 2 / (x + 2) := by field_simp
      linarith [mul_le_mul_of_nonneg_left hgl (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← div_div]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have htend : Filter.Tendsto (fun k : ℕ => (((n + 2 * k : ℕ) : ℝ) + 1) ^ 2 /
      ((((n + 2 * k : ℕ) : ℝ) + 2) * (((n + 2 * k : ℕ) : ℝ) + 1 / 2))) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k : ℕ => (((n + 2 * k : ℕ) : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact Filter.tendsto_atTop_mono
        (fun k : ℕ => by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k])
        tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto (fun k : ℕ =>
        (1 + (((n + 2 * k : ℕ) : ℝ) + 1)⁻¹) * (1 - (1 / 2 : ℝ) * (((n + 2 * k : ℕ) : ℝ) + 1)⁻¹))
        Filter.atTop (nhds ((1 + 0) * (1 - (1 / 2 : ℝ) * 0))) :=
      (tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.sub (hinv.const_mul (1 / 2)))
    simp only [add_zero, mul_zero, sub_zero, mul_one] at hden
    have hinv_den := hden.inv₀ one_ne_zero
    simp only [inv_one] at hinv_den
    refine hinv_den.congr' (Filter.Eventually.of_forall fun k => ?_)
    set x : ℝ := ((n + 2 * k : ℕ) : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have h1 : x + 1 ≠ 0 := by positivity
    have h2 : x + 2 ≠ 0 := by positivity
    have h3 : x + 1 / 2 ≠ 0 := by positivity
    have h4 : 1 + (x + 1)⁻¹ ≠ 0 := by positivity
    have h5 : 1 - (1 / 2 : ℝ) * (x + 1)⁻¹ ≠ 0 := by
      have : (x + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have hmul : ((1 + (x + 1)⁻¹) * (1 - (1 / 2 : ℝ) * (x + 1)⁻¹)) =
        ((x + 2) * (x + 1 / 2)) / (x + 1) ^ 2 := by
      field_simp; ring
    rw [hmul, inv_div]
  have hf0 : 1 ≤ f 0 := by
    apply le_of_tendsto htend
    refine Filter.Eventually.of_forall fun k => le_trans (hlow k) (hant (Nat.zero_le k))
  dsimp only [f] at hf0
  simp only [mul_zero, add_zero] at hf0
  rwa [one_le_div (by positivity : 0 < (n : ℝ) + 1 / 2)] at hf0

/-- Concrete lower bound `B_n^8 ≥ π^4 (n + 1/2)^4 / 16` from `two_mul_gammaRatio_sq_ge` and `gammaRatio_factorial`. -/
theorem radialHusimi_eighth_lower (n : ℕ) :
    Real.pi ^ 4 * ((n : ℝ) + 1 / 2) ^ 4 / 16 ≤
      ((2 : ℝ) ^ n * Real.Gamma ((n : ℝ) / 2 + 1) ^ 2 / (n.factorial : ℝ)) ^ 8 := by
  rw [gammaRatio_factorial n, mul_pow]
  have hpi8 : (Real.sqrt Real.pi) ^ 8 = Real.pi ^ 4 := by
    calc (Real.sqrt Real.pi) ^ 8 = ((Real.sqrt Real.pi) ^ 2) ^ 4 := by ring
      _ = Real.pi ^ 4 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hpi8]
  have h := two_mul_gammaRatio_sq_ge n
  have hpow := pow_le_pow_left₀ (by positivity) h 4
  have h1 : (2 * gammaRatio (n : ℝ) ^ 2) ^ 4 = 16 * gammaRatio (n : ℝ) ^ 8 := by ring
  have h2 : ((n : ℝ) + 1 / 2) ^ 4 / 16 ≤ gammaRatio (n : ℝ) ^ 8 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi ^ 4)
  linarith

#print axioms radialFock_eighth_bound
#print axioms two_mul_gammaRatio_sq_ge
#print axioms radialHusimi_eighth_lower

end F19
