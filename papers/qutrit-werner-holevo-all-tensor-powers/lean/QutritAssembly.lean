import QutritEven
import QutritGram
import QutritChannel

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem tSq_zero : tSq 0=1 := by
  apply le_antisymm _ (tSq_positive 0)
  have h := tSq_supermultiplicative 0 1
  simpa [tSq_one] using h

theorem ratio_gate (r v d : ℝ) (hv : 0≤v) (hd : 0≤d)
    (hv4 : v≤1/4+d)
    (hg : r*(1+4*v)≤1+3*v+2*v*Real.sqrt v) :
    r≤1+d/2 := by
  have hs0 := Real.sqrt_nonneg v
  have hs2 := Real.sq_sqrt hv
  have hs : Real.sqrt v≤1/2+d := by
    by_contra! h
    have hm := mul_pos (sub_pos.mpr h)
      (show 0<Real.sqrt v+(1/2+d) by linarith)
    nlinarith [sq_nonneg d]
  have hp := mul_nonneg hv (show 0≤1+2*d-2*Real.sqrt v by linarith)
  have hh : (r-1)*(1+4*v)≤2*v*d := by nlinarith
  have hc : 2*v*d≤(d/2)*(1+4*v) := by linarith
  by_contra! h
  have hm := mul_pos (sub_pos.mpr h) (show 0<1+4*v by linarith)
  nlinarith only [hh,hc,hm]

/-- The exact remaining analytic statement: a calibrated moment
inequality for the actual extremal odd-copy triple at every physical
site. No desired all-copy value appears as a hypothesis. -/
def ActualCalibrationGate : Prop :=
  ∀ (m : ℕ) (x y z : QWord (2*m+1) → ℂ),
    vecSq x=1 → vecSq y=1 → vecSq z=1 →
    ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1) →
    ∀ j : Fin (2*m+1),
      let v := siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • normingRows m x y z) j
      (tSq (2*m+1)/tSq (2*m))*(1+4*v)≤1+3*v+2*v*Real.sqrt v

theorem actual_norming_variance_nonneg (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (j : Fin (2*m+1)) :
    0 ≤ siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • normingRows m x y z) j := by
  rw [← actualSiteGram_variance]
  exact centeredGram_variance_nonneg _ (actualSiteGram_hermitian _ _)

/-- Only the analytic calibrated gate remains as an assumption for
the exact all-copy determinant norm. All tensors and maximizers in
this theorem are concrete complex tensors. -/
theorem actual_all_copy_of_calibration (hgate : ActualCalibrationGate) :
    ∀ m : ℕ, tSq (2*m)=(4/3:ℝ)^m ∧ tSq (2*m+1)=(4/3:ℝ)^m := by
  apply all_copy_from_parity_and_small_ratios tSq (4/3) (by norm_num)
    (fun n => lt_of_lt_of_le zero_lt_one (tSq_positive n))
    tSq_zero tSq_one tSq_supermultiplicative odd_even_exact
  intro e he
  obtain ⟨N,hN⟩ := odd_norming_good_site ((16/9)*e) (by positivity)
  refine ⟨N,?_⟩
  intro m hm
  obtain ⟨x,y,z,hx,hy,hz,hmax⟩ := (tSq_greatest (2*m+1)).1
  obtain ⟨j,hj⟩ := hN m (by omega) x y z hx hy hz hmax.symm
  let v := siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • normingRows m x y z) j
  have hv : 0≤v := actual_norming_variance_nonneg m x y z j
  have hbound : v≤1/4+2*e := by
    change v≤1/4+9*((16/9)*e)/8 at hj
    linarith
  have hg := hgate m x y z hx hy hz hmax.symm j
  have h := ratio_gate (tSq (2*m+1)/tSq (2*m)) v (2*e)
    hv (by positivity) hbound hg
  linarith

theorem whRayleigh_all_copy_of_calibration (hgate : ActualCalibrationGate) (m : ℕ) :
    whRayleighMax (2*m)=(1/3:ℝ)^m ∧
      whRayleighMax (2*m+1)=(1/3:ℝ)^m/2 := by
  have ⟨he,ho⟩ := actual_all_copy_of_calibration hgate m
  constructor
  · rw [whRayleighMax_eq,he,pow_mul]
    rw [← div_pow]
    norm_num
  · rw [whRayleighMax_eq,ho,pow_succ,pow_mul]
    rw [div_mul_eq_div_div,← div_pow]
    norm_num

end QutritWernerHolevo
