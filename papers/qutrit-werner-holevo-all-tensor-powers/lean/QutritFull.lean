import QutritGateIntegrals
import QutritPointwise
import QutritGramAdjoint
import QutritAssembly
import QutritOperator

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem unitary_det_norm (V : U3) : ‖(V:U3Matrix).det‖=1 := by
  have h := congrArg norm (calDet_unitary V)
  simp only [norm_mul,norm_star,norm_one] at h
  nlinarith only [h,norm_nonneg (V:U3Matrix).det]

theorem complex_re_sq_le_norm_sq (z : ℂ) : z.re^2≤‖z‖^2 := by
  have h := Complex.abs_re_le_norm z
  have hh := mul_le_mul h h (abs_nonneg z.re) (norm_nonneg z)
  simpa only [← pow_two,sq_abs] using hh

/-- The actual calibrated moment gate, on every physical site of every
odd-copy norming triple. All representation, Haar, stationarity,
normalization, orthogonality and pointwise estimates are supplied by
the imported theorem chain. -/
theorem actual_calibration_gate : ActualCalibrationGate := by
  intro m x y z hx hy hz hmax j
  dsimp only
  let U := normingRows m x y z
  let G := actualSiteGram U j
  let H := centeredGram G
  let P := determinantTri (2*m+1) x y z
  let T := siteCubic U j
  let v := siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • U) j
  let d := tSq (2*m)
  let r := tSq (2*m+1)/d
  let R := Real.sqrt r
  let s : ℂ := (R:ℂ)/P
  let T₀ := calibrationResidual T P H
  let Y : U3 → ℝ := fun V => (calQuadratic H V).re
  let q : U3 → ℝ := fun V => (s*twistedCubic T₀ V).re
  have hd : 0<d := lt_of_lt_of_le zero_lt_one (tSq_positive (2*m))
  have ho : 0<tSq (2*m+1) := lt_of_lt_of_le zero_lt_one (tSq_positive (2*m+1))
  have hr : 0<r := div_pos ho hd
  have hR : R^2=r := Real.sq_sqrt hr.le
  have hP : P≠0 := by
    intro hp
    change ‖P‖^2=tSq (2*m+1) at hmax
    rw [hp,norm_zero,zero_pow (by decide)] at hmax
    linarith
  have hsP : s*P=(R:ℂ) := div_mul_cancel₀ _ hP
  have hsNorm : ‖s‖^2=1/d := by
    unfold s
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg r),
      div_pow,hR]
    change ‖P‖^2=tSq (2*m+1) at hmax
    rw [hmax]
    unfold r
    field_simp [ne_of_gt hd,ne_of_gt ho]
  obtain ⟨hf,hs⟩ := actualSiteGram_marginals m x y z hx hy hz hmax j
  have hH : Hᴴ=H := centeredGram_hermitian G (actualSiteGram_hermitian U j)
  have hH1 : firstMarginal H=0 := centeredGram_first G hf
  have hH2 : secondMarginal H=0 := centeredGram_second G
  obtain ⟨hT₀,hM₀⟩ := actual_calibrationResidual_kernel m x y z hx hy hz hmax j
  let C : R8Matrix := gramAdjCoeff H
  have hYC (V : U3) : calQuadratic H V=(adjTest C V:ℂ) :=
    gramAdj_quadratic H hH hH1 hH2 V
  have hYeq : Y=adjTest C := by
    funext V
    change (calQuadratic H V).re=_
    rw [hYC]
    rfl
  have hreal (V : U3) : calQuadratic H V=((calQuadratic H V).re:ℂ) := by
    rw [hYC]
    rfl
  have hvariance : frobSq C/8=v := by
    have he := actualSiteGram_variance U j
    rw [gramAdj_trace_sq H hH hH1 hH2] at he
    exact he
  have hm : (∫ V : U3,Y V ∂u3Haar)=0 := by
    rw [hYeq]
    exact adjTest_first C
  have hv : (∫ V : U3,Y V^2 ∂u3Haar)=v := by
    simp only [hYeq,adjTest_second C,hvariance]
  have hthird : (∫ V : U3,Y V^3 ∂u3Haar)≤2*v*Real.sqrt v := by
    have he := adjTest_sharp_third C
    simpa only [hYeq,hvariance] using he
  have hqm : (∫ V : U3,q V ∂u3Haar)=0 :=
    calResidual_real_mean T₀ hT₀ hM₀ s
  have hYqm : (∫ V : U3,Y V*q V ∂u3Haar)=0 :=
    calResidual_real_mixed T₀ hT₀ hM₀ H s hreal
  have hYc : Continuous Y := by
    rw [hYeq]
    exact adjTest_continuous C
  have hqc : Continuous q :=
    Complex.continuous_re.comp (continuous_const.mul (twistedCubic_continuous T₀))
  have hpoint (V : U3) : (R*(1+2*Y V)+q V)^2≤(1+Y V)^3 := by
    have hres : twistedCubic T₀ V=twistedCubic T V-P*(1+2*calQuadratic H V) := by
      exact calEval_residual T P H V
    have hcal : s*twistedCubic T V=(R:ℂ)*(1+2*calQuadratic H V)+s*twistedCubic T₀ V := by
      rw [hres,← hsP]
      ring
    have hcalRe : (s*twistedCubic T V).re=R*(1+2*Y V)+q V := by
      rw [hcal,hreal V]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.one_re,Complex.one_im,Complex.ofNat_re,Complex.ofNat_im,zero_mul,mul_zero,
        sub_zero,add_zero,zero_add,Y,q]
    have hp := actual_calibration_pointwise m x y z hx hy hz hmax j V
    change ‖calEval T V‖^2≤d*(1+Y V)^3 at hp
    have hnorm : ‖s*twistedCubic T V‖^2=(1/d)*‖calEval T V‖^2 := by
      unfold twistedCubic
      rw [norm_mul,norm_mul,norm_star,unitary_det_norm,one_mul,mul_pow,hsNorm]
    calc
      _ = (s*twistedCubic T V).re^2 := by rw [hcalRe]
      _ ≤ ‖s*twistedCubic T V‖^2 := complex_re_sq_le_norm_sq _
      _ = (1/d)*‖calEval T V‖^2 := hnorm
      _ ≤ (1/d)*(d*(1+Y V)^3) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp [ne_of_gt hd]
  have hg := calibrated_gate_integral u3Haar Y q R v
    (u3Haar_integrable_continuous Y hYc)
    (u3Haar_integrable_continuous _ (hYc.pow 2))
    (u3Haar_integrable_continuous _ (hYc.pow 3))
    (u3Haar_integrable_continuous q hqc)
    (u3Haar_integrable_continuous _ (hqc.pow 2))
    (u3Haar_integrable_continuous _ (hYc.mul hqc))
    hm hv hqm hYqm hthird (Filter.Eventually.of_forall hpoint)
  rw [hR] at hg
  exact hg

/-- All-copy injective norm, with no remaining calibration, moment,
representation or asymptotic hypotheses. -/
theorem qutrit_determinant_all_tensor_powers (m : ℕ) :
    tSq (2*m)=(4/3:ℝ)^m ∧ tSq (2*m+1)=(4/3:ℝ)^m :=
  actual_all_copy_of_calibration actual_calibration_gate m

/-- Exact maximum output operator norm of every tensor power of the
actual qutrit Werner--Holevo channel, over all density matrices. -/
theorem qutrit_werner_holevo_all_tensor_powers (m : ℕ) :
    whOperatorMax (2*m)=(1/3:ℝ)^m ∧
      whOperatorMax (2*m+1)=(1/3:ℝ)^m/2 := by
  have h := whRayleigh_all_copy_of_calibration actual_calibration_gate m
  rw [whOperatorMax_eq,whOperatorMax_eq,← whRayleighMax_eq,← whRayleighMax_eq]
  exact h

end QutritWernerHolevo
