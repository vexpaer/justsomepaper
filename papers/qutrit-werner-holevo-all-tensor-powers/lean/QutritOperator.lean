import QutritChannel
import QutritExtremal
import QutritEven
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Positive

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem whKernel_adjoint (n : ℕ) : (tensorGramKernel n)ᴴ=tensorGramKernel n := by
  rw [← tensorMap_gram,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem whPure_hermitian (n : ℕ) (x : QWord n → ℂ) :
    (whUnnormalized n (pureInput x))ᴴ=whUnnormalized n (pureInput x) := by
  ext a c
  simp only [Matrix.conjTranspose_apply,whUnnormalized,pureInput,star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  have h := congrArg (fun M : Matrix (QWord n × QWord n) (QWord n × QWord n) ℂ =>
    M (a,b) (c,d)) (whKernel_adjoint n)
  change star (tensorGramKernel n (c,d) (a,b))=tensorGramKernel n (a,b) (c,d) at h
  rw [h]
  ring

theorem whPure_normalization_real (n : ℕ) :
    ((2:ℂ)^n)⁻¹=(↑(((2:ℝ)^n)⁻¹):ℂ) := by push_cast; norm_num

theorem whChannel_pure_hermitian (n : ℕ) (x : QWord n → ℂ) :
    (whChannel n (pureInput x))ᴴ=whChannel n (pureInput x) := by
  unfold whChannel
  rw [Matrix.conjTranspose_smul,whPure_hermitian,whPure_normalization_real]
  congr 1

theorem whChannel_pure_psd (n : ℕ) (x : QWord n → ℂ) :
    (whChannel n (pureInput x)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (whChannel_pure_hermitian n x)
  intro y
  have h : star y ⬝ᵥ (whChannel n (pureInput x) *ᵥ y) =
      ((2:ℂ)^n)⁻¹*(star y ⬝ᵥ (whUnnormalized n (pureInput x) *ᵥ y)) := by
    unfold whChannel
    simp only [dotProduct,Matrix.mulVec,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h,whUnnormalized_expectation,tensor_gram_expectation,vecSq_dot_complex,
    whPure_normalization_real,← Complex.ofReal_mul]
  exact_mod_cast mul_nonneg (inv_nonneg.mpr (by positivity : 0≤(2:ℝ)^n)) (vecSq_nonneg _)

theorem whChannel_add (n : ℕ) (X Y : Matrix (QWord n) (QWord n) ℂ) :
    whChannel n (X+Y)=whChannel n X+whChannel n Y := by
  ext i j
  simp only [whChannel,whUnnormalized,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib]

theorem whChannel_smul (n : ℕ) (c : ℂ) (X : Matrix (QWord n) (QWord n) ℂ) :
    whChannel n (c • X)=c • whChannel n X := by
  ext i j
  simp only [whChannel,whUnnormalized,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem whChannel_sum {ι : Type*} (n : ℕ) (s : Finset ι)
    (X : ι → Matrix (QWord n) (QWord n) ℂ) :
    whChannel n (∑ i ∈ s, X i)=∑ i ∈ s, whChannel n (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [whChannel,whUnnormalized]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,whChannel_add,ih,Finset.sum_insert hi]

theorem pureInput_trace {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    Matrix.trace (pureInput x)=(vecSq x:ℂ) := by
  rw [← vecSq_dot_complex]
  simp only [Matrix.trace,Matrix.diag,pureInput,dotProduct,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pureInput_scale_real {ι : Type*} (x : ι → ℂ) (r : ℝ) :
    pureInput (fun i => (r:ℂ)*x i)=(↑(r^2):ℂ) • pureInput x := by
  ext i j
  simp [pureInput,star_mul,Complex.star_def,Complex.ofReal_pow]
  ring

/-- Rayleigh maximum bounds the genuine L2 operator norm of every pure
unit-input channel output. -/
theorem whPure_opNorm_bound (n : ℕ) (x : QWord n → ℂ) (hx : vecSq x=1) :
    ‖whChannel n (pureInput x)‖≤whRayleighMax n := by
  let M := whChannel n (pureInput x)
  let T := Matrix.toEuclideanCLM (𝕜:=ℂ) M
  have hHerm : M.IsHermitian := whChannel_pure_hermitian n x
  have hs : T.IsSymmetric := by
    change (T.toLinearMap).IsSymmetric
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hmax : 0≤whRayleighMax n := by rw [whRayleighMax_eq]; exact div_nonneg (tSq_nonneg n) (by positivity)
  have hbound : ∀ y : QWord n → ℂ, quadRe M y≤whRayleighMax n*vecSq y := by
    apply quad_bound_from_unit
    intro y hy
    rw [whRayleighMax_eq]
    exact (whRayleigh_greatest n).2 ⟨x,y,hx,hy,rfl⟩
  change ‖T‖≤whRayleighMax n
  rw [T.norm_eq_iSup_rayleighQuotient hs]
  apply ciSup_le
  intro y
  let v := WithLp.ofLp y
  have hden : vecSq v=‖y‖^2 := vecSq_l2 v
  have he : T.reApplyInnerSelf y=quadRe M v := by
    unfold ContinuousLinearMap.reApplyInnerSelf quadRe
    change (inner ℂ (T y) y).re = _
    rw [← Complex.conj_re (inner ℂ (T y) y),inner_conj_symm,inner_ofLp_dot]
    rfl
  change |T.reApplyInnerSelf y / ‖y‖^2|≤whRayleighMax n
  rw [he,← hden]
  have hnon : 0≤quadRe M v := whOutputExpectation_nonneg n x v
  rw [abs_of_nonneg (div_nonneg hnon (vecSq_nonneg v))]
  by_cases hv : vecSq v=0
  · simpa [hv] using hmax
  · exact (div_le_iff₀ (lt_of_le_of_ne (vecSq_nonneg v) (Ne.symm hv))).2 (hbound v)

theorem whPure_opNorm_bound_homogeneous (n : ℕ) (x : QWord n → ℂ) :
    ‖whChannel n (pureInput x)‖≤whRayleighMax n*vecSq x := by
  by_cases h : vecSq x=0
  · rw [h,(vecSq_zero_iff x).mp h]
    have hz : whUnnormalized n (pureInput (0 : QWord n → ℂ))=0 := by
      ext a b
      simp [whUnnormalized,pureInput]
    simp [whChannel,hz]
  · have hp := lt_of_le_of_ne (vecSq_nonneg x) (Ne.symm h)
    let r := (Real.sqrt (vecSq x))⁻¹
    have hr : r^2*vecSq x=1 := by
      dsimp [r]
      rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ h]
    have hh := whPure_opNorm_bound n (fun i => (r:ℂ)*x i)
      (by rw [vecSq_scale_real,hr])
    rw [pureInput_scale_real,whChannel_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg r)] at hh
    have hm := mul_le_mul_of_nonneg_left hh hp.le
    calc
      _ = (vecSq x*r^2)*‖whChannel n (pureInput x)‖ := by
        rw [mul_comm (vecSq x),hr,one_mul]
      _ = vecSq x*(r^2*‖whChannel n (pureInput x)‖) := by ring
      _ ≤ vecSq x*whRayleighMax n := hm
      _ = _ := mul_comm _ _

/-- All positive trace-one inputs, including mixed states, obey the
same bound, using Mathlib's PSD rank-one decomposition. -/
theorem whMixed_opNorm_bound (n : ℕ) (ρ : Matrix (QWord n) (QWord n) ℂ)
    (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ=1) :
    ‖whChannel n ρ‖≤whRayleighMax n := by
  obtain ⟨k,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  change ρ=∑ i : Fin k, pureInput (v i) at hv
  have hw : ∑ i : Fin k, vecSq (v i)=1 := by
    rw [hv,Matrix.trace_sum] at ht
    simp_rw [pureInput_trace] at ht
    exact_mod_cast ht
  rw [hv,whChannel_sum]
  calc
    _ ≤ ∑ i : Fin k, ‖whChannel n (pureInput (v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin k, whRayleighMax n*vecSq (v i) :=
      Finset.sum_le_sum (fun i _ => whPure_opNorm_bound_homogeneous n (v i))
    _ = _ := by rw [← Finset.mul_sum,hw,mul_one]

noncomputable def whOperatorValues (n : ℕ) : Set ℝ :=
  {r | ∃ ρ : Matrix (QWord n) (QWord n) ℂ, ρ.PosSemidef ∧
    Matrix.trace ρ=1 ∧ r=‖whChannel n ρ‖}

theorem whOperator_greatest (n : ℕ) :
    IsGreatest (whOperatorValues n) (whRayleighMax n) := by
  have hg := whRayleigh_greatest n
  obtain ⟨x,y,hx,hy,he⟩ := hg.1
  let M := whChannel n (pureInput x)
  let T := Matrix.toEuclideanCLM (𝕜:=ℂ) M
  let Y : EuclideanSpace ℂ (QWord n) := WithLp.toLp 2 y
  have hY : ‖Y‖=1 := norm_toLp_unit n y hy
  have hq : T.reApplyInnerSelf Y=whOutputExpectation n x y := by
    unfold ContinuousLinearMap.reApplyInnerSelf whOutputExpectation
    change (inner ℂ (T Y) Y).re = _
    rw [← Complex.conj_re (inner ℂ (T Y) Y),inner_conj_symm,inner_ofLp_dot]
    rfl
  have hlo : whRayleighMax n≤‖M‖ := by
    rw [whRayleighMax_eq,he,← hq]
    have h := T.rayleighQuotient_le_norm Y
    change |T.reApplyInnerSelf Y/‖Y‖^2|≤‖T‖ at h
    rw [hY,one_pow,div_one] at h
    exact (le_abs_self _).trans h
  have hup := whPure_opNorm_bound n x hx
  constructor
  · refine ⟨pureInput x,?_,?_,le_antisymm hlo hup⟩
    · exact Matrix.posSemidef_vecMulVec_self_star x
    · rw [pureInput_trace,hx]
      norm_num
  · rintro r ⟨ρ,hρ,ht,rfl⟩
    exact whMixed_opNorm_bound n ρ hρ ht

noncomputable def whOperatorMax (n : ℕ) : ℝ := sSup (whOperatorValues n)

theorem whOperatorMax_eq (n : ℕ) :
    whOperatorMax n=tSq n/(2:ℝ)^n := by
  rw [← whRayleighMax_eq]
  exact (whOperator_greatest n).csSup_eq

end QutritWernerHolevo
