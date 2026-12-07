import QutritTensor
import QutritMonogamy

open scoped BigOperators Matrix InnerProductSpace
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

section LinearStationarity
variable {ι : Type*} [Fintype ι]

/-- Equality case for the finite complex linear functional in the
actual Euclidean norm used by the determinant tensor. -/
theorem linear_functional_stationary (w z : ι → ℂ) (hz : vecSq z=1)
    (he : ‖star w ⬝ᵥ z‖^2=vecSq w) :
    w=fun i => star (star w ⬝ᵥ z)*z i := by
  by_cases hw : w=0
  · subst w
    simp [dotProduct]
    rfl
  let W : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  let Z : EuclideanSpace ℂ ι := WithLp.toLp 2 z
  have hW : W≠0 := by
    intro h
    apply hw
    exact congrArg (WithLp.ofLp : EuclideanSpace ℂ ι → (ι → ℂ)) h
  have hZn : ‖Z‖=1 := by
    have h := vecSq_l2 z
    change vecSq z=‖Z‖^2 at h
    rw [hz] at h
    nlinarith [norm_nonneg Z]
  have hZ : Z≠0 := by intro h; simp [h] at hZn
  have hinner : inner ℂ W Z=star w ⬝ᵥ z := inner_ofLp_dot W Z
  have hWsq : vecSq w=‖W‖^2 := vecSq_l2 w
  have hn : ‖inner ℂ Z W‖=‖Z‖*‖W‖ := by
    rw [norm_inner_symm (𝕜:=ℂ) Z W,hinner,hZn,one_mul]
    nlinarith [norm_nonneg W,norm_nonneg (star w ⬝ᵥ z)]
  obtain ⟨r,hr,hrW⟩ := (norm_inner_eq_norm_iff (𝕜:=ℂ) hZ hW).1 hn
  have hval : inner ℂ W Z=star r := by
    rw [hrW,inner_smul_left,inner_self_eq_norm_sq_to_K,hZn]
    simp
  have hcoeff : r=star (star w ⬝ᵥ z) := by
    rw [← hinner,hval,star_star]
  funext i
  have h := congrArg (fun v : EuclideanSpace ℂ ι => WithLp.ofLp v i) hrW
  change w i=r*z i at h
  rwa [hcoeff] at h

end LinearStationarity

noncomputable def thirdCoeff (n : ℕ) (x y : QWord n → ℂ) : QWord n → ℂ :=
  fun c => star (∑ a : QWord n, ∑ b : QWord n,
    (eTensor a b c:ℂ)*x a*y b)

theorem determinantTri_third_dot (n : ℕ) (x y z : QWord n → ℂ) :
    determinantTri n x y z=star (thirdCoeff n x y) ⬝ᵥ z := by
  unfold determinantTri thirdCoeff dotProduct
  simp only [Pi.star_apply,star_star,Finset.sum_mul]
  calc
    _ = ∑ a : QWord n, ∑ c : QWord n, ∑ b : QWord n,
        (eTensor a b c:ℂ)*x a*y b*z c := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem norming_third_stationary (n : ℕ) (x y z : QWord n → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri n x y z‖^2=tSq n) (w : QWord n → ℂ) :
    determinantTri n x y w =
      determinantTri n x y z*(star z ⬝ᵥ w) := by
  let f := thirdCoeff n x y
  have hF := linear_functional_max f
  have hL : ‖star f ⬝ᵥ z‖^2≤vecSq f := hF.2 ⟨z,hz,rfl⟩
  have hU : vecSq f≤tSq n := by
    obtain ⟨v,hv,he⟩ := hF.1
    apply (tSq_greatest n).2
    refine ⟨x,y,v,hx,hy,hv,?_⟩
    rw [determinantTri_third_dot]
    exact he
  have hval : ‖star f ⬝ᵥ z‖^2=tSq n := by
    rw [← determinantTri_third_dot]
    exact hmax
  have he : ‖star f ⬝ᵥ z‖^2=vecSq f := le_antisymm hL (hU.trans_eq hval.symm)
  have hs := linear_functional_stationary f z hz he
  have hf : f=fun i => star (determinantTri n x y z)*z i := by
    rw [determinantTri_third_dot]
    exact hs
  rw [determinantTri_third_dot n x y w]
  change star f ⬝ᵥ w=_
  conv_lhs => rw [hf]
  simp only [dotProduct,Pi.star_apply,star_mul,star_star,Finset.mul_sum,mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem odd_repeat_third_first (m : ℕ) (x y : QWord (2*m+1) → ℂ) :
    determinantTri (2*m+1) x y x=0 := by
  have h := determinantTri_swap23 (2*m+1) x x y
  rw [determinantTri_odd_repeat] at h
  simp at h
  exact h

theorem odd_repeat_third_second (m : ℕ) (x y : QWord (2*m+1) → ℂ) :
    determinantTri (2*m+1) x y y=0 := by
  have h := determinantTri_swap23 (2*m+1) x y y
  have h' : determinantTri (2*m+1) x y y= -determinantTri (2*m+1) x y y := by
    simpa [pow_succ,pow_mul] using h
  linear_combination h'/2

theorem odd_norming_third_orthogonal (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1)) :
    star z ⬝ᵥ x=0 ∧ star z ⬝ᵥ y=0 := by
  have hn : determinantTri (2*m+1) x y z≠0 := by
    intro h
    rw [h,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at hmax
    linarith [tSq_positive (2*m+1)]
  have hx' := norming_third_stationary (2*m+1) x y z hx hy hz hmax x
  have hy' := norming_third_stationary (2*m+1) x y z hx hy hz hmax y
  rw [odd_repeat_third_first] at hx'
  rw [odd_repeat_third_second] at hy'
  exact ⟨(mul_eq_zero.mp hx'.symm).resolve_left hn,
    (mul_eq_zero.mp hy'.symm).resolve_left hn⟩

theorem conjugate_dot_flip {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    star (star x ⬝ᵥ y)=star y ⬝ᵥ x := by
  simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]

/-- Every odd-copy norming triple is already orthonormal; Gram--Schmidt
is unnecessary for a positive extremal alternating form. -/
theorem odd_norming_orthogonal (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1)) :
    star x ⬝ᵥ y=0 ∧ star x ⬝ᵥ z=0 ∧ star y ⬝ᵥ z=0 := by
  have ⟨hzx,hzy⟩ := odd_norming_third_orthogonal m x y z hx hy hz hmax
  have hswap : determinantTri (2*m+1) x z y= -determinantTri (2*m+1) x y z := by
    simpa [pow_succ,pow_mul] using determinantTri_swap23 (2*m+1) x y z
  have hmax' : ‖determinantTri (2*m+1) x z y‖^2=tSq (2*m+1) := by
    rwa [hswap,norm_neg]
  have ⟨hyx,_⟩ := odd_norming_third_orthogonal m x z y hx hz hy hmax'
  have flip (a b : QWord (2*m+1) → ℂ) (h : star a ⬝ᵥ b=0) :
      star b ⬝ᵥ a=0 := by rw [← conjugate_dot_flip,h,star_zero]
  exact ⟨flip y x hyx,flip z x hzx,flip z y hzy⟩

theorem vecSq_dot_complex {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    star x ⬝ᵥ x=(vecSq x:ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ)
    (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
  have h' : inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 x) =
      Complex.ofReal (‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖^2) := by
    rw [Complex.ofReal_pow]
    exact h
  rw [← vecSq_l2 x] at h'
  simpa only [inner_ofLp_dot] using h'

def normingRows (m : ℕ) (x y z : QWord (2*m+1) → ℂ) :
    Matrix (Fin 3) (QWord (2*m+1)) ℂ :=
  fun i w => (![x,y,z] : Fin 3 → QWord (2*m+1) → ℂ) i w

/-- The reference state associated with the actual extremal alternating
triple has maximally mixed reference marginal. -/
theorem odd_norming_reference_marginal (m : ℕ) (x y z : QWord (2*m+1) → ℂ)
    (hx : vecSq x=1) (hy : vecSq y=1) (hz : vecSq z=1)
    (hmax : ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1)) :
    let U := normingRows m x y z
    let Ψ := (((Real.sqrt 3)⁻¹:ℝ):ℂ) • U
    Ψ*Ψᴴ=(1/3:ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  dsimp only
  have ⟨hxy,hxz,hyz⟩ := odd_norming_orthogonal m x y z hx hy hz hmax
  have hyx : star y ⬝ᵥ x=0 := by rw [← conjugate_dot_flip,hxy,star_zero]
  have hzx : star z ⬝ᵥ x=0 := by rw [← conjugate_dot_flip,hxz,star_zero]
  have hzy : star z ⬝ᵥ y=0 := by rw [← conjugate_dot_flip,hyz,star_zero]
  let U := normingRows m x y z
  have hU : U*Uᴴ=(1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    have he : (U*Uᴴ) i j =
        star (fun w => U j w) ⬝ᵥ (fun w => U i w) := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,dotProduct,Pi.star_apply]
      apply Finset.sum_congr rfl
      intro w _
      ring
    rw [he]
    fin_cases i <;> fin_cases j <;>
      simp [U,normingRows,Matrix.one_apply,vecSq_dot_complex,hx,hy,hz,hxy,hxz,hyz,hyx,hzx,hzy]
  let r : ℝ := (Real.sqrt 3)⁻¹
  change ((r:ℂ) • U)*(((r:ℂ) • U)ᴴ)=_
  have hr : r^2=1/3 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hU]
  have hrr : (r:ℂ)*star (r:ℂ)=(1/3:ℂ) := by
    rw [Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,hr]
    norm_num
  rw [hrr]

/-- A uniform good-site variance for the actual norming triple,
rather than an abstract assumed sequence of states. -/
theorem odd_norming_good_site (e : ℝ) (he : 0<e) :
    ∃ N : ℕ, ∀ m : ℕ, N≤2*m+1 →
      ∀ x y z : QWord (2*m+1) → ℂ,
      vecSq x=1 → vecSq y=1 → vecSq z=1 →
      ‖determinantTri (2*m+1) x y z‖^2=tSq (2*m+1) →
      ∃ j : Fin (2*m+1),
        siteVariance ((((Real.sqrt 3)⁻¹:ℝ):ℂ) • normingRows m x y z) j≤1/4+9*e/8 := by
  obtain ⟨N,hN⟩ := pure_state_variance_good_site e he
  refine ⟨N,?_⟩
  intro m hm x y z hx hy hz ht
  exact hN (2*m+1) hm _ (odd_norming_reference_marginal m x y z hx hy hz ht)

end QutritWernerHolevo
