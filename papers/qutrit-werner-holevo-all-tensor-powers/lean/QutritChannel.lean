import QutritTensor

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- The channel on arbitrary input matrices, before the normalization 2^n.
The coefficient is the product of the individual Werner--Holevo kernels. -/
noncomputable def whUnnormalized (n : ℕ) (X : Matrix (QWord n) (QWord n) ℂ) :
    Matrix (QWord n) (QWord n) ℂ :=
  fun a c => ∑ b : QWord n, ∑ d : QWord n,
    tensorGramKernel n (a,b) (c,d) * X b d

noncomputable def whChannel (n : ℕ) (X : Matrix (QWord n) (QWord n) ℂ) :
    Matrix (QWord n) (QWord n) ℂ :=
  ((2:ℂ)^n)⁻¹ • whUnnormalized n X

noncomputable def pureInput {ι : Type*} (x : ι → ℂ) : Matrix ι ι ℂ :=
  fun b d => x b * star (x d)

theorem whChannel_entries (n : ℕ) (X : Matrix (QWord n) (QWord n) ℂ) (a c : QWord n) :
    whChannel n X a c =
      ∑ b : QWord n, ∑ d : QWord n,
        (∏ i : Fin n, (oneCopyKernel (a i) (b i) (c i) (d i):ℂ)/2) * X b d := by
  simp only [whChannel,Matrix.smul_apply,smul_eq_mul,whUnnormalized,tensorGramKernel,
    Finset.mul_sum,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The n=1 definition agrees entrywise with (Tr X I - Xᵀ)/2. -/
theorem whChannel_one (X : Matrix (QWord 1) (QWord 1) ℂ) :
    whChannel 1 X = (1/2:ℂ) •
      (Matrix.trace X • (1 : Matrix (QWord 1) (QWord 1) ℂ) - Xᵀ) := by
  classical
  ext a c
  simp only [whChannel,whUnnormalized,tensorGram_one,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,Matrix.transpose_apply,pow_one,Matrix.one_apply,qSwap,Prod.mk.injEq,
    sub_mul,Finset.sum_sub_distrib]
  have h₁ : (∑ b : QWord 1, ∑ d : QWord 1,
      (if a=c ∧ b=d then (1:ℂ) else 0)*X b d) =
      if a=c then Matrix.trace X else 0 := by
    by_cases h : a=c
    · simp [h,ite_mul,Matrix.trace,Matrix.diag,eq_comm]
    · simp [h]
  have h₂ : (∑ b : QWord 1, ∑ d : QWord 1,
      (if c=b ∧ d=a then (1:ℂ) else 0)*X b d) = X c a := by
    calc
      _ = ∑ b : QWord 1, if c=b then X b a else 0 := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : c=b
        · simp only [h,true_and,if_true,ite_mul,one_mul,zero_mul]
          rw [Finset.sum_ite_eq]
          simp
        · simp [h]
      _ = _ := by rw [Finset.sum_ite_eq]; simp
  rw [h₁,h₂]
  by_cases h : a=c <;> simp [h] <;> ring

/-- The unnormalized channel quadratic form is exactly the product
tester of the unnormalized Choi matrix, including input conjugation. -/
theorem whUnnormalized_expectation (n : ℕ) (x y : QWord n → ℂ) :
    star y ⬝ᵥ (whUnnormalized n (pureInput x) *ᵥ y) =
      star (qProduct n y (star x)) ⬝ᵥ
        (tensorGramKernel n *ᵥ qProduct n y (star x)) := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,whUnnormalized,pureInput,
    qProduct,Fintype.sum_prod_type,star_mul,star_star,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

noncomputable def whOutputExpectation (n : ℕ) (x y : QWord n → ℂ) : ℝ :=
  (star y ⬝ᵥ (whChannel n (pureInput x) *ᵥ y)).re

theorem whOutputExpectation_eq (n : ℕ) (x y : QWord n → ℂ) :
    whOutputExpectation n x y =
      (star (qProduct n y (star x)) ⬝ᵥ
        (tensorGramKernel n *ᵥ qProduct n y (star x))).re / (2:ℝ)^n := by
  have h : star y ⬝ᵥ (whChannel n (pureInput x) *ᵥ y) =
      ((2:ℂ)^n)⁻¹ * (star y ⬝ᵥ (whUnnormalized n (pureInput x) *ᵥ y)) := by
    unfold whChannel
    simp only [dotProduct,Matrix.mulVec,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    ring
  unfold whOutputExpectation
  rw [h,whUnnormalized_expectation]
  have hscale : ((2:ℂ)^n)⁻¹ = (((2:ℝ)^n)⁻¹:ℂ) := by push_cast; norm_num
  let q : ℝ := ((2:ℝ)^n)⁻¹
  let v := star (qProduct n y (star x)) ⬝ᵥ
    (tensorGramKernel n *ᵥ qProduct n y (star x))
  change (((2:ℂ)^n)⁻¹*v).re=v.re/(2:ℝ)^n
  have hq : ((2:ℂ)^n)⁻¹ = (q:ℂ) := hscale
  rw [hq]
  change ((q:ℂ)*v).re=v.re/(2:ℝ)^n
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  dsimp [q]
  ring

theorem whOutputExpectation_nonneg (n : ℕ) (x y : QWord n → ℂ) :
    0 ≤ whOutputExpectation n x y := by
  rw [whOutputExpectation_eq,tensor_gram_expectation,vecSq_dot]
  exact div_nonneg (vecSq_nonneg _) (by positivity)

/-- This set is the actual output Rayleigh expectation over pure input
and unit output vectors, allowing all within-party correlations. -/
noncomputable def whRayleighValues (n : ℕ) : Set ℝ :=
  {r | ∃ x y : QWord n → ℂ, vecSq x=1 ∧ vecSq y=1 ∧
    r=whOutputExpectation n x y}

theorem whRayleighValues_eq (n : ℕ) :
    whRayleighValues n = (fun r : ℝ => r/(2:ℝ)^n) '' gramValues n := by
  ext r
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    refine ⟨_,⟨y,star x,hy,by rwa [vecSq_star],rfl⟩,?_⟩
    exact (whOutputExpectation_eq n x y).symm
  · rintro ⟨s,⟨x,y,hx,hy,rfl⟩,rfl⟩
    refine ⟨star y,x,by rwa [vecSq_star],hx,?_⟩
    rw [whOutputExpectation_eq,star_star]

theorem whRayleigh_greatest (n : ℕ) :
    IsGreatest (whRayleighValues n) (tSq n/(2:ℝ)^n) := by
  have hg := (gramValues_compact n).isGreatest_sSup (gramValues_nonempty n)
  rw [← tSq_eq_gram] at hg
  rw [whRayleighValues_eq]
  refine ⟨⟨tSq n,hg.1,rfl⟩,?_⟩
  rintro r ⟨s,hs,rfl⟩
  exact div_le_div_of_nonneg_right (hg.2 hs) (by positivity)

noncomputable def whRayleighMax (n : ℕ) : ℝ := sSup (whRayleighValues n)

theorem whRayleighMax_eq (n : ℕ) :
    whRayleighMax n = tSq n/(2:ℝ)^n := by
  exact (whRayleigh_greatest n).csSup_eq

theorem whRayleighMax_one : whRayleighMax 1=1/2 := by
  rw [whRayleighMax_eq,tSq_one]
  norm_num

end QutritWernerHolevo
