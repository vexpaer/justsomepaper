import QutritCore
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative

open scoped BigOperators Matrix Polynomial
open Polynomial
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev LieMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev LieCubic := LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] ℂ

def UnitConjInvariant (T : LieCubic) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin 3) ℂ, ∀ A B C : LieMatrix,
    T ((U:LieMatrix)*A*(U:LieMatrix)ᴴ) ((U:LieMatrix)*B*(U:LieMatrix)ᴴ)
      ((U:LieMatrix)*C*(U:LieMatrix)ᴴ)=T A B C

/-- A polynomial vanishing on the real axis vanishes identically. -/
theorem complex_poly_zero_of_real (p : ℂ[X]) (h : ∀ t : ℝ, p.eval (t:ℂ)=0) :
    p=0 := by
  classical
  by_contra hp
  let f : ℝ → {z : ℂ // z ∈ p.roots.toFinset} := fun t =>
    ⟨(t:ℂ),Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h t))⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Complex.ofReal_injective (congrArg Subtype.val hab)
  letI : Finite ℝ := Finite.of_injective f hf
  exact not_finite ℝ

/-- Real-parameter polynomial numerator of a unitary Cayley curve.
Only generators with X^3=-X are needed, so no matrix inverse or
analytic matrix exponential theorem is involved. -/
noncomputable def cayleyNumerator (X : LieMatrix) (t : ℂ) : LieMatrix :=
  (1+t^2) • (1:LieMatrix) + (2*t) • X + (2*t^2) • (X*X)

theorem cayley_adjoint (X : LieMatrix) (hX : Xᴴ=-X) (t : ℝ) :
    (cayleyNumerator X t)ᴴ=cayleyNumerator X (-t:ℝ) := by
  unfold cayleyNumerator
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul,hX,star_add,star_mul,star_pow,star_one,star_ofNat,
    Complex.star_def,Complex.conj_ofReal,neg_mul_neg,Complex.ofReal_neg,neg_sq,
    mul_neg,neg_smul,smul_neg]
  simp only [neg_mul,smul_neg,neg_neg]
  rw [mul_comm (↑t:ℂ) 2,mul_comm ((↑t:ℂ)^2) 2]

theorem cayley_numerator_product (X : LieMatrix) (hX : X*X*X=-X) (t : ℂ) :
    cayleyNumerator X t*cayleyNumerator X (-t)=(1+t^2)^2 • (1:LieMatrix) := by
  have h4 : X*X*(X*X)=-(X*X) := by
    rw [← Matrix.mul_assoc,hX,neg_mul]
  unfold cayleyNumerator
  simp only [neg_sq,mul_neg,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  -- Normalize each matrix coordinate after reducing the degree-three and
  -- degree-four products.
  simp only [← Matrix.mul_assoc,hX,h4]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,Pi.neg_apply,smul_eq_mul]
  have hh : (X*(-X)) i j= -((X*X) i j) := by rw [Matrix.mul_neg]; rfl
  rw [hh]
  ring

noncomputable def cayleyUnit (X : LieMatrix) (hX : Xᴴ=-X)
    (h3 : X*X*X=-X) (t : ℝ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨((1+(t:ℂ)^2)⁻¹) • cayleyNumerator X t, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change _*(_ : LieMatrix)ᴴ=1
    have hd : (1+(t:ℂ)^2)≠0 := by
      exact_mod_cast (show (1:ℝ)+t^2≠0 by positivity)
    have hs : star ((1+(t:ℂ)^2)⁻¹)=(1+(t:ℂ)^2)⁻¹ := by simp
    rw [Matrix.conjTranspose_smul,hs,cayley_adjoint X hX t,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_neg,
      cayley_numerator_product X h3,smul_smul]
    have he : (1+(t:ℂ)^2)⁻¹*((1+(t:ℂ)^2)⁻¹)*(1+(t:ℂ)^2)^2=1 := by
      field_simp
    rw [he,one_smul]⟩

/-- Conjugation numerator written as five coefficients, with coefficient
one equal to twice the commutator. -/
def cayleyCoeff (X A : LieMatrix) : Fin 5 → LieMatrix :=
  ![A,2 • (X*A-A*X),
    (1+2 • (X*X))*A+A*(1+2 • (X*X))-4 • (X*A*X),
    2 • (X*A*(1+2 • (X*X))-(1+2 • (X*X))*A*X),
    (1+2 • (X*X))*A*(1+2 • (X*X))]

theorem cayley_conjugation_polynomial (X A : LieMatrix) (t : ℂ) :
    cayleyNumerator X t*A*cayleyNumerator X (-t)=
      ∑ i : Fin 5, t^i.val • cayleyCoeff X A i := by
  unfold cayleyNumerator cayleyCoeff
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,neg_sq,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.neg_apply,Matrix.zero_apply]
  norm_num
  ring

noncomputable def cayleyCubicPoly (T : LieCubic) (X A B C : LieMatrix) : ℂ[X] :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    Polynomial.C (T (cayleyCoeff X A i) (cayleyCoeff X B j) (cayleyCoeff X C k)) *
      Polynomial.X^(i.val+j.val+k.val)

theorem cayleyCubicPoly_eval (T : LieCubic) (X A B C : LieMatrix) (t : ℂ) :
    (cayleyCubicPoly T X A B C).eval t =
    T (cayleyNumerator X t*A*cayleyNumerator X (-t))
      (cayleyNumerator X t*B*cayleyNumerator X (-t))
      (cayleyNumerator X t*C*cayleyNumerator X (-t)) := by
  unfold cayleyCubicPoly
  change (Polynomial.evalRingHom t) (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    Polynomial.C (T (cayleyCoeff X A i) (cayleyCoeff X B j) (cayleyCoeff X C k)) *
      Polynomial.X^(i.val+j.val+k.val))=_
  simp only [map_sum,Polynomial.coe_evalRingHom]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    cayley_conjugation_polynomial,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  calc
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      t^i.val*(t^j.val*(t^k.val*T (cayleyCoeff X A i)
        (cayleyCoeff X B j) (cayleyCoeff X C k))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add,pow_add]
      ring
    _ = ∑ k : Fin 5, ∑ j : Fin 5, ∑ i : Fin 5,
      t^i.val*(t^j.val*(t^k.val*T (cayleyCoeff X A i)
        (cayleyCoeff X B j) (cayleyCoeff X C k))) := by
      let F := fun i j k : Fin 5 => t^i.val*(t^j.val*(t^k.val*T
        (cayleyCoeff X A i) (cayleyCoeff X B j) (cayleyCoeff X C k)))
      change (∑ i,∑ j,∑ k,F i j k) = ∑ k,∑ j,∑ i,F i j k
      calc
        _ = ∑ j : Fin 5,∑ i : Fin 5,∑ k : Fin 5,F i j k := Finset.sum_comm
        _ = ∑ j : Fin 5,∑ k : Fin 5,∑ i : Fin 5,F i j k := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring


theorem cayleyCubicPoly_coeff_one (T : LieCubic) (X A B C : LieMatrix) :
    (cayleyCubicPoly T X A B C).coeff 1 =
      2*(T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)) := by
  unfold cayleyCubicPoly
  change (Polynomial.lcoeff ℂ 1) (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
    Polynomial.C (T (cayleyCoeff X A i) (cayleyCoeff X B j) (cayleyCoeff X C k)) *
      Polynomial.X^(i.val+j.val+k.val))=_
  simp only [map_sum]
  simp only [Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow]
  -- Keep coefficient extraction separate from the normalization of the
  -- finite sum; avoid expanding the polynomial products first.
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_zero,cayleyCoeff,Matrix.cons_val_zero,
    Matrix.cons_val_succ,map_smul,LinearMap.smul_apply,smul_eq_mul]
  simp only [← two_smul ℂ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  ring


/-- Actual unitary invariance implies the infinitesimal equation on
every elementary skew generator. -/
theorem unitConj_skew_cayley (T : LieCubic) (hT : UnitConjInvariant T)
    (X A B C : LieMatrix) (hX : Xᴴ=-X) (h3 : X*X*X=-X) :
    T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)=0 := by
  let p := cayleyCubicPoly T X A B C
  let q : ℂ[X] := Polynomial.C (T A B C)*(1+Polynomial.X^2)^6
  have hpq : p=q := by
    apply sub_eq_zero.mp
    apply complex_poly_zero_of_real
    intro t
    let d : ℂ := 1+(t:ℂ)^2
    have hd : d≠0 := by
      dsimp [d]
      exact_mod_cast (show (1:ℝ)+t^2≠0 by positivity)
    have hs : star d⁻¹=d⁻¹ := by simp [d]
    have h := hT (cayleyUnit X hX h3 t) A B C
    change T ((d⁻¹ • cayleyNumerator X t)*A*(d⁻¹ • cayleyNumerator X t)ᴴ)
      ((d⁻¹ • cayleyNumerator X t)*B*(d⁻¹ • cayleyNumerator X t)ᴴ)
      ((d⁻¹ • cayleyNumerator X t)*C*(d⁻¹ • cayleyNumerator X t)ᴴ)=T A B C at h
    simp only [Matrix.conjTranspose_smul,hs,cayley_adjoint X hX t,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Complex.ofReal_neg] at h
    change (p-q).eval (t:ℂ)=0
    rw [Polynomial.eval_sub]
    dsimp [p,q]
    rw [cayleyCubicPoly_eval]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
    change _-T A B C*d^6=0
    field_simp [hd] at h
    linear_combination h
  have hc := congrArg (fun p : ℂ[X] => p.coeff 1) hpq
  change (cayleyCubicPoly T X A B C).coeff 1=q.coeff 1 at hc
  rw [cayleyCubicPoly_coeff_one] at hc
  have hq : q.coeff 1=0 := by
    dsimp [q]
    rw [Polynomial.coeff_C_mul]
    have hh : ((1+Polynomial.X^2)^6 : ℂ[X]).coeff 1=0 := by
      have he : ((1+Polynomial.X^2)^6 : ℂ[X]) =
          Polynomial.C 1 + Polynomial.C 6 * Polynomial.X^2 +
          Polynomial.C 15 * Polynomial.X^4 + Polynomial.C 20 * Polynomial.X^6 +
          Polynomial.C 15 * Polynomial.X^8 + Polynomial.C 6 * Polynomial.X^10 +
          Polynomial.C 1 * Polynomial.X^12 := by
        simp only [map_one, map_ofNat]
        ring
      rw [he]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
      norm_num
    rw [hh,mul_zero]
  rw [hq] at hc
  linear_combination hc/2

noncomputable def skewReal (i j : Fin 3) : LieMatrix :=
  Matrix.single i j (1:ℂ)-Matrix.single j i 1

noncomputable def skewImag (i j : Fin 3) : LieMatrix :=
  Complex.I • (Matrix.single i j (1:ℂ)+Matrix.single j i 1)

noncomputable def skewDiag (i : Fin 3) : LieMatrix := Matrix.single i i Complex.I

theorem skewReal_properties (i j : Fin 3) (h : i≠j) :
    (skewReal i j)ᴴ= -skewReal i j ∧
      skewReal i j*skewReal i j*skewReal i j= -skewReal i j := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [skewReal,Matrix.single_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_three,Matrix.sub_apply,Matrix.neg_apply]

theorem skewImag_properties (i j : Fin 3) (h : i≠j) :
    (skewImag i j)ᴴ= -skewImag i j ∧
      skewImag i j*skewImag i j*skewImag i j= -skewImag i j := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [skewImag,Matrix.single_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,
      Complex.star_def,Complex.I_mul_I]

theorem skewDiag_properties (i : Fin 3) :
    (skewDiag i)ᴴ= -skewDiag i ∧ skewDiag i*skewDiag i*skewDiag i= -skewDiag i := by
  fin_cases i <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [skewDiag,Matrix.single_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_three,Matrix.neg_apply,Complex.star_def,Complex.I_mul_I]

def lieDifferential (T : LieCubic) (A B C : LieMatrix) : LieMatrix →ₗ[ℂ] ℂ where
  toFun X := T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)
  map_add' X Y := by
    simp only [Matrix.add_mul,Matrix.mul_add,add_sub_add_comm,map_add,LinearMap.add_apply]
    ring
  map_smul' r X := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem unitConj_infinitesimal (T : LieCubic) (hT : UnitConjInvariant T)
    (X A B C : LieMatrix) :
    T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)=0 := by
  let D := lieDifferential T A B C
  have hs (i j : Fin 3) (h : i≠j) : D (skewReal i j)=0 :=
    unitConj_skew_cayley T hT _ A B C (skewReal_properties i j h).1 (skewReal_properties i j h).2
  have ht (i j : Fin 3) (h : i≠j) : D (skewImag i j)=0 :=
    unitConj_skew_cayley T hT _ A B C (skewImag_properties i j h).1 (skewImag_properties i j h).2
  have hu (i : Fin 3) : D (skewDiag i)=0 :=
    unitConj_skew_cayley T hT _ A B C (skewDiag_properties i).1 (skewDiag_properties i).2
  have hb (i j : Fin 3) : D (Matrix.single i j (1:ℂ))=0 := by
    by_cases h : i=j
    · subst j
      have he : Matrix.single i i (1:ℂ)=(-Complex.I) • skewDiag i := by
        unfold skewDiag
        rw [Matrix.smul_single,smul_eq_mul,neg_mul,Complex.I_mul_I,neg_neg]
      rw [he,map_smul,hu,smul_zero]
    · have he : Matrix.single i j (1:ℂ)=(1/2:ℂ) •
          (skewReal i j+(-Complex.I) • skewImag i j) := by
        unfold skewReal skewImag
        rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
        ext a b
        simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
        ring
      rw [he,map_smul,map_add,map_smul,hs i j h,ht i j h,smul_zero,add_zero,smul_zero]
  change D X=0
  rw [Matrix.matrix_eq_sum_single X,map_sum]
  simp_rw [map_sum]
  have he (i j : Fin 3) : Matrix.single i j (X i j)=
      X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  simp_rw [he,map_smul,hb,smul_zero,Finset.sum_const_zero]

end QutritWernerHolevo
