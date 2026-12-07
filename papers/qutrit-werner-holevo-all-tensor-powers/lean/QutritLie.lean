import QutritCore
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped BigOperators Matrix Matrix.Norms.Operator
open NormedSpace
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

abbrev LieMatrix := Matrix (Fin 3) (Fin 3) ℂ
local noncomputable instance lieNormRing : NormedRing LieMatrix :=
  Matrix.linftyOpNormedRing
local noncomputable instance lieNormAlgebra : NormedAlgebra ℝ LieMatrix :=
  Matrix.linftyOpNormedAlgebra

abbrev LieCubic := LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] ℂ

/-- A real-continuous realization of a complex multilinear map,
using finite dimensionality of the actual matrix spaces. -/
noncomputable def lieInner (T : LieMatrix →ₗ[ℂ] ℂ) : LieMatrix →L[ℝ] ℂ :=
  (T.restrictScalars ℝ).toContinuousLinearMap

noncomputable def lieMiddle (T : LieMatrix →ₗ[ℂ] LieMatrix →ₗ[ℂ] ℂ) :
    LieMatrix →L[ℝ] (LieMatrix →L[ℝ] ℂ) :=
  (show LieMatrix →ₗ[ℝ] (LieMatrix →L[ℝ] ℂ) from {
    toFun A := lieInner (T A)
    map_add' A B := by
      ext C
      change T (A+B) C=T A C+T B C
      simp
    map_smul' r A := by
      ext C
      change T (r • A) C=r • T A C
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ), map_smul,LinearMap.smul_apply]
      rfl }).toContinuousLinearMap

noncomputable def lieReal (T : LieCubic) : LieMatrix →L[ℝ] (LieMatrix →L[ℝ] (LieMatrix →L[ℝ] ℂ)) :=
  (show LieMatrix →ₗ[ℝ] (LieMatrix →L[ℝ] (LieMatrix →L[ℝ] ℂ)) from {
    toFun A := lieMiddle (T A)
    map_add' A B := by
      ext C D
      change T (A+B) C D=T A C D+T B C D
      simp
    map_smul' r A := by
      ext C D
      change T (r • A) C D=r • T A C D
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
      rfl }).toContinuousLinearMap

theorem lieReal_apply (T : LieCubic) (A B C : LieMatrix) :
    lieReal T A B C=T A B C := rfl

/-- For skew-Hermitian X, exp(t X) is an actual unitary for every real t.
The calculation avoids the determinant-of-exponential theorem, by
working with U(3), whose conjugation action equals that of SU(3). -/
theorem lie_exp_unitary (X : LieMatrix) (hX : Xᴴ=-X) (t : ℝ) :
    exp (t • X) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change exp (t • X)*(exp (t • X))ᴴ=1
  have hstar : (t • X)ᴴ=-(t • X) := by
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.conjTranspose_smul,starRingEnd_apply,
      Complex.star_def,Complex.conj_ofReal,hX,smul_neg]
    rfl
  rw [← Matrix.exp_conjTranspose,hstar,← Matrix.exp_add_of_commute]
  · simp
  · exact (Commute.refl _).neg_right

theorem lie_exp_deriv (X : LieMatrix) :
    HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa using (hasDerivAt_exp_smul_const X (0:ℝ))

noncomputable def lieCurve (X A : LieMatrix) (t : ℝ) : LieMatrix :=
  exp (t • X)*A*exp (t • (-X))

theorem lieCurve_zero (X A : LieMatrix) : lieCurve X A 0=A := by
  simp [lieCurve]

theorem lieCurve_deriv (X A : LieMatrix) :
    HasDerivAt (lieCurve X A) (X*A-A*X) 0 := by
  have h1 := (lie_exp_deriv X).mul_const A
  have h2 := lie_exp_deriv (-X)
  have h := h1.mul h2
  simpa only [lieCurve,Pi.mul_apply,zero_smul,exp_zero,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,sub_eq_add_neg] using h

theorem lieCurve_conjugation (X A : LieMatrix) (hX : Xᴴ=-X) (t : ℝ) :
    lieCurve X A t = exp (t • X)*A*(exp (t • X))ᴴ := by
  unfold lieCurve
  rw [← Matrix.exp_conjTranspose]
  have hstar : (t • X)ᴴ=t • (-X) := by
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.conjTranspose_smul,starRingEnd_apply,
      Complex.star_def,Complex.conj_ofReal,hX]
    rfl
  rw [hstar]

/-- The actual cubic along a matrix exponential conjugation curve has
the sum-of-commutators derivative; no infinitesimal equation is assumed. -/
theorem lie_cubic_deriv (T : LieCubic) (X A B C : LieMatrix) :
    HasDerivAt (fun t : ℝ => T (lieCurve X A t) (lieCurve X B t) (lieCurve X C t))
      (T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)) 0 := by
  let L := lieReal T
  have hL : HasDerivAt (fun _ : ℝ => L) 0 0 := hasDerivAt_const _ _
  have hA := hL.clm_apply (lieCurve_deriv X A)
  have hB := hA.clm_apply (lieCurve_deriv X B)
  have hC := hB.clm_apply (lieCurve_deriv X C)
  simpa [L,lieReal_apply,lieCurve_zero,add_assoc,add_comm,add_left_comm] using hC

def UnitConjInvariant (T : LieCubic) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin 3) ℂ, ∀ A B C : LieMatrix,
    T ((U:LieMatrix)*A*(U:LieMatrix)ᴴ) ((U:LieMatrix)*B*(U:LieMatrix)ᴴ)
      ((U:LieMatrix)*C*(U:LieMatrix)ᴴ)=T A B C

theorem unitConj_skew_derivative (T : LieCubic) (hT : UnitConjInvariant T)
    (X A B C : LieMatrix) (hX : Xᴴ=-X) :
    T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)=0 := by
  have he : (fun t : ℝ => T (lieCurve X A t) (lieCurve X B t) (lieCurve X C t))=
      fun _ => T A B C := by
    funext t
    simp only [lieCurve_conjugation X _ hX t]
    exact hT ⟨exp (t • X),lie_exp_unitary X hX t⟩ A B C
  have h := lie_cubic_deriv T X A B C
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

/-- Every complex matrix is a complex linear combination of two
skew-Hermitian matrices. Extend the actual unitary invariance derivative
from skew-Hermitian generators to the whole complex matrix algebra. -/
theorem unitConj_infinitesimal (T : LieCubic) (hT : UnitConjInvariant T)
    (X A B C : LieMatrix) :
    T (X*A-A*X) B C+T A (X*B-B*X) C+T A B (X*C-C*X)=0 := by
  let P : LieMatrix := (1/2:ℂ) • (X-Xᴴ)
  let Q : LieMatrix := (Complex.I/2) • (X+Xᴴ)
  have hP : Pᴴ=-P := by
    unfold P
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
    have h : star (1/2:ℂ)=(1/2:ℂ) := by simp
    rw [h,← smul_neg,neg_sub]
  have hQ : Qᴴ=-Q := by
    unfold Q
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose]
    have h : star (Complex.I/2)=-Complex.I/2 := by simp [Complex.star_def]
    rw [h,add_comm Xᴴ X,neg_div,neg_smul]
  have hX : X=P+(-Complex.I) • Q := by
    unfold P Q
    rw [smul_smul]
    have h : -Complex.I*(Complex.I/2)=1/2 := by
      linear_combination (-1/2:ℂ)*Complex.I_mul_I
    rw [h]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hp := unitConj_skew_derivative T hT P A B C hP
  have hq := unitConj_skew_derivative T hT Q A B C hQ
  rw [hX]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  have hd (P Q A : LieMatrix) (r : ℂ) :
      P*A+r • (Q*A)-(A*P+r • (A*Q))=(P*A-A*P)+r • (Q*A-A*Q) := by
    rw [smul_sub]
    abel
  rw [hd,hd,hd]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination hp+(-Complex.I)*hq

end QutritWernerHolevo
