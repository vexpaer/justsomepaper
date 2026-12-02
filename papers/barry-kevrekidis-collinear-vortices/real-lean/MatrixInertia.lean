import BlockSpectrum
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem matrix_form_apply (A : Matrix n n ℝ) (v : n → ℝ) :
    A.toQuadraticForm' v=v ⬝ᵥ (A *ᵥ v) := by
  simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply']

/-- The inverse is given explicitly: the matrix is not assumed to be
orthogonal, so this also handles positive square-root congruence. -/
def inverseMatrixLinearEquiv (P Q : Matrix n n ℝ) (hpq : P*Q=1) (hqp : Q*P=1) :
    (n → ℝ) ≃ₗ[ℝ] (n → ℝ) where
  toFun := fun v => P *ᵥ v
  invFun := fun v => Q *ᵥ v
  left_inv := by
    intro v
    change Q *ᵥ (P *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,hqp,Matrix.one_mulVec]
  right_inv := by
    intro v
    change P *ᵥ (Q *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,hpq,Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add P
  map_smul' := by intro r v; exact Matrix.mulVec_smul P r v

theorem matrix_congruence_equivalent (A P Q : Matrix n n ℝ)
    (hpq : P*Q=1) (hqp : Q*P=1) :
    QuadraticMap.Equivalent (Pᵀ*A*P).toQuadraticForm' A.toQuadraticForm' := by
  refine ⟨{toLinearEquiv := inverseMatrixLinearEquiv P Q hpq hqp, map_app' := ?_}⟩
  intro v
  rw [matrix_form_apply,matrix_form_apply]
  change (P *ᵥ v) ⬝ᵥ (A *ᵥ (P *ᵥ v)) = v ⬝ᵥ ((Pᵀ*A*P) *ᵥ v)
  calc
    _ = (A *ᵥ (P *ᵥ v)) ⬝ᵥ (P *ᵥ v) := dotProduct_comm _ _
    _ = v ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ (P *ᵥ v))) :=
      (Matrix.dotProduct_transpose_mulVec P v (A *ᵥ (P *ᵥ v))).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem matrix_congruence_signature (A P Q : Matrix n n ℝ)
    (hpq : P*Q=1) (hqp : Q*P=1) :
    QuadraticForm.sigPos (Pᵀ*A*P).toQuadraticForm' =
      QuadraticForm.sigPos A.toQuadraticForm' ∧
    QuadraticForm.sigNeg (Pᵀ*A*P).toQuadraticForm' =
      QuadraticForm.sigNeg A.toQuadraticForm' := by
  have h := matrix_congruence_equivalent A P Q hpq hqp
  exact ⟨h.sigPos_eq,h.sigNeg_eq⟩

theorem diagonal_form_weighted (w : n → ℝ) :
    (Matrix.diagonal w).toQuadraticForm'=QuadraticForm.weightedSumSquares ℝ w := by
  ext v
  rw [matrix_form_apply,QuadraticForm.weightedSumSquares_apply]
  simp only [Matrix.mulVec_diagonal,dotProduct,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact inertia of a real symmetric matrix, counted by its
characteristic-polynomial eigenvalues with algebraic multiplicity. -/
theorem hermitian_signature_counts (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    QuadraticForm.sigPos A.toQuadraticForm'={i | 0 < hA.eigenvalues i}.ncard ∧
    QuadraticForm.sigNeg A.toQuadraticForm'={i | hA.eigenvalues i < 0}.ncard := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hu : U*Uᵀ=1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U,Matrix.star_eq_conjTranspose] using h
  have hv : Uᵀ*U=1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U,Matrix.star_eq_conjTranspose] using h
  have hD : A=U*Matrix.diagonal hA.eigenvalues*Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U,conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.mul_assoc] using h
  have h := matrix_congruence_signature (Matrix.diagonal hA.eigenvalues) Uᵀ U hv hu
  rw [Matrix.transpose_transpose,← hD,diagonal_form_weighted,
    QuadraticForm.sigPos_weightedSumSquares,QuadraticForm.sigNeg_weightedSumSquares] at h
  exact h

/-- Sylvester inertia for the symmetric squared vortex block follows
from the explicit congruence D*R and its inverse T*D. -/
theorem vortex_squared_signature (H D R T : Matrix n n ℝ)
    (hDD : D*D=1) (hD : Dᵀ=D) (hR : Rᵀ=R)
    (hRT : R*T=1) (hTR : T*R=1) :
    QuadraticForm.sigPos (symmetricSquaredBlock H D R).toQuadraticForm' =
      QuadraticForm.sigPos (H-1).toQuadraticForm' ∧
    QuadraticForm.sigNeg (symmetricSquaredBlock H D R).toQuadraticForm' =
      QuadraticForm.sigNeg (H-1).toQuadraticForm' := by
  have hpq : (D*R)*(T*D)=1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc R T D,hRT,Matrix.one_mul,hDD]
  have hqp : (T*D)*(D*R)=1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc D D R,hDD,Matrix.one_mul,hTR]
  have he : (D*R)ᵀ*(H-1)*(D*R)=symmetricSquaredBlock H D R := by
    unfold symmetricSquaredBlock
    rw [Matrix.transpose_mul,hD,hR]
    simp only [Matrix.mul_assoc]
  have h := matrix_congruence_signature (H-1) (D*R) (T*D) hpq hqp
  rwa [he] at h

end
end
end BarryKevrekidis.Spectral
