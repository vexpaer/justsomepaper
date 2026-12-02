import Spectral
import Mathlib.LinearAlgebra.QuadraticForm.Signature

namespace BarryKevrekidis.Spectral
open BigOperators Matrix Polynomial
noncomputable section
set_option maxHeartbeats 4000000

/-- The off-diagonal block linearization used for the vortex dynamics. -/
def blockLinearization {n : Type*} [Fintype n]
    (B C : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 B C 0

theorem blockLinearization_det_eval {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℝ) (t : ℝ) (ht : t ≠ 0) :
    (blockLinearization B C).charpoly.eval t = (C*B).charpoly.eval (t^2) := by
  classical
  let D : Matrix n n ℝ := t • (1 : Matrix n n ℝ)
  let E : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 0 C D
  let M : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks D (-B) (-C) D
  have hscalar (z : ℝ) : Matrix.scalar n z = z • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply,Matrix.one_apply,h]
  have hM : Matrix.scalar (n ⊕ n) t-blockLinearization B C=M := by
    ext i j
    cases i <;> cases j <;>
      simp [M,D,blockLinearization,Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal]
  have hD : D.det=t^Fintype.card n := by
    unfold D
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
  have hE : E.det=D.det := by
    unfold E
    rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  have hprod : E*M=Matrix.fromBlocks D (-B) 0 ((t^2) • (1 : Matrix n n ℝ)-C*B) := by
    unfold E M
    rw [Matrix.fromBlocks_multiply]
    have hcomm : C*D=D*C := by
      unfold D
      simp [Matrix.mul_smul,Matrix.smul_mul]
    have hsq : D*D=(t^2) • (1 : Matrix n n ℝ) := by
      unfold D
      simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_two]
    simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,Matrix.mul_neg,
      hcomm,add_neg_cancel,hsq,neg_add_eq_sub]
    congr 1 <;> abel
  have h := congrArg Matrix.det hprod
  rw [Matrix.det_mul,hE,Matrix.det_fromBlocks_zero₂₁] at h
  have hne : D.det ≠ 0 := by rw [hD]; exact pow_ne_zero _ ht
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,hM,hscalar]
  exact mul_left_cancel₀ hne h

/-- An exact polynomial identity, including zero and all algebraic
multiplicities, for a general real off-diagonal block linearization. -/
theorem blockLinearization_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℝ) :
    (blockLinearization B C).charpoly = ((C*B).charpoly).comp (X^2) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℝ)).mono
  intro t ht
  change (blockLinearization B C).charpoly.eval t =
      (((C*B).charpoly).comp (X^2)).eval t
  rw [Polynomial.eval_comp]
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  exact blockLinearization_det_eval B C t (ne_of_gt (Set.mem_Ioi.mp ht))

/-- If the squared block is intertwined by an invertible matrix with a
symmetric matrix, its characteristic polynomial factors into real
quadratic factors. This eliminates complex quartets and retains the
zero eigenvalue's full algebraic multiplicity. -/
theorem blockLinearization_factor {n : Type*} [Fintype n] [DecidableEq n]
    (B C S P Q : Matrix n n ℝ) (hS : S.IsHermitian)
    (hPQ : P*Q=1) (hQP : Q*P=1) (hSim : C*B=P*S*Q) :
    (blockLinearization B C).charpoly =
      ∏ i, (X^2-Polynomial.C (hS.eigenvalues i)) := by
  rw [blockLinearization_charpoly,hSim,Matrix.charpoly_mul_comm (P*S) Q]
  rw [← Matrix.mul_assoc,hQP,Matrix.one_mul,hS.charpoly_eq]
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  simp

/-- The point-vortex block convention: H is the actual Hessian, D is
the alternating diagonal charge matrix. -/
def vortexBlockB {n : Type*} [Fintype n] [DecidableEq n] (H D : Matrix n n ℝ) :
    Matrix n n ℝ := D*(H-1)
def vortexBlockC {n : Type*} [Fintype n] [DecidableEq n] (H D : Matrix n n ℝ) :
    Matrix n n ℝ := D*(1+H)

/-- A square root R of I+H gives the symmetric squared block. Its
quadratic form is congruent to H-I under D*R. -/
def symmetricSquaredBlock {n : Type*} [Fintype n] [DecidableEq n]
    (H D R : Matrix n n ℝ) : Matrix n n ℝ :=
  R*D*(H-1)*D*R

theorem symmetricSquaredBlock_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (H D R : Matrix n n ℝ) (hH : Hᵀ=H) (hD : Dᵀ=D) (hR : Rᵀ=R) :
    (symmetricSquaredBlock H D R)ᵀ=symmetricSquaredBlock H D R := by
  unfold symmetricSquaredBlock
  simp only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,
    hH,hD,hR,Matrix.mul_assoc]

theorem squaredBlock_similarity {n : Type*} [Fintype n] [DecidableEq n]
    (H D R T : Matrix n n ℝ) (hDD : D*D=1)
    (hRT : R*T=1) (hTR : T*R=1) (hR : R*R=1+H) :
    vortexBlockC H D*vortexBlockB H D =
      (D*R)*symmetricSquaredBlock H D R*(T*D) := by
  unfold vortexBlockC vortexBlockB symmetricSquaredBlock
  -- Associate the two adjacent D and R inverses explicitly.
  calc
    _ = D*(R*R)*D*(H-1) := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = (D*R)*(R*D*(H-1)*D*R)*(T*D) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R T,hRT,Matrix.one_mul,hDD,Matrix.mul_one]

end
end BarryKevrekidis.Spectral
