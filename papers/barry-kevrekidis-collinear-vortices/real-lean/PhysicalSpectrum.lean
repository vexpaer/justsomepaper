import MatrixInertia
import PhysicalCharge
import SpectralBridge
import GapTransfer
import Mathlib.Analysis.Matrix.PosDef

namespace BarryKevrekidis.Spectral
open BigOperators Matrix Polynomial
noncomputable section
set_option maxHeartbeats 4000000

section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Construct the invertible symmetric square root by spectral diagonalization.
No square-root or invertibility hypothesis is left as an assumption. -/
theorem real_positive_square_root (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (hpos : ∀ i, 0 < hA.eigenvalues i) :
    ∃ R T : Matrix n n ℝ, Rᵀ=R ∧ R*T=1 ∧ T*R=1 ∧ R*R=A := by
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
  let s : n → ℝ := fun i => Real.sqrt (hA.eigenvalues i)
  let t : n → ℝ := fun i => (s i)⁻¹
  have hs (i : n) : 0 < s i := Real.sqrt_pos.2 (hpos i)
  have hmul (d e : n → ℝ) :
      (U*Matrix.diagonal d*Uᵀ)*(U*Matrix.diagonal e*Uᵀ) =
        U*(Matrix.diagonal d*Matrix.diagonal e)*Uᵀ := by
    calc
      _ = U*Matrix.diagonal d*(Uᵀ*U)*Matrix.diagonal e*Uᵀ := by noncomm_ring
      _ = _ := by rw [hv]; simp [Matrix.mul_assoc]
  have hst : Matrix.diagonal s*Matrix.diagonal t=1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hs i).ne'
  have hts : Matrix.diagonal t*Matrix.diagonal s=1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i).ne'
  have hsq : Matrix.diagonal s*Matrix.diagonal s=Matrix.diagonal hA.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hpos i).le
  refine ⟨U*Matrix.diagonal s*Uᵀ,U*Matrix.diagonal t*Uᵀ,?_,?_,?_,?_⟩
  · simp [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc]
  · rw [hmul,hst,Matrix.mul_one,hu]
  · rw [hmul,hts,Matrix.mul_one,hu]
  · rw [hmul,hsq,← hD]

/-- A positive definite I+H suffices for the exact real quadratic
factorization and preservation of both signs of inertia. -/
theorem vortex_factor_and_inertia (H D : Matrix n n ℝ)
    (hH : Hᵀ=H) (hD : Dᵀ=D) (hDD : D*D=1)
    (hP : (1+H).PosDef) :
    ∃ (S : Matrix n n ℝ) (hS : S.IsHermitian),
      (blockLinearization (vortexBlockB H D) (vortexBlockC H D)).charpoly =
        ∏ i, (X^2-Polynomial.C (hS.eigenvalues i)) ∧
      {i | 0 < hS.eigenvalues i}.ncard = QuadraticForm.sigPos (H-1).toQuadraticForm' ∧
      {i | hS.eigenvalues i < 0}.ncard = QuadraticForm.sigNeg (H-1).toQuadraticForm' := by
  obtain ⟨R,T,hR,hRT,hTR,hRR⟩ :=
    real_positive_square_root (1+H) hP.isHermitian
      ((hP.isHermitian.posDef_iff_eigenvalues_pos).mp hP)
  let S := symmetricSquaredBlock H D R
  have hS : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (symmetricSquaredBlock_transpose H D R hH hD hR)
  have hpq : (D*R)*(T*D)=1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc R T D,hRT,Matrix.one_mul,hDD]
  have hqp : (T*D)*(D*R)=1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc D D R,hDD,Matrix.one_mul,hTR]
  have hs := vortex_squared_signature H D R T hDD hD hR hRT hTR
  have hc := hermitian_signature_counts S hS
  refine ⟨S,hS,?_,hc.1.symm.trans hs.1,hc.2.symm.trans hs.2⟩
  exact blockLinearization_factor (vortexBlockB H D) (vortexBlockC H D)
    S (D*R) (T*D) hS hpq hqp
    (squaredBlock_similarity H D R T hDD hRT hTR hRR)

end

/-- The actual finite-coordinate reciprocal-force Hessian as a matrix. -/
def physicalHessian {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of (signedInteraction x) -
    Matrix.diagonal (fun i => ∑ j, signedInteraction x i j)

theorem physicalHessian_symmetric {N : ℕ} (x : Fin N → ℝ) :
    (physicalHessian x)ᵀ=physicalHessian x := by
  have h : (Matrix.of (signedInteraction x))ᵀ=Matrix.of (signedInteraction x) := by
    ext i j
    exact signedInteraction_symm x j i
  unfold physicalHessian
  rw [Matrix.transpose_sub,h,Matrix.diagonal_transpose]

theorem physicalHessian_action {N : ℕ} (x v : Fin N → ℝ) :
    physicalHessian x *ᵥ v = hessianAction x v := by
  unfold physicalHessian
  rw [Matrix.sub_mulVec,Matrix.mulVec_diagonal]
  funext i
  change (∑ j, signedInteraction x i j*v j) -
    (∑ j, signedInteraction x i j)*v i = hessianAction x v i
  simp only [hessianAction,signedInteraction,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]

theorem physicalHessian_constant {N : ℕ} (x : Fin N → ℝ) :
    physicalHessian x *ᵥ (fun _ => 1) = 0 := by
  rw [physicalHessian_action]
  funext i
  exact hessian_constant x 1 i

theorem physicalHessian_equilibrium_mode {N : ℕ} (x : Fin N → ℝ)
    (hx : RealModel.Equilibrium x) : physicalHessian x *ᵥ x=x := by
  rw [physicalHessian_action]
  funext i
  exact hessian_equilibrium_position x hx i

/-- I+H is positive definite at every ordered actual configuration,
using the already audited reciprocal-force Hessian nonnegativity. -/
theorem physicalHessian_shift_posDef {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictMono x) : (1+physicalHessian x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · apply Matrix.isHermitian_iff_isSymm.mpr
    change (1+physicalHessian x)ᵀ=1+physicalHessian x
    rw [Matrix.transpose_add,Matrix.transpose_one,physicalHessian_symmetric]
  · intro v hv
    have hstar : star v=v := by funext i; simp
    rw [hstar,Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add,physicalHessian_action]
    exact add_pos_of_pos_of_nonneg (real_dot_self_pos v hv)
      (hessian_quadratic_nonneg x v hx)

def physicalChargeMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => (-1:ℝ)^i.val)

theorem physicalChargeMatrix_symm (N : ℕ) :
    (physicalChargeMatrix N)ᵀ=physicalChargeMatrix N := by
  exact Matrix.diagonal_transpose _

theorem physicalChargeMatrix_square (N : ℕ) :
    physicalChargeMatrix N*physicalChargeMatrix N=1 := by
  unfold physicalChargeMatrix
  rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [h] <;> norm_num

/-- The block expression of the physical linearization used by the paper.
The all-N Hessian gap is still needed to evaluate its signature numerically. -/
def physicalBlockJacobian {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  blockLinearization (vortexBlockB (physicalHessian x) (physicalChargeMatrix N))
    (vortexBlockC (physicalHessian x) (physicalChargeMatrix N))

theorem physicalBlockJacobian_factor_inertia {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictMono x) :
    ∃ (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.IsHermitian),
      (physicalBlockJacobian x).charpoly =
        ∏ i, (X^2-Polynomial.C (hS.eigenvalues i)) ∧
      {i | 0 < hS.eigenvalues i}.ncard =
        QuadraticForm.sigPos (physicalHessian x-1).toQuadraticForm' ∧
      {i | hS.eigenvalues i < 0}.ncard =
        QuadraticForm.sigNeg (physicalHessian x-1).toQuadraticForm' := by
  exact vortex_factor_and_inertia (physicalHessian x) (physicalChargeMatrix N)
    (physicalHessian_symmetric x) (physicalChargeMatrix_symm N)
    (physicalChargeMatrix_square N) (physicalHessian_shift_posDef x hx)

end
end BarryKevrekidis.Spectral
