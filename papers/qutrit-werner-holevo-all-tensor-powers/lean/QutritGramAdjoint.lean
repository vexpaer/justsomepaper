import QutritGram
import QutritCalEval
import QutritAdjoint
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def gramBlock (H : CoordMatrix) (i j : Fin 3) : H3 :=
  fun a b => H (i,a) (j,b)

noncomputable def gramBlockCoeff (H : CoordMatrix) (k : Fin 8) : H3 :=
  fun i j => Matrix.trace (orthoHerm k*(gramBlock H i j)ᵀ)

theorem gramBlock_traceless (H : CoordMatrix) (h : firstMarginal H=0) (i j : Fin 3) :
    Matrix.trace (gramBlock H i j)=0 := by
  have hh := congrArg (fun M : H3 => M i j) h
  exact hh

theorem gramBlockCoeff_traceless (H : CoordMatrix) (h : secondMarginal H=0) (k : Fin 8) :
    Matrix.trace (gramBlockCoeff H k)=0 := by
  unfold gramBlockCoeff
  change (∑ i : Fin 3,Matrix.trace (orthoHerm k*(gramBlock H i i)ᵀ))=0
  rw [← Matrix.trace_sum,← Matrix.mul_sum]
  have hh : (∑ i : Fin 3,(gramBlock H i i)ᵀ)=0 := by
    ext a b
    change (∑ i : Fin 3,H (i,b) (i,a))=0
    exact congrArg (fun M : H3 => M b a) h
  rw [hh,Matrix.mul_zero,Matrix.trace_zero]

theorem gramBlockCoeff_hermitian (H : CoordMatrix) (hH : Hᴴ=H) (k : Fin 8) :
    (gramBlockCoeff H k)ᴴ=gramBlockCoeff H k := by
  ext i j
  change star (Matrix.trace (orthoHerm k*(gramBlock H j i)ᵀ))=
    Matrix.trace (orthoHerm k*(gramBlock H i j)ᵀ)
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,orthoHerm_hermitian,Matrix.trace_mul_comm]
  have hb : ((gramBlock H j i)ᵀ)ᴴ=(gramBlock H i j)ᵀ := by
    ext a b
    exact congrArg (fun M : CoordMatrix => M (i,b) (j,a)) hH
  rw [hb]

noncomputable def gramAdjCoeff (H : CoordMatrix) (i j : Fin 8) : ℝ :=
  (Matrix.trace (orthoHerm i*gramBlockCoeff H j)).re

theorem gramAdjCoeff_complex (H : CoordMatrix) (hH : Hᴴ=H) (i j : Fin 8) :
    (gramAdjCoeff H i j:ℂ)=Matrix.trace (orthoHerm i*gramBlockCoeff H j) := by
  let z := Matrix.trace (orthoHerm i*gramBlockCoeff H j)
  have h := herm_trace_real (orthoHerm i) (gramBlockCoeff H j)
    (orthoHerm_hermitian i) (gramBlockCoeff_hermitian H hH j)
  change star z=z at h
  have hi := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at hi
  change (z.re:ℂ)=z
  apply Complex.ext <;> simp <;> linarith

theorem gramBlock_reconstruct (H : CoordMatrix) (h : firstMarginal H=0) (i j : Fin 3) :
    gramBlock H i j=∑ k : Fin 8,gramBlockCoeff H k i j • (orthoHerm k)ᵀ := by
  have ht : Matrix.trace (gramBlock H i j)ᵀ=0 := by
    rw [Matrix.trace_transpose,gramBlock_traceless H h]
  have he := congrArg Matrix.transpose (orthoHerm_reconstruct _ ht)
  simpa only [Matrix.transpose_transpose,Matrix.transpose_sum,Matrix.transpose_smul,gramBlockCoeff] using he

theorem gramBlockCoeff_reconstruct (H : CoordMatrix) (hH : Hᴴ=H)
    (h : secondMarginal H=0) (k : Fin 8) :
    gramBlockCoeff H k=∑ i : Fin 8,(gramAdjCoeff H i k:ℂ) • orthoHerm i := by
  simpa only [gramAdjCoeff_complex H hH] using
    orthoHerm_reconstruct _ (gramBlockCoeff_traceless H h k)

noncomputable def gramTensorBasis (p : Fin 8 × Fin 8) : CoordMatrix :=
  orthoHerm p.1 ⊗ₖ (orthoHerm p.2)ᵀ

/-- Actual centered Gram matrices with both marginals zero expand in
the real 8x8 tensor product of traceless Hermitian basis matrices.
The transpose on the second factor matches column vectorization. -/
theorem gramAdj_reconstruct (H : CoordMatrix) (hH : Hᴴ=H)
    (h1 : firstMarginal H=0) (h2 : secondMarginal H=0) :
    H=∑ p : Fin 8 × Fin 8,(gramAdjCoeff H p.1 p.2:ℂ) • gramTensorBasis p := by
  ext p q
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  have he := congrArg (fun M : H3 => M a b) (gramBlock_reconstruct H h1 i j)
  change H (i,a) (j,b)=_ at he
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  rw [he]
  have hcoeff (k : Fin 8) : gramBlockCoeff H k i j=
      ∑ l : Fin 8,(gramAdjCoeff H l k:ℂ)*orthoHerm l i j := by
    have hh := congrArg (fun M : H3 => M i j) (gramBlockCoeff_reconstruct H hH h2 k)
    simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using hh
  simp_rw [hcoeff,Finset.sum_mul]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,gramTensorBasis,
    Matrix.kronecker_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gramTensorBasis_pair (p q : Fin 8 × Fin 8) :
    Matrix.trace (gramTensorBasis p*gramTensorBasis q)=if p=q then 1 else 0 := by
  unfold gramTensorBasis
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    ← Matrix.transpose_mul,Matrix.trace_transpose,orthoHerm_trace_pair,orthoHerm_trace_pair]
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  by_cases h : i=k <;> by_cases h' : j=l <;> simp [h,h',eq_comm]

theorem gramAdj_trace_sq (H : CoordMatrix) (hH : Hᴴ=H)
    (h1 : firstMarginal H=0) (h2 : secondMarginal H=0) :
    (Matrix.trace (H*H)).re=∑ i : Fin 8,∑ j : Fin 8,gramAdjCoeff H i j^2 := by
  have he := gramAdj_reconstruct H hH h1 h2
  conv_lhs => rw [he]
  -- Expand only the two matrices, not the coefficients.
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp_rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    gramTensorBasis_pair]
  have hterm (p q : Fin 8 × Fin 8) :
      ((gramAdjCoeff H p.1 p.2 : ℂ) * ((gramAdjCoeff H q.1 q.2 : ℂ) * (if p = q then (1 : ℂ) else 0))).re =
        gramAdjCoeff H p.1 p.2 * gramAdjCoeff H q.1 q.2 * (if p = q then 1 else 0) := by
    by_cases h : p = q
    · simp only [h, ↓reduceIte, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp only [h, ↓reduceIte, mul_zero, Complex.zero_re]
  simp_rw [hterm]
  have hsum (p : Fin 8 × Fin 8) :
      (∑ q : Fin 8 × Fin 8, gramAdjCoeff H p.1 p.2 * gramAdjCoeff H q.1 q.2 * (if p = q then 1 else 0)) =
        gramAdjCoeff H p.1 p.2 ^ 2 := by
    rw [Finset.sum_eq_single p]
    · simp [pow_two]
    · intro q _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ p) h
  simp_rw [hsum]
  rw [Fintype.sum_prod_type]

theorem calQuadratic_kronecker (A B V : H3) :
    calQuadratic (A ⊗ₖ Bᵀ) V=Matrix.trace (A*V*B*Vᴴ) := by
  simp only [calQuadratic,calVec,Matrix.kronecker_apply,Matrix.transpose_apply,
    Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem calQuadratic_sum_basis (c : Fin 8 × Fin 8 → ℂ) (V : U3Matrix) :
    calQuadratic (∑ p,c p • gramTensorBasis p) V=
      ∑ p,c p*calQuadratic (gramTensorBasis p) V := by
  unfold calQuadratic
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  let F := fun (a r : Coord) (p : Fin 8 × Fin 8) =>
    star (calVec V a)*(c p*gramTensorBasis p a r)*calVec V r
  calc
    _ = ∑ a : Coord,∑ r : Coord,∑ p : Fin 8 × Fin 8,F a r p := by rfl
    _ = ∑ p : Fin 8 × Fin 8,∑ a : Coord,∑ r : Coord,F a r p := by
      calc
        _ = ∑ a : Coord,∑ p : Fin 8 × Fin 8,∑ r : Coord,F a r p := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro r _
      dsimp [F]
      ring

/-- The actual scalar quadratic test Y(U) equals a real matrix
coefficient of the genuine adjoint action, with no assumed expansion. -/
theorem gramAdj_quadratic (H : CoordMatrix) (hH : Hᴴ=H)
    (h1 : firstMarginal H=0) (h2 : secondMarginal H=0) (V : U3) :
    calQuadratic H V=
      (↑(∑ i : Fin 8,∑ j : Fin 8,gramAdjCoeff H i j*adjRep V i j):ℂ) := by
  conv_lhs => rw [gramAdj_reconstruct H hH h1 h2]
  rw [calQuadratic_sum_basis]
  simp only [gramTensorBasis,calQuadratic_kronecker,Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [adjRep_apply,adjEntry_complex]
  unfold u3Conj
  simp only [Matrix.mul_assoc]

end QutritWernerHolevo
