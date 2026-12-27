import QutritFramePair
import QutritAdjoint
import QutritSVD
import QutritTraceNorm
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def rotateHerm (O : R8Matrix) (i : Fin 8) : H3 :=
  ∑ a : Fin 8,(O a i:ℂ) • orthoHerm a

theorem rotateHerm_hermitian (O : R8Matrix) (i : Fin 8) :
    (rotateHerm O i)ᴴ=rotateHerm O i := by
  unfold rotateHerm
  simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,orthoHerm_hermitian,
    Complex.star_def,Complex.conj_ofReal]

theorem rotateHerm_traceless (O : R8Matrix) (i : Fin 8) :
    Matrix.trace (rotateHerm O i)=0 := by
  simp [rotateHerm,Matrix.trace_sum,Matrix.trace_smul,orthoHerm_traceless]

theorem rotateHerm_trace_pair (O : R8Matrix) (hO : Oᵀ*O=1) (i j : Fin 8) :
    Matrix.trace (rotateHerm O i*rotateHerm O j)=if i=j then 1 else 0 := by
  unfold rotateHerm
  rw [trace_ortho_expansion]
  have h := congrArg (fun M : R8Matrix => M i j) hO
  change (∑ a : Fin 8,O a i*O a j)=(1:R8Matrix) i j at h
  by_cases he : i=j
  · subst he
    rw [Matrix.one_apply_eq] at h
    simp only [↓reduceIte]
    exact_mod_cast h
  · rw [Matrix.one_apply_ne he] at h
    simp only [ite_eq_right he]
    exact_mod_cast h

theorem rotateHerm_trace_coord (O : R8Matrix) (i : Fin 8) (A : H3) :
    Matrix.trace (rotateHerm O i*A)=∑ a : Fin 8,(O a i:ℂ)*Matrix.trace (orthoHerm a*A) := by
  simp only [rotateHerm,Matrix.sum_mul,Matrix.trace_sum,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem rotateHerm_reconstruct (O : R8Matrix) (hO : O*Oᵀ=1)
    (A : H3) (hA : Matrix.trace A=0) :
    A=∑ i : Fin 8,Matrix.trace (rotateHerm O i*A) • rotateHerm O i := by
  have hc (a b : Fin 8) :
      (∑ i : Fin 8,(O a i:ℂ)*(O b i:ℂ))=if a=b then 1 else 0 := by
    have h := congrArg (fun M : R8Matrix => M a b) hO
    change (∑ i : Fin 8,O a i*O b i)=(1:R8Matrix) a b at h
    by_cases he : a=b
    · subst he
      rw [Matrix.one_apply_eq] at h
      simp only [↓reduceIte]
      exact_mod_cast h
    · rw [Matrix.one_apply_ne he] at h
      simp only [ite_eq_right he]
      exact_mod_cast h
  ext r s
  have h := congrArg (fun M : H3 => M r s) (orthoHerm_reconstruct A hA)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  rw [h]
  simp_rw [rotateHerm_trace_coord]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,rotateHerm]
  let F := fun i a b : Fin 8 =>
    (O a i:ℂ)*Matrix.trace (orthoHerm a*A)*((O b i:ℂ)*orthoHerm b r s)
  symm
  calc
    _ = ∑ i : Fin 8,∑ a : Fin 8,∑ b : Fin 8,F i a b := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = ∑ a : Fin 8,∑ b : Fin 8,∑ i : Fin 8,F i a b := by
      calc
        _ = ∑ a : Fin 8,∑ i : Fin 8,∑ b : Fin 8,F i a b := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
    _ = ∑ a : Fin 8,∑ b : Fin 8,
        Matrix.trace (orthoHerm a*A)*orthoHerm b r s*(if a=b then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← hc a b,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [F]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp [mul_ite]

noncomputable def rotatedHermFrame (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1) : HermFrame where
  e := rotateHerm O
  herm := rotateHerm_hermitian O
  traceless := rotateHerm_traceless O
  ortho := rotateHerm_trace_pair O hO
  reconstruct := rotateHerm_reconstruct O hO'

/-- Full tensor transform of a trace cycle under an arbitrary real
orthogonal matrix, stated before the real/imaginary projection. -/
theorem rotateHerm_trace_triple (O : R8Matrix) (i j k : Fin 8) :
    Matrix.trace (rotateHerm O i*rotateHerm O j*rotateHerm O k)=
      ∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,
        (O a i:ℂ)*(O b j:ℂ)*(O c k:ℂ)*
          Matrix.trace (orthoHerm a*orthoHerm b*orthoHerm c) := by
  unfold rotateHerm
  conv_lhs => arg 1; arg 1; rw [Matrix.sum_mul]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => arg 1; arg 1; rw [Matrix.mul_sum]
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem rotateHerm_D (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1) (i j k : Fin 8) :
    frameD (rotatedHermFrame O hO hO') i j k=
      ∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,
        O a i*O b j*O c k*normTraceRe a b c := by
  dsimp only [frameD, rotatedHermFrame]
  rw [rotateHerm_trace_triple]
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  simp [Complex.mul_re, Complex.mul_im, normTraceRe]

theorem rotateHerm_F (O : R8Matrix) (hO : Oᵀ*O=1) (hO' : O*Oᵀ=1) (i j k : Fin 8) :
    frameF (rotatedHermFrame O hO hO') i j k=
      ∑ a : Fin 8,∑ b : Fin 8,∑ c : Fin 8,
        O a i*O b j*O c k*normTraceIm a b c := by
  dsimp only [frameF, rotatedHermFrame]
  rw [rotateHerm_trace_triple]
  simp only [Complex.im_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  simp [Complex.mul_re, Complex.mul_im, normTraceIm]

/-- Kronecker lifts of a real orthogonal matrix preserve the Euclidean
norm, on the tensor square and the tensor cube. -/
theorem kronecker_transpose_real {ι κ : Type*}
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    (A ⊗ₖ B)ᵀ=Aᵀ ⊗ₖ Bᵀ := by
  rfl

theorem kronecker_row_orthogonal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (hA : A*Aᵀ=1) (hB : B*Bᵀ=1) :
    (A ⊗ₖ B)*(A ⊗ₖ B)ᵀ=1 := by
  rw [kronecker_transpose_real,← Matrix.mul_kronecker_mul,hA,hB,Matrix.one_kronecker_one]

theorem orthogonal_transpose_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : O*Oᵀ=1) (v : ι → ℝ) :
    (Oᵀ *ᵥ v) ⬝ᵥ (Oᵀ *ᵥ v)=v ⬝ᵥ v := by
  have h1 : Oᵀ *ᵥ v = v ᵥ* O := by
    ext i
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  calc
    (Oᵀ *ᵥ v) ⬝ᵥ (Oᵀ *ᵥ v) = (v ᵥ* O) ⬝ᵥ (Oᵀ *ᵥ v) := by rw [h1]
    _ = v ⬝ᵥ (O *ᵥ (Oᵀ *ᵥ v)) := (Matrix.dotProduct_mulVec v O (Oᵀ *ᵥ v)).symm
    _ = v ⬝ᵥ ((O * Oᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ v := by rw [hO, Matrix.one_mulVec]

end QutritWernerHolevo
