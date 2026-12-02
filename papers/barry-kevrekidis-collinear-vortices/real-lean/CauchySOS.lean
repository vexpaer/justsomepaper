import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

/-- The squared real Frobenius norm of a finite matrix. -/
def frobeniusSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

theorem frobeniusSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusSq A := by
  unfold frobeniusSq
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

theorem frobeniusSq_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusSq A = (Aᵀ*A).trace := by
  change (∑ i : m, ∑ j : n, (A i j)^2) = ∑ j : n, ∑ i : m, A i j*A i j
  simp only [pow_two]
  exact Finset.sum_comm

theorem frobeniusSq_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hU : U*Uᵀ=1) :
    frobeniusSq (Uᵀ*A)=frobeniusSq A := by
  rw [frobeniusSq_trace,frobeniusSq_trace,Matrix.transpose_mul,Matrix.transpose_transpose]
  congr 1
  calc
    Aᵀ*U*(Uᵀ*A) = Aᵀ*(U*Uᵀ)*A := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU,Matrix.mul_one]

theorem trace_square_eq_sum {n : Type*} [Fintype n] (K : Matrix n n ℝ) :
    (K*K).trace=∑ i, ∑ j, K i j*K j i := by
  unfold Matrix.trace
  rfl

theorem frobenius_skew_identity {n : Type*} [Fintype n] (K : Matrix n n ℝ) :
    frobeniusSq (K-Kᵀ)=2*frobeniusSq K-2*(K*K).trace := by
  rw [trace_square_eq_sum]
  unfold frobeniusSq
  simp only [Matrix.sub_apply,Matrix.transpose_apply]
  have h (i j : n) : (K i j-K j i)^2=(K i j)^2+(K j i)^2-2*(K i j*K j i) := by ring
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  have hswap : (∑ i, ∑ j, (K j i)^2) = ∑ i, ∑ j, (K i j)^2 := Finset.sum_comm
  rw [hswap]
  ring

/-- Exact real-matrix Cauchy sum-of-squares expression.
The remaining geometric identification with the vortex Hessian is separate. -/
theorem cauchy_matrix_sos {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hU : U*Uᵀ=1) :
    2*frobeniusSq A-((Uᵀ*A)*(Uᵀ*A)).trace =
      frobeniusSq A+(1/2:ℝ)*frobeniusSq (Uᵀ*A-(Uᵀ*A)ᵀ) := by
  rw [frobenius_skew_identity,frobeniusSq_orthogonal U A hU]
  ring

theorem cauchy_matrix_lower_bound {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hU : U*Uᵀ=1) :
    frobeniusSq A ≤ 2*frobeniusSq A-((Uᵀ*A)*(Uᵀ*A)).trace := by
  rw [cauchy_matrix_sos U A hU]
  linarith [frobeniusSq_nonneg (Uᵀ*A-(Uᵀ*A)ᵀ)]

theorem cauchy_matrix_equality_of_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℝ) (hU : U*Uᵀ=1) (hK : (Uᵀ*A)ᵀ=Uᵀ*A) :
    2*frobeniusSq A-((Uᵀ*A)*(Uᵀ*A)).trace=frobeniusSq A := by
  rw [cauchy_matrix_sos U A hU,hK,sub_self]
  simp [frobeniusSq]

/-- Actual displacement matrix of a Cauchy kernel, including possible
padded zero columns. -/
def displacementMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (v w : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal v*C-C*Matrix.diagonal w

theorem displacementMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (v w : n → ℝ) (i j : n) :
    displacementMatrix C v w i j=C i j*(v i-w j) := by
  unfold displacementMatrix
  simp [Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem displacement_frobenius {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (v w : n → ℝ) :
    frobeniusSq (displacementMatrix C v w) =
      ∑ i, ∑ j, (C i j)^2*(v i-w j)^2 := by
  unfold frobeniusSq
  simp_rw [displacementMatrix_apply,mul_pow]

theorem displacement_constant_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (v w : n → ℝ) (a : ℝ) :
    displacementMatrix C (fun i => v i+a) (fun j => w j+a)=displacementMatrix C v w := by
  ext i j
  simp only [displacementMatrix_apply]
  ring

/-- A scaling mode with a zero-padded column has symmetric transformed
displacement. The mask is one on actual columns and zero on padding. -/
theorem scale_displacement_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    (U C : Matrix n n ℝ) (a b mask : n → ℝ)
    (hU : Uᵀ*U=1)
    (hC : ∀ i j, C i j*(a i-b j)= -U i j*mask j) :
    (Uᵀ*displacementMatrix C a b)ᵀ=Uᵀ*displacementMatrix C a b := by
  have hD : displacementMatrix C a b = -(U*Matrix.diagonal mask) := by
    ext i j
    rw [displacementMatrix_apply,hC,Matrix.neg_apply,Matrix.mul_diagonal]
    ring
  rw [hD,Matrix.mul_neg,← Matrix.mul_assoc,hU,Matrix.one_mul]
  simp

/-- For an unpadded even Cauchy transform the squared-coordinate mode
also has a symmetric transformed displacement. -/
theorem square_displacement_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    (U C : Matrix n n ℝ) (a b : n → ℝ)
    (hU : Uᵀ*U=1)
    (hC : ∀ i j, C i j*(a i-b j)= -U i j) :
    (Uᵀ*displacementMatrix C (fun i => (a i)^2) (fun j => (b j)^2))ᵀ=
      Uᵀ*displacementMatrix C (fun i => (a i)^2) (fun j => (b j)^2) := by
  have hD : displacementMatrix C (fun i => (a i)^2) (fun j => (b j)^2) =
      -(Matrix.diagonal a*U)-U*Matrix.diagonal b := by
    ext i j
    rw [displacementMatrix_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    calc
      _ = (C i j*(a i-b j))*(a i+b j) := by ring
      _ = _ := by rw [hC]; ring
  rw [hD,Matrix.mul_sub,Matrix.mul_neg,← Matrix.mul_assoc Uᵀ U, hU,Matrix.one_mul]
  have hd (v : n → ℝ) : (Matrix.diagonal v)ᵀ=Matrix.diagonal v := by
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · have hji : j ≠ i := fun h => hij h.symm
      simp [Matrix.diagonal,Matrix.transpose_apply,hij,hji]
  simp only [Matrix.transpose_sub,Matrix.transpose_neg,Matrix.transpose_mul,
    Matrix.transpose_transpose,hd,Matrix.mul_assoc]

end
end BarryKevrekidis.Spectral
