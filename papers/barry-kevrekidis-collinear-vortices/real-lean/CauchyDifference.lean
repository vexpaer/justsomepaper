import CauchySOS

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

section
variable {n : Type*} [Fintype n] [DecidableEq n]

def diffForm (R : Matrix n n ℝ) (v w : n → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j*(v i-w j)^2

def rowSquareForm (R : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j*(v i)^2

def colSquareForm (R : Matrix n n ℝ) (w : n → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j*(w j)^2

def productForm (R : Matrix n n ℝ) (v w : n → ℝ) : ℝ :=
  ∑ i, ∑ j, R i j*v i*w j

theorem diffForm_expand (R : Matrix n n ℝ) (v w : n → ℝ) :
    diffForm R v w = rowSquareForm R v+colSquareForm R w-2*productForm R v w := by
  unfold diffForm rowSquareForm colSquareForm productForm
  have h (i j : n) : R i j*(v i-w j)^2 =
      R i j*(v i)^2+R i j*(w j)^2-2*(R i j*v i*w j) := by ring
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]

theorem colSquare_eq_rowSquare (R : Matrix n n ℝ) (v : n → ℝ)
    (hR : ∀ i j, R i j=R j i) : colSquareForm R v=rowSquareForm R v := by
  unfold colSquareForm rowSquareForm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hR j i]

theorem rowSquare_eq_of_rows (R S : Matrix n n ℝ) (v : n → ℝ)
    (h : ∀ i, (∑ j, R i j)=∑ j, S i j) :
    rowSquareForm R v=rowSquareForm S v := by
  unfold rowSquareForm
  simp_rw [← Finset.sum_mul,h]

theorem colSquare_eq_of_cols (R S : Matrix n n ℝ) (v : n → ℝ)
    (h : ∀ j, (∑ i, R i j)=∑ i, S i j) :
    colSquareForm R v=colSquareForm S v := by
  unfold colSquareForm
  rw [Finset.sum_comm (f := fun i j => R i j*(v j)^2),
      Finset.sum_comm (f := fun i j => S i j*(v j)^2)]
  simp_rw [← Finset.sum_mul,h]

def pairProduct (M : Matrix n n ℝ) : Matrix n n ℝ := fun i j => M i j*M j i
def mixedProduct (U Z : Matrix n n ℝ) : Matrix n n ℝ := fun i j => U i j*Z i j
def entrySquare (C : Matrix n n ℝ) : Matrix n n ℝ := fun i j => (C i j)^2

theorem pairProduct_symm (M : Matrix n n ℝ) (i j : n) :
    pairProduct M i j=pairProduct M j i := by unfold pairProduct; ring

theorem trace_diagonal_coefficients (v w : n → ℝ) (A B : Matrix n n ℝ) :
    (Matrix.diagonal v*A*Matrix.diagonal w*B).trace =
      ∑ i, ∑ j, A i j*B j i*v i*w j := by
  change (∑ i : n, ∑ j : n, (Matrix.diagonal v*A*Matrix.diagonal w) i j*B j i) = _
  have he (i j : n) : (Matrix.diagonal v*A*Matrix.diagonal w) i j = v i*A i j*w j := by
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp_rw [he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem trace_displacement_square (U C : Matrix n n ℝ) (v w : n → ℝ) :
    ((Uᵀ*displacementMatrix C v w)*(Uᵀ*displacementMatrix C v w)).trace =
      productForm (pairProduct (C*Uᵀ)) v v+
      productForm (pairProduct (Uᵀ*C)) w w-
      2*productForm (mixedProduct U (C*Uᵀ*C)) v w := by
  let M := C*Uᵀ
  let L := Uᵀ*C
  let X := Uᵀ*Matrix.diagonal v*C
  let Y := Uᵀ*C*Matrix.diagonal w
  have hk : Uᵀ*displacementMatrix C v w=X-Y := by
    unfold displacementMatrix X Y
    rw [Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [hk]
  have hx : (X*X).trace = productForm (pairProduct M) v v := by
    calc
      _ = (Uᵀ*(Matrix.diagonal v*C*Uᵀ*Matrix.diagonal v*C)).trace := by
        unfold X
        simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal v*C*Uᵀ*Matrix.diagonal v*C)*Uᵀ).trace :=
        Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal v*M*Matrix.diagonal v*M).trace := by
        unfold M
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_diagonal_coefficients]; rfl
  have hy : (Y*Y).trace = productForm (pairProduct L) w w := by
    calc
      _ = (L*(Matrix.diagonal w*L*Matrix.diagonal w)).trace := by
        unfold Y L
        simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal w*L*Matrix.diagonal w)*L).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [trace_diagonal_coefficients]; rfl
  have hxy : (X*Y).trace = productForm (mixedProduct U (M*C)) v w := by
    calc
      _ = (Uᵀ*(Matrix.diagonal v*C*Uᵀ*C*Matrix.diagonal w)).trace := by
        unfold X Y
        simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal v*C*Uᵀ*C*Matrix.diagonal w)*Uᵀ).trace :=
        Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal v*(M*C)*Matrix.diagonal w*Uᵀ).trace := by
        unfold M
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [trace_diagonal_coefficients]
        unfold productForm mixedProduct
        simp only [Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [sub_mul,mul_sub,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_comm Y X,hx,hy,hxy]
  change _=productForm (pairProduct M) v v+productForm (pairProduct L) w w-
    2*productForm (mixedProduct U (M*C)) v w
  ring

theorem mixed_row_sum (U C : Matrix n n ℝ) (i : n) :
    (∑ j, mixedProduct U (C*Uᵀ*C) i j)=∑ j, pairProduct (C*Uᵀ) i j := by
  let M := C*Uᵀ
  change (∑ j, U i j*(M*C) i j)=∑ j, M i j*M j i
  calc
    _ = ((M*C)*Uᵀ) i i := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.transpose_apply,mul_comm]
    _ = (M*M) i i := by unfold M; simp only [Matrix.mul_assoc]
    _ = _ := rfl

theorem mixed_col_sum (U C : Matrix n n ℝ) (j : n) :
    (∑ i, mixedProduct U (C*Uᵀ*C) i j)=∑ i, pairProduct (Uᵀ*C) i j := by
  let L := Uᵀ*C
  change (∑ i, U i j*(C*Uᵀ*C) i j)=∑ i, L i j*L j i
  calc
    _ = (Uᵀ*(C*Uᵀ*C)) j j := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
    _ = (L*L) j j := by unfold L; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Determinant-free coefficient comparison. The left side is the real
Cauchy SOS; the right side is its exact signed difference-form expansion.
No eigenvalue or Hessian inequality is assumed. -/
theorem cauchy_sos_difference_form (U C : Matrix n n ℝ) (v w : n → ℝ) :
    2*frobeniusSq (displacementMatrix C v w)-
      ((Uᵀ*displacementMatrix C v w)*(Uᵀ*displacementMatrix C v w)).trace =
      (1/2:ℝ)*diffForm (pairProduct (C*Uᵀ)) v v+
      (1/2:ℝ)*diffForm (pairProduct (Uᵀ*C)) w w+
      2*diffForm (entrySquare C) v w-
      diffForm (mixedProduct U (C*Uᵀ*C)) v w := by
  rw [displacement_frobenius,trace_displacement_square]
  change 2*diffForm (entrySquare C) v w-_ = _
  let A := pairProduct (C*Uᵀ)
  let B := pairProduct (Uᵀ*C)
  let Z := mixedProduct U (C*Uᵀ*C)
  have hra : rowSquareForm Z v=rowSquareForm A v :=
    rowSquare_eq_of_rows Z A v (mixed_row_sum U C)
  have hcb : colSquareForm Z w=colSquareForm B w :=
    colSquare_eq_of_cols Z B w (mixed_col_sum U C)
  have ha : colSquareForm A v=rowSquareForm A v :=
    colSquare_eq_rowSquare A v (pairProduct_symm _)
  have hb : colSquareForm B w=rowSquareForm B w :=
    colSquare_eq_rowSquare B w (pairProduct_symm _)
  change 2*diffForm (entrySquare C) v w-
    (productForm A v v+productForm B w w-2*productForm Z v w)=
    (1/2:ℝ)*diffForm A v v+(1/2:ℝ)*diffForm B w w+
      2*diffForm (entrySquare C) v w-diffForm Z v w
  rw [diffForm_expand A v v,diffForm_expand B w w,diffForm_expand Z v w,
    hra,hcb,ha,hb]
  ring

end
end
end BarryKevrekidis.Spectral
