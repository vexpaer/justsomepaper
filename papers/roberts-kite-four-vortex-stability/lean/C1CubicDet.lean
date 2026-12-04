module

public import C1CubicMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace KiteDynamics

open MvPolynomial Matrix Finset
open scoped BigOperators

noncomputable section

/-- Left-to-right finite sum, reducing on literal indices with no quotient
computation. The symbolic determinant certificate uses this only internally. -/
private def c1FinSum : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => f 0 + c1FinSum n (fun i => f i.succ)

private theorem c1_fin_sum (n : ℕ) (f : Fin n → ℝ) :
    c1FinSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [c1FinSum]
  | succ n ih => rw [c1FinSum,Fin.sum_univ_succ,ih]

/-- Laplace expansion on sparse matrices: an absent entry skips its minor. -/
private def c1SparseDet : (n : ℕ) → (Fin n → Fin n → Option ℝ) → ℝ
  | 0, _ => 1
  | n+1, A => c1FinSum (n+1) fun j =>
    match A 0 j with
    | none => 0
    | some x => (-1) ^ (j : ℕ) * x *
      c1SparseDet n (fun i t => A i.succ (j.succAbove t))

private theorem c1_sparse_det (n : ℕ) (A : Fin n → Fin n → Option ℝ) :
    c1SparseDet n A = (Matrix.of fun i j => (A i j).getD 0).det := by
  induction n with
  | zero => simp [c1SparseDet]
  | succ n ih =>
    rw [c1SparseDet,c1_fin_sum,Matrix.det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply]
    cases h : A 0 j with
    | none => simp
    | some x =>
      rw [ih]
      rfl


def getSparse (A : List (List (Option ℝ))) (i j : ℕ) : Option ℝ :=
  ((A[i]?.getD [])[j]?).getD none

private def listDet (n : ℕ) (A : List (List (Option ℝ))) : ℝ :=
  match n with
  | 0 => 1
  | n+1 => c1FinSum (n+1) fun j =>
    match getSparse A 0 j.val with
    | none => 0
    | some x => (-1)^j.val*x*listDet n (A.tail.map (·.eraseIdx j.val))

private theorem getSparse_submatrix (n : ℕ) (A : List (List (Option ℝ)))
    (i t : Fin n) (j : Fin (n+1)) :
    getSparse (A.tail.map (·.eraseIdx j.val)) i.val t.val =
      getSparse A i.succ.val (j.succAbove t).val := by
  have h : (((A.tail.map (·.eraseIdx j.val))[i.val]?).getD []) =
      (((A[i.succ.val]?).getD []).eraseIdx j.val) := by
    simp only [List.getElem?_map,List.getElem?_tail,Fin.val_succ]
    cases A[i.val+1]? <;> rfl
  unfold getSparse
  rw [h,List.getElem?_eraseIdx]
  by_cases ht : t.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j t ht]
    rw [ite_eq_left (show t.val < j.val from ht)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j t (le_of_not_gt ht)]
    rw [ite_eq_right (show ¬ t.val < j.val from ht)]
    rfl

private theorem listDet_eq (n : ℕ) (A : List (List (Option ℝ))) :
    listDet n A = c1SparseDet n (fun i j => getSparse A i.val j.val) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [listDet,c1SparseDet,c1_fin_sum,c1_fin_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = (match getSparse A 0 j.val with
      | none => 0
      | some x => (-1)^j.val*x*c1SparseDet n (fun i t => getSparse A i.succ.val (j.succAbove t).val))
    cases getSparse A 0 j.val with
    | none => rfl
    | some x =>
      dsimp only
      rw [ih]
      have hh : (fun i t : Fin n => getSparse (A.tail.map (·.eraseIdx j.val)) i.val t.val) =
          (fun i t : Fin n => getSparse A i.succ.val (j.succAbove t).val) := by
        funext i t
        exact getSparse_submatrix n A i t j
      rw [hh]

/-- Concrete sparse matrix in the exact odd/even orders. -/
def c1CubicSparseList (a b c d e f g h : ℝ) : List (List (Option ℝ)) :=
  [
    [some (d),none,none,none,some (b),none,none,none,none,none],
    [some (c),some (d),none,none,some (a),some (b),none,none,none,none],
    [none,some (c),some (d),none,none,some (a),some (b),none,none,none],
    [none,none,some (c),none,none,none,some (a),none,none,none],
    [some (2*h),some (f),none,some (3*d),none,none,none,some (b),none,none],
    [none,some (h),some (2*f),some (3*c),none,none,none,some (a),none,none],
    [some (2*g),some (e),none,none,some (2*h),some (f),none,some (2*d),some (2*b),none],
    [none,some (g),some (2*e),none,none,some (h),some (2*f),some (2*c),some (2*a),none],
    [none,none,none,none,some (2*g),some (e),none,none,some (d),some (3*b)],
    [none,none,none,none,none,some (g),some (2*e),none,some (c),some (3*a)]]

def c1CubicSparse (a b c d e f g h : ℝ) : Matrix (Fin 10) (Fin 10) (Option ℝ) :=
  Matrix.of fun i j => getSparse (c1CubicSparseList a b c d e f g h) i.val j.val

/-- The real odd-to-even cubic coefficient matrix for A = [[0,B],[C,0]],
where B=[[a,b],[c,d]], C=[[e,f],[g,h]]. -/
def c1CubicBlockMatrix (a b c d e f g h : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => (c1CubicSparse a b c d e f g h i j).getD 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Exact determinant of the off-diagonal linearization's cubic homological
matrix, using lexicographic exponents. -/
theorem c1_cubic_block_det (a b c d e f g h : ℝ) :
    (c1CubicBlockMatrix a b c d e f g h).det =
      9*(a*d-b*c)^3*(25*((a*d-b*c)*(e*h-f*g))-4*(a*e+b*g+c*f+d*h)^2) := by
  have hm : listDet 10 (c1CubicSparseList a b c d e f g h) =
      (c1CubicBlockMatrix a b c d e f g h).det := by
    rw [listDet_eq,c1_sparse_det]
    rfl
  rw [← hm]
  -- Memoized sparse Laplace certificate: each minor is reduced once, and
  -- its polynomial value is checked by the ring tactic before reuse.
  have hD0 : listDet 1 [[some (3*a)]] = 3*a := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*a) * ((1 : ℝ))) + (0) = _
    ring
  have hD1 : listDet 1 [[some (c)]] = c := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * ((1 : ℝ))) + (0) = _
    ring
  have hD2 : listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]] = 3*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (d) * (listDet 1 [[some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[some (c)]])) + (0)) = _
    simp only [hD0,hD1]
    ring
  have hD3 : listDet 1 [[some (g)]] = g := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * ((1 : ℝ))) + (0) = _
    ring
  have hD4 : listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]] = 3*(a*e-b*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 1 [[some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[some (g)]])) + (0)) = _
    simp only [hD0,hD3]
    ring
  have hD5 : listDet 3 [[some (h),some (2*a),none],[some (e),some (d),some (3*b)],[some (g),some (c),some (3*a)]] = -3*(2*a^2*e-2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]])) + (0 + (0))) = _
    simp only [hD2,hD4]
    ring
  have hD6 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD7 : listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]] = 6*a*g := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 1 [[some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD0,hD6]
    ring
  have hD8 : listDet 3 [[none,some (2*a),none],[some (2*g),some (d),some (3*b)],[none,some (c),some (3*a)]] = -12*a^2*g := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD9 : listDet 3 [[none,some (h),none],[some (2*g),some (e),some (3*b)],[none,some (g),some (3*a)]] = -6*a*g*h := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (h) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD10 : listDet 4 [[some (2*h),some (f),some (2*b),none],[none,some (h),some (2*a),none],[some (2*g),some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]] = -6*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 3 [[some (h),some (2*a),none],[some (e),some (d),some (3*b)],[some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (f) * (listDet 3 [[none,some (2*a),none],[some (2*g),some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (h),none],[some (2*g),some (e),some (3*b)],[none,some (g),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD5,hD8,hD9]
    ring
  have hD11 : listDet 5 [[none,none,some (a),none,none],[some (2*h),some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[some (2*g),some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]] = -6*a*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*h),some (f),some (2*b),none],[none,some (h),some (2*a),none],[some (2*g),some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD10]
    ring
  have hD12 : listDet 5 [[some (3*c),none,none,none,none],[none,some (2*h),some (f),some (2*b),none],[none,none,some (h),some (2*a),none],[none,some (2*g),some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]] = -18*c*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[some (2*h),some (f),some (2*b),none],[none,some (h),some (2*a),none],[some (2*g),some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))) = _
    simp only [hD10]
    ring
  have hD13 : listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (2*h),some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,some (2*g),some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]] = -18*(a*d-b*c)*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*d) * (listDet 5 [[none,none,some (a),none,none],[some (2*h),some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[some (2*g),some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (3*c),none,none,none,none],[none,some (2*h),some (f),some (2*b),none],[none,none,some (h),some (2*a),none],[none,some (2*g),some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD11,hD12]
    ring
  have hD14 : listDet 7 [[none,none,none,some (a),none,none,none],[some (3*d),none,none,none,some (b),none,none],[some (3*c),none,none,none,some (a),none,none],[none,some (2*h),some (f),none,some (2*d),some (2*b),none],[none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]] = 18*a*(a*d-b*c)*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change 0 + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (2*h),some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,some (2*g),some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD13]
    ring
  have hD15 : listDet 1 [[some (2*e)]] = 2*e := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * ((1 : ℝ))) + (0) = _
    ring
  have hD16 : listDet 2 [[none,some (3*b)],[some (2*e),some (3*a)]] = -6*b*e := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[some (2*e)]])) + (0)) = _
    simp only [hD15]
    ring
  have hD17 : listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]] = 6*(2*a*b*e+a*d*f-b*c*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[some (2*e),some (3*a)]])) + (0 + (0))) = _
    simp only [hD2,hD16]
    ring
  have hD18 : listDet 3 [[none,some (2*f),none],[some (2*g),none,some (3*b)],[none,some (2*e),some (3*a)]] = -12*a*f*g := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD19 : listDet 4 [[some (2*h),none,some (2*b),none],[none,some (2*f),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]] = 12*(2*a*b*e*h-2*a*b*f*g+a*d*f*h-b*c*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*f),none],[some (2*g),none,some (3*b)],[none,some (2*e),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD17,hD18]
    ring
  have hD20 : listDet 5 [[none,none,some (a),none,none],[some (2*h),none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[some (2*g),none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]] = 12*a*(2*a*b*e*h-2*a*b*f*g+a*d*f*h-b*c*f*h) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*h),none,some (2*b),none],[none,some (2*f),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD19]
    ring
  have hD21 : listDet 5 [[some (3*c),none,none,none,none],[none,some (2*h),none,some (2*b),none],[none,none,some (2*f),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]] = 36*c*(2*a*b*e*h-2*a*b*f*g+a*d*f*h-b*c*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[some (2*h),none,some (2*b),none],[none,some (2*f),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))) = _
    simp only [hD19]
    ring
  have hD22 : listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (2*h),none,some (2*d),some (2*b),none],[none,none,some (2*f),some (2*c),some (2*a),none],[none,some (2*g),none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]] = 36*(a*d-b*c)*(2*a*b*e*h-2*a*b*f*g+a*d*f*h-b*c*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*d) * (listDet 5 [[none,none,some (a),none,none],[some (2*h),none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[some (2*g),none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (3*c),none,none,none,none],[none,some (2*h),none,some (2*b),none],[none,none,some (2*f),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD20,hD21]
    ring
  have hD23 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD24 : listDet 2 [[none,some (3*b)],[none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD23]
    ring
  have hD25 : listDet 3 [[some (2*c),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]] = 6*c*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*c) * (listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD2,hD24]
    ring
  have hD26 : listDet 3 [[none,some (2*c),none],[some (2*g),none,some (3*b)],[none,none,some (3*a)]] = -12*a*c*g := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD27 : listDet 4 [[some (2*h),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 12*(a*d-b*c)*(2*a*g+c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 3 [[some (2*c),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[none,some (2*a),none],[some (2*g),some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*c),none],[some (2*g),none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD25,hD8,hD26]
    ring
  have hD28 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD29 : listDet 2 [[none,some (3*b)],[none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD28]
    ring
  have hD30 : listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]] = 6*e*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * (listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD2,hD29]
    ring
  have hD31 : listDet 3 [[some (2*e),none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]] = 12*a*e*g := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD32 : listDet 4 [[none,some (2*h),some (2*b),none],[some (2*e),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 12*e*(2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*h) * (listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (2*e),none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD30,hD31]
    ring
  have hD33 : listDet 5 [[some (2*f),none,some (a),none,none],[none,some (2*h),some (2*d),some (2*b),none],[some (2*e),none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 12*(2*a^2*b*e*g-a^2*d*e*h+4*a^2*d*f*g+a*b*c*e*h-4*a*b*c*f*g+2*a*c*d*f*h-2*b*c^2*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 4 [[some (2*h),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,some (2*h),some (2*b),none],[some (2*e),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD27,hD32]
    ring
  have hD34 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD35 : listDet 2 [[none,some (3*b)],[none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD34]
    ring
  have hD36 : listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD37 : listDet 3 [[none,none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (0 + (0 + (0))) = _
    ring
  have hD38 : listDet 4 [[none,some (2*h),some (2*b),none],[none,none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*h) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD36,hD37]
    ring
  have hD39 : listDet 5 [[some (2*f),some (3*c),none,none,none],[none,none,some (2*h),some (2*b),none],[some (2*e),none,none,some (2*a),none],[none,none,some (2*g),some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = -36*c*e*(2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 4 [[none,some (2*h),some (2*b),none],[none,none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[none,some (2*h),some (2*b),none],[some (2*e),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD38,hD32]
    ring
  have hD40 : listDet 6 [[none,some (3*d),none,some (b),none,none],[some (2*f),some (3*c),none,some (a),none,none],[none,none,some (2*h),some (2*d),some (2*b),none],[some (2*e),none,none,some (2*c),some (2*a),none],[none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]] = -36*(a*d-b*c)*(2*a*b*e*g-a*d*e*h+4*a*d*f*g+b*c*e*h+2*c*d*f*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[some (2*f),none,some (a),none,none],[none,some (2*h),some (2*d),some (2*b),none],[some (2*e),none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (2*f),some (3*c),none,none,none],[none,none,some (2*h),some (2*b),none],[some (2*e),none,none,some (2*a),none],[none,none,some (2*g),some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD33,hD39]
    ring
  have hD41 : listDet 7 [[some (c),none,none,some (a),none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (2*h),none,some (2*d),some (2*b),none],[some (2*e),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]] = 36*(a*d-b*c)*(2*a^2*b*e*g-a^2*d*e*h+4*a^2*d*f*g+3*a*b*c*e*h-2*a*b*c*f*g+3*a*c*d*f*h-b*c^2*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (2*h),none,some (2*d),some (2*b),none],[none,none,some (2*f),some (2*c),some (2*a),none],[none,some (2*g),none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[none,some (3*d),none,some (b),none,none],[some (2*f),some (3*c),none,some (a),none,none],[none,none,some (2*h),some (2*d),some (2*b),none],[some (2*e),none,none,some (2*c),some (2*a),none],[none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD22,hD40]
    ring
  have hD42 : listDet 7 [[some (c),none,none,none,none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (2*h),some (f),some (2*d),some (2*b),none],[some (2*e),none,none,some (h),some (2*c),some (2*a),none],[none,none,some (2*g),some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]] = -18*c*(a*d-b*c)*(2*a^2*e*h-2*a^2*f*g-a*d*h^2+b*c*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (2*h),some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,some (2*g),some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0 + (0 + (0))))))) = _
    simp only [hD13]
    ring
  have hD43 : listDet 8 [[some (d),none,none,some (a),some (b),none,none,none],[some (c),none,none,none,some (a),none,none,none],[none,some (3*d),none,none,none,some (b),none,none],[some (2*f),some (3*c),none,none,none,some (a),none,none],[none,none,some (2*h),some (f),none,some (2*d),some (2*b),none],[some (2*e),none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]] = -18*(a*d-b*c)*(4*a^3*b*e*g-4*a^3*d*e*h+10*a^3*d*f*g+8*a^2*b*c*e*h-6*a^2*b*c*f*g+6*a^2*c*d*f*h+a^2*d^2*h^2-2*a*b*c^2*f*h-2*a*b*c*d*h^2+b^2*c^2*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (d) * (listDet 7 [[none,none,none,some (a),none,none,none],[some (3*d),none,none,none,some (b),none,none],[some (3*c),none,none,none,some (a),none,none],[none,some (2*h),some (f),none,some (2*d),some (2*b),none],[none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 7 [[some (c),none,none,some (a),none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (2*h),none,some (2*d),some (2*b),none],[some (2*e),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 4 * (b) * (listDet 7 [[some (c),none,none,none,none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (2*h),some (f),some (2*d),some (2*b),none],[some (2*e),none,none,some (h),some (2*c),some (2*a),none],[none,none,some (2*g),some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0)))))))) = _
    simp only [hD14,hD41,hD42]
    ring
  have hD44 : listDet 3 [[some (h),some (2*f),none],[some (e),none,some (3*b)],[some (g),some (2*e),some (3*a)]] = -6*(a*e*f+b*e*h-b*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 2 [[none,some (3*b)],[some (2*e),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]])) + (0 + (0))) = _
    simp only [hD16,hD4]
    ring
  have hD45 : listDet 4 [[some (f),none,some (2*b),none],[some (h),some (2*f),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),some (2*e),some (c),some (3*a)]] = 6*(a*d*f^2-2*b^2*e*h+2*b^2*f*g-b*c*f^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (h),some (2*f),none],[some (e),none,some (3*b)],[some (g),some (2*e),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD17,hD44]
    ring
  have hD46 : listDet 5 [[none,none,some (a),none,none],[some (f),none,some (2*d),some (2*b),none],[some (h),some (2*f),some (2*c),some (2*a),none],[some (e),none,none,some (d),some (3*b)],[some (g),some (2*e),none,some (c),some (3*a)]] = 6*a*(a*d*f^2-2*b^2*e*h+2*b^2*f*g-b*c*f^2) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (f),none,some (2*b),none],[some (h),some (2*f),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD45]
    ring
  have hD47 : listDet 5 [[some (3*c),none,none,none,none],[none,some (f),none,some (2*b),none],[none,some (h),some (2*f),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),some (2*e),some (c),some (3*a)]] = 18*c*(a*d*f^2-2*b^2*e*h+2*b^2*f*g-b*c*f^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[some (f),none,some (2*b),none],[some (h),some (2*f),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))) = _
    simp only [hD45]
    ring
  have hD48 : listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (f),none,some (2*d),some (2*b),none],[none,some (h),some (2*f),some (2*c),some (2*a),none],[none,some (e),none,none,some (d),some (3*b)],[none,some (g),some (2*e),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(a*d*f^2-2*b^2*e*h+2*b^2*f*g-b*c*f^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*d) * (listDet 5 [[none,none,some (a),none,none],[some (f),none,some (2*d),some (2*b),none],[some (h),some (2*f),some (2*c),some (2*a),none],[some (e),none,none,some (d),some (3*b)],[some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (3*c),none,none,none,none],[none,some (f),none,some (2*b),none],[none,some (h),some (2*f),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD46,hD47]
    ring
  have hD49 : listDet 3 [[some (h),some (2*c),none],[some (e),none,some (3*b)],[some (g),none,some (3*a)]] = -6*c*(a*e-b*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]])) + (0 + (0))) = _
    simp only [hD24,hD4]
    ring
  have hD50 : listDet 4 [[some (f),some (2*d),some (2*b),none],[some (h),some (2*c),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),none,some (c),some (3*a)]] = 6*(a*d-b*c)*(2*a*e-2*b*g+c*f-d*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 3 [[some (2*c),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[some (h),some (2*a),none],[some (e),some (d),some (3*b)],[some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (h),some (2*c),none],[some (e),none,some (3*b)],[some (g),none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD25,hD5,hD49]
    ring
  have hD51 : listDet 3 [[some (2*e),some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]] = 6*e*(a*e-b*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * (listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (h) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD4,hD29]
    ring
  have hD52 : listDet 4 [[none,some (f),some (2*b),none],[some (2*e),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]] = 6*e*(2*a*b*e-a*d*f-2*b^2*g+b*c*f) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (f) * (listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (2*e),some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD30,hD51]
    ring
  have hD53 : listDet 5 [[some (2*f),none,some (a),none,none],[none,some (f),some (2*d),some (2*b),none],[some (2*e),some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]] = 6*(2*a^2*b*e^2+3*a^2*d*e*f-2*a*b^2*e*g-3*a*b*c*e*f-4*a*b*d*f*g+2*a*c*d*f^2-2*a*d^2*f*h+4*b^2*c*f*g-2*b*c^2*f^2+2*b*c*d*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 4 [[some (f),some (2*d),some (2*b),none],[some (h),some (2*c),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,some (f),some (2*b),none],[some (2*e),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD50,hD52]
    ring
  have hD54 : listDet 3 [[none,some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (h) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD55 : listDet 4 [[none,some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (f) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD36,hD54]
    ring
  have hD56 : listDet 5 [[some (2*f),some (3*c),none,none,none],[none,none,some (f),some (2*b),none],[some (2*e),none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]] = -18*c*e*(2*a*b*e-a*d*f-2*b^2*g+b*c*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 4 [[none,some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[none,some (f),some (2*b),none],[some (2*e),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD55,hD52]
    ring
  have hD57 : listDet 6 [[none,some (3*d),none,some (b),none,none],[some (2*f),some (3*c),none,some (a),none,none],[none,none,some (f),some (2*d),some (2*b),none],[some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]] = -18*(a*d-b*c)*(2*a*b*e^2+3*a*d*e*f-2*b^2*e*g+b*c*e*f-4*b*d*f*g+2*c*d*f^2-2*d^2*f*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[some (2*f),none,some (a),none,none],[none,some (f),some (2*d),some (2*b),none],[some (2*e),some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (2*f),some (3*c),none,none,none],[none,none,some (f),some (2*b),none],[some (2*e),none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD53,hD56]
    ring
  have hD58 : listDet 7 [[some (c),none,none,some (a),none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (f),none,some (2*d),some (2*b),none],[some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(2*a^2*b*e^2+3*a^2*d*e*f-2*a*b^2*e*g+a*b*c*e*f-4*a*b*d*f*g+3*a*c*d*f^2-2*a*d^2*f*h-2*b^2*c*e*h+2*b^2*c*f*g-b*c^2*f^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 6 [[some (3*d),none,none,some (b),none,none],[some (3*c),none,none,some (a),none,none],[none,some (f),none,some (2*d),some (2*b),none],[none,some (h),some (2*f),some (2*c),some (2*a),none],[none,some (e),none,none,some (d),some (3*b)],[none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[none,some (3*d),none,some (b),none,none],[some (2*f),some (3*c),none,some (a),none,none],[none,none,some (f),some (2*d),some (2*b),none],[some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD48,hD57]
    ring
  have hD59 : listDet 5 [[some (3*c),none,some (a),none,none],[none,some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]] = 18*c*(a*d-b*c)*(2*a*e-2*b*g+c*f-d*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[some (f),some (2*d),some (2*b),none],[some (h),some (2*c),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD50,hD55]
    ring
  have hD60 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD61 : listDet 2 [[none,some (3*b)],[none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD60]
    ring
  have hD62 : listDet 3 [[some (g),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]] = 3*g*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[some (d),some (3*b)],[some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD2,hD61]
    ring
  have hD63 : listDet 3 [[some (g),some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]] = 3*g*(a*e-b*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[some (e),some (3*b)],[some (g),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (h) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD4,hD61]
    ring
  have hD64 : listDet 4 [[some (e),some (f),some (2*b),none],[some (g),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]] = -3*(2*a^2*e^2-4*a*b*e*g-a*d*e*h+a*d*f*g+2*b^2*g^2+b*c*e*h-b*c*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[some (h),some (2*a),none],[some (e),some (d),some (3*b)],[some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (f) * (listDet 3 [[some (g),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD5,hD62,hD63]
    ring
  have hD65 : listDet 5 [[some (h),none,some (a),none,none],[some (e),some (f),some (2*d),some (2*b),none],[some (g),some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]] = -3*(2*a^3*e^2-4*a^2*b*e*g-5*a^2*d*e*h+a^2*d*f*g+2*a*b^2*g^2+5*a*b*c*e*h-a*b*c*f*g+4*a*b*d*g*h-2*a*c*d*f*h+2*a*d^2*h^2-4*b^2*c*g*h+2*b*c^2*f*h-2*b*c*d*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[some (f),some (2*d),some (2*b),none],[some (h),some (2*c),some (2*a),none],[some (e),none,some (d),some (3*b)],[some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (e),some (f),some (2*b),none],[some (g),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD50,hD64]
    ring
  have hD66 : listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,some (f),some (2*b),none],[some (g),none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]] = 9*c*(2*a^2*e^2-4*a*b*e*g-a*d*e*h+a*d*f*g+2*b^2*g^2+b*c*e*h-b*c*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (e),some (f),some (2*b),none],[some (g),some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD55,hD64]
    ring
  have hD67 : listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (f),some (2*d),some (2*b),none],[some (g),none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]] = 9*(a*d-b*c)*(2*a^2*e^2-4*a*b*e*g+4*a*c*e*f-5*a*d*e*h+a*d*f*g+2*b^2*g^2+b*c*e*h-5*b*c*f*g+4*b*d*g*h+2*c^2*f^2-4*c*d*f*h+2*d^2*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 5 [[some (3*c),none,some (a),none,none],[none,some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[some (h),none,some (a),none,none],[some (e),some (f),some (2*d),some (2*b),none],[some (g),some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,some (f),some (2*b),none],[some (g),none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD59,hD65,hD66]
    ring
  have hD68 : listDet 7 [[none,none,none,some (a),none,none,none],[some (f),some (3*d),none,none,some (b),none,none],[some (h),some (3*c),none,none,some (a),none,none],[some (e),none,some (f),none,some (2*d),some (2*b),none],[some (g),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]] = -9*a*(a*d-b*c)*(2*a^2*e^2-4*a*b*e*g+4*a*c*e*f-5*a*d*e*h+a*d*f*g+2*b^2*g^2+b*c*e*h-5*b*c*f*g+4*b*d*g*h+2*c^2*f^2-4*c*d*f*h+2*d^2*h^2) := by
    rw [listDet]
    change 0 + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (f),some (2*d),some (2*b),none],[some (g),none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD67]
    ring
  have hD69 : listDet 3 [[some (2*f),some (2*c),none],[none,none,some (3*b)],[some (2*e),none,some (3*a)]] = 12*b*c*e := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[none,some (3*b)],[some (2*e),some (3*a)]])) + (0 + (0))) = _
    simp only [hD24,hD16]
    ring
  have hD70 : listDet 4 [[none,some (2*d),some (2*b),none],[some (2*f),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[some (2*e),none,some (c),some (3*a)]] = -12*(a*d-b*c)*(2*b*e+d*f) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (2*f),some (2*c),none],[none,none,some (3*b)],[some (2*e),none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD17,hD69]
    ring
  have hD71 : listDet 3 [[none,some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD72 : listDet 4 [[none,none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD71]
    ring
  have hD73 : listDet 5 [[some (3*c),none,some (a),none,none],[none,none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]] = -36*c*(a*d-b*c)*(2*b*e+d*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[none,some (2*d),some (2*b),none],[some (2*f),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD70,hD72]
    ring
  have hD74 : listDet 3 [[some (g),some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]] = -6*b*e*g := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[none,some (3*b)],[some (2*e),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD16,hD61]
    ring
  have hD75 : listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]] = 6*e*(2*a*b*e+a*d*f-2*b^2*g-b*c*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD17,hD74]
    ring
  have hD76 : listDet 5 [[some (h),none,some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]] = 6*(2*a^2*b*e^2+a^2*d*e*f-2*a*b^2*e*g-a*b*c*e*f-4*a*b*d*e*h-2*a*d^2*f*h+4*b^2*c*e*h+2*b*c*d*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,some (2*d),some (2*b),none],[some (2*f),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD70,hD75]
    ring
  have hD77 : listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,none,some (2*b),none],[some (g),none,some (2*f),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]] = -18*c*e*(2*a*b*e+a*d*f-2*b^2*g-b*c*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD72,hD75]
    ring
  have hD78 : listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,none,some (2*d),some (2*b),none],[some (g),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]] = -18*(a*d-b*c)*(2*a*b*e^2+a*d*e*f-2*b^2*e*g+3*b*c*e*f-4*b*d*e*h+2*c*d*f^2-2*d^2*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 5 [[some (3*c),none,some (a),none,none],[none,none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[some (h),none,some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,none,some (2*b),none],[some (g),none,some (2*f),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD73,hD76,hD77]
    ring
  have hD79 : listDet 3 [[none,some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD80 : listDet 4 [[none,some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD36,hD79]
    ring
  have hD81 : listDet 3 [[some (2*e),some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD24]
    ring
  have hD82 : listDet 4 [[none,some (2*d),some (2*b),none],[some (2*e),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = -12*d*e*(a*d-b*c) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (2*e),some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD30,hD81]
    ring
  have hD83 : listDet 3 [[some (2*e),none,none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*e) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD84 : listDet 4 [[none,none,some (2*b),none],[some (2*e),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (2*e),none,none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD83]
    ring
  have hD85 : listDet 5 [[some (2*f),some (3*c),some (a),none,none],[none,none,some (2*d),some (2*b),none],[some (2*e),none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 36*c*d*e*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*f) * (listDet 4 [[none,some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[none,some (2*d),some (2*b),none],[some (2*e),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,none,some (2*b),none],[some (2*e),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD80,hD82,hD84]
    ring
  have hD86 : listDet 3 [[some (g),some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD24]
    ring
  have hD87 : listDet 4 [[some (e),some (2*d),some (2*b),none],[some (g),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 6*(a*d-b*c)*(c*e-d*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[some (2*c),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[some (g),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD25,hD62,hD86]
    ring
  have hD88 : listDet 3 [[some (g),some (2*e),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*e) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD29]
    ring
  have hD89 : listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 6*e^2*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),some (2*e),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD30,hD88]
    ring
  have hD90 : listDet 5 [[some (h),some (2*f),some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),some (2*e),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 6*(a*d-b*c)*(a*e^2-2*c*e*f-2*d*e*h+2*d*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,some (2*d),some (2*b),none],[some (2*e),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 4 [[some (e),some (2*d),some (2*b),none],[some (g),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD82,hD87,hD89]
    ring
  have hD91 : listDet 3 [[some (g),none,none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0 + (0))) = _
    simp only [hD35]
    ring
  have hD92 : listDet 4 [[some (e),none,some (2*b),none],[some (g),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),none,none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD36,hD91]
    ring
  have hD93 : listDet 5 [[some (h),some (2*f),some (3*c),none,none],[some (e),none,none,some (2*b),none],[some (g),some (2*e),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 18*c*e^2*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,none,some (2*b),none],[some (2*e),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (3*c) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD84,hD92,hD89]
    ring
  have hD94 : listDet 6 [[some (f),none,some (3*d),some (b),none,none],[some (h),some (2*f),some (3*c),some (a),none,none],[some (e),none,none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]] = 18*(a*d-b*c)*(a*d*e^2-b*c*e^2-2*d^2*e*h+2*d^2*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 5 [[some (2*f),some (3*c),some (a),none,none],[none,none,some (2*d),some (2*b),none],[some (2*e),none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (3*d) * (listDet 5 [[some (h),some (2*f),some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),some (2*e),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (h),some (2*f),some (3*c),none,none],[some (e),none,none,some (2*b),none],[some (g),some (2*e),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD85,hD90,hD93]
    ring
  have hD95 : listDet 7 [[none,some (c),none,some (a),none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]] = -18*(a*d-b*c)*(a^2*d*e^2-3*a*b*c*e^2-a*c*d*e*f-2*a*d^2*e*h+2*a*d^2*f*g+2*b^2*c*e*g-3*b*c^2*e*f+4*b*c*d*e*h-2*c^2*d*f^2+2*c*d^2*f*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,none,some (2*d),some (2*b),none],[some (g),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (f),none,some (3*d),some (b),none,none],[some (h),some (2*f),some (3*c),some (a),none,none],[some (e),none,none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD78,hD94]
    ring
  have hD96 : listDet 7 [[none,some (c),none,none,none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,some (f),some (2*d),some (2*b),none],[some (g),some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,none,some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]] = -9*c*(a*d-b*c)*(2*a^2*e^2-4*a*b*e*g+4*a*c*e*f-5*a*d*e*h+a*d*f*g+2*b^2*g^2+b*c*e*h-5*b*c*f*g+4*b*d*g*h+2*c^2*f^2-4*c*d*f*h+2*d^2*h^2) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (f),some (2*d),some (2*b),none],[some (g),none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0 + (0))))))) = _
    simp only [hD67]
    ring
  have hD97 : listDet 8 [[some (c),some (d),none,some (a),some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (e),none,none,some (f),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]] = 9*(a*d-b*c)^2*(4*a^2*e^2-4*a*b*e*g+8*a*c*e*f-9*a*d*e*h+5*a*d*f*g+2*b^2*g^2+5*b*c*e*h-9*b*c*f*g+4*b*d*g*h+4*c^2*f^2-4*c*d*f*h+2*d^2*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 7 [[some (c),none,none,some (a),none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (f),none,some (2*d),some (2*b),none],[some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (d) * (listDet 7 [[none,none,none,some (a),none,none,none],[some (f),some (3*d),none,none,some (b),none,none],[some (h),some (3*c),none,none,some (a),none,none],[some (e),none,some (f),none,some (2*d),some (2*b),none],[some (g),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 7 [[none,some (c),none,some (a),none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 4 * (b) * (listDet 7 [[none,some (c),none,none,none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,some (f),some (2*d),some (2*b),none],[some (g),some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,none,some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0)))))))) = _
    simp only [hD58,hD68,hD95,hD96]
    ring
  have hD98 : listDet 5 [[some (3*c),none,some (a),none,none],[none,some (2*h),some (2*d),some (2*b),none],[none,none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 36*c*(a*d-b*c)*(2*a*g+c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (3*c) * (listDet 4 [[some (2*h),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[none,some (2*h),some (2*b),none],[none,none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD27,hD38]
    ring
  have hD99 : listDet 3 [[some (g),none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]] = 6*a*g^2 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (g) * (listDet 2 [[some (2*g),some (3*b)],[none,some (3*a)]])) + (0 + (0 + (0))) = _
    simp only [hD7]
    ring
  have hD100 : listDet 4 [[some (e),some (2*h),some (2*b),none],[some (g),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]] = -6*g*(2*a^2*e-2*a*b*g+a*d*h-b*c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (e) * (listDet 3 [[none,some (2*a),none],[some (2*g),some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*h) * (listDet 3 [[some (g),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[some (g),none,none],[none,some (2*g),some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD8,hD62,hD99]
    ring
  have hD101 : listDet 5 [[some (h),none,some (a),none,none],[some (e),some (2*h),some (2*d),some (2*b),none],[some (g),none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = -6*(2*a^3*e*g-2*a^2*b*g^2-3*a^2*d*g*h+3*a*b*c*g*h-2*a*c*d*h^2+2*b*c^2*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[some (2*h),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[some (2*g),none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (e),some (2*h),some (2*b),none],[some (g),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD27,hD100]
    ring
  have hD102 : listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,some (2*h),some (2*b),none],[some (g),none,none,some (2*a),none],[none,none,some (2*g),some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 18*c*g*(2*a^2*e-2*a*b*g+a*d*h-b*c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,some (2*h),some (2*b),none],[none,none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (e),some (2*h),some (2*b),none],[some (g),none,some (2*a),none],[none,some (2*g),some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD38,hD100]
    ring
  have hD103 : listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (2*h),some (2*d),some (2*b),none],[some (g),none,none,some (2*c),some (2*a),none],[none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]] = 18*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*f*g-3*a*d*g*h-b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (f) * (listDet 5 [[some (3*c),none,some (a),none,none],[none,some (2*h),some (2*d),some (2*b),none],[none,none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[some (h),none,some (a),none,none],[some (e),some (2*h),some (2*d),some (2*b),none],[some (g),none,some (2*c),some (2*a),none],[none,some (2*g),none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[some (h),some (3*c),none,none,none],[some (e),none,some (2*h),some (2*b),none],[some (g),none,none,some (2*a),none],[none,none,some (2*g),some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD98,hD101,hD102]
    ring
  have hD104 : listDet 7 [[none,none,none,some (a),none,none,none],[some (f),some (3*d),none,none,some (b),none,none],[some (h),some (3*c),none,none,some (a),none,none],[some (e),none,some (2*h),none,some (2*d),some (2*b),none],[some (g),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]] = -18*a*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*f*g-3*a*d*g*h-b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change 0 + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (2*h),some (2*d),some (2*b),none],[some (g),none,none,some (2*c),some (2*a),none],[none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD103]
    ring
  have hD105 : listDet 7 [[none,some (c),none,none,none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,some (2*h),some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (2*c),some (2*a),none],[none,none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,none,some (c),some (3*a)]] = -18*c*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*f*g-3*a*d*g*h-b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 6 [[some (f),some (3*d),none,some (b),none,none],[some (h),some (3*c),none,some (a),none,none],[some (e),none,some (2*h),some (2*d),some (2*b),none],[some (g),none,none,some (2*c),some (2*a),none],[none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0 + (0))))))) = _
    simp only [hD103]
    ring
  have hD106 : listDet 8 [[some (c),some (d),none,none,some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (e),none,none,some (2*h),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,none,some (2*e),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(2*a^3*d*e*g+2*a^2*b*c*e*g-2*a^2*b*d*g^2-2*a^2*c*d*e*h+12*a^2*c*d*f*g-3*a^2*d^2*g*h+2*a*b^2*c*g^2+6*a*b*c^2*e*h-8*a*b*c^2*f*g+2*a*b*c*d*g*h+8*a*c^2*d*f*h-2*a*c*d^2*h^2+b^2*c^2*g*h-4*b*c^3*f*h+2*b*c^2*d*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 7 [[some (c),none,none,some (a),none,none,none],[none,some (3*d),none,none,some (b),none,none],[some (2*f),some (3*c),none,none,some (a),none,none],[none,none,some (2*h),none,some (2*d),some (2*b),none],[some (2*e),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (d) * (listDet 7 [[none,none,none,some (a),none,none,none],[some (f),some (3*d),none,none,some (b),none,none],[some (h),some (3*c),none,none,some (a),none,none],[some (e),none,some (2*h),none,some (2*d),some (2*b),none],[some (g),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 4 * (b) * (listDet 7 [[none,some (c),none,none,none,none,none],[some (f),none,some (3*d),none,some (b),none,none],[some (h),some (2*f),some (3*c),none,some (a),none,none],[some (e),none,none,some (2*h),some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (2*c),some (2*a),none],[none,none,none,some (2*g),none,some (d),some (3*b)],[none,none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0)))))))) = _
    simp only [hD41,hD104,hD105]
    ring
  have hD107 : listDet 9 [[some (d),none,none,some (a),some (b),none,none,none,none],[some (c),some (d),none,none,some (a),some (b),none,none,none],[none,some (c),none,none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,none,some (a),none,none],[some (e),none,none,some (2*h),some (f),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,none,none,some (g),some (2*e),none,some (c),some (3*a)]] = -9*(a*d-b*c)^2*(4*a^3*e^2+8*a^2*c*e*f-17*a^2*d*e*h+25*a^2*d*f*g+6*a*b^2*g^2+17*a*b*c*e*h-25*a*b*c*f*g+10*a*b*d*g*h+4*a*c^2*f^2+8*a*c*d*f*h+4*a*d^2*h^2+2*b^2*c*g*h-8*b*c^2*f*h+2*b*c*d*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (d) * (listDet 8 [[some (d),none,none,some (a),some (b),none,none,none],[some (c),none,none,none,some (a),none,none,none],[none,some (3*d),none,none,none,some (b),none,none],[some (2*f),some (3*c),none,none,none,some (a),none,none],[none,none,some (2*h),some (f),none,some (2*d),some (2*b),none],[some (2*e),none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 8 [[some (c),some (d),none,some (a),some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (e),none,none,some (f),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 4 * (b) * (listDet 8 [[some (c),some (d),none,none,some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (e),none,none,some (2*h),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (2*g),none,none,some (d),some (3*b)],[none,none,none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))))))) = _
    simp only [hD43,hD97,hD106]
    ring
  have hD108 : listDet 1 [[none]] = 0 := by
    rw [listDet]
    change 0 + (0) = _
    ring
  have hD109 : listDet 2 [[none,some (3*b)],[none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*b) * (listDet 1 [[none]])) + (0)) = _
    simp only [hD108]
    ring
  have hD110 : listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*a) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD111 : listDet 3 [[none,some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (h) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD112 : listDet 4 [[some (2*g),some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]] = -6*g*(2*a^2*e-2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[some (h),some (2*a),none],[some (e),some (d),some (3*b)],[some (g),some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (f) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (h),none],[none,some (e),some (3*b)],[none,some (g),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD5,hD110,hD111]
    ring
  have hD113 : listDet 5 [[none,none,some (a),none,none],[some (2*g),some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]] = -6*a*g*(2*a^2*e-2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*g),some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD112]
    ring
  have hD114 : listDet 5 [[none,some (3*c),none,none,none],[some (2*g),none,some (f),some (2*b),none],[none,none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]] = 18*c*g*(2*a^2*e-2*a*b*g-a*d*h+b*c*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (2*g),some (f),some (2*b),none],[none,some (h),some (2*a),none],[none,some (e),some (d),some (3*b)],[none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD112]
    ring
  have hD115 : listDet 6 [[some (2*h),some (3*d),none,some (b),none,none],[none,some (3*c),none,some (a),none,none],[some (2*g),none,some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*e*h-a*d*g*h-3*b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 5 [[some (3*c),none,some (a),none,none],[none,some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[none,none,some (a),none,none],[some (2*g),some (f),some (2*d),some (2*b),none],[none,some (h),some (2*c),some (2*a),none],[none,some (e),none,some (d),some (3*b)],[none,some (g),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[none,some (3*c),none,none,none],[some (2*g),none,some (f),some (2*b),none],[none,none,some (h),some (2*a),none],[none,none,some (e),some (d),some (3*b)],[none,none,some (g),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD59,hD113,hD114]
    ring
  have hD116 : listDet 7 [[none,none,none,some (a),none,none,none],[some (2*h),some (3*d),none,none,some (b),none,none],[none,some (3*c),none,none,some (a),none,none],[some (2*g),none,some (f),none,some (2*d),some (2*b),none],[none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]] = -18*a*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*e*h-a*d*g*h-3*b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change 0 + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (2*h),some (3*d),none,some (b),none,none],[none,some (3*c),none,some (a),none,none],[some (2*g),none,some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD115]
    ring
  have hD117 : listDet 3 [[none,some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD118 : listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]] = 12*g*(2*a*b*e+a*d*f-b*c*f) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[some (2*f),some (2*a),none],[none,some (d),some (3*b)],[some (2*e),some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*f),none],[none,none,some (3*b)],[none,some (2*e),some (3*a)]])) + (0 + (0)))) = _
    simp only [hD17,hD117]
    ring
  have hD119 : listDet 5 [[none,none,some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]] = 12*a*g*(2*a*b*e+a*d*f-b*c*f) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD118]
    ring
  have hD120 : listDet 5 [[none,some (3*c),none,none,none],[some (2*g),none,none,some (2*b),none],[none,none,some (2*f),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]] = -36*c*g*(2*a*b*e+a*d*f-b*c*f) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*f),some (2*a),none],[none,none,some (d),some (3*b)],[none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))) = _
    simp only [hD118]
    ring
  have hD121 : listDet 6 [[some (2*h),some (3*d),none,some (b),none,none],[none,some (3*c),none,some (a),none,none],[some (2*g),none,none,some (2*d),some (2*b),none],[none,none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]] = -36*(a*d-b*c)*(2*a*b*e*g+a*d*f*g+4*b*c*e*h-b*c*f*g+2*c*d*f*h) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 5 [[some (3*c),none,some (a),none,none],[none,none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*d) * (listDet 5 [[none,none,some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,some (2*f),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[none,some (3*c),none,none,none],[some (2*g),none,none,some (2*b),none],[none,none,some (2*f),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,some (2*e),some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD73,hD119,hD120]
    ring
  have hD122 : listDet 3 [[none,some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*c) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD123 : listDet 4 [[some (2*g),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 12*c*g*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[some (2*c),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (2*d) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*c),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD25,hD110,hD122]
    ring
  have hD124 : listDet 3 [[none,some (2*e),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*e) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD125 : listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 12*e*g*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[some (2*e),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (2*e),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD30,hD124]
    ring
  have hD126 : listDet 5 [[none,some (2*f),some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,some (2*e),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 12*g*(a*d-b*c)*(a*e-2*c*f) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 4 [[some (2*g),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD123,hD125]
    ring
  have hD127 : listDet 3 [[none,none,none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (0 + (0 + (0))) = _
    ring
  have hD128 : listDet 4 [[some (2*g),none,some (2*b),none],[none,none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 0 := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,none,none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD36,hD127]
    ring
  have hD129 : listDet 5 [[none,some (2*f),some (3*c),none,none],[some (2*g),none,none,some (2*b),none],[none,some (2*e),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 36*c*e*g*(a*d-b*c) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (2*f) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (3*c) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,some (2*e),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD128,hD125]
    ring
  have hD130 : listDet 6 [[some (2*h),none,some (3*d),some (b),none,none],[none,some (2*f),some (3*c),some (a),none,none],[some (2*g),none,none,some (2*d),some (2*b),none],[none,some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]] = 36*(a*d-b*c)*(a*d*e*g-b*c*e*g+2*c*d*e*h-2*c*d*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 5 [[some (2*f),some (3*c),some (a),none,none],[none,none,some (2*d),some (2*b),none],[some (2*e),none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 2 * (3*d) * (listDet 5 [[none,some (2*f),some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,some (2*e),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[none,some (2*f),some (3*c),none,none],[some (2*g),none,none,some (2*b),none],[none,some (2*e),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD85,hD126,hD129]
    ring
  have hD131 : listDet 7 [[none,some (c),none,some (a),none,none,none],[some (2*h),none,some (3*d),none,some (b),none,none],[none,some (2*f),some (3*c),none,some (a),none,none],[some (2*g),none,none,none,some (2*d),some (2*b),none],[none,some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]] = -36*(a*d-b*c)*(a^2*d*e*g-3*a*b*c*e*g+2*a*c*d*e*h-3*a*c*d*f*g-4*b*c^2*e*h+b*c^2*f*g-2*c^2*d*f*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 6 [[some (2*h),some (3*d),none,some (b),none,none],[none,some (3*c),none,some (a),none,none],[some (2*g),none,none,some (2*d),some (2*b),none],[none,none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (2*h),none,some (3*d),some (b),none,none],[none,some (2*f),some (3*c),some (a),none,none],[some (2*g),none,none,some (2*d),some (2*b),none],[none,some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD121,hD130]
    ring
  have hD132 : listDet 7 [[none,some (c),none,none,none,none,none],[some (2*h),none,some (3*d),none,some (b),none,none],[none,some (2*f),some (3*c),none,some (a),none,none],[some (2*g),none,none,some (f),some (2*d),some (2*b),none],[none,some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,none,some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]] = -18*c*(a*d-b*c)*(2*a^2*e*g-2*a*b*g^2+4*a*c*e*h-a*d*g*h-3*b*c*g*h+2*c^2*f*h-2*c*d*h^2) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 6 [[some (2*h),some (3*d),none,some (b),none,none],[none,some (3*c),none,some (a),none,none],[some (2*g),none,some (f),some (2*d),some (2*b),none],[none,none,some (h),some (2*c),some (2*a),none],[none,none,some (e),none,some (d),some (3*b)],[none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0 + (0))))))) = _
    simp only [hD115]
    ring
  have hD133 : listDet 8 [[none,some (d),none,some (a),some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (2*h),none,some (3*d),none,none,some (b),none,none],[none,some (2*f),some (3*c),none,none,some (a),none,none],[some (2*g),none,none,some (f),none,some (2*d),some (2*b),none],[none,some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(4*a^3*d*e*g-8*a^2*b*c*e*g-2*a^2*b*d*g^2+8*a^2*c*d*e*h-6*a^2*c*d*f*g-a^2*d^2*g*h+2*a*b^2*c*g^2-12*a*b*c^2*e*h+2*a*b*c^2*f*g-2*a*b*c*d*g*h-2*a*c^2*d*f*h-2*a*c*d^2*h^2+3*b^2*c^2*g*h-2*b*c^3*f*h+2*b*c^2*d*h^2) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (d) * (listDet 7 [[none,none,none,some (a),none,none,none],[some (2*h),some (3*d),none,none,some (b),none,none],[none,some (3*c),none,none,some (a),none,none],[some (2*g),none,some (f),none,some (2*d),some (2*b),none],[none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,some (e),none,none,some (d),some (3*b)],[none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 7 [[none,some (c),none,some (a),none,none,none],[some (2*h),none,some (3*d),none,some (b),none,none],[none,some (2*f),some (3*c),none,some (a),none,none],[some (2*g),none,none,none,some (2*d),some (2*b),none],[none,some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 4 * (b) * (listDet 7 [[none,some (c),none,none,none,none,none],[some (2*h),none,some (3*d),none,some (b),none,none],[none,some (2*f),some (3*c),none,some (a),none,none],[some (2*g),none,none,some (f),some (2*d),some (2*b),none],[none,some (2*e),none,some (h),some (2*c),some (2*a),none],[none,none,none,some (e),none,some (d),some (3*b)],[none,none,none,some (g),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0)))))))) = _
    simp only [hD116,hD131,hD132]
    ring
  have hD134 : listDet 5 [[some (h),some (3*c),some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = -18*c*(a*d-b*c)*(c*e-d*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (h) * (listDet 4 [[none,some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (e),some (2*d),some (2*b),none],[some (g),some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (e),none,some (2*b),none],[some (g),none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD80,hD87,hD92]
    ring
  have hD135 : listDet 5 [[none,some (3*c),some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = -36*c^2*g*(a*d-b*c) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (3*c) * (listDet 4 [[some (2*g),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD123,hD128]
    ring
  have hD136 : listDet 3 [[none,some (g),none],[none,none,some (3*b)],[none,none,some (3*a)]] = 0 := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (g) * (listDet 2 [[none,some (3*b)],[none,some (3*a)]])) + (0 + (0))) = _
    simp only [hD109]
    ring
  have hD137 : listDet 4 [[some (2*g),some (e),some (2*b),none],[none,some (g),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]] = 6*g^2*(a*d-b*c) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*g) * (listDet 3 [[some (g),some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (e) * (listDet 3 [[none,some (2*a),none],[none,some (d),some (3*b)],[none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (2*b) * (listDet 3 [[none,some (g),none],[none,none,some (3*b)],[none,none,some (3*a)]])) + (0 + (0)))) = _
    simp only [hD62,hD110,hD136]
    ring
  have hD138 : listDet 5 [[none,some (h),some (a),none,none],[some (2*g),some (e),some (2*d),some (2*b),none],[none,some (g),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 6*g*(a*d-b*c)*(a*g-2*c*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (h) * (listDet 4 [[some (2*g),some (2*d),some (2*b),none],[none,some (2*c),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (a) * (listDet 4 [[some (2*g),some (e),some (2*b),none],[none,some (g),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD123,hD137]
    ring
  have hD139 : listDet 5 [[none,some (h),some (3*c),none,none],[some (2*g),some (e),none,some (2*b),none],[none,some (g),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]] = 18*c*g^2*(a*d-b*c) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (h) * (listDet 4 [[some (2*g),none,some (2*b),none],[none,none,some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (3*c) * (listDet 4 [[some (2*g),some (e),some (2*b),none],[none,some (g),some (2*a),none],[none,none,some (d),some (3*b)],[none,none,some (c),some (3*a)]])) + (0 + (0 + (0))))) = _
    simp only [hD128,hD137]
    ring
  have hD140 : listDet 6 [[some (2*h),some (f),some (3*d),some (b),none,none],[none,some (h),some (3*c),some (a),none,none],[some (2*g),some (e),none,some (2*d),some (2*b),none],[none,some (g),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]] = 18*(a*d-b*c)*(a*d*g^2-b*c*g^2-2*c^2*e*h+2*c^2*f*g) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (2*h) * (listDet 5 [[some (h),some (3*c),some (a),none,none],[some (e),none,some (2*d),some (2*b),none],[some (g),none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (f) * (listDet 5 [[none,some (3*c),some (a),none,none],[some (2*g),none,some (2*d),some (2*b),none],[none,none,some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (3*d) * (listDet 5 [[none,some (h),some (a),none,none],[some (2*g),some (e),some (2*d),some (2*b),none],[none,some (g),some (2*c),some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 3 * (b) * (listDet 5 [[none,some (h),some (3*c),none,none],[some (2*g),some (e),none,some (2*b),none],[none,some (g),none,some (2*a),none],[none,none,none,some (d),some (3*b)],[none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0)))))) = _
    simp only [hD134,hD135,hD138,hD139]
    ring
  have hD141 : listDet 7 [[none,none,none,some (a),none,none,none],[some (2*h),some (f),some (3*d),none,some (b),none,none],[none,some (h),some (3*c),none,some (a),none,none],[some (2*g),some (e),none,none,some (2*d),some (2*b),none],[none,some (g),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]] = -18*a*(a*d-b*c)*(a*d*g^2-b*c*g^2-2*c^2*e*h+2*c^2*f*g) := by
    rw [listDet]
    change 0 + (0 + (0 + (((-1 : ℝ) ^ 3 * (a) * (listDet 6 [[some (2*h),some (f),some (3*d),some (b),none,none],[none,some (h),some (3*c),some (a),none,none],[some (2*g),some (e),none,some (2*d),some (2*b),none],[none,some (g),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0))))))) = _
    simp only [hD140]
    ring
  have hD142 : listDet 7 [[none,none,some (c),none,none,none,none],[some (2*h),some (f),none,some (3*d),some (b),none,none],[none,some (h),some (2*f),some (3*c),some (a),none,none],[some (2*g),some (e),none,none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,none,none,some (c),some (3*a)]] = 18*c*(a*d-b*c)*(a*d*g^2-b*c*g^2-2*c^2*e*h+2*c^2*f*g) := by
    rw [listDet]
    change 0 + (0 + (((-1 : ℝ) ^ 2 * (c) * (listDet 6 [[some (2*h),some (f),some (3*d),some (b),none,none],[none,some (h),some (3*c),some (a),none,none],[some (2*g),some (e),none,some (2*d),some (2*b),none],[none,some (g),none,some (2*c),some (2*a),none],[none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))))) = _
    simp only [hD140]
    ring
  have hD143 : listDet 8 [[none,some (c),some (d),none,some (b),none,none,none],[none,none,some (c),none,some (a),none,none,none],[some (2*h),some (f),none,some (3*d),none,some (b),none,none],[none,some (h),some (2*f),some (3*c),none,some (a),none,none],[some (2*g),some (e),none,none,none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (2*e),none,some (c),some (3*a)]] = 18*(a*d-b*c)*(2*a^2*c*d*e*g-a^2*d^2*g^2-6*a*b*c^2*e*g+2*a*b*c*d*g^2+6*a*c^2*d*e*h-8*a*c^2*d*f*g-b^2*c^2*g^2-10*b*c^3*e*h+4*b*c^3*f*g-4*c^3*d*f*h) := by
    rw [listDet]
    change 0 + (((-1 : ℝ) ^ 1 * (c) * (listDet 7 [[none,some (c),none,some (a),none,none,none],[some (2*h),none,some (3*d),none,some (b),none,none],[none,some (2*f),some (3*c),none,some (a),none,none],[some (2*g),none,none,none,some (2*d),some (2*b),none],[none,some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 2 * (d) * (listDet 7 [[none,none,none,some (a),none,none,none],[some (2*h),some (f),some (3*d),none,some (b),none,none],[none,some (h),some (3*c),none,some (a),none,none],[some (2*g),some (e),none,none,some (2*d),some (2*b),none],[none,some (g),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (((-1 : ℝ) ^ 4 * (b) * (listDet 7 [[none,none,some (c),none,none,none,none],[some (2*h),some (f),none,some (3*d),some (b),none,none],[none,some (h),some (2*f),some (3*c),some (a),none,none],[some (2*g),some (e),none,none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (2*c),some (2*a),none],[none,none,none,none,none,some (d),some (3*b)],[none,none,none,none,none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0)))))))) = _
    simp only [hD131,hD141,hD142]
    ring
  have hD144 : listDet 9 [[some (c),some (d),none,none,some (b),none,none,none,none],[none,some (c),some (d),none,some (a),some (b),none,none,none],[none,none,some (c),none,none,some (a),none,none,none],[some (2*h),some (f),none,some (3*d),none,none,some (b),none,none],[none,some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (2*g),some (e),none,none,some (f),none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,none,some (g),some (2*e),none,some (c),some (3*a)]] = 9*(a*d-b*c)^2*(4*a^2*c*e^2-8*a^2*d*e*g+8*a*b*c*e*g+2*a*b*d*g^2+8*a*c^2*e*f-25*a*c*d*e*h+17*a*c*d*f*g+2*a*d^2*g*h+4*b^2*c*g^2+25*b*c^2*e*h-17*b*c^2*f*g+10*b*c*d*g*h+4*c^3*f^2+6*c*d^2*h^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (c) * (listDet 8 [[some (c),some (d),none,some (a),some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (e),none,none,some (f),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (((-1 : ℝ) ^ 1 * (d) * (listDet 8 [[none,some (d),none,some (a),some (b),none,none,none],[none,some (c),none,none,some (a),none,none,none],[some (2*h),none,some (3*d),none,none,some (b),none,none],[none,some (2*f),some (3*c),none,none,some (a),none,none],[some (2*g),none,none,some (f),none,some (2*d),some (2*b),none],[none,some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (((-1 : ℝ) ^ 4 * (b) * (listDet 8 [[none,some (c),some (d),none,some (b),none,none,none],[none,none,some (c),none,some (a),none,none,none],[some (2*h),some (f),none,some (3*d),none,some (b),none,none],[none,some (h),some (2*f),some (3*c),none,some (a),none,none],[some (2*g),some (e),none,none,none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (2*f),some (2*c),some (2*a),none],[none,none,none,none,none,none,some (d),some (3*b)],[none,none,none,none,some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0))))))))) = _
    simp only [hD97,hD133,hD143]
    ring
  have hD145 : listDet 10 (c1CubicSparseList a b c d e f g h) = 9*(a*d-b*c)^3*(25*((a*d-b*c)*(e*h-f*g))-4*(a*e+b*g+c*f+d*h)^2) := by
    rw [listDet]
    change ((-1 : ℝ) ^ 0 * (d) * (listDet 9 [[some (d),none,none,some (a),some (b),none,none,none,none],[some (c),some (d),none,none,some (a),some (b),none,none,none],[none,some (c),none,none,none,some (a),none,none,none],[some (f),none,some (3*d),none,none,none,some (b),none,none],[some (h),some (2*f),some (3*c),none,none,none,some (a),none,none],[some (e),none,none,some (2*h),some (f),none,some (2*d),some (2*b),none],[some (g),some (2*e),none,none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,some (2*g),some (e),none,none,some (d),some (3*b)],[none,none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (((-1 : ℝ) ^ 4 * (b) * (listDet 9 [[some (c),some (d),none,none,some (b),none,none,none,none],[none,some (c),some (d),none,some (a),some (b),none,none,none],[none,none,some (c),none,none,some (a),none,none,none],[some (2*h),some (f),none,some (3*d),none,none,some (b),none,none],[none,some (h),some (2*f),some (3*c),none,none,some (a),none,none],[some (2*g),some (e),none,none,some (f),none,some (2*d),some (2*b),none],[none,some (g),some (2*e),none,some (h),some (2*f),some (2*c),some (2*a),none],[none,none,none,none,some (e),none,none,some (d),some (3*b)],[none,none,none,none,some (g),some (2*e),none,some (c),some (3*a)]])) + (0 + (0 + (0 + (0 + (0 + (0)))))))))) = _
    simp only [hD107,hD144]
    ring
  exact hD145

/-- Lexicographic order of the even cubic monomials. -/
def c1CubicEven : Fin 10 → Fin 4 → Fin 4 :=
  ![![0,0,0,3],
    ![0,0,1,2],
    ![0,0,2,1],
    ![0,0,3,0],
    ![0,2,0,1],
    ![0,2,1,0],
    ![1,1,0,1],
    ![1,1,1,0],
    ![2,0,0,1],
    ![2,0,1,0]]
private theorem c1_even_image :
    (univ : Finset (Fin 10)).image c1CubicEven = c1CubicIndices false := by
  decide

/-- Lexicographic order of the odd cubic monomials. -/
def c1CubicOdd : Fin 10 → Fin 4 → Fin 4 :=
  ![![0,1,0,2],
    ![0,1,1,1],
    ![0,1,2,0],
    ![0,3,0,0],
    ![1,0,0,2],
    ![1,0,1,1],
    ![1,0,2,0],
    ![1,2,0,0],
    ![2,1,0,0],
    ![3,0,0,0]]
private theorem c1_odd_image :
    (univ : Finset (Fin 10)).image c1CubicOdd = c1CubicIndices true := by
  decide

private theorem c1_odd_injective : Function.Injective c1CubicOdd := by
  intro i j h
  have H : ∀ i j : Fin 10, c1CubicOdd i = c1CubicOdd j → i = j := by decide
  exact H i j h

private theorem cubic_exp_val (u : Fin 4 → Fin 4) (i : Fin 4) :
    c1CubicExponent u i = (u i).val := by
  exact congrFun ((Finsupp.equivFunOnFinite : (Fin 4 →₀ ℕ) ≃ (Fin 4 → ℕ)).apply_symm_apply
    (fun j => (u j).val)) i

private theorem cubic_shift_iff (u v : Fin 4 → Fin 4) (i j : Fin 4) :
    c1CubicExponent u - Finsupp.single i 1 + Finsupp.single j 1 = c1CubicExponent v ↔
      ∀ t : Fin 4, (u t).val - (if i = t then 1 else 0) +
        (if j = t then 1 else 0) = (v t).val := by
  rw [Finsupp.ext_iff]
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,cubic_exp_val]

private theorem cubic_matrix_coeff (A : Fin 4 → Fin 4 → ℝ) (u v : Fin 4 → Fin 4) :
    (c1Homological A (monomial (c1CubicExponent u) 1)).coeff (c1CubicExponent v) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if ∀ t : Fin 4, (u t).val - (if i = t then 1 else 0) +
          (if j = t then 1 else 0) = (v t).val then (u i).val * A i j else 0 := by
  rw [c1_homological_monomial]
  simp only [coeff_sum,coeff_monomial,cubic_shift_iff,cubic_exp_val,one_mul]

def c1OffDiagonal (a b c d e f g h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,0,a,b;0,0,c,d;e,f,0,0;g,h,0,0]

set_option maxHeartbeats 0 in
/-- The sparse table agrees with the polynomial rule in every one of its
100 entries. -/
theorem c1_cubic_block_entry (a b c d e f g h : ℝ) (i j : Fin 10) :
    (c1Homological (fun i j => c1OffDiagonal a b c d e f g h i j)
      (monomial (c1CubicExponent (c1CubicOdd j)) 1)).coeff (c1CubicExponent (c1CubicEven i)) =
      c1CubicBlockMatrix a b c d e f g h i j := by
  rw [cubic_matrix_coeff]
  fin_cases i <;> fin_cases j <;>
    norm_num [c1CubicBlockMatrix,c1CubicSparse,c1OffDiagonal,c1CubicOdd,c1CubicEven,
      Fin.sum_univ_succ,Fin.forall_fin_succ,Matrix.cons_val,Matrix.of_apply,getSparse,c1CubicSparseList]

/-- The physical C1 coefficient array in the explicit ten-element orders. -/
def c1PhysicalCubicMatrix (k l : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j => c1CubicMatrixEntry k l (c1CubicEven i) (c1CubicOdd j)

theorem c1_physical_off_diagonal {k l : ℝ} (hz : CollisionFree (kite k l)) :
    let A := c1PhysicalMatrix k l
    (A : Matrix (Fin 4) (Fin 4) ℝ) =
      c1OffDiagonal (A 0 2) (A 0 3) (A 1 2) (A 1 3) (A 2 0) (A 2 1) (A 3 0) (A 3 1) := by
  dsimp only
  ext i j
  have h := c1_physical_matrix_reflection hz i j
  fin_cases i <;> fin_cases j <;>
    norm_num [c1OffDiagonal,c1ReflectionSign,Matrix.cons_val,Matrix.of_apply] at h ⊢ <;> linarith

theorem c1_physical_cubic_det_nonzero {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hD : 0 < c1ReducedDet k l) (hR : 0 < 25*c1ReducedDet k l - 4*c1ReducedTrace k l ^ 2) :
    (c1PhysicalCubicMatrix k l).det ≠ 0 := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  let A := c1PhysicalMatrix k l
  let a := A 0 2; let b := A 0 3; let c := A 1 2; let d := A 1 3
  let e := A 2 0; let f := A 2 1; let g := A 3 0; let h := A 3 1
  have hM : c1PhysicalCubicMatrix k l = c1CubicBlockMatrix a b c d e f g h := by
    ext i j
    have eqA := c1_physical_off_diagonal hz
    change (A : Matrix (Fin 4) (Fin 4) ℝ) = c1OffDiagonal a b c d e f g h at eqA
    change (c1Homological A (monomial (c1CubicExponent (c1CubicOdd j)) 1)).coeff _ = _
    have eqF : A = (fun u v => c1OffDiagonal a b c d e f g h u v) := by
      funext u v
      exact congrFun (congrFun eqA u) v
    rw [eqF,c1_cubic_block_entry]
  have inv := c1_physical_block_invariants hk hl
  have hT : c1ReducedTrace k l = -(a*e+b*g+c*f+d*h) := by
    have tmp := inv.1
    change c1ReducedTrace k l = -(a*e+b*g)-(c*f+d*h) at tmp
    rw [tmp]
    ring
  have hDD : c1ReducedDet k l = (a*d-b*c)*(e*h-f*g) := by
    have tmp := inv.2.1
    change c1ReducedDet k l = (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) at tmp
    rw [tmp]
    ring
  have hB : a*d-b*c ≠ 0 := by
    intro hZero
    simp only [hDD,hZero,zero_mul] at hD
    exact (lt_irrefl 0) hD
  have hC : 25*((a*d-b*c)*(e*h-f*g))-4*(a*e+b*g+c*f+d*h)^2 ≠ 0 := by
    rw [← hDD]
    rw [hT,neg_sq] at hR
    exact hR.ne'
  rw [hM,c1_cubic_block_det]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hB)) hC

/-- There is an exact odd cubic generator, even at an imaginary collision,
whenever the two signed polynomial margins hold. No simple-eigenbasis
assumption is needed. -/
theorem c1_cubic_generator_exists {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hD : 0 < c1ReducedDet k l) (hR : 0 < 25*c1ReducedDet k l - 4*c1ReducedTrace k l ^ 2) :
    ∃ P : C1Poly, P.IsHomogeneous 3 ∧ c1ReflectionSubst P = -P ∧
      c1Homological (c1PhysicalMatrix k l) P = c1EnergyHomogeneous (kiteCirculation k l) k l 3 := by
  classical
  let K := c1PhysicalCubicMatrix k l
  let H := c1EnergyHomogeneous (kiteCirculation k l) k l 3
  let r := fun i => H.coeff (c1CubicExponent (c1CubicEven i))
  let w := K⁻¹ *ᵥ r
  have hw : K *ᵥ w = r := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K
      (isUnit_iff_ne_zero.mpr (c1_physical_cubic_det_nonzero hk hl hD hR)),Matrix.one_mulVec]
  let x := fun u : Fin 4 → Fin 4 => ∑ j : Fin 10, if c1CubicOdd j = u then w j else 0
  have hodd (i : Fin 10) : x (c1CubicOdd i) = w i := by
    simp [x,c1_odd_injective.eq_iff]
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  refine ⟨c1CubicGenerator x,c1_cubic_generator_homogeneous x,c1_cubic_generator_odd x,
    (c1_cubic_matrix_iff hz x).mpr ?_⟩
  intro u hu
  rw [← c1_even_image] at hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  rw [← c1_odd_image,sum_image (fun _ _ _ _ h => c1_odd_injective h)]
  simp only [hodd]
  have ri := congrFun hw i
  change (∑ j : Fin 10, c1CubicMatrixEntry k l (c1CubicEven i) (c1CubicOdd j) * w j) = _ at ri
  simpa only [mul_comm] using ri

/-- Invertibility of the coefficient matrix makes the odd generator unique. -/
theorem c1_cubic_generator_unique {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hD : 0 < c1ReducedDet k l) (hR : 0 < 25*c1ReducedDet k l - 4*c1ReducedTrace k l ^ 2)
    {P Q : C1Poly} (hP : P.IsHomogeneous 3) (hQ : Q.IsHomogeneous 3)
    (rP : c1ReflectionSubst P = -P) (rQ : c1ReflectionSubst Q = -Q)
    (h : c1Homological (c1PhysicalMatrix k l) P = c1Homological (c1PhysicalMatrix k l) Q) :
    P = Q := by
  classical
  let K := c1PhysicalCubicMatrix k l
  let x := fun j => P.coeff (c1CubicExponent (c1CubicOdd j))
  let y := fun j => Q.coeff (c1CubicExponent (c1CubicOdd j))
  have hXY : K *ᵥ x = K *ᵥ y := by
    funext i
    have hrow (R : C1Poly) (hR₃ : R.IsHomogeneous 3) (hRo : c1ReflectionSubst R = -R) :
        (c1Homological (c1PhysicalMatrix k l) R).coeff (c1CubicExponent (c1CubicEven i)) =
          (K *ᵥ (fun j => R.coeff (c1CubicExponent (c1CubicOdd j)))) i := by
      conv_lhs => rw [← c1_odd_cubic_reconstruct hR₃ hRo]
      rw [c1_cubic_matrix_eval,← c1_odd_image,sum_image (fun _ _ _ _ h => c1_odd_injective h)]
      simp only [K,c1PhysicalCubicMatrix,mulVec,dotProduct,of_apply,mul_comm]
    change (K *ᵥ (fun j => P.coeff (c1CubicExponent (c1CubicOdd j)))) i =
      (K *ᵥ (fun j => Q.coeff (c1CubicExponent (c1CubicOdd j)))) i
    rw [← hrow P hP rP,← hrow Q hQ rQ,h]
  have eq := congrArg (fun v => K⁻¹ *ᵥ v) hXY
  simp only [mulVec_mulVec,Matrix.nonsing_inv_mul K
    (isUnit_iff_ne_zero.mpr (c1_physical_cubic_det_nonzero hk hl hD hR)),one_mulVec] at eq
  rw [← c1_odd_cubic_reconstruct hP rP, ← c1_odd_cubic_reconstruct hQ rQ]
  unfold c1CubicGenerator
  rw [← c1_odd_image,sum_image (fun _ _ _ _ h => c1_odd_injective h),
    sum_image (fun _ _ _ _ h => c1_odd_injective h)]
  refine sum_congr rfl fun j _ => congrArg (monomial (c1CubicExponent (c1CubicOdd j))) (congrFun eq j)

end
end KiteDynamics
