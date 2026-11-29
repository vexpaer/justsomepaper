import A37Carleman.ConcreteHierarchy

/-!
# Tensor coordinate changes for general diagonalizable linear parts

The ordered tensor-power matrices implement the same linear change of
basis at every retained degree, including the pair-index convention of
the quadratic coefficient. This is independent of the spectral estimates.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

def tensorPowerMatrix (Q : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    Matrix (Fin j → Fin N) (Fin j → Fin N) ℂ :=
  fun i w => ∏ p : Fin j, Q (i p) (w p)

def pairCoordinateMatrix (Q : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun i w => Q i.1 w.1 * Q i.2 w.2

theorem tensorPowerMatrix_mul (Q R : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    tensorPowerMatrix Q j * tensorPowerMatrix R j = tensorPowerMatrix (Q * R) j := by
  classical
  ext i w
  change (∑ v : Fin j → Fin N, (∏ p : Fin j, Q (i p) (v p)) *
      (∏ p : Fin j, R (v p) (w p))) =
    ∏ p : Fin j, ∑ a : Fin N, Q (i p) a * R a (w p)
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun p : Fin j => fun a : Fin N =>
    Q (i p) a * R a (w p))).symm

theorem tensorPowerMatrix_mulVec (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) (j : ℕ) :
    (tensorPowerMatrix Q j).mulVec (tensorPower x j) = tensorPower (Q.mulVec x) j := by
  classical
  funext i
  change (∑ v : Fin j → Fin N, (∏ p : Fin j, Q (i p) (v p)) *
      (∏ p : Fin j, x (v p))) =
    ∏ p : Fin j, ∑ a : Fin N, Q (i p) a * x a
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun p : Fin j => fun a : Fin N => Q (i p) a * x a)).symm

theorem tensorPowerMatrix_one (j : ℕ) :
    tensorPowerMatrix (1 : Matrix (Fin N) (Fin N) ℂ) j = 1 := by
  classical
  ext i w
  change (∏ p : Fin j, (1 : Matrix (Fin N) (Fin N) ℂ) (i p) (w p)) = _
  simp only [Matrix.one_apply]
  by_cases h : i = w
  · subst w
    simp
  · rw [if_neg h]
    have hn : ∃ p : Fin j, i p ≠ w p := by
      by_contra! he
      exact h (funext he)
    obtain ⟨p,hp⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

theorem pairCoordinateMatrix_mul (Q R : Matrix (Fin N) (Fin N) ℂ) :
    pairCoordinateMatrix Q * pairCoordinateMatrix R = pairCoordinateMatrix (Q*R) := by
  classical
  ext i w
  change (∑ p : Fin N × Fin N, (Q i.1 p.1 * Q i.2 p.2) *
      (R p.1 w.1 * R p.2 w.2)) =
    (∑ a : Fin N, Q i.1 a * R a w.1) * (∑ b : Fin N, Q i.2 b * R b w.2)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pairCoordinateMatrix_one :
    pairCoordinateMatrix (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  classical
  ext i w
  change (1 : Matrix (Fin N) (Fin N) ℂ) i.1 w.1 *
    (1 : Matrix (Fin N) (Fin N) ℂ) i.2 w.2 = _
  simp only [Matrix.one_apply]
  by_cases h : i.1 = w.1 <;> by_cases h' : i.2 = w.2
  · simp [h,h',Prod.ext h h']
  · have he : i ≠ w := fun e => h' (congrArg Prod.snd e)
    simp [h,h',he]
  · have he : i ≠ w := fun e => h (congrArg Prod.fst e)
    simp [h,h',he]
  · have he : i ≠ w := fun e => h (congrArg Prod.fst e)
    simp [h,h',he]

theorem pairCoordinateMatrix_mulVec (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) :
    (pairCoordinateMatrix Q).mulVec (fun p => x p.1 * x p.2) =
      fun p => (Q.mulVec x) p.1 * (Q.mulVec x) p.2 := by
  classical
  funext i
  change (∑ p : Fin N × Fin N, (Q i.1 p.1 * Q i.2 p.2) * (x p.1 * x p.2)) =
    (∑ a : Fin N, Q i.1 a * x a) * (∑ b : Fin N, Q i.2 b * x b)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Arbitrary (not necessarily diagonal) linear part of the Carleman hierarchy. -/
noncomputable def linearInsertionBlock (A : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    Matrix (Fin j → Fin N) (Fin j → Fin N) ℂ :=
  fun i w => ∑ r : Fin j, ∑ a : Fin N,
    if w = Function.update i r a then A (i r) a else 0

theorem linearInsertionBlock_mulVec (A : Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
    (v : (Fin j → Fin N) → ℂ) (i : Fin j → Fin N) :
    (linearInsertionBlock A j).mulVec v i =
      ∑ r : Fin j, ∑ a : Fin N, A (i r) a * v (Function.update i r a) := by
  classical
  simp only [linearInsertionBlock, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Function.update i r a)]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

theorem tensorPowerMatrix_update_entry (Q : Matrix (Fin N) (Fin N) ℂ)
    {j : ℕ} (i w : Fin j → Fin N) (r : Fin j) (a : Fin N) :
    tensorPowerMatrix Q j (Function.update i r a) w =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, Q (i p) (w p)) * Q a (w r) := by
  classical
  unfold tensorPowerMatrix
  rw [← Finset.prod_erase_mul Finset.univ
    (fun p : Fin j => Q (Function.update i r a p) (w p)) (Finset.mem_univ r)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]

/-- The ordinary linear Carleman block is conjugate to the spectral block. -/
theorem linearInsertionBlock_coordinateChange
    (A Q : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hA : A*Q = Q*Matrix.diagonal lam) (j : ℕ) :
    linearInsertionBlock A j * tensorPowerMatrix Q j =
      tensorPowerMatrix Q j * spectralBlock lam j := by
  classical
  ext i w
  change (linearInsertionBlock A j).mulVec (fun v => tensorPowerMatrix Q j v w) i = _
  rw [linearInsertionBlock_mulVec, spectralBlock, Matrix.mul_diagonal]
  have hA' (a b : Fin N) : ∑ c : Fin N, A a c * Q c b = Q a b * lam b := by
    have h := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ => X a b) hA
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    exact h
  calc
    _ = ∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, Q (i p) (w p)) *
      (∑ a : Fin N, A (i r) a * Q a (w r)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [tensorPowerMatrix_update_entry]
      ring
    _ = ∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, Q (i p) (w p)) *
        (Q (i r) (w r) * lam (w r)) := by simp_rw [hA']
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      unfold tensorPowerMatrix
      rw [← Finset.prod_erase_mul Finset.univ
        (fun p : Fin j => Q (i p) (w p)) (Finset.mem_univ r)]
      ring

end A37Carleman
