import A37Carleman.QuadraticCoordinateChange
import A37Carleman.TruncatedODE
import A37Carleman.VariationConstants
import A37Carleman.FactorizedProjection

/-!
# General Carleman action and change of basis on all finite coordinates

The original block-bidiagonal linear system is defined using the arbitrary
linear and quadratic insertion matrices. The tensor powers of Q implement
the similarity to the concrete eigen-coordinate system.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N k : ℕ}

noncomputable def generalTruncatedAction
    (A : Matrix (Fin N) (Fin N) ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (y : TruncatedIndex N k → ℂ) : TruncatedIndex N k → ℂ :=
  fun i => (linearInsertionBlock A (i.1.val+1)).mulVec
      (fun w => y ⟨i.1,w⟩) i.2 +
    if h : i.1.val+1 < k then
      (quadraticBlock F (i.1.val+1)).mulVec
        (fun w => y ⟨⟨i.1.val+1,h⟩,w⟩) i.2
    else 0

def tensorCoordinateMap (Q : Matrix (Fin N) (Fin N) ℂ)
    (y : TruncatedIndex N k → ℂ) : TruncatedIndex N k → ℂ :=
  fun i => (tensorPowerMatrix Q (i.1.val+1)).mulVec
    (fun w => y ⟨i.1,w⟩) i.2

theorem tensorCoordinateMap_mul (Q R : Matrix (Fin N) (Fin N) ℂ)
    (y : TruncatedIndex N k → ℂ) :
    tensorCoordinateMap Q (tensorCoordinateMap R y) = tensorCoordinateMap (Q*R) y := by
  funext i
  change (tensorPowerMatrix Q (i.1.val+1)).mulVec
    ((tensorPowerMatrix R (i.1.val+1)).mulVec (fun w => y ⟨i.1,w⟩)) i.2 = _
  rw [Matrix.mulVec_mulVec, tensorPowerMatrix_mul]
  rfl

theorem tensorCoordinateMap_one (y : TruncatedIndex N k → ℂ) :
    tensorCoordinateMap (1 : Matrix (Fin N) (Fin N) ℂ) y = y := by
  funext i
  unfold tensorCoordinateMap
  rw [tensorPowerMatrix_one, Matrix.one_mulVec]

theorem tensorCoordinateMap_lift (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin N → ℂ) (k : ℕ) :
    tensorCoordinateMap Q (truncatedTensorState x k) =
      truncatedTensorState (Q.mulVec x) k := by
  funext i
  change (tensorPowerMatrix Q (i.1.val+1)).mulVec (tensorPower x (i.1.val+1)) i.2 = _
  rw [tensorPowerMatrix_mulVec]
  rfl

theorem tensorCoordinateMap_first (Q : Matrix (Fin N) (Fin N) ℂ)
    (n : ℕ) (y : TruncatedIndex N (n+1) → ℂ) (a : Fin N) :
    tensorCoordinateMap Q y (firstTensorIndex n a) =
      Q.mulVec (fun b => y (firstTensorIndex n b)) a := by
  classical
  change (∑ v : Fin 1 → Fin N, (∏ p : Fin 1, Q a (v p)) *
    y ⟨⟨0,Nat.zero_lt_succ n⟩,v⟩) =
      ∑ b : Fin N, Q a b * y (firstTensorIndex n b)
  simp only [Fin.prod_univ_one]
  let f := fun b : Fin N => Q a b * y (firstTensorIndex n b)
  have h : (∑ v : Fin 1 → Fin N, Q a (v 0) * y ⟨⟨0,Nat.zero_lt_succ n⟩,v⟩) =
      ∑ v : Fin 1 → Fin N, f (tupleOneEquiv v) := by
    apply Finset.sum_congr rfl
    intro v _
    have hv : (fun _ : Fin 1 => v 0) = v := by
      funext p
      have hp : p = 0 := Subsingleton.elim _ _
      rw [hp]
    change Q a (v 0) * y ⟨⟨0,Nat.zero_lt_succ n⟩,v⟩ =
      Q a (v 0) * y ⟨⟨0,Nat.zero_lt_succ n⟩,fun _ => v 0⟩
    rw [hv]
  rw [h, tupleOneEquiv.bijective.sum_comp f]
  rfl

/-- The concrete finite spectral matrix has precisely its diagonal and
successor-degree action on every coordinate. -/
theorem truncatedCarleman_action_blocks (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (y : TruncatedIndex N k → ℂ) (i : TruncatedIndex N k) :
    (truncatedCarlemanMatrix lam F k).mulVec y i =
      (spectralBlock lam (i.1.val+1)).mulVec (fun w => y ⟨i.1,w⟩) i.2 +
      if h : i.1.val+1 < k then
        (quadraticBlock F (i.1.val+1)).mulVec (fun w => y ⟨⟨i.1.val+1,h⟩,w⟩) i.2
      else 0 := by
  rw [truncatedCarleman_mulVec_apply, spectralBlock_apply_mulVec]
  rfl

theorem generalTruncatedAction_coordinateChange
    (A Q : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (F G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (hF : F*pairCoordinateMatrix Q = Q*G)
    (y : TruncatedIndex N k → ℂ) :
    generalTruncatedAction A F (tensorCoordinateMap Q y) =
      tensorCoordinateMap Q ((truncatedCarlemanMatrix lam G k).mulVec y) := by
  funext i
  let a := i.1.val+1
  let v : (Fin a → Fin N) → ℂ := fun w => y ⟨i.1,w⟩
  have hlin :
      (linearInsertionBlock A a).mulVec ((tensorPowerMatrix Q a).mulVec v) =
      (tensorPowerMatrix Q a).mulVec ((spectralBlock lam a).mulVec v) := by
    rw [Matrix.mulVec_mulVec, linearInsertionBlock_coordinateChange A Q lam hA,
      ← Matrix.mulVec_mulVec]
  by_cases hi : i.1.val+1 < k
  · let u : (Fin (a+1) → Fin N) → ℂ := fun w => y ⟨⟨i.1.val+1,hi⟩,w⟩
    have hquad :
        (quadraticBlock F a).mulVec ((tensorPowerMatrix Q (a+1)).mulVec u) =
        (tensorPowerMatrix Q a).mulVec ((quadraticBlock G a).mulVec u) := by
      rw [Matrix.mulVec_mulVec, quadraticBlock_coordinateChange F G Q hF,
        ← Matrix.mulVec_mulVec]
    have hblock : (fun w : Fin a → Fin N =>
        (truncatedCarlemanMatrix lam G k).mulVec y ⟨i.1,w⟩) =
        fun w => (spectralBlock lam a).mulVec v w + (quadraticBlock G a).mulVec u w := by
      funext w
      rw [truncatedCarleman_action_blocks]
      rw [dif_pos hi]
      rfl
    change (linearInsertionBlock A a).mulVec ((tensorPowerMatrix Q a).mulVec v) i.2 +
      (if h : i.1.val+1 < k then
        (quadraticBlock F a).mulVec (fun w =>
          tensorCoordinateMap Q y ⟨⟨i.1.val+1,h⟩,w⟩) i.2 else 0) =
      (tensorPowerMatrix Q a).mulVec
        (fun w => (truncatedCarlemanMatrix lam G k).mulVec y ⟨i.1,w⟩) i.2
    rw [dif_pos hi]
    change (linearInsertionBlock A a).mulVec ((tensorPowerMatrix Q a).mulVec v) i.2 +
      (quadraticBlock F a).mulVec ((tensorPowerMatrix Q (a+1)).mulVec u) i.2 = _
    rw [hlin, hquad, hblock, mulVec_add_pointwise]
  · have hblock : (fun w : Fin a → Fin N =>
        (truncatedCarlemanMatrix lam G k).mulVec y ⟨i.1,w⟩) =
        (spectralBlock lam a).mulVec v := by
      funext w
      rw [truncatedCarleman_action_blocks, dif_neg hi, add_zero]
      rfl
    unfold generalTruncatedAction
    rw [dif_neg hi, add_zero]
    change (linearInsertionBlock A a).mulVec ((tensorPowerMatrix Q a).mulVec v) i.2 =
      (tensorPowerMatrix Q a).mulVec
        (fun w => (truncatedCarlemanMatrix lam G k).mulVec y ⟨i.1,w⟩) i.2
    rw [hlin, hblock]

/-- The derivative of the transformed finite vector is obtained by its
fixed tensor-coordinate linear map. -/
theorem tensorCoordinateMap_hasDerivAt
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (y : ℝ → TruncatedIndex N k → ℂ) (d : TruncatedIndex N k → ℂ)
    (t : ℝ) (hy : ∀ i, HasDerivAt (fun u => y u i) (d i) t)
    (i : TruncatedIndex N k) :
    HasDerivAt (fun u => tensorCoordinateMap Q (y u) i) (tensorCoordinateMap Q d i) t := by
  exact matrix_mulVec_hasDerivAt (tensorPowerMatrix Q (i.1.val+1))
    (fun u w => y u ⟨i.1,w⟩) (fun w => d ⟨i.1,w⟩) t
    (fun w => hy ⟨i.1,w⟩) i.2

end A37Carleman
