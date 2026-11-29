import A37Carleman.TensorCoordinateChange

/-!
# Quadratic insertion commutes with tensor changes of coordinates

For every slot, the exact finite-index reindexing is described by the
collapsed word and the pair at the split slot. This proves the quadratic
block conjugation on arbitrary tensors, not just on pure tensor powers.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

def collapseWord {j : ℕ} (w : Fin (j+1) → Fin N) (r : Fin j) :
    Fin j → Fin N :=
  fun p => w (r.castSucc.succAbove p)

def splitPair {j : ℕ} (w : Fin (j+1) → Fin N) (r : Fin j) : Fin N × Fin N :=
  (w r.castSucc, collapseWord w r r)

/-- The free output letter and the fixed expanded pair determine exactly
one pre-insertion word. -/
theorem expandSlot_reconstruct {j : ℕ} (w : Fin (j+1) → Fin N)
    (r : Fin j) (a : Fin N) :
    expandSlot (Function.update (collapseWord w r) r a) r (splitPair w r) = w := by
  unfold expandSlot
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rfl
  · funext p
    by_cases hp : p = r
    · subst p
      simp [splitPair, Fin.removeNth, collapseWord]
    · simp [Function.update_of_ne hp, Fin.removeNth, collapseWord]

theorem expandSlot_recover {j : ℕ} (w : Fin (j+1) → Fin N)
    (r : Fin j) (v : Fin j → Fin N) (q : Fin N × Fin N)
    (h : expandSlot v r q = w) :
    q = splitPair w r ∧ v = Function.update (collapseWord w r) r (v r) := by
  unfold expandSlot at h
  have he := Fin.insertNth_eq_iff.mp h
  have hq2 : q.2 = collapseWord w r r := by
    have hh := congrFun he.2 r
    simpa [Fin.removeNth, collapseWord] using hh
  refine ⟨Prod.ext he.1 hq2, ?_⟩
  funext p
  by_cases hp : p = r
  · subst p
    simp
  · have hh := congrFun he.2 p
    rw [Function.update_of_ne hp]
    simpa [Fin.removeNth, collapseWord, Function.update_of_ne hp] using hh

theorem tensorPowerMatrix_expandSlot_entry
    (Q : Matrix (Fin N) (Fin N) ℂ) {j : ℕ}
    (i : Fin j → Fin N) (w : Fin (j+1) → Fin N)
    (r : Fin j) (q : Fin N × Fin N) :
    tensorPowerMatrix Q (j+1) (expandSlot i r q) w =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r,
        Q (i p) (collapseWord w r p)) * pairCoordinateMatrix Q q (splitPair w r) := by
  classical
  unfold tensorPowerMatrix expandSlot
  rw [Fin.prod_univ_succAbove _ r.castSucc]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hprod : (∏ p : Fin j, Q (Function.update i r q.2 p) (w (r.castSucc.succAbove p))) =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r, Q (i p) (collapseWord w r p)) *
        Q q.2 (collapseWord w r r) := by
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    rfl
  rw [hprod]
  unfold pairCoordinateMatrix splitPair
  ring

/-- Reindex the insertion constraint by the one free original letter. -/
theorem sum_quadratic_insertion_fiber {j : ℕ}
    (w : Fin (j+1) → Fin N) (r : Fin j)
    (H : (Fin j → Fin N) → Fin N × Fin N → ℂ) :
    (∑ v : Fin j → Fin N, ∑ q : Fin N × Fin N,
      if w = expandSlot v r q then H v q else 0) =
      ∑ a : Fin N, H (Function.update (collapseWord w r) r a) (splitPair w r) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => p.1 r) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_univ _
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have hpR := expandSlot_recover w r p.1 p.2 hp'.symm
    have hqR := expandSlot_recover w r q.1 q.2 hq'.symm
    exact Prod.ext (hpR.2.trans ((congrArg
      (fun a => Function.update (collapseWord w r) r a) he).trans hqR.2.symm))
      (hpR.1.trans hqR.1.symm)
  · intro a ha
    refine ⟨(Function.update (collapseWord w r) r a, splitPair w r), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (expandSlot_reconstruct w r a).symm⟩
    · exact Function.update_self r a _
  · intro p hp
    have he := expandSlot_recover w r p.1 p.2 ((Finset.mem_filter.mp hp).2.symm)
    exact congrArg₂ H he.2 he.1

/-- Ordinary quadratic Carleman blocks transform by the tensor powers of
Q when the degree-one quadratic coefficients obey F (Q ⊗ Q) = Q G. -/
theorem quadraticBlock_coordinateChange
    (F G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (hF : F * pairCoordinateMatrix Q = Q * G) (j : ℕ) :
    quadraticBlock F j * tensorPowerMatrix Q (j+1) =
      tensorPowerMatrix Q j * quadraticBlock G j := by
  classical
  ext i w
  change (quadraticBlock F j).mulVec (fun v => tensorPowerMatrix Q (j+1) v w) i =
    (tensorPowerMatrix Q j * quadraticBlock G j) i w
  rw [quadraticBlock_mulVec]
  have hF' (a : Fin N) (q : Fin N × Fin N) :
      (∑ p : Fin N × Fin N, F a p * pairCoordinateMatrix Q p q) =
        ∑ b : Fin N, Q a b * G b q := by
    have h := congrArg (fun X : Matrix (Fin N) (Fin N × Fin N) ℂ => X a q) hF
    simpa only [Matrix.mul_apply] using h
  have hl :
      (∑ r : Fin j, ∑ q : Fin N × Fin N,
        F (i r) q * tensorPowerMatrix Q (j+1) (expandSlot i r q) w) =
      ∑ r : Fin j, (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r,
        Q (i p) (collapseWord w r p)) * (∑ b : Fin N, Q (i r) b * G b (splitPair w r)) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [← hF', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [tensorPowerMatrix_expandSlot_entry]
    ring
  rw [hl, Matrix.mul_apply]
  simp only [quadraticBlock, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hr :
      (∑ v : Fin j → Fin N, ∑ q : Fin N × Fin N,
        tensorPowerMatrix Q j i v * (if w = expandSlot v r q then G (v r) q else 0)) =
      ∑ a : Fin N, tensorPowerMatrix Q j i (Function.update (collapseWord w r) r a) *
        G a (splitPair w r) := by
    calc
      _ = ∑ v : Fin j → Fin N, ∑ q : Fin N × Fin N,
          if w = expandSlot v r q then tensorPowerMatrix Q j i v * G (v r) q else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> simp
      _ = _ := by
        rw [sum_quadratic_insertion_fiber]
        simp
  rw [hr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hu : tensorPowerMatrix Q j i (Function.update (collapseWord w r) r a) =
      (∏ p ∈ (Finset.univ : Finset (Fin j)).erase r,
        Q (i p) (collapseWord w r p)) * Q (i r) a := by
    unfold tensorPowerMatrix
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
  rw [hu]
  ring

end A37Carleman
