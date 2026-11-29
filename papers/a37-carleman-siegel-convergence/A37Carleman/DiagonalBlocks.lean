import A37Carleman.CompositionSplit
import A37Carleman.ConcreteInverse
import A37Carleman.SpectralLeibniz

/-!
# Diagonal blocks of finite tensor substitutions

The only positive composition of a degree into itself consists of ones.
Consequently the diagonal blocks of a substitution with identity linear
coefficient are actual identity matrices.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

theorem positiveList_eq_replicate_one (c : List ℕ)
    (hp : ∀ x ∈ c, 1 ≤ x) (hs : c.sum = c.length) :
    c = List.replicate c.length 1 := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    have hx := hp x (by simp)
    have ht : ∀ y ∈ xs, 1 ≤ y := fun y hy => hp y (by simp [hy])
    have hle := positiveList_length_le_sum xs ht
    simp only [List.sum_cons, List.length_cons] at hs
    have hx1 : x = 1 := by omega
    have hs' : xs.sum = xs.length := by omega
    rw [hx1, ih ht hs']
    simp [List.replicate_succ]

/-- The defining enumeration has exactly one composition on the diagonal. -/
theorem compositions_self (a : ℕ) :
    compositions a a = [List.replicate a 1] := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases a with
    | zero => rfl
    | succ a =>
      have htail : ∀ i ∈ List.range (a + 1),
          (if i + 2 < a + 2 then
            (compositions (a + 2 - (i + 2)) (a + 1)).map ((i + 2) :: ·)
            else []) = ([] : List (List ℕ)) := by
        intro i hi
        split_ifs with h
        · rw [compositions_empty_of_lt (by omega)]
          rfl
        · rfl
      have hflat : ((List.range (a + 1)).map Nat.succ).flatMap
          (fun i => if i + 1 < a + 2 then
            (compositions (a + 2 - (i + 1)) (a + 1)).map ((i + 1) :: ·)
            else []) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        simp only [List.mem_flatMap, List.mem_map] at hx
        rcases hx with ⟨i, ⟨j, hj, rfl⟩, hx⟩
        have he := htail j hj
        rw [show j.succ + 1 = j + 2 by omega, he] at hx
        exact List.not_mem_nil hx
      have hrange : List.range (a + 2) = 0 :: (List.range (a + 1)).map Nat.succ := by
        exact List.range_succ_eq_map
      rw [compositions, hrange] <;> try omega
      simp only [List.flatMap_cons]
      have hlt : (0 : ℕ) + 1 < a + 2 := by omega
      rw [if_pos hlt, hflat, List.append_nil]
      have he : a + 2 - (0 + 1) = a + 1 := by omega
      rw [he, ih]
      rfl

theorem tensorMat_one (a b : ℕ) :
    tensorMat (1 : Matrix (Fin a → Fin N) (Fin a → Fin N) ℂ)
      (1 : Matrix (Fin b → Fin N) (Fin b → Fin N) ℂ) = 1 := by
  classical
  ext i j
  rw [tensorMat_entry]
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp
  · by_cases hL : (tupleSplitEquiv a b i).1 = (tupleSplitEquiv a b j).1
    · have hR : (tupleSplitEquiv a b i).2 ≠ (tupleSplitEquiv a b j).2 := by
        intro he
        exact h ((tupleSplitEquiv a b).injective (Prod.ext hL he))
      simp [h, hL, hR]
    · simp [h, hL]

theorem transportBlock_identity {a b : ℕ} (h : a = b) :
    transportBlock h h (1 : Matrix (Fin a → Fin N) (Fin a → Fin N) ℂ) = 1 := by
  subst b
  ext i j
  rfl

theorem oneOutputBlock_identity
    (A : Matrix (Fin N) (Fin 1 → Fin N) ℂ)
    (hA : ∀ i w, A i w = if i = w 0 then 1 else 0) :
    oneOutputBlock A = 1 := by
  classical
  ext i w
  change A (i 0) w = _
  rw [hA, Matrix.one_apply]
  have he : i 0 = w 0 ↔ i = w := by
    constructor
    · intro h
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      simpa [hj] using h
    · intro h
      rw [h]
  simp [he]

theorem forestBlock_replicate_identity
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : ∀ i w, P 1 i w = if i = w 0 then 1 else 0) (a : ℕ) :
    transportBlock (by simp : (List.replicate a (1 : ℕ)).length = a)
      (by simp : (List.replicate a (1 : ℕ)).sum = a)
      (forestBlock P (List.replicate a 1)) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have hlen : (List.replicate a (1 : ℕ)).length = a := by simp
    have hsum : (List.replicate a (1 : ℕ)).sum = a := by simp
    let c := List.replicate a (1 : ℕ)
    have ht : transportBlock hlen hsum (forestBlock P c) = 1 := ih
    change transportBlock (by simp : (List.replicate (a + 1) (1 : ℕ)).length = a + 1)
      (by simp : (List.replicate (a + 1) (1 : ℕ)).sum = a + 1)
      (forestBlock P (List.replicate (a + 1) 1)) = _
    have hc : c ∈ compositions a a := by rw [compositions_self]; simp [c]
    have hsplit := forestTerm_cons_split P (a := a) (b := a + 1) (r := 1)
      (by omega) (c := c) (by simpa using hc)
    have hleft : forestTerm P (a + 1) (a + 1) (1 :: c) =
        transportBlock (by simp [c] : (List.replicate (a + 1) (1 : ℕ)).length = a + 1)
          (by simp [c] : (List.replicate (a + 1) (1 : ℕ)).sum = a + 1)
          (forestBlock P (List.replicate (a + 1) 1)) := by
      unfold forestTerm
      rw [dif_pos (by simp [c]), dif_pos (by simp [c, Nat.add_comm])]
      simp only [List.replicate_succ, c] <;> omega
    rw [← hleft, hsplit]
    have hdeg : a = a + 1 - 1 := by omega
    have htail : forestTerm P a (a + 1 - 1) c =
        transportBlock (rfl : a = a) hdeg (1 : Matrix (Fin a → Fin N) (Fin a → Fin N) ℂ) := by
      have hcLen : c.length = a := hlen
      have hcSum : c.sum = a + 1 - 1 := hsum.trans hdeg
      unfold forestTerm
      rw [dif_pos hcLen, dif_pos hcSum, ← ht, transportBlock_trans]
    rw [htail]
    change transportBlock _ _ (tensorMat (oneOutputBlock (P 1))
      (transportBlock (rfl : a = a) hdeg (1 : Matrix (Fin a → Fin N) (Fin a → Fin N) ℂ))) = _
    rw [oneOutputBlock_identity _ hP, tensorMat_transportRight, transportBlock_trans, tensorMat_one, transportBlock_identity]

theorem compositionBlock_diagonal_identity
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : ∀ i w, P 1 i w = if i = w 0 then 1 else 0) (a : ℕ) :
    compositionBlock P a a = 1 := by
  unfold compositionBlock
  rw [compositions_self]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold forestTerm
  rw [dif_pos (by simp : (List.replicate a (1 : ℕ)).length = a),
    dif_pos (by simp : (List.replicate a (1 : ℕ)).sum = a)]
  exact forestBlock_replicate_identity P hP a

theorem forwardBlock_diagonal (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (a : ℕ) :
    forwardBlock lam F a a = 1 :=
  compositionBlock_diagonal_identity _ (psiCoefficient_one lam F) a

end A37Carleman
