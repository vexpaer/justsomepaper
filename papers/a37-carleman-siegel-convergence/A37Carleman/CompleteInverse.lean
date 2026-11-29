import A37Carleman.WordSubstitution
import A37Carleman.WordMatrixBridge
import A37Carleman.FiniteInverseFirst

/-!
# Complete inverse identity of the actual finite substitution matrices

The first row of the inverse recursion is the identity. Finite word
substitution is multiplicative, so the identity extends to every tensor
row. No higher-order inverse identity is taken as an assumption.
-/

namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

noncomputable def wordLetterDelta (a : Fin N) (w : List (Fin N)) : ℂ :=
  if w = [a] then 1 else 0

theorem wordConv_letterDelta (a b : Fin N) (f : List (Fin N) → ℂ)
    (w : List (Fin N)) :
    wordConv (wordLetterDelta a) f (b :: w) = if a = b then f w else 0 := by
  classical
  have hs : (fun v => wordLetterDelta a (b :: v)) =
      if a = b then wordUnit else fun _ => 0 := by
    funext v
    cases v <;> by_cases h : a = b <;> simp [wordLetterDelta, wordUnit, h, eq_comm]
  have hz : wordLetterDelta a [] = 0 := by simp [wordLetterDelta]
  rw [wordConv, hz, zero_mul, zero_add, hs]
  split_ifs with h
  · exact wordConv_unit_left f w
  · exact wordConv_zero_left f w

theorem wordForest_letterDelta (v w : List (Fin N)) :
    wordForest wordLetterDelta v w = if v = w then 1 else 0 := by
  classical
  induction v generalizing w with
  | nil =>
    cases w <;> simp [wordForest, wordUnit]
  | cons a v ih =>
    cases w with
    | nil => simp [wordForest, wordConv, wordLetterDelta]
    | cons b w =>
      change wordConv (wordLetterDelta a) (wordForest wordLetterDelta v) (b :: w) = _
      rw [wordConv_letterDelta, ih]
      by_cases h : a = b <;> simp [h]

theorem wordForest_congr_on_length (k : ℕ)
    {P Q : Fin N → List (Fin N) → ℂ}
    (h : ∀ a w, w.length ≤ k → P a w = Q a w)
    (v w : List (Fin N)) (hw : w.length ≤ k) :
    wordForest P v w = wordForest Q v w := by
  induction v generalizing w with
  | nil => rfl
  | cons a v ih =>
    exact wordConv_congr_on_length k (h a) ih w hw

def truncatedIndexWord {k : ℕ} (i : TruncatedIndex N k) : List (Fin N) :=
  List.ofFn i.2

theorem truncatedIndexWord_length {k : ℕ} (i : TruncatedIndex N k) :
    (truncatedIndexWord i).length = i.1.val+1 := by simp [truncatedIndexWord]

theorem truncatedIndexWord_injective {k : ℕ} :
    Function.Injective (truncatedIndexWord (N := N) (k := k)) := by
  intro i j h
  obtain ⟨r,v⟩ := i
  obtain ⟨s,w⟩ := j
  change List.ofFn v = List.ofFn w at h
  have he := congrArg List.length h
  simp only [List.length_ofFn] at he
  have hrs : r = s := Fin.ext (by omega)
  subst s
  have hvw := List.ofFn_injective h
  subst w
  rfl

theorem truncatedIndexWord_first (n : ℕ) (a : Fin N) :
    truncatedIndexWord (firstTensorIndex n a) = [a] := by
  change List.ofFn (fun _ : Fin 1 => a) = [a]
  simp [List.ofFn_const]

/-- The ordinary matrix product is exactly the finite substitution sum in
the ordered-word representation. -/
theorem wordSubstitute_matrix_product
    (P Q : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : P 0 = 0) (hQ : Q 0 = 0) {k : ℕ}
    (i j : TruncatedIndex N k) :
    wordSubstitute k (wordCoefficient Q)
      (wordForest (wordCoefficient P) (truncatedIndexWord i)) (truncatedIndexWord j) =
      (assembleBlocks (k := k) (compositionBlock P) *
        assembleBlocks (k := k) (compositionBlock Q)) i j := by
  classical
  let H := fun r : ℕ => ∑ v : Fin r → Fin N,
    wordForest (wordCoefficient P) (truncatedIndexWord i) (List.ofFn v) *
      wordForest (wordCoefficient Q) (List.ofFn v) (truncatedIndexWord j)
  unfold wordSubstitute
  rw [sum_wordsUpTo]
  change (∑ r ∈ Finset.range (k+1), H r) = _
  have hzero : H 0 = 0 := by
    dsimp only [H]
    apply Finset.sum_eq_zero
    intro v _
    have hlt : (List.ofFn v).length < (truncatedIndexWord i).length := by
      simp [truncatedIndexWord_length]
    have hp : ∀ a, wordCoefficient P a [] = 0 := by simp [wordCoefficient, hP]
    rw [wordForest_zero_of_length_lt _ hp _ _ hlt, zero_mul]
  have hrange : Finset.range (k+1) = insert 0 (Finset.Icc 1 k) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 k), hzero, zero_add,
    ← sum_fin_positive_degrees k H, assembleBlocks_mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  unfold H
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v _
  unfold truncatedIndexWord
  rw [← compositionBlock_eq_wordForest P hP i.1.val,
    ← compositionBlock_eq_wordForest Q hQ r.val]

/-- The inverse recursion gives identity substitution on each single
letter, including the empty coefficient. -/
theorem wordSubstitute_inverse_letter
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (a : Fin N) (w : List (Fin N)) (hw : w.length ≤ n+1) :
    wordSubstitute (n+1) (wordCoefficient (inverseCoefficient (psiCoefficient lam F)))
      (wordCoefficient (psiCoefficient lam F) a) w = wordLetterDelta a w := by
  classical
  let P := psiCoefficient lam F
  let Q := inverseCoefficient P
  have hP : P 0 = 0 := by simp [P, psiCoefficient]
  have hQ : Q 0 = 0 := by simp [Q, inverseCoefficient_zero]
  change wordSubstitute (n+1) (wordCoefficient Q) (wordCoefficient P a) w = _
  cases w with
  | nil =>
    unfold wordSubstitute wordLetterDelta
    rw [if_neg (by simp : ([] : List (Fin N)) ≠ [a])]
    apply Finset.sum_eq_zero
    intro v hv
    cases v with
    | nil => simp [wordCoefficient, hP]
    | cons b v =>
      have hq : ∀ a, wordCoefficient Q a [] = 0 := by simp [wordCoefficient, hQ]
      rw [wordForest_zero_of_length_lt _ hq _ _ (by simp), mul_zero]
  | cons b w =>
    let r : Fin (n+1) := ⟨w.length, by simp only [List.length_cons] at hw; omega⟩
    let v : Fin (r.val+1) → Fin N := fun l => (b :: w)[l.val]'(by
      have := l.isLt
      simpa [r] using this)
    let j : TruncatedIndex N (n+1) := ⟨r,v⟩
    have hv : truncatedIndexWord j = b :: w := by
      change List.ofFn v = b :: w
      apply List.ext_getElem
      · simp [r]
      · intro l hl hl'
        simp only [List.getElem_ofFn]
        rfl
    have hprod := wordSubstitute_matrix_product P Q hP hQ (firstTensorIndex n a) j
    change wordSubstitute (n+1) (wordCoefficient Q)
      (wordForest (wordCoefficient P) (truncatedIndexWord (firstTensorIndex n a)))
      (truncatedIndexWord j) =
        (truncatedForwardMatrix lam F (n+1) * truncatedInverseMatrix lam F (n+1))
          (firstTensorIndex n a) j at hprod
    rw [truncatedForwardInverse_first_identity, truncatedIndexWord_first, hv] at hprod
    have hf : wordForest (wordCoefficient P) [a] = wordCoefficient P a :=
      funext (wordConv_unit_right _)
    rw [hf] at hprod
    rw [hprod]
    rw [Matrix.one_apply]
    have he : firstTensorIndex n a = j ↔ b :: w = [a] := by
      constructor
      · intro h
        have hh := congrArg truncatedIndexWord h
        rw [truncatedIndexWord_first, hv] at hh
        exact hh.symm
      · intro h
        apply truncatedIndexWord_injective
        rw [truncatedIndexWord_first, hv, h]
    by_cases h : firstTensorIndex n a = j
    · rw [if_pos h, wordLetterDelta, if_pos (he.mp h)]
    · rw [if_neg h, wordLetterDelta, if_neg (fun hh => h (he.mpr hh))]

/-- Full, unconditional finite inverse product. The higher rows follow
from multiplicativity, rather than being a hypothesis of the main result. -/
theorem truncatedForwardInverse_identity (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    truncatedForwardMatrix lam F k * truncatedInverseMatrix lam F k = 1 := by
  classical
  cases k with
  | zero => ext i j; exact Fin.elim0 i.1
  | succ n =>
    let P := psiCoefficient lam F
    let Q := inverseCoefficient P
    have hP : P 0 = 0 := by simp [P, psiCoefficient]
    have hQ : Q 0 = 0 := by simp [Q, inverseCoefficient_zero]
    have hq : ∀ a, wordCoefficient Q a [] = 0 := by simp [wordCoefficient, hQ]
    ext i j
    have hprod := wordSubstitute_matrix_product P Q hP hQ i j
    change wordSubstitute (n+1) (wordCoefficient Q)
      (wordForest (wordCoefficient P) (truncatedIndexWord i)) (truncatedIndexWord j) =
      (truncatedForwardMatrix lam F (n+1) * truncatedInverseMatrix lam F (n+1)) i j at hprod
    rw [← hprod]
    have hj : (truncatedIndexWord j).length ≤ n+1 := by
      rw [truncatedIndexWord_length]
      have := j.1.isLt
      omega
    rw [wordSubstitute_forest _ _ _ hq _ _ hj]
    rw [wordForest_congr_on_length (n+1)
      (wordSubstitute_inverse_letter lam F n) _ _ hj, wordForest_letterDelta, Matrix.one_apply]
    by_cases he : i = j
    · subst j
      simp
    · have hne : truncatedIndexWord i ≠ truncatedIndexWord j :=
        fun h => he (truncatedIndexWord_injective h)
      rw [if_neg hne, if_neg he]

theorem truncatedInverseForward_identity (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    truncatedInverseMatrix lam F k * truncatedForwardMatrix lam F k = 1 :=
  truncated_inverse_left_of_right lam F k (truncatedForwardInverse_identity lam F k)

end A37Carleman
