import A37Carleman.WordConvolution
import A37Carleman.CompositionSplit
import Mathlib.Data.List.OfFn

/-!
# Exact equivalence of ordered word convolution and tensor-index forests

The list representation avoids repeated dependent casts in the algebraic
proofs. This file identifies its coefficients with the existing concrete
matrices, preserving the original ordered tensor basis.
-/

namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

def wordCoefficient (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (i : Fin N) (w : List (Fin N)) : ℂ :=
  P w.length i (fun j : Fin w.length => w[j.val])

theorem wordCoefficient_ofFn
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (i : Fin N) {b : ℕ} (w : Fin b → Fin N) :
    wordCoefficient P i (List.ofFn w) = P b i w := by
  have h : (⟨(List.ofFn w).length, fun j : Fin (List.ofFn w).length =>
      (List.ofFn w)[j.val]⟩ : Σ n, Fin n → Fin N) = ⟨b, w⟩ :=
    List.ofFn_inj'.mp List.ofFn_getElem
  exact congrArg (fun z : Σ n, Fin n → Fin N => P z.1 i z.2) h

theorem ofFn_prefixWord {b r : ℕ} (h : r ≤ b) (w : Fin b → Fin N) :
    List.ofFn (prefixWord h w) = (List.ofFn w).take r := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_take]
    rfl

theorem ofFn_suffixWord {b r : ℕ} (h : r ≤ b) (w : Fin b → Fin N) :
    List.ofFn (suffixWord h w) = (List.ofFn w).drop r := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_drop]
    rfl

/-- Every coefficient of the concrete matrix is the corresponding ordered
word convolution product. Only a positive output degree is needed. -/
theorem compositionBlock_eq_wordForest
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (hP : P 0 = 0) (a : ℕ) :
    ∀ (b : ℕ) (i : Fin (a+1) → Fin N) (w : Fin b → Fin N),
      compositionBlock P (a+1) b i w =
        wordForest (wordCoefficient P) (List.ofFn i) (List.ofFn w) := by
  induction a with
  | zero =>
    intro b i w
    have hi : List.ofFn i = [i 0] := by
      rw [List.ofFn_succ]
      simp
    rw [hi]
    change compositionBlock P 1 b i w =
      wordConv (wordCoefficient P (i 0)) wordUnit (List.ofFn w)
    rw [wordConv_unit_right, wordCoefficient_ofFn]
    by_cases hb : 1 ≤ b
    · exact compositionBlock_one_apply P hb i w
    · have h : b = 0 := by omega
      subst b
      rw [compositionBlock_zero_of_lt P (by omega), hP]
      rfl
  | succ a ih =>
    intro b i w
    let v : Fin (a+1) → Fin N := fun j => i j.succ
    have hi : Fin.cons (i 0) v = i := by
      funext j
      refine Fin.cases ?_ (fun p => ?_) j
      · simp
      · simp [v]
    have hlist : List.ofFn i = i 0 :: List.ofFn v := by
      rw [← hi, List.ofFn_cons]
      simp [hi]
    have hf : wordCoefficient P (i 0) [] = 0 := by
      simp [wordCoefficient, hP]
    have hg : wordForest (wordCoefficient P) (List.ofFn v) [] = 0 := by
      rw [List.ofFn_succ]
      apply wordForest_empty
      intro a
      simp [wordCoefficient, hP]
    rw [hlist]
    change compositionBlock P (a+2) b i w =
      wordConv (wordCoefficient P (i 0)) (wordForest (wordCoefficient P) (List.ofFn v)) (List.ofFn w)
    conv_lhs => rw [← hi, compositionBlock_cons_entry]
    rw [wordConv_positive_cuts _ _ hf hg]
    simp only [List.length_ofFn, Fin.cons_zero]
    congr 1
    apply List.map_congr_left
    intro j hj
    by_cases h : j+1 < b
    · simp only [dif_pos h, if_pos h]
      rw [← ofFn_prefixWord (le_of_lt h), ← ofFn_suffixWord (le_of_lt h),
        wordCoefficient_ofFn, ← ih]
    · simp [h]

/-- The additive spectral weight is unchanged when a tensor index is
converted into an ordered word. -/
theorem listEigenvalue_ofFn (lam : Fin N → ℂ) {b : ℕ} (w : Fin b → Fin N) :
    listEigenvalue lam (List.ofFn w) = wordEigenvalue lam w := by
  induction b with
  | zero => simp [listEigenvalue, wordEigenvalue]
  | succ b ih =>
    rw [List.ofFn_succ, listEigenvalue_cons]
    unfold wordEigenvalue
    rw [Fin.sum_univ_succ]
    rw [ih]
    rfl

end A37Carleman
