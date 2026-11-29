import A37Carleman.CompositionSplit

/-!
# Ordered word convolution

A finite-word convolution enumerates every cut exactly once. Its algebra
identities isolate the combinatorial rearrangements needed for tensor
substitution and spectral intertwining.
-/

namespace A37Carleman
open scoped BigOperators Classical

variable {α : Type*}

/-- Cauchy product of coefficient functions on noncommutative words. -/
def wordConv (f g : List α → ℂ) : List α → ℂ
  | [] => f [] * g []
  | a :: w => f [] * g (a :: w) + wordConv (fun v => f (a :: v)) g w

theorem wordConv_add_left (f g h : List α → ℂ) (w : List α) :
    wordConv (fun v => f v + g v) h w = wordConv f h w + wordConv g h w := by
  induction w generalizing f g with
  | nil => simp [wordConv, add_mul]
  | cons a w ih =>
    simp only [wordConv, ih]
    ring

theorem wordConv_add_right (f g h : List α → ℂ) (w : List α) :
    wordConv f (fun v => g v + h v) w = wordConv f g w + wordConv f h w := by
  induction w generalizing f with
  | nil => simp [wordConv, mul_add]
  | cons a w ih =>
    simp only [wordConv, ih]
    ring

theorem wordConv_const_mul_left (c : ℂ) (f g : List α → ℂ) (w : List α) :
    wordConv (fun v => c * f v) g w = c * wordConv f g w := by
  induction w generalizing f with
  | nil => simp [wordConv, mul_assoc]
  | cons a w ih =>
    simp only [wordConv, ih]
    ring

theorem wordConv_const_mul_right (c : ℂ) (f g : List α → ℂ) (w : List α) :
    wordConv f (fun v => c * g v) w = c * wordConv f g w := by
  induction w generalizing f with
  | nil => simp [wordConv, mul_left_comm]
  | cons a w ih =>
    simp only [wordConv, ih]
    ring

/-- Rebracketing is a finite, exact identity for ordered words. -/
theorem wordConv_assoc (f g h : List α → ℂ) (w : List α) :
    wordConv (wordConv f g) h w = wordConv f (wordConv g h) w := by
  induction w generalizing f g h with
  | nil => simp [wordConv, mul_assoc]
  | cons a w ih =>
    simp only [wordConv]
    have he : (fun v => wordConv f g (a :: v)) =
        fun v => f [] * g (a :: v) + wordConv (fun u => f (a :: u)) g v := rfl
    rw [he, wordConv_add_left, wordConv_const_mul_left, ih]
    ring

def wordUnit : List α → ℂ
  | [] => 1
  | _ :: _ => 0

theorem wordConv_zero_left (g : List α → ℂ) (w : List α) :
    wordConv (fun _ => 0) g w = 0 := by
  induction w with
  | nil => simp [wordConv]
  | cons a w ih => simp [wordConv, ih]

theorem wordConv_unit_left (g : List α → ℂ) (w : List α) :
    wordConv wordUnit g w = g w := by
  cases w with
  | nil => simp [wordConv, wordUnit]
  | cons a w => simp [wordConv, wordUnit, wordConv_zero_left]

theorem wordConv_unit_right (f : List α → ℂ) (w : List α) :
    wordConv f wordUnit w = f w := by
  induction w generalizing f with
  | nil => simp [wordConv, wordUnit]
  | cons a w ih => simp [wordConv, wordUnit, ih]

/-- Finite summation distributes through the left input of convolution. -/
theorem wordConv_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → List α → ℂ) (g : List α → ℂ) (w : List α) :
    wordConv (fun v => ∑ i ∈ s, f i v) g w = ∑ i ∈ s, wordConv (f i) g w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordConv_zero_left]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, wordConv_add_left, ih]

/-- Weight of an ordered word, additive under concatenation. -/
def listEigenvalue (lam : α → ℂ) (w : List α) : ℂ :=
  (w.map lam).sum

theorem listEigenvalue_cons (lam : α → ℂ) (a : α) (w : List α) :
    listEigenvalue lam (a :: w) = lam a + listEigenvalue lam w := rfl

/-- Spectral difference on coefficient functions. The constants are output
weights and add under concatenation of output words. -/
def wordDifference (lam : α → ℂ) (c : ℂ) (f : List α → ℂ) (w : List α) : ℂ :=
  (c - listEigenvalue lam w) * f w

/-- The spectral difference is a derivation of word convolution. -/
theorem wordDifference_conv (lam : α → ℂ) (c d : ℂ)
    (f g : List α → ℂ) (w : List α) :
    wordDifference lam (c+d) (wordConv f g) w =
      wordConv (wordDifference lam c f) g w +
        wordConv f (wordDifference lam d g) w := by
  induction w generalizing f c with
  | nil => simp [wordDifference, listEigenvalue, wordConv]; ring
  | cons a w ih =>
    have he : (fun v => wordDifference lam c f (a :: v)) =
        wordDifference lam (c-lam a) (fun v => f (a :: v)) := by
      funext v
      simp only [wordDifference, listEigenvalue_cons]
      ring
    simp only [wordDifference, listEigenvalue_cons, wordConv]
    have htail := ih (c := c-lam a) (f := fun v => f (a :: v))
    change ((c-lam a)+d-listEigenvalue lam w) * wordConv (fun v => f (a :: v)) g w =
      wordConv (wordDifference lam (c-lam a) (fun v => f (a :: v))) g w +
        wordConv (fun v => f (a :: v)) (wordDifference lam d g) w at htail
    have hshift : (fun v => (c-(lam a+listEigenvalue lam v)) * f (a :: v)) =
        wordDifference lam (c-lam a) (fun v => f (a :: v)) := by
      funext v
      simp only [wordDifference]
      ring
    rw [hshift, ← htail]
    simp only [listEigenvalue, List.map_nil, List.sum_nil, sub_zero]
    ring

end A37Carleman
