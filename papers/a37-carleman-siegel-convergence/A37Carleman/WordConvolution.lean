import A37Carleman.MainTheorem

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
    rw [wordConv_add_left, wordConv_const_mul_left, ih]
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
    rw [hshift]
    simp only [listEigenvalue, List.map_nil, List.sum_nil, sub_zero] at *
    linear_combination htail

theorem wordConv_zero_right (f : List α → ℂ) (w : List α) :
    wordConv f (fun _ => 0) w = 0 := by
  induction w generalizing f with
  | nil => simp [wordConv]
  | cons a w ih => simp [wordConv, ih]

theorem wordConv_sum_right {ι : Type*} (s : Finset ι)
    (f : List α → ℂ) (g : ι → List α → ℂ) (w : List α) :
    wordConv f (fun v => ∑ i ∈ s, g i v) w = ∑ i ∈ s, wordConv f (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wordConv_zero_right]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, wordConv_add_right, ih]

theorem wordConv_neg_left (f g : List α → ℂ) (w : List α) :
    wordConv (fun v => -f v) g w = -wordConv f g w := by
  simpa only [neg_one_mul] using wordConv_const_mul_left (-1) f g w

theorem wordConv_neg_right (f g : List α → ℂ) (w : List α) :
    wordConv f (fun v => -g v) w = -wordConv f g w := by
  simpa only [neg_one_mul] using wordConv_const_mul_right (-1) f g w

theorem wordDifference_unit (lam : α → ℂ) (w : List α) :
    wordDifference lam 0 wordUnit w = 0 := by
  cases w <;> simp [wordDifference, wordUnit, listEigenvalue]

/-- Ordered product of the one-output coefficient functions. -/
def wordForest (P : α → List α → ℂ) : List α → List α → ℂ
  | [] => wordUnit
  | a :: v => wordConv (P a) (wordForest P v)

/-- Explicitly sum the replacement of each output letter by an ordered pair. -/
noncomputable def wordInsertionSum [Fintype α]
    (F : α → α × α → ℂ) (H : List α → ℂ) : List α → ℂ
  | [] => 0
  | a :: v => (∑ q : α × α, F a q * H (q.1 :: q.2 :: v)) +
      wordInsertionSum F (fun u => H (a :: u)) v

/-- Convolution commutes with the finite sum of all tail replacements. -/
theorem wordConv_insertion_right [Fintype α]
    (F : α → α × α → ℂ) (f : List α → ℂ)
    (H : List α → List α → ℂ) (v w : List α) :
    wordConv f (fun u => wordInsertionSum F (fun t => H t u) v) w =
      wordInsertionSum F (fun t => wordConv f (H t) w) v := by
  induction v generalizing H with
  | nil => simp [wordInsertionSum, wordConv_zero_right]
  | cons a v ih =>
    simp only [wordInsertionSum]
    rw [wordConv_add_right, wordConv_sum_right, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    exact wordConv_const_mul_right (F a q) f (H (q.1 :: q.2 :: v)) w

/-- The first-slot contribution uses exactly the one-output quadratic law;
associativity attaches the entire unchanged tail. -/
theorem wordConv_quadratic_left [Fintype α]
    (P : α → List α → ℂ) (F : α → α × α → ℂ)
    (a : α) (v w : List α) :
    wordConv (fun u => ∑ q : α × α, F a q * wordConv (P q.1) (P q.2) u)
      (wordForest P v) w =
      ∑ q : α × α, F a q * wordForest P (q.1 :: q.2 :: v) w := by
  rw [wordConv_sum_left]
  apply Finset.sum_congr rfl
  intro q _
  rw [wordConv_const_mul_left, wordConv_assoc]
  rfl

/-- All-output spectral intertwining in the ordered-word basis. The premise
is the single-letter Sylvester law; the higher-order relation is derived by
induction, not assumed for the forest blocks. -/
theorem wordForest_spectral_intertwining [Fintype α]
    (lam : α → ℂ) (P : α → List α → ℂ) (F : α → α × α → ℂ)
    (hbase : ∀ a w, wordDifference lam (lam a) (P a) w =
      -(∑ q : α × α, F a q * wordConv (P q.1) (P q.2) w))
    (v w : List α) :
    wordDifference lam (listEigenvalue lam v) (wordForest P v) w =
      -wordInsertionSum F (fun t => wordForest P t w) v := by
  induction v generalizing w with
  | nil =>
    change wordDifference lam 0 wordUnit w = -(0 : ℂ)
    rw [wordDifference_unit, neg_zero]
  | cons a v ih =>
    rw [listEigenvalue_cons]
    change wordDifference lam (lam a + listEigenvalue lam v)
      (wordConv (P a) (wordForest P v)) w = _
    rw [wordDifference_conv]
    have hfirst : wordDifference lam (lam a) (P a) =
        fun u => -(∑ q : α × α, F a q * wordConv (P q.1) (P q.2) u) :=
      funext (hbase a)
    have htail : wordDifference lam (listEigenvalue lam v) (wordForest P v) =
        fun u => -wordInsertionSum F (fun t => wordForest P t u) v :=
      funext ih
    rw [hfirst, htail, wordConv_neg_left, wordConv_neg_right,
      wordConv_quadratic_left, wordConv_insertion_right]
    change -(∑ q : α × α, F a q * wordForest P (q.1 :: q.2 :: v) w) +
      -wordInsertionSum F (fun t => wordForest P (a :: t) w) v =
      -(∑ q : α × α, F a q * wordForest P (q.1 :: q.2 :: v) w +
        wordInsertionSum F (fun t => wordForest P (a :: t) w) v)
    ring

/-- The recursive convolution equals the finite sum over every cut. -/
theorem wordConv_eq_range (f g : List α → ℂ) (w : List α) :
    wordConv f g w = ((List.range (w.length+1)).map fun r =>
      f (w.take r) * g (w.drop r)).sum := by
  induction w generalizing f with
  | nil => simp [wordConv]
  | cons a w ih =>
    rw [wordConv]
    rw [ih]
    rw [List.length_cons]
    rw [show w.length + 1 + 1 = (w.length+1).succ by rfl]
    conv_rhs => rw [List.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, Nat.succ_eq_add_one,
      List.take_succ_cons, List.drop_succ_cons]

theorem wordForest_empty (P : α → List α → ℂ)
    (hP : ∀ a, P a [] = 0) (a : α) (v : List α) :
    wordForest P (a :: v) [] = 0 := by
  simp [wordForest, wordConv, hP]

/-- When both inputs have zero constant coefficient, only strictly interior
cuts contribute. This is the exact enumeration used in the matrix forests. -/
theorem wordConv_positive_cuts (f g : List α → ℂ)
    (hf : f [] = 0) (hg : g [] = 0) (w : List α) :
    wordConv f g w =
      ((List.range w.length).map fun j =>
        if j+1 < w.length then f (w.take (j+1)) * g (w.drop (j+1))
        else 0).sum := by
  rw [wordConv_eq_range, List.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, hf, zero_mul, zero_add]
  congr 1
  apply List.map_congr_left
  intro j hj
  by_cases h : j+1 < w.length
  · simp [h, Nat.succ_eq_add_one]
  · have hlen : j+1 = w.length := by
      have := List.mem_range.mp hj
      omega
    simp [h, Nat.succ_eq_add_one, hlen, hg]

end A37Carleman
