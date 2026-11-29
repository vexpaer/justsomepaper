import A37Carleman.WordConvolution
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite substitution algebra on ordered words

All sums are finite. Substitution by coefficient functions with zero constant
terms is multiplicative on each truncation. The proof reindexes an explicit
finite set of marked cuts, including the empty-word endpoint.
-/

namespace A37Carleman
open scoped BigOperators Classical

variable {α : Type*} [Fintype α]

theorem wordConv_eq_finset_range (f g : List α → ℂ) (w : List α) :
    wordConv f g w = ∑ r ∈ Finset.range (w.length+1),
      f (w.take r) * g (w.drop r) := by
  rw [wordConv_eq_range]
  generalize w.length+1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem wordForest_append (P : α → List α → ℂ) (v u : List α) :
    wordForest P (v ++ u) = wordConv (wordForest P v) (wordForest P u) := by
  induction v with
  | nil =>
    funext w
    exact (wordConv_unit_left (wordForest P u) w).symm
  | cons a v ih =>
    change wordConv (P a) (wordForest P (v ++ u)) =
      wordConv (wordConv (P a) (wordForest P v)) (wordForest P u)
    rw [ih]
    funext w
    exact (wordConv_assoc (P a) (wordForest P v) (wordForest P u) w).symm

/-- Positive-degree coefficient families cannot reduce word length. -/
theorem wordForest_zero_of_length_lt (P : α → List α → ℂ)
    (hP : ∀ a, P a [] = 0) (v w : List α) (h : w.length < v.length) :
    wordForest P v w = 0 := by
  induction v generalizing w with
  | nil => simp at h
  | cons a v ih =>
    change wordConv (P a) (wordForest P v) w = 0
    rw [wordConv_eq_finset_range]
    apply Finset.sum_eq_zero
    intro r hr
    have hr' := Finset.mem_range.mp hr
    by_cases hz : r = 0
    · subst r
      simp [hP]
    · have hlt : (w.drop r).length < v.length := by
        simp only [List.length_drop, List.length_cons] at *
        omega
      rw [ih _ hlt, mul_zero]

noncomputable def wordsExact (n : ℕ) : Finset (List α) := by
  classical
  exact Finset.univ.image (List.ofFn : (Fin n → α) → List α)

noncomputable def wordsUpTo (k : ℕ) : Finset (List α) :=
  (Finset.range (k+1)).biUnion wordsExact

theorem mem_wordsExact {n : ℕ} {v : List α} :
    v ∈ wordsExact n ↔ v.length = n := by
  classical
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    subst n
    apply Finset.mem_image.mpr
    exact ⟨fun i : Fin v.length => v[i.val], Finset.mem_univ _, List.ofFn_getElem⟩

theorem mem_wordsUpTo {k : ℕ} {v : List α} :
    v ∈ wordsUpTo k ↔ v.length ≤ k := by
  classical
  simp only [wordsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_wordsExact]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨v.length, by omega, rfl⟩

theorem sum_wordsExact {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : List α → M) :
    ∑ v ∈ wordsExact n, f v = ∑ v : Fin n → α, f (List.ofFn v) := by
  classical
  unfold wordsExact
  exact Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)

theorem sum_wordsUpTo {M : Type*} [AddCommMonoid M]
    (k : ℕ) (f : List α → M) :
    ∑ v ∈ wordsUpTo k, f v =
      ∑ n ∈ Finset.range (k+1), ∑ v : Fin n → α, f (List.ofFn v) := by
  classical
  unfold wordsUpTo
  rw [Finset.sum_biUnion]
  · simp_rw [sum_wordsExact]
  · intro a ha b hb hab
    change Disjoint (wordsExact (α := α) a) (wordsExact b)
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((mem_wordsExact.mp hva).symm.trans (mem_wordsExact.mp hvb))

/-- Reindex a word together with its marked cut by the two resulting words.
The length filter is essential and includes zero-length factors. -/
theorem sum_word_cuts {M : Type*} [AddCommMonoid M]
    (k : ℕ) (H : List α → List α → M) :
    (∑ v ∈ wordsUpTo k, ∑ r ∈ Finset.range (v.length+1),
      H (v.take r) (v.drop r)) =
      ∑ p ∈ ((wordsUpTo k).product (wordsUpTo k)).filter
        (fun p => p.1.length + p.2.length ≤ k), H p.1 p.2 := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.1.take x.2, x.1.drop x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    have hh := Finset.mem_sigma.mp hx
    have hl := mem_wordsUpTo.mp hh.1
    have hr := Finset.mem_range.mp hh.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨mem_wordsUpTo.mpr ?_, mem_wordsUpTo.mpr ?_⟩, ?_⟩
    all_goals
      simp only [List.length_take, List.length_drop]
      omega
  · intro x hx y hy he
    have hx' := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
    have hy' := Finset.mem_range.mp (Finset.mem_sigma.mp hy).2
    have hw : x.1 = y.1 := by
      have h := congrArg (fun p : List α × List α => p.1 ++ p.2) he
      simpa using h
    have hr : x.2 = y.2 := by
      have h := congrArg (fun p : List α × List α => p.1.length) he
      change (x.1.take x.2).length = (y.1.take y.2).length at h
      simp only [List.length_take] at h
      omega
    exact Sigma.ext hw (heq_of_eq hr)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    refine ⟨⟨p.1 ++ p.2, p.1.length⟩, ?_, ?_⟩
    · apply Finset.mem_sigma.mpr
      refine ⟨mem_wordsUpTo.mpr ?_, Finset.mem_range.mpr ?_⟩
      · simpa using hp'
      · simp
    · exact Prod.ext List.take_left List.drop_left
  · intro x _
    rfl

/-- Substitution at a fixed finite cutoff. -/
noncomputable def wordSubstitute (k : ℕ) (Q : α → List α → ℂ)
    (f : List α → ℂ) (w : List α) : ℂ :=
  ∑ v ∈ wordsUpTo k, f v * wordForest Q v w

theorem wordSubstitute_unit (k : ℕ) (Q : α → List α → ℂ) (w : List α) :
    wordSubstitute k Q wordUnit w = wordUnit w := by
  classical
  unfold wordSubstitute
  rw [Finset.sum_eq_single []]
  · simp [wordUnit, wordForest]
  · intro v hv hne
    cases v with
    | nil => exact False.elim (hne rfl)
    | cons a v => simp [wordUnit]
  · intro h
    exact False.elim (h (mem_wordsUpTo.mpr (by simp)))

/-- Multiplicativity of finite substitution for every retained word. -/
theorem wordSubstitute_conv (k : ℕ) (Q : α → List α → ℂ)
    (hQ : ∀ a, Q a [] = 0) (f g : List α → ℂ)
    (w : List α) (hw : w.length ≤ k) :
    wordSubstitute k Q (wordConv f g) w =
      wordConv (wordSubstitute k Q f) (wordSubstitute k Q g) w := by
  classical
  let H := fun v u : List α => f v * g u * wordForest Q (v ++ u) w
  have hcut :
      wordSubstitute k Q (wordConv f g) w =
        ∑ v ∈ wordsUpTo k, ∑ r ∈ Finset.range (v.length+1),
          H (v.take r) (v.drop r) := by
    unfold wordSubstitute
    apply Finset.sum_congr rfl
    intro v hv
    rw [wordConv_eq_finset_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    simp [H]
  rw [hcut, sum_word_cuts]
  have hfilter :
      (∑ p ∈ ((wordsUpTo k).product (wordsUpTo k)).filter
        (fun p => p.1.length + p.2.length ≤ k), H p.1 p.2) =
      ∑ p ∈ (wordsUpTo k).product (wordsUpTo k), H p.1 p.2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have hlen : w.length < (p.1 ++ p.2).length := by
      simp only [Finset.mem_filter, hp, true_and, not_le] at hn
      simp only [List.length_append]
      omega
    simp [H, wordForest_zero_of_length_lt Q hQ _ _ hlen]
  rw [hfilter, wordConv_eq_finset_range]
  change (∑ p ∈ (wordsUpTo (α := α) k) ×ˢ (wordsUpTo (α := α) k), H p.1 p.2) = _
  rw [Finset.sum_product]
  simp only [H, wordForest_append]
  simp_rw [wordConv_eq_finset_range, Finset.mul_sum]
  have hswap : (∑ v ∈ wordsUpTo k, ∑ u ∈ wordsUpTo k,
      ∑ r ∈ Finset.range (w.length+1), f v * g u *
        (wordForest Q v (w.take r) * wordForest Q u (w.drop r))) =
      ∑ r ∈ Finset.range (w.length+1), ∑ v ∈ wordsUpTo k, ∑ u ∈ wordsUpTo k,
        f v * g u * (wordForest Q v (w.take r) * wordForest Q u (w.drop r)) := by
    calc
      _ = ∑ v ∈ wordsUpTo k, ∑ r ∈ Finset.range (w.length+1), ∑ u ∈ wordsUpTo k,
          f v * g u * (wordForest Q v (w.take r) * wordForest Q u (w.drop r)) := by
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  unfold wordSubstitute
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

/-- Equality on retained words propagates through a convolution. -/
theorem wordConv_congr_on_length (k : ℕ)
    {f f' g g' : List α → ℂ}
    (hf : ∀ w, w.length ≤ k → f w = f' w)
    (hg : ∀ w, w.length ≤ k → g w = g' w)
    (w : List α) (hw : w.length ≤ k) :
    wordConv f g w = wordConv f' g' w := by
  rw [wordConv_eq_finset_range, wordConv_eq_finset_range]
  apply Finset.sum_congr rfl
  intro r hr
  rw [hf _ (by simp only [List.length_take]; omega),
    hg _ (by simp only [List.length_drop]; omega)]

/-- Multiplicativity of substitution extends from generators to all forests. -/
theorem wordSubstitute_forest (k : ℕ) (P Q : α → List α → ℂ)
    (hQ : ∀ a, Q a [] = 0) (v w : List α) (hw : w.length ≤ k) :
    wordSubstitute k Q (wordForest P v) w =
      wordForest (fun a => wordSubstitute k Q (P a)) v w := by
  induction v generalizing w with
  | nil => exact wordSubstitute_unit k Q w
  | cons a v ih =>
    change wordSubstitute k Q (wordConv (P a) (wordForest P v)) w =
      wordConv (wordSubstitute k Q (P a))
        (wordForest (fun a => wordSubstitute k Q (P a)) v) w
    rw [wordSubstitute_conv k Q hQ _ _ w hw]
    exact wordConv_congr_on_length k (fun _ _ => rfl) ih w hw

end A37Carleman
