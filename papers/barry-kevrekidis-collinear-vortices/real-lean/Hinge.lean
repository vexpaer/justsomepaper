import Cuts

namespace BarryKevrekidis.Cuts

set_option maxHeartbeats 3000000

/-- Alternating signed pair sum on a contiguous block, beginning with
positive nearest-neighbor sign. -/
def rowScore {α : Type*} (h : α → α → ℝ) (a : α) : List α → ℝ
  | [] => 0
  | b::bs => h a b - rowScore h a bs

def score {α : Type*} (h : α → α → ℝ) : List α → ℝ
  | [] => 0
  | a::as => rowScore h a as + score h as

theorem rowScore_congr {α : Type*} (h k : α → α → ℝ) (a : α) (xs : List α)
    (he : ∀ b ∈ xs, h a b = k a b) : rowScore h a xs = rowScore k a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [rowScore]
    rw [he b (by simp), ih (fun z hz => he z (by simp [hz]))]

theorem score_congr {α : Type*} (h k : α → α → ℝ) (xs : List α)
    (he : ∀ a ∈ xs, ∀ b ∈ xs, h a b = k a b) : score h xs = score k xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [score]
    rw [rowScore_congr h k a as (fun b hb => he a (by simp) b (by simp [hb])),
      ih (fun u hu v hv => he u (by simp [hu]) v (by simp [hv]))]

theorem rowScore_add {α : Type*} (h k : α → α → ℝ) (a : α) (xs : List α) :
    rowScore (fun a b => h a b + k a b) a xs = rowScore h a xs + rowScore k a xs := by
  induction xs with
  | nil => simp [rowScore]
  | cons b bs ih => simp only [rowScore, ih]; ring

theorem score_add {α : Type*} (h k : α → α → ℝ) (xs : List α) :
    score (fun a b => h a b+k a b) xs = score h xs + score k xs := by
  induction xs with
  | nil => simp [score]
  | cons a as ih => simp only [score, rowScore_add, ih]; ring

theorem rowScore_smul {α : Type*} (h : α → α → ℝ) (c : ℝ) (a : α) (xs : List α) :
    rowScore (fun a b => c*h a b) a xs = c*rowScore h a xs := by
  induction xs with
  | nil => simp [rowScore]
  | cons b bs ih => simp only [rowScore, ih]; ring

theorem score_smul {α : Type*} (h : α → α → ℝ) (c : ℝ) (xs : List α) :
    score (fun a b => c*h a b) xs = c*score h xs := by
  induction xs with
  | nil => simp [score]
  | cons a as ih => simp only [score, rowScore_smul, ih]; ring

theorem rowScore_map {α β : Type*} (h : β → β → ℝ) (f : α → β) (a : α) (xs : List α) :
    rowScore h (f a) (xs.map f) = rowScore (fun a b => h (f a) (f b)) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [rowScore, ih]

theorem score_map {α β : Type*} (h : β → β → ℝ) (f : α → β) (xs : List α) :
    score h (xs.map f) = score (fun a b => h (f a) (f b)) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [score, rowScore_map, ih]

theorem rowScore_zero {α : Type*} (a : α) (xs : List α) :
    rowScore (fun _ _ => (0:ℝ)) a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [rowScore, ih]

theorem score_zero {α : Type*} (xs : List α) :
    score (fun _ _ => (0:ℝ)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [score, rowScore_zero, ih]

def cutKernel (a b : Bool) : ℝ := if !a && b then 1 else 0

theorem rowScore_cut (a : Bool) (xs : List Bool) :
    rowScore cutKernel a xs = if a then 0 else (altOne xs : ℝ) := by
  induction xs with
  | nil => cases a <;> simp [rowScore, altOne]
  | cons b bs ih =>
    cases a <;> cases b <;> simp [rowScore, cutKernel, altOne, ih, Int.cast_sub]

theorem score_cut (xs : List Bool) : score cutKernel xs = (directedCut xs : ℝ) := by
  induction xs with
  | nil => simp [score, directedCut]
  | cons a as ih =>
    cases a <;> simp [score, directedCut, rowScore_cut, ih] <;> ring

def posDiff (a b : ℝ) : ℝ := max (b-a) 0

/-- Clipping the highest occupied level down to the next highest level
splits the positive-difference kernel into a smaller one and one cut. -/
theorem clip_identity (a b m M : ℝ) (hm : m < M)
    (ha : a = M ∨ a ≤ m) (hb : b = M ∨ b ≤ m) :
    posDiff a b = posDiff (min a m) (min b m) +
      (M-m)*cutKernel (decide (m < a)) (decide (m < b)) := by
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · simp [posDiff, cutKernel, min_eq_right hm.le, hm]
  · simp [posDiff, cutKernel, min_eq_right hm.le, min_eq_left hb,
      max_eq_right (sub_nonpos.mpr (hb.trans hm.le)),
      max_eq_right (sub_nonpos.mpr hb), hm, not_lt.mpr hb]
  · simp [posDiff, cutKernel, min_eq_left ha, min_eq_right hm.le,
      max_eq_left (sub_nonneg.mpr (ha.trans hm.le)),
      max_eq_left (sub_nonneg.mpr ha), hm, not_lt.mpr ha]
    <;> ring
  · simp [cutKernel, min_eq_left ha, min_eq_left hb, not_lt.mpr ha, not_lt.mpr hb]

/-- All unweighted directed positive-increment sums are nonnegative.
This removes the finite-level decomposition hypothesis in the paper proof. -/
theorem score_posDiff_nonneg_of_mem (s : Finset ℝ) (xs : List ℝ)
    (hxs : ∀ a ∈ xs, a ∈ s) : 0 ≤ score posDiff xs := by
  classical
  induction s using Finset.strongInductionOn generalizing xs with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let M := s.max' hs
      have hM : M ∈ s := s.max'_mem hs
      let t := s.erase M
      by_cases ht : t.Nonempty
      · let m := t.max' ht
        have hm : m ∈ t := t.max'_mem ht
        have hmM : m < M := by
          have hne : m ≠ M := (Finset.mem_erase.mp hm).1
          exact lt_of_le_of_ne (s.le_max' m (Finset.mem_erase.mp hm).2) hne
        have hclass (a : ℝ) (ha : a ∈ s) : a = M ∨ a ≤ m := by
          by_cases h : a = M
          · exact Or.inl h
          · exact Or.inr (t.le_max' a (Finset.mem_erase.mpr ⟨h,ha⟩))
        have hclip (a : ℝ) (ha : a ∈ s) : min a m ∈ t := by
          rcases hclass a ha with h | h
          · rw [h, min_eq_right hmM.le]
            exact hm
          · rw [min_eq_left h]
            exact Finset.mem_erase.mpr ⟨fun he => by subst a; exact (not_lt_of_ge h) hmM, ha⟩
        have hsmall := ih t (Finset.erase_ssubset hM) (xs.map (fun a => min a m))
          (by
            intro a ha
            obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
            exact hclip b (hxs b hb))
        have hcut : 0 ≤ score cutKernel (xs.map (fun a => decide (m < a))) := by
          rw [score_cut]
          exact_mod_cast directedCut_nonneg (xs.map (fun a => decide (m < a)))
        have hid : score posDiff xs =
          score (fun a b => posDiff (min a m) (min b m) +
            (M-m)*cutKernel (decide (m < a)) (decide (m < b))) xs :=
          score_congr _ _ xs (fun a ha b hb => clip_identity a b m M hmM
            (hclass a (hxs a ha)) (hclass b (hxs b hb)))
        rw [hid, score_add, score_smul, ← score_map posDiff (fun a => min a m),
          ← score_map cutKernel (fun a => decide (m < a))]
        exact add_nonneg hsmall (mul_nonneg (sub_nonneg.mpr hmM.le) hcut)
      · have hall (a : ℝ) (ha : a ∈ s) : a = M := by
          by_contra h
          exact ht ⟨a, Finset.mem_erase.mpr ⟨h,ha⟩⟩
        have he : score posDiff xs = score (fun _ _ => 0) xs :=
          score_congr _ _ xs (fun a ha b hb => by
            rw [hall a (hxs a ha), hall b (hxs b hb)]
            simp [posDiff])
        rw [he, score_zero]
    · have he : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as => exact False.elim (hs ⟨a,hxs a (by simp)⟩)
      simp [he, score]

theorem score_posDiff_nonneg (xs : List ℝ) : 0 ≤ score posDiff xs :=
  score_posDiff_nonneg_of_mem xs.toFinset xs (by simp)

end BarryKevrekidis.Cuts
