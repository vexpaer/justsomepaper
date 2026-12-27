/-
MO513798/BubbleCycles.lean
Bubble-sort reduced word for revList n and mod-8 parity obstruction.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.RedWord

namespace MO513798

def bubblePass (k : Nat) : List Nat :=
  List.range k

def bubbleWord : Nat → List Nat
  | 0 => []
  | n + 1 => bubblePass n ++ bubbleWord n

theorem bubblePass_validWord (n : Nat) : ∀ k ≤ n, ValidWord (n + 1) (bubblePass k) := by
  intro k hk
  dsimp [bubblePass]
  suffices h : ∀ a b, a + b ≤ n → ValidWord (n + 1) (List.range' a b) by
    simpa [List.range_eq_range'] using h 0 k (by omega)
  intro a b hab
  induction b generalizing a with
  | zero => exact trivial
  | succ b ih =>
    dsimp [List.range', ValidWord]
    exact ⟨by omega, ih (a + 1) (by omega)⟩

theorem validWord_append {n : Nat} {u v : List Nat} :
    ValidWord n u → ValidWord n v → ValidWord n (u ++ v) := by
  intro hu hv
  induction u with
  | nil => exact hv
  | cons a u ih => exact ⟨hu.1, ih hu.2⟩

theorem validWord_mono {n m : Nat} (h : n ≤ m) :
    ∀ {w : List Nat}, ValidWord n w → ValidWord m w
  | [], _ => trivial
  | _ :: _, hw => ⟨Nat.lt_of_lt_of_le hw.1 h, validWord_mono h hw.2⟩

theorem bubbleWord_validWord (n : Nat) : ValidWord n (bubbleWord n) := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    dsimp [bubbleWord]
    exact validWord_append (bubblePass_validWord n n (Nat.le_refl _)) (validWord_mono (by omega) ih)

theorem bubblePass_length (k : Nat) : (bubblePass k).length = k := by
  dsimp [bubblePass]; exact List.length_range

theorem bubbleWord_length (n : Nat) : (bubbleWord n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [bubbleWord]
    rw [List.length_append, bubblePass_length, ih, tri_succ n]
    omega

theorem applySwaps_range'_push (x : Nat) :
    ∀ (a b : Nat) (pref suff : List Nat),
      pref.length = a → b ≤ suff.length →
      applySwaps (List.range' a b) (pref ++ x :: suff) =
        pref ++ suff.take b ++ [x] ++ suff.drop b
  | a, 0, pref, suff, _, _ => by
    dsimp [List.range', applySwaps]; simp
  | a, b + 1, pref, [], _, hb => by simp at hb
  | a, b + 1, pref, y :: suff, ha, hb => by
    dsimp [List.range', applySwaps]
    have hswap : swapAdj a (pref ++ x :: y :: suff) = (pref ++ [y]) ++ x :: suff := by
      clear hb
      induction pref generalizing a with
      | nil =>
        cases a with
        | zero => rfl
        | succ a => simp at ha
      | cons p ps ih =>
        cases a with
        | zero => simp at ha
        | succ a =>
          dsimp [List.cons_append]
          rw [swapAdj_succ_cons_of_ne_nil a p (by simp), ih a (by simp at ha; omega)]
    rw [hswap]
    have ih := applySwaps_range'_push x (a + 1) b (pref ++ [y]) suff (by simp [ha]) (by simp at hb; omega)
    rw [ih]
    simp

theorem applySwaps_bubblePass (n : Nat) :
    applySwaps (bubblePass n) (revList (n + 1)) = revList n ++ [n] := by
  have hrev : revList (n + 1) = n :: revList n := by
    dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl
  rw [hrev]
  dsimp [bubblePass]
  rw [List.range_eq_range']
  have h := applySwaps_range'_push n 0 n [] (revList n) rfl (by rw [revList_length]; exact Nat.le_refl _)
  have hle : (revList n).length ≤ n := by rw [revList_length]; exact Nat.le_refl _
  rw [List.take_of_length_le hle, List.drop_of_length_le hle] at h
  simpa using h

theorem swapAdj_append_single (k : Nat) (xs : List Nat) (z : Nat) (hk : k + 1 < xs.length) :
    swapAdj k (xs ++ [z]) = swapAdj k xs ++ [z] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k =>
        change swapAdj (k + 1) (a :: (b :: bs ++ [z])) = swapAdj (k + 1) (a :: b :: bs) ++ [z]
        rw [swapAdj_succ_cons_of_ne_nil k a (by simp), swapAdj_succ_cons, ih k (by simp at hk ⊢; omega)]; rfl

theorem applySwaps_append_single (w : List Nat) (xs : List Nat) (z : Nat)
    (hval : ValidWord xs.length w) :
    applySwaps w (xs ++ [z]) = applySwaps w xs ++ [z] := by
  induction w generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    dsimp [applySwaps]
    rw [swapAdj_append_single k xs z hval.1, ih (swapAdj k xs) (by rw [swapAdj_length]; exact hval.2)]

theorem invCount_revList (n : Nat) : invCount (revList n) = n * (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrev : revList (n + 1) = n :: revList n := by
      dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev]
    dsimp [invCount]
    have hfilt : (revList n).filter (fun y => decide (y < n)) = revList n := by
      rw [List.filter_eq_self]
      intro y hy
      exact decide_eq_true (revList_mem_lt n y hy)
    rw [hfilt, revList_length, ih, tri_succ n]
    omega

theorem bubbleWord_isReducedFor (n : Nat) : IsReducedFor (revList n) (bubbleWord n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [revList_length]; exact bubbleWord_validWord n
  · rw [revList_length]
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [bubbleWord]
      rw [applySwaps_append, applySwaps_bubblePass,
          applySwaps_append_single (bubbleWord n) (revList n) n (by rw [revList_length]; exact bubbleWord_validWord n),
          ih, List.range_succ]
  · rw [bubbleWord_length, invCount_revList]

theorem bubble_cycle_count_parity_even_mod8 (m : Nat)
    (hmod : (2 * m + 1) % 8 = 1 ∨ (2 * m + 1) % 8 = 7) :
    (m * (m + 1) / 2) % 2 = 0 := by
  have hm : m % 4 = 0 ∨ m % 4 = 3 := by omega
  rcases hm with h0 | h3
  · have h4 : ∃ q, m = 4 * q := ⟨m / 4, by omega⟩
    rcases h4 with ⟨q, rfl⟩
    have : 4 * q * (4 * q + 1) = 4 * (q * (4 * q + 1)) := Nat.mul_assoc 4 q (4 * q + 1)
    rw [this]; omega
  · have h4 : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
    rcases h4 with ⟨q, rfl⟩
    have : (4 * q + 3) * (4 * q + 3 + 1) = 4 * ((4 * q + 3) * (q + 1)) := by
      rw [show 4 * q + 3 + 1 = 4 * (q + 1) by omega]
      rw [Nat.mul_left_comm]
    rw [this]; omega

theorem no_single_cycle_mod8 (m : Nat)
    (hmod : (2 * m + 1) % 8 = 1 ∨ (2 * m + 1) % 8 = 7) :
    m * (m + 1) / 2 ≠ 1 := by
  have heven := bubble_cycle_count_parity_even_mod8 m hmod
  omega

end MO513798
