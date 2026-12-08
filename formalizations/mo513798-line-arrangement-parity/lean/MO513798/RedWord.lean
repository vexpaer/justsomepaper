/-
MO513798/RedWord.lean
Matsumoto's theorem for reduced words of permutations:
any two reduced words for xs are WordEquiv via commutation and braid relations.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.Basic

namespace MO513798

theorem swapAdj_succ_cons (k a b : Nat) (bs : List Nat) :
    swapAdj (k + 1) (a :: b :: bs) = a :: swapAdj k (b :: bs) := rfl

theorem swapAdj_ne_nil (k : Nat) : ∀ {xs : List Nat}, xs ≠ [] → swapAdj k xs ≠ []
  | [], h => absurd rfl h
  | [a], _ => by cases k <;> simp [swapAdj]
  | _ :: _ :: _, _ => by cases k <;> simp [swapAdj]

theorem swapAdj_succ_cons_of_ne_nil (k a : Nat) {xs : List Nat} (h : xs ≠ []) :
    swapAdj (k + 1) (a :: xs) = a :: swapAdj k xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons b bs => rfl

theorem filter_swapAdj_length (k : Nat) (P : Nat → Bool) :
    ∀ xs : List Nat, ((swapAdj k xs).filter P).length = (xs.filter P).length
  | [] => by cases k <;> rfl
  | [_] => by cases k <;> rfl
  | a :: b :: rest => by
    cases k with
    | zero =>
      dsimp [swapAdj]
      rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons]
      by_cases ha : P a <;> by_cases hb : P b <;> simp [ha, hb] <;> omega
    | succ k =>
      rw [swapAdj_succ_cons]
      rw [List.filter_cons, List.filter_cons]
      have ih := filter_swapAdj_length k P (b :: rest)
      by_cases ha : P a <;> simp [ha, ih]

theorem invCount_swapAdj_lt (k : Nat) : ∀ (xs : List Nat) (hk : k + 1 < xs.length),
    xs[k + 1] < xs[k] → invCount (swapAdj k xs) + 1 = invCount xs
  | [], hk, _ => by simp at hk
  | [_], hk, _ => by simp at hk
  | a :: b :: rest, hk, hlt => by
    cases k with
    | zero =>
      have hlt' : b < a := hlt
      have hba : ¬(a < b) := by omega
      dsimp [swapAdj, invCount]
      have hfilt_a : (b :: rest).filter (fun y => decide (y < a)) =
          b :: rest.filter (fun y => decide (y < a)) := by simp [List.filter, hlt']
      have hfilt_b : (a :: rest).filter (fun y => decide (y < b)) =
          rest.filter (fun y => decide (y < b)) := by simp [List.filter, hba]
      rw [hfilt_a, hfilt_b]
      simp [List.length]; omega
    | succ k =>
      rw [swapAdj_succ_cons]
      change ((swapAdj k (b :: rest)).filter (fun y => decide (y < a))).length + invCount (swapAdj k (b :: rest)) + 1 =
        ((b :: rest).filter (fun y => decide (y < a))).length + invCount (b :: rest)
      have ih := invCount_swapAdj_lt k (b :: rest) (by simp at hk ⊢; omega) hlt
      rw [filter_swapAdj_length]
      omega

theorem invCount_swapAdj_le (k : Nat) : ∀ (xs : List Nat),
    invCount xs ≤ invCount (swapAdj k xs) + 1
  | [] => by cases k <;> simp [swapAdj, invCount]
  | [a] => by cases k <;> simp [swapAdj, invCount]
  | a :: b :: rest => by
    cases k with
    | zero =>
      dsimp [swapAdj, invCount]
      by_cases hab : b < a <;> by_cases hba : a < b <;> simp [hab, hba] <;> omega
    | succ k =>
      rw [swapAdj_succ_cons]
      change ((b :: rest).filter (fun y => decide (y < a))).length + invCount (b :: rest) ≤
        ((swapAdj k (b :: rest)).filter (fun y => decide (y < a))).length + invCount (swapAdj k (b :: rest)) + 1
      have ih := invCount_swapAdj_le k (b :: rest)
      rw [filter_swapAdj_length]
      omega

theorem invCount_le_applySwaps (w xs : List Nat) :
    invCount xs ≤ invCount (applySwaps w xs) + w.length := by
  induction w generalizing xs with
  | nil => simp [applySwaps]
  | cons k ks ih =>
    dsimp [applySwaps, List.length]
    have h1 := invCount_swapAdj_le k xs
    have h2 := ih (swapAdj k xs)
    omega

theorem invCount_range (n : Nat) : invCount (List.range n) = 0 := by
  suffices h : ∀ a b, invCount (List.range' a b) = 0 by
    simpa [List.range_eq_range'] using h 0 n
  intro a b
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    dsimp [List.range', invCount]
    have hfilt : (List.range' (a + 1) b).filter (fun y => decide (y < a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rw [List.mem_range'] at hy
      simp; omega
    rw [hfilt, ih (a + 1)]; rfl

theorem invCount_tail_eq {xs : List Nat} {w : List Nat}
    (h : applySwaps w xs = List.range xs.length) (hlen : w.length = invCount xs) :
    ∀ k ks, w = k :: ks →
      ∃ (hk : k + 1 < xs.length), xs[k + 1] < xs[k] ∧
      invCount (swapAdj k xs) = ks.length := by
  intro k ks hw
  subst hw
  have h1 := invCount_le_applySwaps ks (swapAdj k xs)
  have h2 : invCount (applySwaps ks (swapAdj k xs)) = 0 := by
    dsimp [applySwaps] at h; rw [h, invCount_range]
  rw [h2, Nat.zero_add] at h1
  have h3 := invCount_swapAdj_le k xs
  dsimp [List.length] at hlen
  have hlt_len : k + 1 < xs.length := by
    by_cases hkl : k + 1 < xs.length
    · exact hkl
    · exfalso
      have hge : swapAdj k xs = xs := by
        clear h hlen h1 h2 h3
        induction xs generalizing k with
        | nil => cases k <;> rfl
        | cons a rest ih =>
          cases rest with
          | nil => cases k <;> rfl
          | cons b bs =>
            cases k with
            | zero => simp at hkl
            | succ k =>
              rw [swapAdj_succ_cons, ih k (by simp at hkl ⊢; omega)]
      rw [hge] at h1; omega
  have hinv_eq : invCount (swapAdj k xs) = ks.length := by omega
  have hlt_val : xs[k + 1] < xs[k] := by
    by_cases hval : xs[k + 1] < xs[k]
    · exact hval
    · exfalso
      have hle : invCount xs ≤ invCount (swapAdj k xs) := by
        clear h hlen h1 h2 h3 hinv_eq
        induction xs generalizing k with
        | nil => simp at hlt_len
        | cons a rest ih =>
          cases rest with
          | nil => simp at hlt_len
          | cons b bs =>
            cases k with
            | zero =>
              have hba : ¬(b < a) := hval
              dsimp [swapAdj, invCount]
              have hfilt_a : (b :: bs).filter (fun y => decide (y < a)) =
                  bs.filter (fun y => decide (y < a)) := by simp [List.filter, hba]
              have hfilt_b : (a :: bs).filter (fun y => decide (y < b)) =
                  (if a < b then [a] else []) ++ bs.filter (fun y => decide (y < b)) := by
                by_cases hab : a < b <;> simp [List.filter, hab]
              rw [hfilt_a, hfilt_b, List.length_append]
              by_cases hab : a < b <;> simp [hab] <;> omega
            | succ k =>
              rw [swapAdj_succ_cons]
              change ((b :: bs).filter (fun y => decide (y < a))).length + invCount (b :: bs) ≤
                ((swapAdj k (b :: bs)).filter (fun y => decide (y < a))).length + invCount (swapAdj k (b :: bs))
              have ihk := ih k (by simp at hlt_len ⊢; omega) hval
              rw [filter_swapAdj_length]
              omega
      omega
  exact ⟨hlt_len, hlt_val, hinv_eq⟩

theorem isReducedFor_tail {xs : List Nat} {k : Nat} {ks : List Nat}
    (hred : IsReducedFor xs (k :: ks)) :
    IsReducedFor (swapAdj k xs) ks := by
  rcases hred with ⟨hval, happ, hlen⟩
  have htail := invCount_tail_eq happ hlen k ks rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [swapAdj_length]; exact hval.2
  · rw [swapAdj_length]; exact happ
  · exact htail.2.2.symm

theorem isReducedFor_validWord (xs w : List Nat) (hred : IsReducedFor xs w) :
    ValidWord xs.length w := hred.1

theorem swapAdj_comm (j k : Nat) (h : j + 2 ≤ k ∨ k + 2 ≤ j) (xs : List Nat) :
    swapAdj j (swapAdj k xs) = swapAdj k (swapAdj j xs) := by
  induction xs generalizing j k with
  | nil => cases j <;> cases k <;> rfl
  | cons a rest ih =>
    cases rest with
    | nil => cases j <;> cases k <;> rfl
    | cons b bs =>
      cases j with
      | zero =>
        cases k with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ k =>
            dsimp [swapAdj]
            cases bs <;> rfl
      | succ j =>
        cases k with
        | zero =>
          cases j with
          | zero => omega
          | succ j =>
            dsimp [swapAdj]
            cases bs <;> rfl
        | succ k =>
          rw [swapAdj_succ_cons, swapAdj_succ_cons,
              swapAdj_succ_cons_of_ne_nil j a (swapAdj_ne_nil k (by simp)),
              swapAdj_succ_cons_of_ne_nil k a (swapAdj_ne_nil j (by simp)),
              ih j k (by omega)]

theorem swapAdj_braid (k : Nat) (xs : List Nat) (hk : k + 2 < xs.length) :
    swapAdj k (swapAdj (k + 1) (swapAdj k xs)) =
      swapAdj (k + 1) (swapAdj k (swapAdj (k + 1) xs)) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases rest with
    | nil => simp at hk
    | cons b bs =>
      cases bs with
      | nil => exact absurd hk (by simp)
      | cons c cs =>
        cases k with
        | zero => rfl
        | succ k =>
          rw [swapAdj_succ_cons, swapAdj_succ_cons,
              swapAdj_succ_cons_of_ne_nil (k + 1) a (swapAdj_ne_nil k (by simp)),
              swapAdj_succ_cons_of_ne_nil k a (swapAdj_ne_nil (k + 1) (swapAdj_ne_nil k (by simp))),
              swapAdj_succ_cons_of_ne_nil k a (swapAdj_ne_nil (k + 1) (by simp)),
              swapAdj_succ_cons_of_ne_nil (k + 1) a (swapAdj_ne_nil k (swapAdj_ne_nil (k + 1) (by simp))),
              ih k (by simp at hk ⊢; omega)]

theorem wordStep_applySwaps {u v : List Nat} (h : WordStep u v) (xs : List Nat)
    (hval : ValidWord xs.length u) :
    applySwaps u xs = applySwaps v xs := by
  induction h generalizing xs with
  | comm j k hjk suff =>
    dsimp [applySwaps]
    rw [swapAdj_comm j k hjk xs]
  | braidL k suff =>
    dsimp [applySwaps]
    rw [swapAdj_braid k xs hval.2.1]
  | braidR k suff =>
    dsimp [applySwaps]
    rw [← swapAdj_braid k xs hval.1]
  | congr a _ ih =>
    dsimp [applySwaps]
    apply ih (swapAdj a xs)
    rw [swapAdj_length]; exact hval.2

theorem wordStep_validWord {n : Nat} {u v : List Nat} (h : WordStep u v) :
    ValidWord n u ↔ ValidWord n v := by
  induction h with
  | comm j k _ suff => dsimp [ValidWord]; constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3⟩
  | braidL k suff => dsimp [ValidWord]; constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h2, h4⟩
  | braidR k suff => dsimp [ValidWord]; constructor <;> intro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h2, h4⟩
  | congr a _ ih => dsimp [ValidWord]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

theorem wordEquiv_validWord {n : Nat} {u v : List Nat} (h : WordEquiv u v) :
    ValidWord n u ↔ ValidWord n v := by
  induction h with
  | refl => exact Iff.rfl
  | step hs => exact wordStep_validWord hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem wordStep_length {u v : List Nat} (h : WordStep u v) : u.length = v.length := by
  induction h with
  | comm => rfl
  | braidL => rfl
  | braidR => rfl
  | congr _ _ ih => dsimp [List.length]; omega

theorem wordEquiv_length {u v : List Nat} (h : WordEquiv u v) : u.length = v.length := by
  induction h with
  | refl => rfl
  | step hs => exact wordStep_length hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem wordEquiv_applySwaps {u v : List Nat} (h : WordEquiv u v) (xs : List Nat)
    (hval : ValidWord xs.length u) :
    applySwaps u xs = applySwaps v xs := by
  induction h generalizing xs with
  | refl => rfl
  | step hs => exact wordStep_applySwaps hs xs hval
  | symm h1 ih =>
    have hv := (wordEquiv_validWord h1).mpr hval
    exact (ih xs hv).symm
  | trans h1 _ ih1 ih2 =>
    have hv := (wordEquiv_validWord h1).mp hval
    exact (ih1 xs hval).trans (ih2 xs hv)

theorem wordEquiv_isReducedFor {xs u v : List Nat} (h : WordEquiv u v) :
    IsReducedFor xs u ↔ IsReducedFor xs v := by
  constructor <;> intro ⟨hval, happ, hlen⟩
  · refine ⟨(wordEquiv_validWord h).mp hval, ?_, ?_⟩
    · rw [← wordEquiv_applySwaps h xs hval]; exact happ
    · rw [← wordEquiv_length h]; exact hlen
  · refine ⟨(wordEquiv_validWord h).mpr hval, ?_, ?_⟩
    · rw [wordEquiv_applySwaps h xs ((wordEquiv_validWord h).mpr hval)]; exact happ
    · rw [wordEquiv_length h]; exact hlen

theorem wordEquiv_cons (a : Nat) {u v : List Nat} (h : WordEquiv u v) :
    WordEquiv (a :: u) (a :: v) := by
  induction h with
  | refl => exact WordEquiv.refl _
  | step hs => exact WordEquiv.step (WordStep.congr a hs)
  | symm _ ih => exact WordEquiv.symm ih
  | trans _ _ ih1 ih2 => exact WordEquiv.trans ih1 ih2

theorem swapAdj_getElem_of_ne (k i : Nat) :
    ∀ (xs : List Nat) (hi : i < xs.length),
      i ≠ k → i ≠ k + 1 → (swapAdj k xs)[i]'(by rw [swapAdj_length]; exact hi) = xs[i]'hi
  | [], hi, _, _ => by simp at hi
  | [a], hi, _, _ => by cases k <;> rfl
  | a :: b :: rest, hi, h1, h2 => by
    cases k with
    | zero =>
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => rfl
    | succ k =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [swapAdj_succ_cons, List.getElem_cons_succ]
        exact swapAdj_getElem_of_ne k i (b :: rest) (by simp at hi ⊢; omega) (by omega) (by omega)

theorem swapAdj_getElem_k (k : Nat) :
    ∀ (xs : List Nat) (hk : k + 1 < xs.length),
      (swapAdj k xs)[k]'(by rw [swapAdj_length]; omega) = xs[k + 1]'hk
  | [], hk => by simp at hk
  | [_], hk => by simp at hk
  | a :: b :: rest, hk => by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [swapAdj_succ_cons, List.getElem_cons_succ]
      exact swapAdj_getElem_k k (b :: rest) (by simp at hk ⊢; omega)

theorem swapAdj_getElem_k1 (k : Nat) :
    ∀ (xs : List Nat) (hk : k + 1 < xs.length),
      (swapAdj k xs)[k + 1]'(by rw [swapAdj_length]; exact hk) = xs[k]'(by omega)
  | [], hk => by simp at hk
  | [_], hk => by simp at hk
  | a :: b :: rest, hk => by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [swapAdj_succ_cons, List.getElem_cons_succ]
      exact swapAdj_getElem_k1 k (b :: rest) (by simp at hk ⊢; omega)

theorem exists_head_of_inv :
    ∀ (len : Nat) (xs w : List Nat), w.length ≤ len →
      IsReducedFor xs w → ∀ (k : Nat) (hk : k + 1 < xs.length),
        xs[k + 1]'hk < xs[k]'(by omega) →
        ∃ w', WordEquiv w (k :: w') ∧ IsReducedFor (swapAdj k xs) w' := by
  intro len
  induction len with
  | zero =>
    intro xs w hwlen hred k hk hinv
    have hw0 : w = [] := by cases w <;> simp at hwlen ⊢
    subst hw0
    have h0 := hred.2.2
    have := invCount_swapAdj_lt k xs hk hinv
    simp at h0; omega
  | succ len ih =>
    intro xs w hwlen hred k hk hinv
    cases w with
    | nil =>
      have h0 := hred.2.2
      have := invCount_swapAdj_lt k xs hk hinv
      simp at h0; omega
    | cons j w0 =>
      have hw0_len : w0.length ≤ len := by simp at hwlen; omega
      have hw0_red : IsReducedFor (swapAdj j xs) w0 := isReducedFor_tail hred
      have hj_tail := invCount_tail_eq hred.2.1 hred.2.2 j w0 rfl
      have hj_len : j + 1 < xs.length := hj_tail.1
      have hj_inv : xs[j + 1]'hj_len < xs[j]'(by omega) := hj_tail.2.1
      by_cases hjk : j = k
      · subst hjk
        exact ⟨w0, WordEquiv.refl _, hw0_red⟩
      · by_cases hfar : j + 2 ≤ k ∨ k + 2 ≤ j
        · have hk' : k + 1 < (swapAdj j xs).length := by rw [swapAdj_length]; exact hk
          have hinv' : (swapAdj j xs)[k + 1]'hk' < (swapAdj j xs)[k]'(by omega) := by
            rw [swapAdj_getElem_of_ne j (k + 1) xs hk (by omega) (by omega),
                swapAdj_getElem_of_ne j k xs (by omega) (by omega) (by omega)]
            exact hinv
          rcases ih (swapAdj j xs) w0 hw0_len hw0_red k hk' hinv' with
            ⟨w1, hw0_eq, hw1_red⟩
          have heq : WordEquiv (j :: w0) (k :: j :: w1) :=
            WordEquiv.trans (wordEquiv_cons j hw0_eq) (WordEquiv.step (WordStep.comm j k hfar w1))
          exact ⟨j :: w1, heq, isReducedFor_tail ((wordEquiv_isReducedFor heq).mp hred)⟩
        · have hadj : j = k + 1 ∨ k = j + 1 := by omega
          rcases hadj with rfl | rfl
          · have hk2 : k + 2 < xs.length := hj_len
            have hk' : k + 1 < (swapAdj (k + 1) xs).length := by rw [swapAdj_length]; exact hk
            have hinv' : (swapAdj (k + 1) xs)[k + 1]'hk' < (swapAdj (k + 1) xs)[k]'(by omega) := by
              rw [swapAdj_getElem_k (k + 1) xs hk2,
                  swapAdj_getElem_of_ne (k + 1) k xs (by omega) (by omega) (by omega)]
              exact Nat.lt_trans hj_inv hinv
            rcases ih (swapAdj (k + 1) xs) w0 hw0_len hw0_red k hk' hinv' with
              ⟨w1, hw0_eq, hw1_red⟩
            have hw1_len : w1.length ≤ len - 1 := by
              have hlen1 := wordEquiv_length hw0_eq
              simp at hlen1 hwlen; omega
            have hk1' : (k + 1) + 1 < (swapAdj k (swapAdj (k + 1) xs)).length := by
              rw [swapAdj_length, swapAdj_length]; exact hk2
            have hinv'' : (swapAdj k (swapAdj (k + 1) xs))[k + 2]'hk1' <
                (swapAdj k (swapAdj (k + 1) xs))[k + 1]'(by omega) := by
              rw [swapAdj_getElem_of_ne k (k + 2) (swapAdj (k + 1) xs) (by rw [swapAdj_length]; exact hk2) (by omega) (by omega),
                  swapAdj_getElem_k1 (k + 1) xs hk2,
                  swapAdj_getElem_k1 k (swapAdj (k + 1) xs) hk',
                  swapAdj_getElem_of_ne (k + 1) k xs (by omega) (by omega) (by omega)]
              exact hinv
            rcases ih (swapAdj k (swapAdj (k + 1) xs)) w1 (by omega) hw1_red (k + 1) hk1' hinv'' with
              ⟨w2, hw1_eq, _⟩
            have heq : WordEquiv ((k + 1) :: w0) (k :: (k + 1) :: k :: w2) :=
              WordEquiv.trans (wordEquiv_cons (k + 1) hw0_eq)
                (WordEquiv.trans (wordEquiv_cons (k + 1) (wordEquiv_cons k hw1_eq))
                  (WordEquiv.step (WordStep.braidR k w2)))
            exact ⟨(k + 1) :: k :: w2, heq, isReducedFor_tail ((wordEquiv_isReducedFor heq).mp hred)⟩
          · have hj2 : j + 2 < xs.length := hk
            have hj1' : (j + 1) + 1 < (swapAdj j xs).length := by rw [swapAdj_length]; exact hj2
            have hinv' : (swapAdj j xs)[j + 2]'hj1' < (swapAdj j xs)[j + 1]'(by omega) := by
              rw [swapAdj_getElem_of_ne j (j + 2) xs hj2 (by omega) (by omega),
                  swapAdj_getElem_k1 j xs hj_len]
              exact Nat.lt_trans hinv hj_inv
            rcases ih (swapAdj j xs) w0 hw0_len hw0_red (j + 1) hj1' hinv' with
              ⟨w1, hw0_eq, hw1_red⟩
            have hj' : j + 1 < (swapAdj (j + 1) (swapAdj j xs)).length := by
              rw [swapAdj_length, swapAdj_length]; exact hj_len
            have hinv'' : (swapAdj (j + 1) (swapAdj j xs))[j + 1]'hj' <
                (swapAdj (j + 1) (swapAdj j xs))[j]'(by omega) := by
              have hj0 : j < xs.length := by omega
              rw [swapAdj_getElem_k (j + 1) (swapAdj j xs) hj1',
                  swapAdj_getElem_of_ne j (j + 2) xs hj2 (by omega) (by omega),
                  swapAdj_getElem_of_ne (j + 1) j (swapAdj j xs) (by rw [swapAdj_length]; exact hj0) (by omega) (by omega),
                  swapAdj_getElem_k j xs hj_len]
              exact hinv
            rcases ih (swapAdj (j + 1) (swapAdj j xs)) w1
                (by have hlen1 := wordEquiv_length hw0_eq; simp at hlen1 hwlen; omega) hw1_red j hj' hinv'' with
              ⟨w2, hw1_eq, _⟩
            have heq : WordEquiv (j :: w0) ((j + 1) :: j :: (j + 1) :: w2) :=
              WordEquiv.trans (wordEquiv_cons j hw0_eq)
                (WordEquiv.trans (wordEquiv_cons j (wordEquiv_cons (j + 1) hw1_eq))
                  (WordEquiv.step (WordStep.braidL j w2)))
            exact ⟨j :: (j + 1) :: w2, heq, isReducedFor_tail ((wordEquiv_isReducedFor heq).mp hred)⟩

theorem matsumoto (xs u v : List Nat) (hu : IsReducedFor xs u) (hv : IsReducedFor xs v) :
    WordEquiv u v := by
  suffices h : ∀ len xs u v, u.length ≤ len → IsReducedFor xs u → IsReducedFor xs v → WordEquiv u v from
    h u.length xs u v (Nat.le_refl _) hu hv
  intro len
  induction len with
  | zero =>
    intro xs u v hu_len hu hv
    have hu0 : u = [] := by cases u <;> simp at hu_len ⊢
    subst hu0
    have hv0 : v = [] := by
      have h1 := hu.2.2; have h2 := hv.2.2
      cases v <;> simp at h1 h2 ⊢; omega
    subst hv0
    exact WordEquiv.refl []
  | succ len ih =>
    intro xs u v hu_len hu hv
    cases u with
    | nil =>
      have hv0 : v = [] := by
        have h1 := hu.2.2; have h2 := hv.2.2
        cases v <;> simp at h1 h2 ⊢; omega
      subst hv0
      exact WordEquiv.refl []
    | cons k u0 =>
      have hu0_red := isReducedFor_tail hu
      have htail := invCount_tail_eq hu.2.1 hu.2.2 k u0 rfl
      rcases exists_head_of_inv v.length xs v (Nat.le_refl _) hv k htail.1 htail.2.1 with
        ⟨v0, hv_eq, hv0_red⟩
      have hu0_eq_v0 := ih (swapAdj k xs) u0 v0 (by simp at hu_len; omega) hu0_red hv0_red
      exact WordEquiv.trans (wordEquiv_cons k hu0_eq_v0) (WordEquiv.symm hv_eq)

end MO513798
