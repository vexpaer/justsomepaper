/-
Copyright (c) 2026. All rights reserved.
Clipped-distance jump-injection bound and immediate special-case bounds
for Vetrík–Imran–Knor–Škrekovski (2023), Conjecture 1.
-/

import CirculantMetricDim.Basic

namespace CirculantMetricDim

/-- Clipped distance `max(1, distCK(x, w))`, which equals `distCK(x, w)` whenever `x ≠ w`. -/
def clippedDist (n k : Nat) (x w : Fin n) : Nat :=
  max 1 (distCK n k x w)

/-- Jump indicator for a single landmark `w`: true iff `clippedDist(·, w)` changes
    between `x` and `nextFin n x`. -/
def isJump (n k : Nat) (w x : Fin n) : Bool :=
  decide (clippedDist n k x w ≠ clippedDist n k (nextFin n x) w)

/-- Combined jump indicator for a resolving set `W`. -/
def isJumpSet (n k : Nat) (W : List (Fin n)) (x : Fin n) : Bool :=
  W.any (fun w => isJump n k w x)

/-- Number of jumps per side for a single landmark: `q = ⌊(⌊n/2⌋ - 1) / k⌋`. -/
def jumpHalfCount (n k : Nat) : Nat :=
  (n / 2 - 1) / k

private theorem nodup_map_of_inj_on {α β : Type} (l : List α) (f : α → β)
    (hnodup : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.mp hnodup).1
    have ht : t.Nodup := (List.nodup_cons.mp hnodup).2
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact ha (hba ▸ hb)

theorem clippedDist_eq_distCK_of_ne {n k : Nat} (hk : 1 ≤ k) {x w : Fin n} (hne : x ≠ w) :
    clippedDist n k x w = distCK n k x w := by
  have hpos : 0 < distCK n k x w := by
    by_cases h0 : distCK n k x w = 0
    · exfalso; exact hne ((distCK_eq_zero_iff hk x w).mp h0)
    · omega
  unfold clippedDist
  omega

/-- Arithmetic criterion for a jump of `d ↦ max 1 ((d + k - 1) / k)` between `d` and `d + 1`. -/
theorem clipped_step_ne_iff {k d : Nat} (hk : 1 ≤ k) :
    max 1 ((d + k - 1) / k) ≠ max 1 ((d + 1 + k - 1) / k) ↔ 1 ≤ d ∧ d % k = 0 := by
  constructor
  · intro hne
    by_cases hd0 : d = 0
    · subst hd0
      have h1 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (0 + 1 + k - 1) / k = 1 := by
        have : 0 + 1 + k - 1 = k := by omega
        rw [this, Nat.div_self (by omega)]
      rw [h1, h2] at hne
      simp at hne
    · refine ⟨by omega, ?_⟩
      by_cases hmod : d % k = 0
      · exact hmod
      · exfalso
        have hr_lt : d % k < k := Nat.mod_lt d (by omega)
        have hdiv_eq : (d + k - 1) / k = (d + 1 + k - 1) / k := by
          have h1 : d + k - 1 = k * (d / k) + (d % k + k - 1) := by
            have := Nat.div_add_mod d k; omega
          have h2 : d + 1 + k - 1 = k * (d / k) + (d % k + k) := by
            have := Nat.div_add_mod d k; omega
          rw [h1, h2, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega)]
          have ha : (d % k + k - 1) / k = 1 := by
            have hge := Nat.div_pos (by omega : k ≤ d % k + k - 1) (by omega : 0 < k)
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : d % k + k - 1 < 2 * k)
            omega
          have hb : (d % k + k) / k = 1 := by
            have hge := Nat.div_pos (by omega : k ≤ d % k + k) (by omega : 0 < k)
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : d % k + k < 2 * k)
            omega
          rw [ha, hb]
        exact hne (by rw [hdiv_eq])
  · rintro ⟨hd1, hmod⟩
    have hq : d = k * (d / k) := by
      have := Nat.div_add_mod d k; omega
    have hq_pos : 1 ≤ d / k := by
      cases h0 : d / k with
      | zero => rw [h0, Nat.mul_zero] at hq; omega
      | succ _ => omega
    have h1 : (d + k - 1) / k = d / k := by
      have heq : d + k - 1 = k * (d / k) + (k - 1) := by omega
      have hlt : k - 1 < k := by omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have h2 : (d + 1 + k - 1) / k = d / k + 1 := by
      have heq : d + 1 + k - 1 = k * (d / k) + k := by omega
      rw [heq, Nat.mul_add_div (by omega), Nat.div_self (by omega)]
    rw [h1, h2]
    omega

/-- Exact characterization of the jump positions of a single landmark `w`. -/
theorem isJump_iff {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (w x : Fin n) :
    isJump n k w x = true ↔
      (∃ j, 1 ≤ j ∧ j ≤ jumpHalfCount n k ∧ subMod n x w = j * k) ∨
      (∃ j, 1 ≤ j ∧ j ≤ jumpHalfCount n k ∧ subMod n x w = n - 1 - j * k) := by
  let s := subMod n x w
  have hs_lt : s < n := subMod_lt x w
  have hx_eq : x = addMod n w s := (addMod_subMod x w).symm
  have hnext_eq : nextFin n x = addMod n w ((s + 1) % n) := by
    rw [nextFin_eq_addMod, hx_eq, addMod_add, addMod_mod]
  have hcd_x : circDist n x w = min s (n - s) := by
    calc circDist n x w
        = circDist n (addMod n w s) w := congrArg (fun u => circDist n u w) hx_eq
      _ = min s (n - s) := circDist_addMod_self w s hs_lt
  have hcd_nx : circDist n (nextFin n x) w = min ((s + 1) % n) (n - (s + 1) % n) := by
    rw [hnext_eq]
    exact circDist_addMod_self w ((s + 1) % n) (Nat.mod_lt _ (by omega))
  unfold isJump clippedDist distCK
  rw [decide_eq_true_eq, hcd_x, hcd_nx]
  by_cases hlow : s < n / 2
  · have hmod_s1 : (s + 1) % n = s + 1 := Nat.mod_eq_of_lt (by omega)
    have hm1 : min s (n - s) = s := by omega
    have hm2 : min ((s + 1) % n) (n - (s + 1) % n) = s + 1 := by rw [hmod_s1]; omega
    rw [hm1, hm2, clipped_step_ne_iff hk]
    constructor
    · rintro ⟨hs1, hmod⟩
      left
      refine ⟨s / k, ?_, ?_, ?_⟩
      · cases h0 : s / k with
        | zero => have := Nat.div_add_mod s k; rw [h0, Nat.mul_zero] at this; omega
        | succ _ => omega
      · unfold jumpHalfCount
        exact Nat.div_le_div_right (by omega)
      · have := Nat.div_add_mod s k
        rw [Nat.mul_comm]
        omega
    · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
      · refine ⟨by have : 1 * k ≤ j * k := Nat.mul_le_mul_right k hj1; omega, ?_⟩
        show subMod n x w % k = 0
        rw [hseq, Nat.mul_mod_left]
      · exfalso
        have hjk_le : j * k ≤ n / 2 - 1 := by
          have h1 : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
          have h2 : jumpHalfCount n k * k ≤ n / 2 - 1 := by
            unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
          omega
        omega
  · by_cases hmid : s = n / 2 ∧ n % 2 = 1
    · have hmod_s1 : (s + 1) % n = s + 1 := Nat.mod_eq_of_lt (by omega)
      have hm1 : min s (n - s) = n / 2 := by omega
      have hm2 : min ((s + 1) % n) (n - (s + 1) % n) = n / 2 := by rw [hmod_s1]; omega
      rw [hm1, hm2]
      constructor
      · intro h; exact absurd rfl h
      · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
        · have hjk_le : j * k ≤ n / 2 - 1 := by
            have h1 : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
            have h2 : jumpHalfCount n k * k ≤ n / 2 - 1 := by
              unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
            omega
          omega
        · have hjk_le : j * k ≤ n / 2 - 1 := by
            have h1 : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
            have h2 : jumpHalfCount n k * k ≤ n / 2 - 1 := by
              unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
            omega
          omega
    · by_cases hlast : s = n - 1
      · have hmod_s1 : (s + 1) % n = 0 := by
          have : s + 1 = n := by omega
          rw [this, Nat.mod_self]
        have hm1 : min s (n - s) = 1 := by omega
        have hm2 : min ((s + 1) % n) (n - (s + 1) % n) = 0 := by rw [hmod_s1]; omega
        rw [hm1, hm2]
        have h1 : (1 + k - 1) / k = 1 := by
          have : 1 + k - 1 = k := by omega
          rw [this, Nat.div_self (by omega)]
        have h0 : (0 + k - 1) / k = 0 := Nat.div_eq_of_lt (by omega)
        rw [h1, h0]
        constructor
        · intro h; simp at h
        · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
          · have hjk_le : j * k ≤ n / 2 - 1 := by
              have h1' : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
              have h2' : jumpHalfCount n k * k ≤ n / 2 - 1 := by
                unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
              omega
            omega
          · have : 1 * k ≤ j * k := Nat.mul_le_mul_right k hj1
            omega
      · have hmod_s1 : (s + 1) % n = s + 1 := Nat.mod_eq_of_lt (by omega)
        let d := n - 1 - s
        have hm1 : min s (n - s) = d + 1 := by omega
        have hm2 : min ((s + 1) % n) (n - (s + 1) % n) = d := by rw [hmod_s1]; omega
        rw [hm1, hm2, ne_comm, clipped_step_ne_iff hk]
        constructor
        · rintro ⟨hd1, hmod⟩
          right
          refine ⟨d / k, ?_, ?_, ?_⟩
          · cases h0 : d / k with
            | zero => have := Nat.div_add_mod d k; rw [h0, Nat.mul_zero] at this; omega
            | succ _ => omega
          · unfold jumpHalfCount
            exact Nat.div_le_div_right (by omega)
          · have := Nat.div_add_mod d k
            have hdk : d = (d / k) * k := by rw [Nat.mul_comm]; omega
            omega
        · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
          · exfalso
            have hjk_le : j * k ≤ n / 2 - 1 := by
              have h1' : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
              have h2' : jumpHalfCount n k * k ≤ n / 2 - 1 := by
                unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
              omega
            omega
          · have hjk_le : j * k ≤ n / 2 - 1 := by
              have h1' : j * k ≤ jumpHalfCount n k * k := Nat.mul_le_mul_right k hjq
              have h2' : jumpHalfCount n k * k ≤ n / 2 - 1 := by
                unfold jumpHalfCount; rw [Nat.mul_comm]; exact Nat.mul_div_le (n / 2 - 1) k
              omega
            have hdeq : d = j * k := by omega
            rw [hdeq]
            refine ⟨by have : 1 * k ≤ j * k := Nat.mul_le_mul_right k hj1; omega,
                    Nat.mul_mod_left j k⟩

/-- Every single landmark `w` produces exactly `2 * jumpHalfCount n k` jumps. -/
theorem jump_count_single_eq {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (w : Fin n) :
    ((List.finRange n).filter (isJump n k w)).length = 2 * jumpHalfCount n k := by
  let q := jumpHalfCount n k
  have hqk : q * k ≤ n / 2 - 1 := by
    show ((n / 2 - 1) / k) * k ≤ n / 2 - 1
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (n / 2 - 1) k
  let rise := (List.range q).map (fun i => addMod n w ((i + 1) * k))
  let fall := (List.range q).map (fun i => addMod n w (n - 1 - (i + 1) * k))
  let allJumps := rise ++ fall
  have hall_len : allJumps.length = 2 * q := by
    simp [allJumps, rise, fall]; omega
  have hle : ((List.finRange n).filter (isJump n k w)).length ≤ allJumps.length := by
    apply length_le_of_inj _ _ id (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x hx
      rw [List.mem_filter] at hx
      rcases (isJump_iff hk hn w x).mp hx.2 with ⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩
      · apply List.mem_append_left
        rw [List.mem_map]
        refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
        have hj' : j - 1 + 1 = j := by omega
        rw [hj', ← hseq, addMod_subMod]; rfl
      · apply List.mem_append_right
        rw [List.mem_map]
        refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
        have hj' : j - 1 + 1 = j := by omega
        rw [hj', ← hseq, addMod_subMod]; rfl
    · intro x _ y _ h; exact h
  have hrise_nodup : rise.Nodup := by
    apply nodup_map_of_inj_on (List.range q) _ List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have h1 := congrArg (fun x => subMod n x w) heq
    simp only [subMod_addMod_self] at h1
    have hi_lt : (i + 1) * k < n := by
      have : (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hj_lt : (j + 1) * k < n := by
      have : (j + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at h1
    have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h1
    omega
  have hfall_nodup : fall.Nodup := by
    apply nodup_map_of_inj_on (List.range q) _ List.nodup_range
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    have h1 := congrArg (fun x => subMod n x w) heq
    simp only [subMod_addMod_self] at h1
    have hi_le : (i + 1) * k ≤ n / 2 - 1 := by
      have : (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hj_le : (j + 1) * k ≤ n / 2 - 1 := by
      have : (j + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have hmul : (i + 1) * k = (j + 1) * k := by omega
    have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul
    omega
  have hdisj : ∀ x ∈ rise, x ∉ fall := by
    intro x hxr hxf
    rw [List.mem_map] at hxr hxf
    rcases hxr with ⟨i, hi, rfl⟩
    rcases hxf with ⟨j, hj, heq⟩
    rw [List.mem_range] at hi hj
    have h1 := congrArg (fun z => subMod n z w) heq
    simp only [subMod_addMod_self] at h1
    have hi_le : (i + 1) * k ≤ n / 2 - 1 := by
      have : (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    have hj_le : (j + 1) * k ≤ n / 2 - 1 := by
      have : (j + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
      omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hall_nodup : allJumps.Nodup :=
    List.nodup_append.mpr ⟨hrise_nodup, hfall_nodup, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hge : allJumps.length ≤ ((List.finRange n).filter (isJump n k w)).length := by
    apply length_le_of_inj _ _ id hall_nodup
    · intro x hx
      rw [List.mem_filter]
      refine ⟨List.mem_finRange x, (isJump_iff hk hn w x).mpr ?_⟩
      rcases List.mem_append.mp hx with hxr | hxf
      · left
        rw [List.mem_map] at hxr
        rcases hxr with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        refine ⟨i + 1, by omega, by omega, ?_⟩
        rw [subMod_addMod_self]
        have : (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
        exact Nat.mod_eq_of_lt (by omega)
      · right
        rw [List.mem_map] at hxf
        rcases hxf with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        refine ⟨i + 1, by omega, by omega, ?_⟩
        rw [subMod_addMod_self]
        have : (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
        exact Nat.mod_eq_of_lt (by omega)
    · intro x _ y _ h; exact h
  omega

/-- Total number of jumps of `W` is at most `2 * jumpHalfCount n k * W.length`. -/
theorem jump_set_le {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) (W : List (Fin n)) :
    ((List.finRange n).filter (isJumpSet n k W)).length ≤ 2 * jumpHalfCount n k * W.length := by
  have h1 : ((List.finRange n).filter (isJumpSet n k W)).length ≤
      (W.map (fun w => ((List.finRange n).filter (isJump n k w)).length)).sum :=
    length_filter_any_le (List.finRange n) W (isJump n k)
  have hsum : ∀ L : List (Fin n),
      (L.map (fun w => ((List.finRange n).filter (isJump n k w)).length)).sum =
      2 * jumpHalfCount n k * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [jump_count_single_eq hk hn w, ih, Nat.mul_succ]
      omega
  rw [hsum W] at h1
  exact h1

/-! ### Clockwise-first-jump injection -/

theorem resolving_nonempty {n k : Nat} (hn : 2 ≤ n) {W : List (Fin n)}
    (hW : IsResolvingSet n k W) : W ≠ [] := by
  intro hempty
  subst hempty
  have h01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    hW.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (fun w hw => absurd hw (List.not_mem_nil))
  have hval := congrArg Fin.val h01
  simp at hval

/-- Fuel-based clockwise search for the first jump starting at `x`. -/
def findJumpStep (n k : Nat) (W : List (Fin n)) (x : Fin n) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if isJumpSet n k W x = true then 0
    else 1 + findJumpStep n k W (nextFin n x) fuel

/-- First jump encountered walking clockwise from `x`. -/
def firstJump (n k : Nat) (W : List (Fin n)) (x : Fin n) : Fin n :=
  addMod n x (findJumpStep n k W x n)

private theorem findJumpStep_spec {n k : Nat} (W : List (Fin n)) :
    ∀ (fuel : Nat) (x : Fin n),
      (∃ t, t < fuel ∧ isJumpSet n k W (addMod n x t) = true) →
      isJumpSet n k W (addMod n x (findJumpStep n k W x fuel)) = true ∧
      ∀ w ∈ W, clippedDist n k x w =
        clippedDist n k (addMod n x (findJumpStep n k W x fuel)) w := by
  intro fuel
  induction fuel with
  | zero =>
    intro x ⟨t, ht, _⟩; omega
  | succ f ih =>
    intro x ⟨t, ht, hjt⟩
    unfold findJumpStep
    by_cases hj0 : isJumpSet n k W x = true
    · simp [hj0, addMod_zero]
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte]
      have ht_pos : 1 ≤ t := by
        by_cases h0 : t = 0
        · subst h0; rw [addMod_zero] at hjt; exact absurd hjt hj0
        · omega
      have hex : ∃ t', t' < f ∧ isJumpSet n k W (addMod n (nextFin n x) t') = true := by
        refine ⟨t - 1, by omega, ?_⟩
        rw [nextFin_eq_addMod, addMod_add]
        have h1 : 1 + (t - 1) = t := by omega
        rw [h1]; exact hjt
      rcases ih (nextFin n x) hex with ⟨hj_rec, hcd_rec⟩
      have hadd_eq : addMod n x (1 + findJumpStep n k W (nextFin n x) f) =
          addMod n (nextFin n x) (findJumpStep n k W (nextFin n x) f) := by
        rw [nextFin_eq_addMod, addMod_add]
      rw [hadd_eq]
      refine ⟨hj_rec, ?_⟩
      intro w hw
      have hnojump : isJump n k w x = false := by
        by_cases hjw : isJump n k w x = true
        · exfalso
          apply hj0
          unfold isJumpSet
          rw [List.any_eq_true]
          exact ⟨w, hw, hjw⟩
        · cases h : isJump n k w x
          · rfl
          · exact absurd h hjw
      have heq_step : clippedDist n k x w = clippedDist n k (nextFin n x) w := by
        unfold isJump at hnojump
        exact Classical.not_not.mp (of_decide_eq_false hnojump)
      rw [heq_step]
      exact hcd_rec w hw

theorem exists_jump_of_nonempty {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {W : List (Fin n)} (hne : W ≠ []) :
    ∃ e : Fin n, isJumpSet n k W e = true := by
  cases W with
  | nil => exact absurd rfl hne
  | cons w ws =>
    refine ⟨addMod n w k, ?_⟩
    unfold isJumpSet
    rw [List.any_eq_true]
    refine ⟨w, List.mem_cons_self .., (isJump_iff hk hn w _).mpr ?_⟩
    left
    refine ⟨1, by omega, ?_, ?_⟩
    · unfold jumpHalfCount
      exact Nat.div_pos (by omega) (by omega)
    · rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

theorem firstJump_mem_and_clippedDist {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {W : List (Fin n)} (hne : W ≠ []) (x : Fin n) :
    isJumpSet n k W (firstJump n k W x) = true ∧
    ∀ w ∈ W, clippedDist n k x w = clippedDist n k (firstJump n k W x) w := by
  rcases exists_jump_of_nonempty hk hn hne with ⟨e, he⟩
  have hex : ∃ t, t < n ∧ isJumpSet n k W (addMod n x t) = true := by
    refine ⟨subMod n e x, subMod_lt e x, ?_⟩
    rw [addMod_subMod]; exact he
  exact findJumpStep_spec W n x hex

/-- Fundamental injection bound: `n - |W| ≤ |E_W|`. -/
theorem outside_le_jumpSet {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    n - W.length ≤ ((List.finRange n).filter (isJumpSet n k W)).length := by
  have hne := resolving_nonempty (by omega) hW
  rw [← length_finRange_filter_not_mem W hW.1]
  apply length_le_of_inj _ _ (firstJump n k W)
    (List.Pairwise.filter _ (List.nodup_finRange n))
  · intro x _
    rw [List.mem_filter]
    exact ⟨List.mem_finRange _, (firstJump_mem_and_clippedDist hk hn hne x).1⟩
  · intro x hx y hy hfj
    rw [List.mem_filter] at hx hy
    have hx_not : x ∉ W := fun hmem => by simp [hmem] at hx
    have hy_not : y ∉ W := fun hmem => by simp [hmem] at hy
    apply hW.2 x y
    intro w hw
    have hxne : x ≠ w := fun heq => hx_not (heq ▸ hw)
    have hyne : y ≠ w := fun heq => hy_not (heq ▸ hw)
    rw [← clippedDist_eq_distCK_of_ne hk hxne, ← clippedDist_eq_distCK_of_ne hk hyne]
    rw [(firstJump_mem_and_clippedDist hk hn hne x).2 w hw,
        (firstJump_mem_and_clippedDist hk hn hne y).2 w hw, hfj]

/-- Universal arc bound: for `n ≥ 2k + 2`, `n ≤ (2q + 1) * |W|`. -/
theorem universal_arc_bound {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    n ≤ (2 * jumpHalfCount n k + 1) * W.length := by
  have h1 := outside_le_jumpSet hk hn hW
  have h2 := jump_set_le hk hn W
  have hmul : (2 * jumpHalfCount n k + 1) * W.length =
      2 * jumpHalfCount n k * W.length + W.length := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Immediate special-case bounds (`n = 2k+1, 2k+2, 2k+3, 4k+2`) -/

/-- `n = 2k + 1`: `C_{2k+1}(1,...,k) = K_{2k+1}`, so `|W| ≥ 2k`. -/
theorem bound_2k_plus_1 {k n : Nat} (hk : 1 ≤ k) (hn : n = 2 * k + 1)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    2 * k ≤ W.length := by
  have hout : ((List.finRange n).filter (fun x => !decide (x ∈ W))).length ≤ 1 := by
    have hle : ((List.finRange n).filter (fun x => !decide (x ∈ W))).length ≤ [()].length := by
      apply length_le_of_inj _ _ (fun _ => ()) (List.Pairwise.filter _ (List.nodup_finRange n))
      · intro _ _; exact List.mem_cons_self ..
      · intro x hx y hy _
        rw [List.mem_filter] at hx hy
        have hx_not : x ∉ W := fun hm => by simp [hm] at hx
        have hy_not : y ∉ W := fun hm => by simp [hm] at hy
        apply hW.2 x y
        intro w hw
        have hxne : x ≠ w := fun h => hx_not (h ▸ hw)
        have hyne : y ≠ w := fun h => hy_not (h ▸ hw)
        have hdist1 : ∀ u : Fin n, u ≠ w → distCK n k u w = 1 := by
          intro u huw
          unfold distCK
          have h1 := circDist_le_half u w
          have h0 : circDist n u w ≠ 0 := fun h => huw ((circDist_eq_zero_iff u w).mp h)
          have hge := Nat.div_pos (by omega : k ≤ circDist n u w + k - 1) (by omega : 0 < k)
          have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n u w + k - 1 < 2 * k)
          omega
        rw [hdist1 x hxne, hdist1 y hyne]
    simpa using hle
  rw [length_finRange_filter_not_mem W hW.1] at hout
  omega

/-- `n = 2k + 2`: antipodal pairs `{x, x + k + 1}` cannot both lie outside `W`, so `|W| ≥ k + 1`. -/
theorem bound_2k_plus_2 {k n : Nat} (hk : 1 ≤ k) (hn : n = 2 * k + 2)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    k + 1 ≤ W.length := by
  have hout_le : ((List.finRange n).filter (fun x => !decide (x ∈ W))).length ≤ W.length := by
    apply length_le_of_inj _ _ (fun x => addMod n x (k + 1))
      (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x hx
      rw [List.mem_filter] at hx
      have hx_not : x ∉ W := fun hm => by simp [hm] at hx
      by_cases hmem : addMod n x (k + 1) ∈ W
      · exact hmem
      · exfalso
        have heq : x = addMod n x (k + 1) := by
          apply hW.2 x (addMod n x (k + 1))
          intro w hw
          have hxne : x ≠ w := fun h => hx_not (h ▸ hw)
          have hane : addMod n x (k + 1) ≠ w := fun h => hmem (h ▸ hw)
          have hnot_antip1 : x ≠ addMod n w (k + 1) := by
            intro h
            have h2 : addMod n x (k + 1) = w := by
              rw [h, addMod_add]
              have : k + 1 + (k + 1) = n := by omega
              rw [this, addMod_n]
            exact hane h2
          have hnot_antip2 : addMod n x (k + 1) ≠ addMod n w (k + 1) :=
            fun h => hxne (addMod_inj (k + 1) h)
          have hdist1 : ∀ u : Fin n, u ≠ w → u ≠ addMod n w (k + 1) → distCK n k u w = 1 := by
            intro u huw hua
            have hcd_le : circDist n u w ≤ k := by
              have hhalf := circDist_le_half u w
              by_cases hmax : circDist n u w = k + 1
              · exfalso
                unfold circDist at hmax
                have hsm : subMod n u w = k + 1 := by
                  have hsum := subMod_add_subMod_symm u w huw; omega
                apply hua
                rw [← hsm, addMod_subMod]
              · omega
            have h0 : circDist n u w ≠ 0 := fun h => huw ((circDist_eq_zero_iff u w).mp h)
            unfold distCK
            have hge := Nat.div_pos (by omega : k ≤ circDist n u w + k - 1) (by omega : 0 < k)
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n u w + k - 1 < 2 * k)
            omega
          rw [hdist1 x hxne hnot_antip1, hdist1 (addMod n x (k + 1)) hane hnot_antip2]
        have hsm := congrArg (fun z => subMod n z x) heq
        rw [subMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm
        omega
    · intro x _ y _ h; exact addMod_inj (k + 1) h
  rw [length_finRange_filter_not_mem W hW.1] at hout_le
  omega

/-- `n = 2k + 3`: incidence bound `5 |W| ≥ 4k + 4`. -/
theorem bound_2k_plus_3 {k n : Nat} (hk : 1 ≤ k) (hn : n = 2 * k + 3)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    4 * k + 4 ≤ 5 * W.length := by
  let isDist2 : Fin n → Fin n → Bool := fun w x => decide (distCK n k x w = 2)
  let degW : Fin n → Nat := fun x => (W.filter (fun w => isDist2 w x)).length
  let out := (List.finRange n).filter (fun x => !decide (x ∈ W))
  let out0 := out.filter (fun x => decide (degW x = 0))
  let out1 := out.filter (fun x => decide (degW x = 1))
  let out2 := out.filter (fun x => decide (2 ≤ degW x))
  have hdist2_iff : ∀ w x : Fin n, isDist2 w x = true ↔
      x = addMod n w (k + 1) ∨ x = addMod n w (k + 2) := by
    intro w x
    unfold isDist2 distCK
    rw [decide_eq_true_eq]
    have hcd_le := circDist_le_half x w
    have hcd_eq : (circDist n x w + k - 1) / k = 2 ↔ circDist n x w = k + 1 := by
      constructor
      · intro h
        have hlo : 2 * k ≤ circDist n x w + k - 1 := by
          have := Nat.mul_div_le (circDist n x w + k - 1) k
          rw [h] at this; omega
        omega
      · intro h
        rw [h]
        have : k + 1 + k - 1 = 2 * k := by omega
        rw [this, Nat.mul_div_cancel _ (by omega)]
    rw [hcd_eq]
    constructor
    · intro h
      have hne : x ≠ w := fun heq => by rw [heq, circDist_self] at h; omega
      have hsum := subMod_add_subMod_symm x w hne
      unfold circDist at h
      by_cases hsm : subMod n x w = k + 1
      · left; rw [← hsm, addMod_subMod]
      · right
        have hsm2 : subMod n x w = k + 2 := by omega
        rw [← hsm2, addMod_subMod]
    · rintro (rfl | rfl)
      · rw [circDist_addMod_self w (k + 1) (by omega)]; omega
      · rw [circDist_addMod_self w (k + 2) (by omega)]; omega
  have hdist2_count : ∀ w : Fin n, ((List.finRange n).filter (isDist2 w)).length ≤ 2 := by
    intro w
    have hle : ((List.finRange n).filter (isDist2 w)).length ≤
        [addMod n w (k + 1), addMod n w (k + 2)].length := by
      apply length_le_of_inj _ _ id (List.Pairwise.filter _ (List.nodup_finRange n))
      · intro x hx
        rw [List.mem_filter] at hx
        rcases (hdist2_iff w x).mp hx.2 with rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · intro x _ y _ h; exact h
    simpa using hle
  have hdist_1_or_2 : ∀ x : Fin n, x ∉ W → ∀ w ∈ W,
      distCK n k x w = if isDist2 w x = true then 2 else 1 := by
    intro x hx w hw
    have hne : x ≠ w := fun h => hx (h ▸ hw)
    have h0 : circDist n x w ≠ 0 := fun h => hne ((circDist_eq_zero_iff x w).mp h)
    have hle := circDist_le_half x w
    unfold isDist2
    by_cases h2 : distCK n k x w = 2
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      unfold distCK at h2 ⊢
      have hcd_le : circDist n x w ≤ k := by
        by_cases h1 : circDist n x w = k + 1
        · exfalso; apply h2; rw [h1]
          have : k + 1 + k - 1 = 2 * k := by omega
          rw [this, Nat.mul_div_cancel _ (by omega)]
        · omega
      have hge := Nat.div_pos (by omega : k ≤ circDist n x w + k - 1) (by omega : 0 < k)
      have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n x w + k - 1 < 2 * k)
      omega
  have ha0 : out0.length ≤ 1 := by
    have hle : out0.length ≤ [()].length := by
      apply length_le_of_inj _ _ (fun _ => ())
        (List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_finRange n)))
      · intro _ _; exact List.mem_cons_self ..
      · intro x hx y hy _
        rw [List.mem_filter] at hx hy
        have hx_out := (List.mem_filter.mp hx.1).2
        have hy_out := (List.mem_filter.mp hy.1).2
        have hx_not : x ∉ W := fun hm => by simp [hm] at hx_out
        have hy_not : y ∉ W := fun hm => by simp [hm] at hy_out
        have hdx0 : degW x = 0 := of_decide_eq_true hx.2
        have hdy0 : degW y = 0 := of_decide_eq_true hy.2
        apply hW.2 x y
        intro w hw
        rw [hdist_1_or_2 x hx_not w hw, hdist_1_or_2 y hy_not w hw]
        have hfx : isDist2 w x = false := by
          cases hb : isDist2 w x
          · rfl
          · exfalso
            have hm : w ∈ W.filter (fun w => isDist2 w x) := List.mem_filter.mpr ⟨hw, hb⟩
            have hpos := List.length_pos_of_mem hm
            change 0 < degW x at hpos; omega
        have hfy : isDist2 w y = false := by
          cases hb : isDist2 w y
          · rfl
          · exfalso
            have hm : w ∈ W.filter (fun w => isDist2 w y) := List.mem_filter.mpr ⟨hw, hb⟩
            have hpos := List.length_pos_of_mem hm
            change 0 < degW y at hpos; omega
        rw [hfx, hfy]
    simpa using hle
  have ha1 : out1.length ≤ W.length := by
    let uniqW : Fin n → Fin n := fun x =>
      match W.filter (fun w => isDist2 w x) with
      | w :: _ => w
      | [] => x
    apply length_le_of_inj out1 W uniqW
      (List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_finRange n)))
    · intro x hx
      rw [List.mem_filter] at hx
      have hdeg1 : (W.filter (fun w => isDist2 w x)).length = 1 := of_decide_eq_true hx.2
      unfold uniqW
      cases hf : W.filter (fun w => isDist2 w x) with
      | nil => rw [hf] at hdeg1; simp at hdeg1
      | cons w ws =>
        have hm : w ∈ W.filter (fun w => isDist2 w x) := by rw [hf]; exact List.mem_cons_self ..
        exact (List.mem_filter.mp hm).1
    · intro x hx y hy heq
      rw [List.mem_filter] at hx hy
      have hx_out := (List.mem_filter.mp hx.1).2
      have hy_out := (List.mem_filter.mp hy.1).2
      have hx_not : x ∉ W := fun hm => by simp [hm] at hx_out
      have hy_not : y ∉ W := fun hm => by simp [hm] at hy_out
      have hdx1 : (W.filter (fun w => isDist2 w x)).length = 1 := of_decide_eq_true hx.2
      have hdy1 : (W.filter (fun w => isDist2 w y)).length = 1 := of_decide_eq_true hy.2
      cases hfx : W.filter (fun w => isDist2 w x) with
      | nil => rw [hfx] at hdx1; simp at hdx1
      | cons wx wsx =>
        cases hfy : W.filter (fun w => isDist2 w y) with
        | nil => rw [hfy] at hdy1; simp at hdy1
        | cons wy wsy =>
          have hwsx : wsx = [] := by
            rw [hfx] at hdx1; cases wsx <;> simp at hdx1; rfl
          have hwsy : wsy = [] := by
            rw [hfy] at hdy1; cases wsy <;> simp at hdy1; rfl
          subst hwsx; subst hwsy
          have hwxy : wx = wy := by
            unfold uniqW at heq; rw [hfx, hfy] at heq; exact heq
          subst hwxy
          apply hW.2 x y
          intro w hw
          rw [hdist_1_or_2 x hx_not w hw, hdist_1_or_2 y hy_not w hw]
          have hiff_x : isDist2 w x = true ↔ w = wx := by
            constructor
            · intro h
              have hm : w ∈ W.filter (fun w => isDist2 w x) := List.mem_filter.mpr ⟨hw, h⟩
              rw [hfx] at hm; simpa using hm
            · intro hweq
              rw [hweq]
              have hm : wx ∈ W.filter (fun w => isDist2 w x) := by rw [hfx]; exact List.mem_cons_self ..
              exact (List.mem_filter.mp hm).2
          have hiff_y : isDist2 w y = true ↔ w = wx := by
            constructor
            · intro h
              have hm : w ∈ W.filter (fun w => isDist2 w y) := List.mem_filter.mpr ⟨hw, h⟩
              rw [hfy] at hm; simpa using hm
            · intro hweq
              rw [hweq]
              have hm : wx ∈ W.filter (fun w => isDist2 w y) := by rw [hfy]; exact List.mem_cons_self ..
              exact (List.mem_filter.mp hm).2
          by_cases hww : w = wx
          · rw [hiff_x.mpr hww, hiff_y.mpr hww]
          · have hfx' : isDist2 w x = false := by
              cases hb : isDist2 w x
              · rfl
              · exact absurd (hiff_x.mp hb) hww
            have hfy' : isDist2 w y = false := by
              cases hb : isDist2 w y
              · rfl
              · exact absurd (hiff_y.mp hb) hww
            rw [hfx', hfy']
  have hsum_deg : out1.length + 2 * out2.length ≤ (out.map degW).sum := by
    have hgen : ∀ l : List (Fin n),
        (l.filter (fun x => decide (degW x = 1))).length +
        2 * (l.filter (fun x => decide (2 ≤ degW x))).length ≤ (l.map degW).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h1 : degW a = 1
        · have h2 : ¬(2 ≤ degW a) := by omega
          simp [h1]; omega
        · by_cases h2 : 2 ≤ degW a
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega
    exact hgen out
  have hsum_le_2w : (out.map degW).sum ≤ 2 * W.length := by
    have hcomm := sum_filter_comm W out isDist2
    have hle_all : ∀ (L : List (Fin n)),
        (L.map (fun w => (out.filter (isDist2 w)).length)).sum ≤
        (L.map (fun w => ((List.finRange n).filter (isDist2 w)).length)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsub : (out.filter (isDist2 w)).length ≤ ((List.finRange n).filter (isDist2 w)).length := by
          apply length_le_of_inj _ _ id
            (List.Pairwise.filter _ (List.Pairwise.filter _ (List.nodup_finRange n)))
          · intro x hx
            rw [List.mem_filter] at hx ⊢
            exact ⟨List.mem_finRange x, hx.2⟩
          · intro x _ y _ h; exact h
        omega
    have hle_2 : ∀ (L : List (Fin n)),
        (L.map (fun w => ((List.finRange n).filter (isDist2 w)).length)).sum ≤ 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hdist2_count w
        omega
    have heq_deg : (out.map degW).sum = (W.map (fun w => (out.filter (isDist2 w)).length)).sum :=
      hcomm.symm
    have h1 := hle_all W
    have h2 := hle_2 W
    omega
  have hpart : out0.length + out1.length + out2.length = out.length := by
    have hgen : ∀ l : List (Fin n),
        (l.filter (fun x => decide (degW x = 0))).length +
        (l.filter (fun x => decide (degW x = 1))).length +
        (l.filter (fun x => decide (2 ≤ degW x))).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h0 : degW a = 0
        · simp [h0]; omega
        · by_cases h1 : degW a = 1
          · simp [h1]; omega
          · have h2 : 2 ≤ degW a := by omega
            simp [h0, h1, h2]; omega
    exact hgen out
  have hout_len : out.length = n - W.length := length_finRange_filter_not_mem W hW.1
  omega

/-- Helper recursive search for first distance-1/2 jump. -/
private def findJump12Step {n : Nat} (p : Fin n → Bool) (x : Fin n) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if p x = true then 0 else 1 + findJump12Step p (nextFin n x) fuel

/-- `n = 4k + 2`: at most `|W|` antipodal vertices have distance `3` from any `w ∈ W`,
    and the remaining vertices outside `W` inject into the `≤ 2|W|` distance-1/2 jumps,
    giving `4|W| ≥ 4k + 2`, i.e., `|W| ≥ k + 1`. -/
theorem bound_4k_plus_2 {k n : Nat} (hk : 1 ≤ k) (hn : n = 4 * k + 2)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    k + 1 ≤ W.length := by
  have hne := resolving_nonempty (by omega) hW
  let d12 : Fin n → Fin n → Nat := fun x w => min 2 (clippedDist n k x w)
  let isJump12 : Fin n → Fin n → Bool := fun w x => decide (d12 x w ≠ d12 (nextFin n x) w)
  let isJump12Set : Fin n → Bool := fun x => W.any (fun w => isJump12 w x)
  let hasDist3 : Fin n → Bool := fun x => W.any (fun w => decide (distCK n k x w = 3))
  have hdist3_iff : ∀ w x : Fin n, distCK n k x w = 3 ↔ x = addMod n w (2 * k + 1) := by
    intro w x
    have hle := circDist_le_half x w
    unfold distCK
    constructor
    · intro h
      have hlo : 3 * k ≤ circDist n x w + k - 1 := by
        have := Nat.mul_div_le (circDist n x w + k - 1) k
        rw [h] at this; omega
      have hcd : circDist n x w = 2 * k + 1 := by omega
      have hne' : x ≠ w := fun heq => by rw [heq, circDist_self] at hcd; omega
      have hsum := subMod_add_subMod_symm x w hne'
      unfold circDist at hcd
      have hsm : subMod n x w = 2 * k + 1 := by omega
      rw [← hsm, addMod_subMod]
    · rintro rfl
      rw [circDist_addMod_self w (2 * k + 1) (by omega)]
      have hm : min (2 * k + 1) (n - (2 * k + 1)) = 2 * k + 1 := by omega
      rw [hm]
      have : 2 * k + 1 + k - 1 = 3 * k := by omega
      rw [this, Nat.mul_div_cancel _ (by omega)]
  have hdist3_le : ((List.finRange n).filter hasDist3).length ≤ W.length := by
    have h1 : ((List.finRange n).filter hasDist3).length ≤
        (W.map (fun w => ((List.finRange n).filter (fun x => decide (distCK n k x w = 3))).length)).sum :=
      length_filter_any_le (List.finRange n) W (fun w x => decide (distCK n k x w = 3))
    have hsum : ∀ L : List (Fin n),
        (L.map (fun w => ((List.finRange n).filter (fun x => decide (distCK n k x w = 3))).length)).sum ≤ L.length := by
      intro L
      induction L with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1w : ((List.finRange n).filter (fun x => decide (distCK n k x w = 3))).length ≤ 1 := by
          have hle' : ((List.finRange n).filter (fun x => decide (distCK n k x w = 3))).length ≤
              [addMod n w (2 * k + 1)].length := by
            apply length_le_of_inj _ _ id (List.Pairwise.filter _ (List.nodup_finRange n))
            · intro x hx
              rw [List.mem_filter] at hx
              rw [(hdist3_iff w x).mp (of_decide_eq_true hx.2)]
              exact List.mem_cons_self ..
            · intro x _ y _ h; exact h
          simpa using hle'
        omega
    exact Nat.le_trans h1 (hsum W)
  have hjump12_single : ∀ w : Fin n, ((List.finRange n).filter (isJump12 w)).length ≤ 2 := by
    intro w
    have hle' : ((List.finRange n).filter (isJump12 w)).length ≤
        [addMod n w k, addMod n w (3 * k + 1)].length := by
      apply length_le_of_inj _ _ id (List.Pairwise.filter _ (List.nodup_finRange n))
      · intro x hx
        rw [List.mem_filter] at hx
        have hne_d12 : d12 x w ≠ d12 (nextFin n x) w := of_decide_eq_true hx.2
        have hd12_val : ∀ u : Fin n, d12 u w = if circDist n u w ≤ k then 1 else 2 := by
          intro u
          unfold d12 clippedDist distCK
          by_cases hle_k : circDist n u w ≤ k
          · simp only [hle_k, ↓reduceIte]
            have hlt : (circDist n u w + k - 1) / k < 2 :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega)
            omega
          · simp only [hle_k, ↓reduceIte]
            have hge : 2 ≤ (circDist n u w + k - 1) / k := by
              have hlo : 2 * k ≤ circDist n u w + k - 1 := by omega
              have h1 := Nat.div_le_div_right (c := k) hlo
              rw [Nat.mul_div_cancel _ (by omega)] at h1
              exact h1
            omega
        rw [hd12_val x, hd12_val (nextFin n x)] at hne_d12
        let s := subMod n x w
        have hs_lt : s < n := subMod_lt x w
        have hx_eq : x = addMod n w s := (addMod_subMod x w).symm
        have hnx_eq : nextFin n x = addMod n w ((s + 1) % n) := by
          rw [nextFin_eq_addMod, hx_eq, addMod_add, addMod_mod]
        have hcx : circDist n x w = min s (n - s) := by
          calc circDist n x w
              = circDist n (addMod n w s) w := congrArg (fun u => circDist n u w) hx_eq
            _ = min s (n - s) := circDist_addMod_self w s hs_lt
        have hcnx : circDist n (nextFin n x) w = min ((s + 1) % n) (n - (s + 1) % n) := by
          rw [hnx_eq]; exact circDist_addMod_self w ((s + 1) % n) (Nat.mod_lt _ (by omega))
        rw [hcx, hcnx] at hne_d12
        by_cases hsk : s = k
        · rw [hx_eq, hsk]; exact List.mem_cons_self ..
        · have hs3 : s = 3 * k + 1 := by
            by_cases hlast : s = n - 1
            · exfalso
              have hmod : (s + 1) % n = 0 := by
                have : s + 1 = n := by omega
                rw [this, Nat.mod_self]
              rw [hmod] at hne_d12
              have h1 : min s (n - s) ≤ k := by omega
              have h2 : min 0 (n - 0) ≤ k := by omega
              simp [h1] at hne_d12
            · have hmod : (s + 1) % n = s + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod] at hne_d12
              by_cases h1 : min s (n - s) ≤ k
              · by_cases h2 : min (s + 1) (n - (s + 1)) ≤ k
                · simp [h1, h2] at hne_d12
                · omega
              · by_cases h2 : min (s + 1) (n - (s + 1)) ≤ k
                · omega
                · simp [h1, h2] at hne_d12
          rw [hx_eq, hs3]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · intro x _ y _ h; exact h
    simpa using hle'
  have hjump12_le : ((List.finRange n).filter isJump12Set).length ≤ 2 * W.length := by
    have h1 : ((List.finRange n).filter isJump12Set).length ≤
        (W.map (fun w => ((List.finRange n).filter (isJump12 w)).length)).sum :=
      length_filter_any_le (List.finRange n) W isJump12
    have hsum : ∀ L : List (Fin n),
        (L.map (fun w => ((List.finRange n).filter (isJump12 w)).length)).sum ≤ 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hjump12_single w
        omega
    exact Nat.le_trans h1 (hsum W)
  have hex_j12 : ∃ e : Fin n, isJump12Set e = true := by
    cases W with
    | nil => exact absurd rfl hne
    | cons w ws =>
      refine ⟨addMod n w k, ?_⟩
      show (w :: ws).any (fun w' => isJump12 w' (addMod n w k)) = true
      rw [List.any_eq_true]
      refine ⟨w, List.mem_cons_self .., ?_⟩
      unfold isJump12 d12 clippedDist distCK
      rw [decide_eq_true_eq, nextFin_eq_addMod, addMod_add]
      rw [circDist_addMod_self w k (by omega), circDist_addMod_self w (k + 1) (by omega)]
      have hm1 : min k (n - k) = k := by omega
      have hm2 : min (k + 1) (n - (k + 1)) = k + 1 := by omega
      rw [hm1, hm2]
      have hd1 : (k + k - 1) / k = 1 := by
        have hge := Nat.div_pos (by omega : k ≤ k + k - 1) (by omega : 0 < k)
        have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : k + k - 1 < 2 * k)
        omega
      have hd2 : (k + 1 + k - 1) / k = 2 := by
        have : k + 1 + k - 1 = 2 * k := by omega
        rw [this, Nat.mul_div_cancel _ (by omega)]
      rw [hd1, hd2]
      omega
  have hgo12_spec : ∀ (f : Nat) (x : Fin n),
      (∃ t, t < f ∧ isJump12Set (addMod n x t) = true) →
      isJump12Set (addMod n x (findJump12Step isJump12Set x f)) = true ∧
      ∀ w ∈ W, d12 x w = d12 (addMod n x (findJump12Step isJump12Set x f)) w := by
    intro f
    induction f with
    | zero => intro x ⟨t, ht, _⟩; omega
    | succ f ih =>
      intro x ⟨t, ht, hjt⟩
      unfold findJump12Step
      by_cases hj0 : isJump12Set x = true
      · simp [hj0, addMod_zero]
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte]
        have ht_pos : 1 ≤ t := by
          by_cases h0 : t = 0
          · subst h0; rw [addMod_zero] at hjt; exact absurd hjt hj0
          · omega
        have hex : ∃ t', t' < f ∧ isJump12Set (addMod n (nextFin n x) t') = true := by
          refine ⟨t - 1, by omega, ?_⟩
          rw [nextFin_eq_addMod, addMod_add]
          have : 1 + (t - 1) = t := by omega
          rw [this]; exact hjt
        rcases ih (nextFin n x) hex with ⟨hj_rec, hd_rec⟩
        have hadd_eq : addMod n x (1 + findJump12Step isJump12Set (nextFin n x) f) =
            addMod n (nextFin n x) (findJump12Step isJump12Set (nextFin n x) f) := by
          rw [nextFin_eq_addMod, addMod_add]
        rw [hadd_eq]
        refine ⟨hj_rec, ?_⟩
        intro w hw
        have hnojump : isJump12 w x = false := by
          by_cases hjw : isJump12 w x = true
          · exfalso; apply hj0
            show W.any (fun w' => isJump12 w' x) = true
            rw [List.any_eq_true]; exact ⟨w, hw, hjw⟩
          · cases h : isJump12 w x
            · rfl
            · exact absurd h hjw
        have heq_step : d12 x w = d12 (nextFin n x) w := by
          unfold isJump12 at hnojump
          exact Classical.not_not.mp (of_decide_eq_false hnojump)
        rw [heq_step]
        exact hd_rec w hw
  let fj12 : Fin n → Fin n := fun x => addMod n x (findJump12Step isJump12Set x n)
  have hfj12 : ∀ x : Fin n, isJump12Set (fj12 x) = true ∧ ∀ w ∈ W, d12 x w = d12 (fj12 x) w := by
    intro x
    rcases hex_j12 with ⟨e, he⟩
    exact hgo12_spec n x ⟨subMod n e x, subMod_lt e x, by rw [addMod_subMod]; exact he⟩
  let out_no3 := (List.finRange n).filter (fun x => !decide (x ∈ W) && !hasDist3 x)
  have hout_no3_le : out_no3.length ≤ ((List.finRange n).filter isJump12Set).length := by
    apply length_le_of_inj _ _ fj12 (List.Pairwise.filter _ (List.nodup_finRange n))
    · intro x _
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, (hfj12 x).1⟩
    · intro x hx y hy heq
      rw [List.mem_filter] at hx hy
      have hx_notW : x ∉ W := fun hm => by simp [hm] at hx
      have hy_notW : y ∉ W := fun hm => by simp [hm] at hy
      have hx_no3 : hasDist3 x = false := by
        cases h : hasDist3 x
        · rfl
        · simp [h] at hx
      have hy_no3 : hasDist3 y = false := by
        cases h : hasDist3 y
        · rfl
        · simp [h] at hy
      apply hW.2 x y
      intro w hw
      have hxne : x ≠ w := fun h => hx_notW (h ▸ hw)
      have hyne : y ≠ w := fun h => hy_notW (h ▸ hw)
      have hx_le2 : distCK n k x w ≤ 2 := by
        have hle3 : distCK n k x w ≤ 3 := by
          unfold distCK
          have := circDist_le_half x w
          have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n x w + k - 1 < 4 * k)
          omega
        by_cases h3 : distCK n k x w = 3
        · exfalso
          have : hasDist3 x = true := by
            show W.any (fun w' => decide (distCK n k x w' = 3)) = true
            rw [List.any_eq_true]; exact ⟨w, hw, decide_eq_true h3⟩
          rw [this] at hx_no3; cases hx_no3
        · omega
      have hy_le2 : distCK n k y w ≤ 2 := by
        have hle3 : distCK n k y w ≤ 3 := by
          unfold distCK
          have := circDist_le_half y w
          have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n y w + k - 1 < 4 * k)
          omega
        by_cases h3 : distCK n k y w = 3
        · exfalso
          have : hasDist3 y = true := by
            show W.any (fun w' => decide (distCK n k y w' = 3)) = true
            rw [List.any_eq_true]; exact ⟨w, hw, decide_eq_true h3⟩
          rw [this] at hy_no3; cases hy_no3
        · omega
      have hdx : d12 x w = distCK n k x w := by
        unfold d12; rw [clippedDist_eq_distCK_of_ne hk hxne]; omega
      have hdy : d12 y w = distCK n k y w := by
        unfold d12; rw [clippedDist_eq_distCK_of_ne hk hyne]; omega
      rw [← hdx, ← hdy, (hfj12 x).2 w hw, (hfj12 y).2 w hw, heq]
  have hcover : ((List.finRange n).filter (fun x => !decide (x ∈ W))).length ≤
      out_no3.length + ((List.finRange n).filter hasDist3).length := by
    have h1 : ((List.finRange n).filter (fun x => (!decide (x ∈ W) && !hasDist3 x) || hasDist3 x)).length ≤
        out_no3.length + ((List.finRange n).filter hasDist3).length :=
      length_filter_or_le (List.finRange n) (fun x => !decide (x ∈ W) && !hasDist3 x) hasDist3
    have h2 : ((List.finRange n).filter (fun x => !decide (x ∈ W))).length ≤
        ((List.finRange n).filter (fun x => (!decide (x ∈ W) && !hasDist3 x) || hasDist3 x)).length := by
      apply length_filter_mono
      intro x _ hx
      cases h : hasDist3 x <;> simp [hx]
    omega
  rw [length_finRange_filter_not_mem W hW.1] at hcover
  omega

end CirculantMetricDim
