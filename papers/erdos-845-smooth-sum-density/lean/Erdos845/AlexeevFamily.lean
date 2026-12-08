import Erdos845.Canonical
import Erdos845.SeedCert

/-!
# Erdős Problem #845: Alexeev's Infinite Family (Theorem 3 / `thm:alex`, Section 6)

Formalizes the complete end-to-end infinite parity-descent proof of Theorem 3 (`thm:alex`)
for ALL `t : Nat`:

- `xSeq t`: largest power of `3` at most `2^t * 59049` (`xSeq 0 = 59049`).
- `nSeq t`: `n_0 = 353515`, `n_{t+1} = 2 * n_t + x_{t+1}`.
- `alexeev_upper_rep`: For every `t : Nat`, `nSeq t` admits a distinct `3`-smooth representation
  with least term `2^t * 16384` and largest term `2^t * 59049` (ratio exactly `59049 / 16384`).
- `alexeev_maxLeastTerm`: For every `t : Nat`, `M_{3,2}(nSeq t) = 2^t * 19683`.
- `alexeev_no_smaller_ratio`: For every `t : Nat`, NO distinct `3`-smooth representation of `nSeq t`
  has pairwise ratio strictly less than `59049 / 16384`.
- `thm_alexeev_exact_ratio`: Combined statement of Theorem 3 for all `t : Nat`.
-/

namespace Erdos845

/-! ### Alexeev's infinite sequence `(x_t, n_t)` -/

/-- Exponent `k_t` of the largest power of `3` at most `2^t * 59049`. -/
def xExp : Nat → Nat
  | 0 => 10
  | t + 1 =>
    if 3 ^ (xExp t + 1) ≤ 2 ^ (t + 1) * bStar then xExp t + 1 else xExp t

/-- `x_t = 3^{k_t}`: largest power of `3` at most `2^t * 59049`. -/
def xSeq (t : Nat) : Nat := 3 ^ xExp t

/-- Alexeev's sequence: `n_0 = 353515`, `n_{t+1} = 2 * n_t + x_{t+1}`. -/
def nSeq : Nat → Nat
  | 0 => n0Val
  | t + 1 => 2 * nSeq t + xSeq (t + 1)

theorem xExp_ge_ten (t : Nat) : 10 ≤ xExp t := by
  induction t with
  | zero => exact Nat.le_refl 10
  | succ t ih =>
    unfold xExp
    split <;> omega

theorem xExp_mono {s t : Nat} (h : s ≤ t) : xExp s ≤ xExp t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hstep : xExp m ≤ xExp (m + 1) := by
      conv => rhs; unfold xExp
      split <;> omega
    exact Nat.le_trans ih hstep

theorem xSeq_bounds (t : Nat) : 2 ^ t * AVal < xSeq t ∧ xSeq t ≤ 2 ^ t * bStar := by
  induction t with
  | zero =>
    unfold xSeq xExp AVal bStar
    constructor <;> decide
  | succ t ih =>
    unfold xSeq xExp
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbA : bStar = 3 * AVal := by decide
    split
    · rename_i hle
      refine ⟨?_, hle⟩
      rw [hpow2, Nat.pow_succ 3, Nat.mul_assoc]
      have h1 : 2 ^ t * AVal < 3 ^ xExp t := ih.1
      omega
    · rename_i hgt
      refine ⟨?_, ?_⟩
      · rw [hbA] at hgt
        have h1 : 3 ^ (xExp t + 1) = 3 * 3 ^ xExp t := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1] at hgt
        have h2 : 2 ^ (t + 1) * (3 * AVal) = 3 * (2 ^ (t + 1) * AVal) := by
          rw [Nat.mul_left_comm]
        rw [h2] at hgt
        omega
      · rw [hpow2, Nat.mul_assoc]
        have h2 : 3 ^ xExp t ≤ 2 ^ t * bStar := ih.2
        omega

theorem xSeq_smooth (t : Nat) : Is3Smooth (xSeq t) :=
  ⟨0, xExp t, by simp [xSeq]⟩

theorem pow3_odd (k : Nat) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem xSeq_odd (t : Nat) : xSeq t % 2 = 1 := pow3_odd (xExp t)

theorem AVal_dvd_xSeq (t : Nat) : AVal ∣ xSeq t := by
  have hge := xExp_ge_ten t
  refine ⟨3 ^ (xExp t - 9), ?_⟩
  have hA : AVal = 3 ^ 9 := by decide
  unfold xSeq; rw [hA, ← Nat.pow_add, show 9 + (xExp t - 9) = xExp t by omega]

theorem xSeq_dvd_xSeq {s t : Nat} (h : s ≤ t) : xSeq s ∣ xSeq t := by
  have hm := xExp_mono h
  refine ⟨3 ^ (xExp t - xExp s), ?_⟩
  unfold xSeq; rw [← Nat.pow_add]; congr 1; omega

theorem nSeq_pos (t : Nat) : 1 ≤ nSeq t := by
  induction t with
  | zero => decide
  | succ t ih => unfold nSeq; omega

theorem nSeq_odd (t : Nat) : nSeq t % 2 = 1 := by
  induction t with
  | zero => decide
  | succ t _ =>
    unfold nSeq
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
    exact xSeq_odd (t + 1)

/-! ### Elementary `3`-smooth parity & halving helpers -/

theorem odd_3smooth_is_pow3 {w : Nat} (hs : Is3Smooth w) (hodd : w % 2 = 1) :
    ∃ k : Nat, w = 3 ^ k := by
  obtain ⟨i, j, rfl⟩ := hs
  cases i with
  | zero => exact ⟨j, by simp⟩
  | succ i =>
    have heven : (2 ^ (i + 1) * 3 ^ j) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_mod_right]
    omega

theorem even_3smooth_half {w : Nat} (hs : Is3Smooth w) (heven : w % 2 = 0) :
    Is3Smooth (w / 2) ∧ 2 * (w / 2) = w := by
  obtain ⟨i, j, rfl⟩ := hs
  cases i with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at heven
    have := pow3_odd j; omega
  | succ i =>
    have heq : 2 ^ (i + 1) * 3 ^ j = 2 * (2 ^ i * 3 ^ j) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    rw [heq, Nat.mul_div_right _ (by omega)]
    exact ⟨⟨i, j, rfl⟩, rfl⟩

/-- Uniqueness of the odd `3`-smooth number in `(2^t * AVal, 2^t * bStar]`: it must be `xSeq t`. -/
theorem odd_3smooth_in_band_eq_xSeq {t w : Nat} (hs : Is3Smooth w) (hodd : w % 2 = 1)
    (hlo : 2 ^ t * AVal < w) (hhi : w ≤ 2 ^ t * bStar) : w = xSeq t := by
  obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 hs hodd
  have hx := xSeq_bounds t
  have hbA : bStar = 3 * AVal := by decide
  rw [hbA] at hhi hx
  apply Classical.byContradiction
  intro hne
  unfold xSeq at hne hx
  have hk_ne : k ≠ xExp t := fun h => hne (by rw [h])
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have h3 : 3 ^ (k + 1) ≤ 3 ^ xExp t := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.pow_succ, Nat.mul_comm] at h3
    have hmul : 3 * (2 ^ t * AVal) < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left hlo (by omega)
    have hre : 2 ^ t * (3 * AVal) = 3 * (2 ^ t * AVal) := by rw [Nat.mul_left_comm]
    omega
  · have h3 : 3 ^ (xExp t + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hgt
    rw [Nat.pow_succ, Nat.mul_comm] at h3
    have hmul : 3 * (2 ^ t * AVal) < 3 * 3 ^ xExp t := Nat.mul_lt_mul_of_pos_left hx.1 (by omega)
    have hre : 2 ^ t * (3 * AVal) = 3 * (2 ^ t * AVal) := by rw [Nat.mul_left_comm]
    omega

/-- Splitting a list into odd elements and halved even elements. -/
def stripOdd (S : List Nat) : List Nat := S.filter (fun w => w % 2 == 1)
def evenHalf (S : List Nat) : List Nat := (S.filter (fun w => w % 2 == 0)).map (· / 2)

theorem sum_eq_stripOdd_add_two_evenHalf (S : List Nat) :
    S.sum = (stripOdd S).sum + 2 * (evenHalf S).sum := by
  induction S with
  | nil => simp [stripOdd, evenHalf]
  | cons a as ih =>
    unfold stripOdd evenHalf at ih ⊢
    by_cases ha : a % 2 = 0
    · have h1 : (a % 2 == 1) = false := by simp [ha]
      have h2 : (a % 2 == 0) = true := by simp [ha]
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.mul_add]
      omega
    · have ha1 : a % 2 = 1 := by omega
      have h1 : (a % 2 == 1) = true := by simp [ha1]
      have h2 : (a % 2 == 0) = false := by simp [ha1]
      simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, List.sum_cons]
      omega

theorem mem_stripOdd {S : List Nat} {w : Nat} :
    w ∈ stripOdd S ↔ w ∈ S ∧ w % 2 = 1 := by
  unfold stripOdd
  simp [List.mem_filter]

theorem mem_evenHalf {S : List Nat} {w : Nat} :
    w ∈ evenHalf S ↔ 2 * w ∈ S := by
  unfold evenHalf
  constructor
  · intro hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨huS, hueven⟩ := List.mem_filter.mp hu
    simp only [beq_iff_eq] at hueven
    have : 2 * (u / 2) = u := by omega
    rwa [this]
  · intro h2w
    apply List.mem_map.mpr
    refine ⟨2 * w, List.mem_filter.mpr ⟨h2w, by simp⟩, by omega⟩

theorem nodup_filter_aux {α : Type} (p : α → Bool) {L : List α} (hnd : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    split
    · rw [List.nodup_cons]
      exact ⟨fun h => hnd.1 (List.mem_filter.mp h).1, ih hnd.2⟩
    · exact ih hnd.2

theorem stripOdd_nodup {S : List Nat} (hnd : S.Nodup) : (stripOdd S).Nodup :=
  nodup_filter_aux _ hnd

theorem evenHalf_nodup {S : List Nat} (hnd : S.Nodup) : (evenHalf S).Nodup := by
  unfold evenHalf
  have hndf := nodup_filter_aux (fun w => w % 2 == 0) hnd
  have hmap : ∀ L : List Nat, L.Nodup → (∀ u ∈ L, u % 2 = 0) → (L.map (· / 2)).Nodup := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hL hall
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hL.2 (fun u hu => hall u (List.mem_cons_of_mem a hu))⟩
      intro hmem
      obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
      have ha0 := hall a (List.mem_cons_self ..)
      have hb0 := hall b (List.mem_cons_of_mem a hb)
      have hab : b = a := by omega
      exact hL.1 (hab ▸ hb)
  exact hmap _ hndf (fun u hu => by simpa using (List.mem_filter.mp hu).2)

theorem evenHalf_smooth {S : List Nat} (hs : ∀ w ∈ S, Is3Smooth w) :
    ∀ w ∈ evenHalf S, Is3Smooth w := by
  intro w hw
  have h2w := mem_evenHalf.mp hw
  have ⟨hsm, _⟩ := even_3smooth_half (hs (2 * w) h2w) (by omega)
  simpa using hsm

/-- Iterate `evenHalf` `k` times. -/
def iterHalf : Nat → List Nat → List Nat
  | 0, S => S
  | k + 1, S => evenHalf (iterHalf k S)

theorem mem_iterHalf (k : Nat) (S : List Nat) (w : Nat) :
    w ∈ iterHalf k S ↔ 2 ^ k * w ∈ S := by
  induction k generalizing w with
  | zero => simp [iterHalf]
  | succ k ih =>
    unfold iterHalf
    rw [mem_evenHalf, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 w, ← Nat.mul_assoc]

theorem iterHalf_nodup (k : Nat) {S : List Nat} (hnd : S.Nodup) : (iterHalf k S).Nodup := by
  induction k with
  | zero => exact hnd
  | succ k ih => exact evenHalf_nodup ih

theorem iterHalf_smooth (k : Nat) {S : List Nat} (hs : ∀ w ∈ S, Is3Smooth w) :
    ∀ w ∈ iterHalf k S, Is3Smooth w := by
  induction k with
  | zero => exact hs
  | succ k ih => exact evenHalf_smooth ih

/-! ### Part 1: Explicit upper-bound construction achieving ratio `59049 / 16384` -/

def seedUpper : List Nat :=
  [16384, 26244, 34992, 36864, 39366, 41472, 46656, 52488, 59049]

theorem seedUpper_valid :
    IsDistinct3SmoothRep n0Val seedUpper ∧
    aStar ∈ seedUpper ∧ bStar ∈ seedUpper ∧
    AllGe aStar seedUpper ∧ AllLe bStar seedUpper := by
  refine ⟨⟨by decide, ?_, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro w hw
    simp only [seedUpper, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨14, 0, by decide⟩
    · exact ⟨2, 8, by decide⟩
    · exact ⟨4, 7, by decide⟩
    · exact ⟨12, 2, by decide⟩
    · exact ⟨1, 9, by decide⟩
    · exact ⟨9, 4, by decide⟩
    · exact ⟨6, 6, by decide⟩
    · exact ⟨3, 8, by decide⟩
    · exact ⟨0, 10, by decide⟩
  · intro w hw
    simp only [seedUpper, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro w hw
    simp only [seedUpper, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def upperRep : Nat → List Nat
  | 0 => seedUpper
  | t + 1 => xSeq (t + 1) :: (upperRep t).map (2 * ·)

theorem map_two_sum (L : List Nat) : (L.map (2 * ·)).sum = 2 * L.sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem map_two_nodup {L : List Nat} (hnd : L.Nodup) : (L.map (2 * ·)).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
    have : b = a := by omega
    exact hnd.1 (this ▸ hb)

/-- **Theorem 3 (Upper-Bound Construction)**: For every `t : Nat`, `nSeq t` admits a distinct
    `3`-smooth representation with least term `2^t * 16384` and largest term `2^t * 59049`. -/
theorem alexeev_upper_rep (t : Nat) :
    IsDistinct3SmoothRep (nSeq t) (upperRep t) ∧
    2 ^ t * aStar ∈ upperRep t ∧
    2 ^ t * bStar ∈ upperRep t ∧
    AllGe (2 ^ t * aStar) (upperRep t) ∧
    AllLe (2 ^ t * bStar) (upperRep t) := by
  induction t with
  | zero => simpa [upperRep, nSeq] using seedUpper_valid
  | succ t ih =>
    obtain ⟨⟨hnd, hsm, hsum⟩, ha_in, hb_in, hge, hle⟩ := ih
    have hxb := xSeq_bounds (t + 1)
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [upperRep, List.nodup_cons]
      refine ⟨?_, map_two_nodup hnd⟩
      intro hmem
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
      have hodd := xSeq_odd (t + 1)
      omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact xSeq_smooth (t + 1)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        obtain ⟨i, j, rfl⟩ := hsm u hu
        exact ⟨i + 1, j, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]⟩
    · rw [upperRep, List.sum_cons, map_two_sum, hsum, nSeq]; omega
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨2 ^ t * aStar, ha_in, by rw [hpow2, Nat.mul_assoc]⟩
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨2 ^ t * bStar, hb_in, by rw [hpow2, Nat.mul_assoc]⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have : aStar < AVal := by decide
        have : 2 ^ (t + 1) * aStar ≤ 2 ^ (t + 1) * AVal := Nat.mul_le_mul_left _ (by omega)
        omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        have := hge u hu
        rw [hpow2, Nat.mul_assoc]; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hxb.2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        have := hle u hu
        rw [hpow2, Nat.mul_assoc]; omega

/-! ### Part 2: Greatest least term `M_{3,2}(nSeq t) = 2^t * 19683` -/

def seedCutoff : List Nat :=
  [19683, 20736, 24576, 41472, 52488, 55296, 65536, 73728]

theorem seedCutoff_valid :
    IsDistinct3SmoothRep n0Val seedCutoff ∧ AllGe AVal seedCutoff := by
  refine ⟨⟨by decide, ?_, by decide⟩, ?_⟩
  · intro w hw
    simp only [seedCutoff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 9, by decide⟩
    · exact ⟨8, 4, by decide⟩
    · exact ⟨13, 1, by decide⟩
    · exact ⟨9, 4, by decide⟩
    · exact ⟨3, 8, by decide⟩
    · exact ⟨11, 3, by decide⟩
    · exact ⟨16, 0, by decide⟩
    · exact ⟨13, 2, by decide⟩
  · intro w hw
    simp only [seedCutoff, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def cutoffRep : Nat → List Nat
  | 0 => seedCutoff
  | t + 1 => xSeq (t + 1) :: (cutoffRep t).map (2 * ·)

theorem alexeev_cutoff_rep (t : Nat) :
    IsDistinct3SmoothRep (nSeq t) (cutoffRep t) ∧ AllGe (2 ^ t * AVal) (cutoffRep t) := by
  induction t with
  | zero => simpa [cutoffRep, nSeq] using seedCutoff_valid
  | succ t ih =>
    obtain ⟨⟨hnd, hsm, hsum⟩, hge⟩ := ih
    have hxb := xSeq_bounds (t + 1)
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [cutoffRep, List.nodup_cons]
      refine ⟨?_, map_two_nodup hnd⟩
      intro hmem
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
      have hodd := xSeq_odd (t + 1)
      omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact xSeq_smooth (t + 1)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        obtain ⟨i, j, rfl⟩ := hsm u hu
        exact ⟨i + 1, j, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]⟩
    · rw [cutoffRep, List.sum_cons, map_two_sum, hsum, nSeq]; omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        have := hge u hu
        rw [hpow2, Nat.mul_assoc]; omega

/-- Parity descent for cutoff exclusion: for ALL `t`, no distinct `3`-smooth subset of
    `(2^t * AVal, 2^t * bStar]` has sum `≤ nSeq t` and `≡ nSeq t (mod 2^t * 32768)`. -/
theorem cutoff_descent : ∀ t : Nat, ∀ S : List Nat,
    S.Nodup → (∀ w ∈ S, Is3Smooth w) →
    (∀ w ∈ S, 2 ^ t * AVal < w) → (∀ w ∈ S, w ≤ 2 ^ t * bStar) →
    ¬ (S.sum ≤ nSeq t ∧ S.sum % (2 ^ t * 32768) = nSeq t % (2 ^ t * 32768)) := by
  intro t
  induction t with
  | zero =>
    intro S hnd hsm hlo hhi
    simpa [nSeq] using cutoff_sound hnd hsm (fun w hw => by simpa using hlo w hw) (fun w hw => by simpa using hhi w hw)
  | succ t ih =>
    intro S hnd hsm hlo hhi ⟨hle, hmod⟩
    -- Since `2^(t+1) * 32768` is even and `nSeq (t + 1)` is odd, `S.sum` is odd!
    have h2dvd : 2 ∣ 2 ^ (t + 1) * 32768 := ⟨2 ^ t * 32768, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]⟩
    have hS_odd : S.sum % 2 = 1 := by
      have := congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd, nSeq_odd (t + 1)] at this
      exact this
    -- Every element of `stripOdd S` equals `xSeq (t + 1)`!
    have hodd_eq : ∀ w ∈ stripOdd S, w = xSeq (t + 1) := by
      intro w hw
      obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
      exact odd_3smooth_in_band_eq_xSeq (hsm w hwS) hwodd (hlo w hwS) (hhi w hwS)
    -- `stripOdd S` cannot be empty (otherwise `S.sum = 2 * (evenHalf S).sum` is even!)
    have hstrip_ne : stripOdd S ≠ [] := by
      intro hemp
      have := sum_eq_stripOdd_add_two_evenHalf S
      rw [hemp, List.sum_nil, Nat.zero_add] at this
      omega
    -- Since `stripOdd S` is `Nodup`, non-empty, and all elements equal `xSeq (t + 1)`, it is `[xSeq (t + 1)]`!
    have hstrip_eq : stripOdd S = [xSeq (t + 1)] := by
      have hnd_odd := stripOdd_nodup hnd
      cases hst : stripOdd S with
      | nil => exact False.elim (hstrip_ne hst)
      | cons a as =>
        have ha : a = xSeq (t + 1) := hodd_eq a (by rw [hst]; exact List.mem_cons_self ..)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = xSeq (t + 1) := hodd_eq b (by rw [hst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          subst hb
          rw [hst, List.nodup_cons] at hnd_odd
          exact False.elim (hnd_odd.1 (List.mem_cons_self ..))
    have hsum_eq := sum_eq_stripOdd_add_two_evenHalf S
    rw [hstrip_eq, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_eq
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    -- Apply `ih` to `evenHalf S`!
    apply ih (evenHalf S) (evenHalf_nodup hnd) (evenHalf_smooth hsm)
    · intro w hw
      have h1 := hlo (2 * w) (mem_evenHalf.mp hw)
      rw [hpow2, Nat.mul_assoc] at h1; omega
    · intro w hw
      have h1 := hhi (2 * w) (mem_evenHalf.mp hw)
      rw [hpow2, Nat.mul_assoc] at h1; omega
    · refine ⟨?_, ?_⟩
      · unfold nSeq at hle; omega
      · -- Cancel `+ xSeq (t + 1)` and factor `2` modulo `2^(t+1) * 32768 = 2 * (2^t * 32768)`
        rw [hsum_eq, nSeq] at hmod
        let M := 2 ^ t * 32768
        have h2M : 2 ^ (t + 1) * 32768 = 2 * M := by
          dsimp only [M]; rw [hpow2, Nat.mul_assoc]
        rw [h2M] at hmod
        have hmod2 : (2 * (evenHalf S).sum) % (2 * M) = (2 * nSeq t) % (2 * M) := by
          rw [Nat.add_comm (xSeq (t + 1))] at hmod
          -- Cancel `+ xSeq (t + 1)` modulo `2 * M`
          have hMpos : 0 < 2 * M := by dsimp only [M]; have := Nat.pow_pos (a := 2) (n := t) (by omega); omega
          have ha := Nat.mod_lt (2 * (evenHalf S).sum) hMpos
          have hb := Nat.mod_lt (2 * nSeq t) hMpos
          have hx := Nat.mod_lt (xSeq (t + 1)) hMpos
          rw [Nat.add_mod (2 * (evenHalf S).sum), Nat.add_mod (2 * nSeq t)] at hmod
          by_cases h1 : (2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) < 2 * M <;>
          by_cases h2 : (2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) < 2 * M
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_of_lt h1] at hmod
            have hsub : ((2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M)) % (2 * M) =
                (2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M := by
              have : (2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) =
                  ((2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod; omega
          · rw [Nat.mod_eq_of_lt h2] at hmod
            have hsub : ((2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M)) % (2 * M) =
                (2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M := by
              have : (2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) =
                  ((2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod; omega
          · have hsub1 : ((2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M)) % (2 * M) =
                (2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M := by
              have : (2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) =
                  ((2 * (evenHalf S).sum) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : ((2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M)) % (2 * M) =
                (2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M := by
              have : (2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) =
                  ((2 * nSeq t) % (2 * M) + xSeq (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1, hsub2] at hmod; omega
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod2
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmod2

/-- **Greatest Least Term of Alexeev's Sequence**: `M_{3,2}(nSeq t) = 2^t * 19683` for all `t`. -/
theorem alexeev_maxLeastTerm (t : Nat) :
    maxLeastTerm 3 2 (nSeq t) (by omega) (nSeq_pos t) = 2 ^ t * AVal := by
  have hcop : Nat.Coprime 3 2 := by decide
  have hspec := maxLeastTerm_spec (p := 3) (q := 2) (n := nSeq t) (by omega) (nSeq_pos t)
  -- First: `¬ ∃ S, IsPQRep 3 2 (nSeq t) S ∧ AllGe (2^t * AVal + 1) S`
  have hno_above : ¬ ∃ S, IsPQRep 3 2 (nSeq t) S ∧ AllGe (2 ^ t * AVal + 1) S := by
    intro hex
    have hm_le : canonicalVal 3 2 (2 ^ t * AVal + 1) (by omega) (by omega) hcop (nSeq t) ≤ nSeq t :=
      (exists_pqRep_ge_iff (by omega) (by omega) hcop).mp hex
    let S := canonicalRep 3 2 (2 ^ t * AVal + 1) (by omega) (by omega) hcop (nSeq t)
    have hvalid := canonicalRep_valid 3 2 (2 ^ t * AVal + 1) (by omega) (by omega) hcop (nSeq t)
    have hnd : S.Nodup := ((isPQRep_two_iff_nodup 3 _ S).mp hvalid).1
    have hsm : ∀ w ∈ S, Is3Smooth w := hvalid.1
    have hlo : ∀ w ∈ S, 2 ^ t * AVal < w := fun w hw => by
      have := (canonicalRep_mem_bounds 3 2 (2 ^ t * AVal + 1) (by omega) (by omega) hcop (nSeq t) w hw).2.1
      omega
    have hhi : ∀ w ∈ S, w ≤ 2 ^ t * bStar := fun w hw => by
      have h1 := (canonicalRep_mem_bounds 3 2 (2 ^ t * AVal + 1) (by omega) (by omega) hcop (nSeq t) w hw).2.2
      rw [show 2 ^ t * AVal + 1 - 1 = 2 ^ t * AVal by omega] at h1
      have hbA : bStar = 3 * AVal := by decide
      rw [hbA, Nat.mul_left_comm]
      exact h1
    have hdvd_s0 : 2 ^ t * 32768 ∣ rowS 3 2 (2 ^ t * AVal + 1) 0 := by
      have h32 : 32768 = 2 ^ 15 := by decide
      rw [h32, ← Nat.pow_add]
      unfold rowS
      have hexp_ge : t + 15 ≤ rowExp 3 2 (2 ^ t * AVal + 1) 0 := by
        apply Classical.byContradiction
        intro hlt
        have hle14 : rowExp 3 2 (2 ^ t * AVal + 1) 0 ≤ t + 14 := by omega
        have h1 := rowL_ge_cutoff (p := 3) (q := 2) (x := 2 ^ t * AVal + 1) (j := 0) (by omega) (by omega)
        unfold rowL rowS at h1
        rw [Nat.pow_zero, Nat.one_mul] at h1
        have h2 : 2 ^ rowExp 3 2 (2 ^ t * AVal + 1) 0 ≤ 2 ^ (t + 14) := Nat.pow_le_pow_right (by omega) hle14
        rw [Nat.pow_add] at h2
        have h14 : 2 ^ 14 = 16384 := by decide
        rw [h14] at h2
        have : 2 ^ t * 16384 < 2 ^ t * AVal := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by omega))
        omega
      refine ⟨2 ^ (rowExp 3 2 (2 ^ t * AVal + 1) 0 - (t + 15)), ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hmod_s0 : S.sum % rowS 3 2 (2 ^ t * AVal + 1) 0 = nSeq t % rowS 3 2 (2 ^ t * AVal + 1) 0 := by
      rw [canonicalRep_sum]; exact canonicalVal_mod ..
    have hmod : S.sum % (2 ^ t * 32768) = nSeq t % (2 ^ t * 32768) := by
      have := congrArg (· % (2 ^ t * 32768)) hmod_s0
      rwa [Nat.mod_mod_of_dvd _ hdvd_s0, Nat.mod_mod_of_dvd _ hdvd_s0] at this
    apply cutoff_descent t S hnd hsm hlo hhi
    exact ⟨by rw [canonicalRep_sum]; exact hm_le, hmod⟩
  -- Combine with `alexeev_cutoff_rep t`!
  have hex_ge : ∃ S, IsPQRep 3 2 (nSeq t) S ∧ AllGe (2 ^ t * AVal) S := by
    obtain ⟨hrep, hge⟩ := alexeev_cutoff_rep t
    exact ⟨cutoffRep t, (isDistinct3SmoothRep_iff _ _).mp hrep, hge⟩
  -- Now `maxLeastTerm` must equal `2^t * AVal`!
  let a := maxLeastTerm 3 2 (nSeq t) (by omega) (nSeq_pos t)
  by_cases hlt : a < 2 ^ t * AVal
  · obtain ⟨S, hSrep, hSge⟩ := hex_ge
    exact False.elim (hspec.2.2.2 ⟨S, hSrep, fun w hw => Nat.le_trans (by omega) (hSge w hw)⟩)
  · by_cases hgt : 2 ^ t * AVal < a
    · obtain ⟨S, hSrep, hSge⟩ := hspec.2.2.1
      exact False.elim (hno_above ⟨S, hSrep, fun w hw => Nat.le_trans (by omega) (hSge w hw)⟩)
    · omega

/-! ### Part 3: Strict Lower Bound — No representation of `nSeq t` has ratio `< 59049 / 16384` -/

/-- Sum of distinct powers of `3` strictly below `3^e` is strictly less than `3^e`. -/
theorem sum_distinct_pow3_lt (e : Nat) : ∀ L : List Nat, L.Nodup →
    (∀ w ∈ L, ∃ k < e, w = 3 ^ k) → L.sum < 3 ^ e := by
  intro L hnd hall
  have hsub : ∀ w ∈ L, w ∈ (List.range e).map (3 ^ ·) := by
    intro w hw
    obtain ⟨k, hke, rfl⟩ := hall w hw
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hke, rfl⟩
  have hle := sum_le_of_nodup_subset hnd hsub
  have hgeom : ∀ m : Nat, 2 * ((List.range m).map (3 ^ ·)).sum + 1 = 3 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.pow_succ]; omega
  have hg := hgeom e
  omega

/-- Key odd-stripping dichotomy in Case 1 (`∀ w ∈ S, w ≤ 2^s * bStar`):
    either `(stripOdd S).sum ≤ xSeq s`, OR `(stripOdd S).sum = xSeq s + xSeq s / 3` and `xSeq s ∈ S`. -/
theorem stripOdd_dichotomy {s : Nat} {S : List Nat} (hnd : S.Nodup)
    (hsm : ∀ w ∈ S, Is3Smooth w) (hhi : ∀ w ∈ S, w ≤ 2 ^ s * bStar)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, aStar * v < bStar * u) :
    (stripOdd S).sum ≤ xSeq s ∨
    ((stripOdd S).sum = xSeq s + xSeq s / 3 ∧ xSeq s ∈ S) := by
  have hx_ge : 10 ≤ xExp s := xExp_ge_ten s
  -- Every `w ∈ stripOdd S` is `3^k` with `k ≤ xExp s`!
  have hpow3 : ∀ w ∈ stripOdd S, ∃ k ≤ xExp s, w = 3 ^ k := by
    intro w hw
    obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
    obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (hsm w hwS) hwodd
    refine ⟨k, ?_, rfl⟩
    apply Classical.byContradiction
    intro hgt
    have h1 : 3 ^ (xExp s + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hxb := (xSeq_bounds s).1
    unfold xSeq at hxb
    have hbA : bStar = 3 * AVal := by decide
    have h2 : 2 ^ s * bStar < 3 ^ (xExp s + 1) := by
      rw [hbA, Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (3 ^ xExp s) 3]
      exact Nat.mul_lt_mul_of_pos_left hxb (by omega)
    have h3 := hhi (3 ^ k) hwS
    have h4 := Nat.lt_of_lt_of_le h2 h1
    omega
  by_cases hx_in : xSeq s ∈ S
  · -- Then every `w ∈ stripOdd S` is either `xSeq s` or `xSeq s / 3`!
    have hx_sub : ∀ w ∈ stripOdd S, w = xSeq s ∨ w = xSeq s / 3 := by
      intro w hw
      obtain ⟨k, hkle, rfl⟩ := hpow3 w hw
      by_cases hkeq : k = xExp s
      · left; rw [hkeq]; rfl
      · by_cases hkp : k = xExp s - 1
        · right
          unfold xSeq
          have heq : xExp s = (xExp s - 1) + 1 := by omega
          conv => rhs; rw [heq, Nat.pow_succ]
          rw [Nat.mul_div_cancel _ (by omega : 0 < 3), hkp]
        · -- Then `k + 2 ≤ xExp s`, so `9 * 3^k ≤ xSeq s`, violating `aStar * xSeq s < bStar * 3^k`!
          have hk2 : k + 2 ≤ xExp s := by omega
          have h9 : 3 ^ (k + 2) ≤ xSeq s := Nat.pow_le_pow_right (by omega) hk2
          have hpow9 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
          rw [hpow9] at h9
          have hrat := hratio (3 ^ k) (mem_stripOdd.mp hw).1 (xSeq s) hx_in
          have hmul : aStar * (9 * 3 ^ k) ≤ aStar * xSeq s := Nat.mul_le_mul_left aStar h9
          dsimp only [aStar, bStar] at hrat hmul
          omega
    -- Since `stripOdd S` is `Nodup` and `xSeq s ∈ stripOdd S`, its sum is either `xSeq s` or `xSeq s + xSeq s / 3`!
    have hx_odd_in : xSeq s ∈ stripOdd S := mem_stripOdd.mpr ⟨hx_in, xSeq_odd s⟩
    have hnd_odd := stripOdd_nodup hnd
    have hsub_pair : ∀ w ∈ stripOdd S, w ∈ [xSeq s, xSeq s / 3] := by
      intro w hw
      rcases hx_sub w hw with rfl | rfl <;> simp
    by_cases hdiv_in : xSeq s / 3 ∈ stripOdd S
    · right
      refine ⟨?_, hx_in⟩
      -- `stripOdd S` has length 2 with elements `xSeq s` and `xSeq s / 3` (which are distinct!)
      have hne : xSeq s ≠ xSeq s / 3 := by
        unfold xSeq
        have hpos : 3 ^ 10 ≤ 3 ^ xExp s := Nat.pow_le_pow_right (by omega) hx_ge
        have : 3 ^ 10 = 59049 := by decide
        omega
      have hle1 : (stripOdd S).sum ≤ ([xSeq s, xSeq s / 3] : List Nat).sum :=
        sum_le_of_nodup_subset hnd_odd hsub_pair
      have hle2 : ([xSeq s, xSeq s / 3] : List Nat).sum ≤ (stripOdd S).sum := by
        apply sum_le_of_nodup_subset (by simp [hne])
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hx_odd_in
        · exact hdiv_in
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hle1 hle2
      omega
    · left
      have hsub1 : ∀ w ∈ stripOdd S, w ∈ [xSeq s] := by
        intro w hw
        rcases hx_sub w hw with rfl | rfl
        · simp
        · exact False.elim (hdiv_in hw)
      have hle1 := sum_le_of_nodup_subset hnd_odd hsub1
      simpa using hle1
  · -- `xSeq s ∉ S`, so all `w ∈ stripOdd S` are `3^k` with `k < xExp s`!
    left
    have hlt := sum_distinct_pow3_lt (xExp s) (stripOdd S) (stripOdd_nodup hnd) (fun w hw => by
      obtain ⟨k, hkle, rfl⟩ := hpow3 w hw
      have hne : k ≠ xExp s := fun h => hx_in (by unfold xSeq; rw [← h]; exact (mem_stripOdd.mp hw).1)
      exact ⟨k, by omega, rfl⟩)
    unfold xSeq; omega

/-- Helper: cancel factor `2` from `(2 * a) % m = (2 * b) % m` when `m` is odd (`m % 2 = 1`). -/
theorem mod_eq_of_mul_two_mod_eq {a b m : Nat} (hm : m % 2 = 1)
    (h : (2 * a) % m = (2 * b) % m) : a % m = b % m := by
  have hm_pos : 0 < m := by omega
  have hcop : Nat.Coprime 2 m := by
    rw [Nat.Coprime, Nat.gcd_rec, hm]; decide
  have ha := Nat.mod_lt a hm_pos
  have hb := Nat.mod_lt b hm_pos
  have h' : (2 * (a % m)) % m = (2 * (b % m)) % m := by
    rw [Nat.mul_mod 2 (a % m), Nat.mod_mod, ← Nat.mul_mod, h,
        Nat.mul_mod 2 (b % m), Nat.mod_mod, ← Nat.mul_mod]
  by_cases hle : a % m ≤ b % m
  · have hdvd : m ∣ 2 * (b % m - a % m) := by
      rw [Nat.mul_sub]; exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left 2 hle) h'.symm
    have hdvd2 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
    omega
  · have hdvd : m ∣ 2 * (a % m - b % m) := by
      rw [Nat.mul_sub]; exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left 2 (by omega)) h'
    have hdvd2 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
    omega

/-- Helper: if `m ∣ (stripOdd S_r).sum` and `m ∣ xSeq r` for all `r` with `s < r ≤ t`,
    and `m` is odd, then `S_s.sum % m = nSeq s % m`! -/
theorem descent_mod_invariant {t m : Nat} (hm : m % 2 = 1) (S : List Nat) (hsum : S.sum = nSeq t) :
    ∀ s ≤ t,
      (∀ r, s < r → r ≤ t → m ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ m ∣ xSeq r) →
      (iterHalf (t - s) S).sum % m = nSeq s % m := by
  -- Downward induction on `d = t - s` (from `0` to `t`)!
  have haux : ∀ d ≤ t,
      (∀ r, t - d < r → r ≤ t → m ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ m ∣ xSeq r) →
      (iterHalf d S).sum % m = nSeq (t - d) % m := by
    intro d; induction d with
    | zero =>
      intro _ _
      simp [iterHalf, hsum]
    | succ d ih =>
      intro hd hall
      have hprev := ih (by omega) (fun r h1 h2 => hall r (by omega) h2)
      let r := t - d
      have hr_gt : t - (d + 1) < r := by omega
      have hr_le : r ≤ t := by omega
      have ⟨hodd_dvd, hx_dvd⟩ := hall r hr_gt hr_le
      have hsub_r : t - r = d := by omega
      rw [hsub_r] at hodd_dvd
      have hstep := sum_eq_stripOdd_add_two_evenHalf (iterHalf d S)
      have hiter : evenHalf (iterHalf d S) = iterHalf (d + 1) S := rfl
      rw [hiter] at hstep
      have hn_step : nSeq r = 2 * nSeq (t - (d + 1)) + xSeq r := by
        have : r = (t - (d + 1)) + 1 := by omega
        conv => lhs; rw [this, nSeq]
        rw [← this]
      have hmod_r : (2 * (iterHalf (d + 1) S).sum) % m = (2 * nSeq (t - (d + 1))) % m := by
        have h1 : ((stripOdd (iterHalf d S)).sum + 2 * (iterHalf (d + 1) S).sum) % m =
            (2 * nSeq (t - (d + 1)) + xSeq r) % m := by
          rw [← hstep, ← hn_step]; exact hprev
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hodd_dvd, Nat.zero_add, Nat.mod_mod] at h1
        rw [Nat.add_mod (2 * nSeq (t - (d + 1))), Nat.mod_eq_zero_of_dvd hx_dvd] at h1
        simp only [Nat.add_zero, Nat.mod_mod] at h1
        exact h1
      exact mod_eq_of_mul_two_mod_eq hm hmod_r
  intro s hs hall
  have := haux (t - s) (by omega) (fun r h1 h2 => hall r (by omega) h2)
  rwa [show t - (t - s) = s by omega] at this

theorem dvd_sum_of_dvd_all {m : Nat} {L : List Nat} (h : ∀ w ∈ L, m ∣ w) : m ∣ L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (h a (List.mem_cons_self ..)) (ih (fun w hw => h w (List.mem_cons_of_mem a hw)))

/-- **Theorem 3 (Strict Lower Bound)**: For EVERY `t : Nat`, NO distinct `3`-smooth
    representation of `nSeq t` can have pairwise ratio strictly less than `59049 / 16384`. -/
theorem alexeev_no_smaller_ratio (t : Nat) {S : List Nat}
    (hrep : IsDistinct3SmoothRep (nSeq t) S)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, aStar * v < bStar * u) : False := by
  obtain ⟨hnd, hsm, hsum⟩ := hrep
  have hne : S ≠ [] := by
    intro h; subst h; have := nSeq_pos t; simp at hsum; omega
  obtain ⟨minS, hminS_in, hminS_le⟩ := exists_min_mem hne
  -- From `M_{3,2}(nSeq t) = 2^t * AVal`, we have `minS ≤ 2^t * AVal`!
  have hminS_bound : minS ≤ 2 ^ t * AVal := by
    apply Classical.byContradiction
    intro hgt
    have hge : AllGe (2 ^ t * AVal + 1) S := fun w hw => by have := hminS_le w hw; omega
    have hmax := alexeev_maxLeastTerm t
    have hspec := (maxLeastTerm_spec (p := 3) (q := 2) (n := nSeq t) (by omega) (nSeq_pos t)).2.2.2
    rw [hmax] at hspec
    exact hspec ⟨S, (isDistinct3SmoothRep_iff _ _).mp ⟨hnd, hsm, hsum⟩, hge⟩
  -- Therefore EVERY `w ∈ S` satisfies `aStar * w < bStar * (2^t * AVal)`!
  have hS_upper : ∀ w ∈ S, aStar * w < bStar * (2 ^ t * AVal) := fun w hw =>
    Nat.lt_of_lt_of_le (hratio minS hminS_in w hw) (Nat.mul_le_mul_left bStar hminS_bound)
  -- At level `0`, every `w ∈ iterHalf t S` satisfies `w ≤ highMax = 70938`!
  have hS0_hi : ∀ w ∈ iterHalf t S, w ≤ highMax := by
    intro w hw
    have h1 := hS_upper (2 ^ t * w) ((mem_iterHalf t S w).mp hw)
    have hre1 : aStar * (2 ^ t * w) = 2 ^ t * (aStar * w) := by rw [Nat.mul_left_comm]
    have hre2 : bStar * (2 ^ t * AVal) = 2 ^ t * (bStar * AVal) := by rw [Nat.mul_left_comm]
    rw [hre1, hre2] at h1
    have h2 : aStar * w < bStar * AVal := Nat.lt_of_mul_lt_mul_left h1
    dsimp only [aStar, bStar, AVal, highMax] at h2 ⊢
    omega
  -- Pairwise ratio is preserved by `iterHalf`!
  have hratio_k : ∀ k, ∀ u ∈ iterHalf k S, ∀ v ∈ iterHalf k S, aStar * v < bStar * u := by
    intro k u hu v hv
    have h1 := hratio (2 ^ k * u) ((mem_iterHalf k S u).mp hu) (2 ^ k * v) ((mem_iterHalf k S v).mp hv)
    have hre1 : aStar * (2 ^ k * v) = 2 ^ k * (aStar * v) := by rw [Nat.mul_left_comm]
    have hre2 : bStar * (2 ^ k * u) = 2 ^ k * (bStar * u) := by rw [Nat.mul_left_comm]
    rw [hre1, hre2] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Split into Case 2 (`∃ w ∈ S, 2^t * bStar < w`) vs Case 1 (`∀ w ∈ S, w ≤ 2^t * bStar`)!
  by_cases hcase2 : ∃ w ∈ S, 2 ^ t * bStar < w
  · -- **Case 2**: Every `u ∈ S` satisfies `2^t * aStar < u`!
    obtain ⟨w₀, hw₀_in, hw₀_gt⟩ := hcase2
    have hS_lo : ∀ u ∈ S, 2 ^ t * aStar < u := by
      intro u hu
      have h1 := hratio u hu w₀ hw₀_in
      have h2 : aStar * (2 ^ t * bStar) < aStar * w₀ := Nat.mul_lt_mul_of_pos_left hw₀_gt (by decide)
      have h3 : aStar * (2 ^ t * bStar) < bStar * u := Nat.lt_trans h2 h1
      have hre : aStar * (2 ^ t * bStar) = bStar * (2 ^ t * aStar) := by
        rw [Nat.mul_left_comm, Nat.mul_comm aStar bStar, Nat.mul_left_comm]
      rw [hre] at h3
      exact Nat.lt_of_mul_lt_mul_left h3
    -- Every `u ∈ iterHalf (t - r) S` satisfies `2^r * aStar < u`!
    have hSr_lo : ∀ r ≤ t, ∀ u ∈ iterHalf (t - r) S, 2 ^ r * aStar < u := by
      intro r hr u hu
      have h1 := hS_lo (2 ^ (t - r) * u) ((mem_iterHalf (t - r) S u).mp hu)
      have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    -- For all `1 ≤ r ≤ t`, `AVal ∣ (stripOdd (iterHalf (t - r) S)).sum`!
    have hmod_0 : (iterHalf t S).sum % AVal = n0Val % AVal := by
      have h := descent_mod_invariant (t := t) (m := AVal) (by decide) S hsum 0 (Nat.zero_le t)
      have hall : ∀ r, 0 < r → r ≤ t → AVal ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ AVal ∣ xSeq r := by
        intro r hr1 hr2
        refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, AVal_dvd_xSeq r⟩
        obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
        obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
        have hlo := hSr_lo r hr2 (3 ^ k) hwS
        have h2r : 2 ≤ 2 ^ r := by
          have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
          simpa using this
        have hge9 : 9 ≤ k := by
          apply Classical.byContradiction
          intro hlt
          have h3k : 3 ^ k ≤ 3 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          have h8 : 3 ^ 8 = 6561 := by decide
          have h2a : 2 * aStar ≤ 2 ^ r * aStar := Nat.mul_le_mul_right aStar h2r
          dsimp only [aStar] at h2a hlo
          omega
        refine ⟨3 ^ (k - 9), ?_⟩
        have hA : AVal = 3 ^ 9 := by decide
        rw [hA, ← Nat.pow_add]; congr 1; omega
      simpa [nSeq] using h hall
    -- Contradicts `high_ratio_sound`!
    exact high_ratio_sound (iterHalf_nodup t hnd) (iterHalf_smooth t hsm)
      (fun u hu => by simpa using hSr_lo 0 (Nat.zero_le t) u hu) hS0_hi (hratio_k t) hmod_0
  · -- **Case 1**: `∀ w ∈ S, w ≤ 2^t * bStar`!
    have hS_hi : ∀ w ∈ S, w ≤ 2 ^ t * bStar := fun w hw => by
      apply Classical.byContradiction
      intro hgt
      exact hcase2 ⟨w, hw, by omega⟩
    have hSr_hi : ∀ r ≤ t, ∀ w ∈ iterHalf (t - r) S, w ≤ 2 ^ r * bStar := by
      intro r hr w hw
      have h1 := hS_hi (2 ^ (t - r) * w) ((mem_iterHalf (t - r) S w).mp hw)
      have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
    -- Prove `nSeq s ≤ (iterHalf (t - s) S).sum` for ALL `s ≤ t` by downward induction on `d = t - s`!
    have hge_all : ∀ d ≤ t, nSeq (t - d) ≤ (iterHalf d S).sum := by
      intro d; induction d with
      | zero => intro _; simp [iterHalf, hsum]
      | succ d ih =>
        intro hd
        let s := t - d
        have hprev : nSeq s ≤ (iterHalf d S).sum := ih (by omega)
        have hs1 : 1 ≤ s := by omega
        have hs_le : s ≤ t := by omega
        have hsub_s : t - s = d := by omega
        have hstep := sum_eq_stripOdd_add_two_evenHalf (iterHalf d S)
        have hiter : evenHalf (iterHalf d S) = iterHalf (d + 1) S := rfl
        rw [hiter] at hstep
        have hn_step : nSeq s = 2 * nSeq (t - (d + 1)) + xSeq s := by
          have : s = (t - (d + 1)) + 1 := by omega
          conv => lhs; rw [this, nSeq]
          rw [← this]
        have hdich := stripOdd_dichotomy (s := s) (iterHalf_nodup d hnd) (iterHalf_smooth d hsm)
          (fun w hw => hSr_hi s hs_le w (by rwa [hsub_s])) (hratio_k d)
        rcases hdich with hle_x | ⟨heq_x, hx_in⟩
        · omega
        · -- `xSeq s ∈ iterHalf d S`! Therefore `xSeq s ∣ ((iterHalf d S).sum - nSeq s)`!
          have hxs_in_S : 2 ^ d * xSeq s ∈ S := (mem_iterHalf d S (xSeq s)).mp hx_in
          have hmod_xs : (iterHalf d S).sum % xSeq s = nSeq s % xSeq s := by
            have h := descent_mod_invariant (t := t) (m := xSeq s) (xSeq_odd s) S hsum s hs_le
            have hall : ∀ r, s < r → r ≤ t → xSeq s ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ xSeq s ∣ xSeq r := by
              intro r hr1 hr2
              refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, xSeq_dvd_xSeq (by omega)⟩
              obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
              obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
              have hw_in_S : 2 ^ (t - r) * 3 ^ k ∈ S := (mem_iterHalf (t - r) S (3 ^ k)).mp hwS
              have hrat := hratio (2 ^ (t - r) * 3 ^ k) hw_in_S (2 ^ d * xSeq s) hxs_in_S
              have hpow_d : 2 ^ d = 2 ^ (t - r) * 2 ^ (r - s) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hpow_d, Nat.mul_assoc] at hrat
              have hre1 : aStar * (2 ^ (t - r) * (2 ^ (r - s) * xSeq s)) = 2 ^ (t - r) * (aStar * (2 ^ (r - s) * xSeq s)) := by
                rw [Nat.mul_left_comm]
              have hre2 : bStar * (2 ^ (t - r) * 3 ^ k) = 2 ^ (t - r) * (bStar * 3 ^ k) := by
                rw [Nat.mul_left_comm]
              rw [hre1, hre2] at hrat
              have hrat' := Nat.lt_of_mul_lt_mul_left hrat
              have h2rs : 2 ≤ 2 ^ (r - s) := by
                have : 2 ^ 1 ≤ 2 ^ (r - s) := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              have hk_ge : xExp s ≤ k := by
                apply Classical.byContradiction
                intro hlt
                have h3 : 3 ^ (k + 1) ≤ xSeq s := Nat.pow_le_pow_right (by omega) (by omega)
                rw [Nat.pow_succ, Nat.mul_comm] at h3
                have hmul1 : 2 * xSeq s ≤ 2 ^ (r - s) * xSeq s := Nat.mul_le_mul_right _ h2rs
                have hmul2 : aStar * (2 * xSeq s) ≤ aStar * (2 ^ (r - s) * xSeq s) := Nat.mul_le_mul_left _ hmul1
                dsimp only [aStar, bStar] at hrat' hmul2
                omega
              refine ⟨3 ^ (k - xExp s), ?_⟩
              unfold xSeq; rw [← Nat.pow_add]; congr 1; omega
            simpa [hsub_s] using h hall
          have hdvd_D : xSeq s ∣ (iterHalf d S).sum - nSeq s :=
            dvd_sub_of_mod_eq hprev hmod_xs
          -- `xSeq s / 3` is odd, while `2 * (iterHalf (d+1) S).sum + xSeq s + xSeq s / 3 = 2 * nSeq (t-(d+1)) + xSeq s + D`, so `D` is odd, hence `D ≥ 1`, hence `D ≥ xSeq s`!
          have hdiv3_odd : (xSeq s / 3) % 2 = 1 := by
            unfold xSeq
            have hge := xExp_ge_ten s
            have heq : xExp s = (xExp s - 1) + 1 := by omega
            conv => lhs; rw [heq, Nat.pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 3)]
            exact pow3_odd (xExp s - 1)
          have hD_pos : 0 < (iterHalf d S).sum - nSeq s := by omega
          have hD_ge : xSeq s ≤ (iterHalf d S).sum - nSeq s := Nat.le_of_dvd hD_pos hdvd_D
          omega
    have hS0_ge : n0Val ≤ (iterHalf t S).sum := by
      have := hge_all t (Nat.le_refl t)
      simpa [nSeq] using this
    -- Subcase 1a (`∀ w ∈ S, w ≤ 2^t * AVal`) vs Subcase 1b (`∃ w ∈ S, 2^t * AVal < w`)!
    by_cases hsub1b : ∃ w ∈ S, 2 ^ t * AVal < w
    · -- **Subcase 1b**: Every `u ∈ S` satisfies `3 * u > 2^t * aStar`, so `AVal ∣ (stripOdd S_r).sum` for `r ≥ 1`!
      obtain ⟨w₀, hw₀_in, hw₀_gt⟩ := hsub1b
      have hS_lo3 : ∀ u ∈ S, 2 ^ t * aStar < 3 * u := by
        intro u hu
        have h1 := hratio u hu w₀ hw₀_in
        have h2 : aStar * (2 ^ t * AVal) < aStar * w₀ := Nat.mul_lt_mul_of_pos_left hw₀_gt (by decide)
        have h3 : aStar * (2 ^ t * AVal) < bStar * u := Nat.lt_trans h2 h1
        have hbA : bStar = 3 * AVal := by decide
        rw [hbA] at h3
        have hre1 : aStar * (2 ^ t * AVal) = AVal * (2 ^ t * aStar) := by
          rw [Nat.mul_left_comm, Nat.mul_comm aStar AVal, Nat.mul_left_comm]
        have hre2 : 3 * AVal * u = AVal * (3 * u) := by
          rw [Nat.mul_comm 3 AVal, Nat.mul_assoc]
        rw [hre1, hre2] at h3
        exact Nat.lt_of_mul_lt_mul_left h3
      have hSr_lo3 : ∀ r ≤ t, ∀ u ∈ iterHalf (t - r) S, 2 ^ r * aStar < 3 * u := by
        intro r hr u hu
        have h1 := hS_lo3 (2 ^ (t - r) * u) ((mem_iterHalf (t - r) S u).mp hu)
        have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_left_comm 3] at h1
        exact Nat.lt_of_mul_lt_mul_left h1
      have hmod_0 : (iterHalf t S).sum % AVal = n0Val % AVal := by
        have h := descent_mod_invariant (t := t) (m := AVal) (by decide) S hsum 0 (Nat.zero_le t)
        have hall : ∀ r, 0 < r → r ≤ t → AVal ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ AVal ∣ xSeq r := by
          intro r hr1 hr2
          refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, AVal_dvd_xSeq r⟩
          obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
          obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
          have hlo := hSr_lo3 r hr2 (3 ^ k) hwS
          have h2r : 2 ≤ 2 ^ r := by
            have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
            simpa using this
          have hge9 : 9 ≤ k := by
            apply Classical.byContradiction
            intro hlt
            have h3k : 3 ^ k ≤ 3 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
            have h8 : 3 ^ 8 = 6561 := by decide
            have h2a : 2 * aStar ≤ 2 ^ r * aStar := Nat.mul_le_mul_right aStar h2r
            dsimp only [aStar] at h2a hlo
            omega
          refine ⟨3 ^ (k - 9), ?_⟩
          have hA : AVal = 3 ^ 9 := by decide
          rw [hA, ← Nat.pow_add]; congr 1; omega
        simpa [nSeq] using h hall
      exact seed_ratio_sound (iterHalf_nodup t hnd) (iterHalf_smooth t hsm) hS0_hi (hratio_k t)
        ⟨hS0_ge, hmod_0⟩
    · -- **Subcase 1a**: `∀ w ∈ S, w ≤ 2^t * AVal`, so `∀ w ∈ iterHalf t S, w ≤ AVal`, contradicting `total_smooth_le_A_lt_n0`!
      have hS0_leA : ∀ w ∈ iterHalf t S, w ≤ AVal := by
        intro w hw
        have h1 : 2 ^ t * w ≤ 2 ^ t * AVal := by
          apply Classical.byContradiction
          intro hgt
          exact hsub1b ⟨2 ^ t * w, (mem_iterHalf t S w).mp hw, by omega⟩
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
      have hlt := total_smooth_le_A_lt_n0 (iterHalf_nodup t hnd) (iterHalf_smooth t hsm) hS0_leA
      omega

/-- **Theorem 3 (`thm:alex`, Section 6)**:
    For every `t : Nat`, Alexeev's integer `nSeq t` has:
    1. Greatest possible least term `M_{3,2}(nSeq t) = 2^t * 19683`,
    2. An explicit distinct `3`-smooth representation with least term `2^t * 16384` and
       largest term `2^t * 59049` (ratio exactly `59049 / 16384`), and
    3. No distinct `3`-smooth representation with pairwise ratio strictly less than `59049 / 16384`. -/
theorem thm_alexeev_exact_ratio (t : Nat) :
    maxLeastTerm 3 2 (nSeq t) (by omega) (nSeq_pos t) = 2 ^ t * AVal ∧
    (∃ S : List Nat,
      IsDistinct3SmoothRep (nSeq t) S ∧
      2 ^ t * aStar ∈ S ∧ 2 ^ t * bStar ∈ S ∧
      AllGe (2 ^ t * aStar) S ∧ AllLe (2 ^ t * bStar) S) ∧
    (∀ S : List Nat, IsDistinct3SmoothRep (nSeq t) S →
      ∃ u ∈ S, ∃ v ∈ S, bStar * u ≤ aStar * v) := by
  refine ⟨alexeev_maxLeastTerm t, ⟨upperRep t, alexeev_upper_rep t⟩, ?_⟩
  intro S hrep
  apply Classical.byContradiction
  intro hnot
  have hratio : ∀ u ∈ S, ∀ v ∈ S, aStar * v < bStar * u := by
    intro u hu v hv
    apply Classical.byContradiction
    intro hge
    exact hnot ⟨u, hu, v, hv, by omega⟩
  exact alexeev_no_smaller_ratio t hrep hratio

end Erdos845
