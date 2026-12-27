import Lean

namespace Snug845

def bits : List Nat → Nat
  | [] => 1
  | x :: xs => let b := bits xs; b ||| (b <<< x)

theorem bit_sublist {xs ys : List Nat} (h : xs.Sublist ys) :
    (bits ys).testBit xs.sum = true := by
  induction h with
  | slnil => decide
  | cons a _ ih =>
      rw [bits, Nat.testBit_or, ih]
      simp
  | @cons_cons xs ys a _ ih =>
      rw [bits, List.sum_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
      have ha : a ≤ a + xs.sum := by omega
      have hs : a + xs.sum - a = xs.sum := by omega
      simp [ha, hs, ih]

theorem sum_sublist {xs ys : List Nat} (h : xs.Sublist ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

def excludes (l : List Nat) (m r lower : Nat) : Bool :=
  let b := bits l
  (List.range (l.sum / m + 1)).all fun k =>
    decide (r + m*k < lower) || !(b.testBit (r + m*k))

theorem excludes_sound {l xs : List Nat} {m r lower : Nat}
    (h : excludes l m r lower = true) (hs : xs.Sublist l)
    (hr : xs.sum % m = r) (hlo : lower ≤ xs.sum) : False := by
  have e : r + m * (xs.sum / m) = xs.sum := by
    rw [← hr]; exact Nat.mod_add_div _ _
  have hk : xs.sum / m ∈ List.range (l.sum / m + 1) := by
    apply List.mem_range.mpr
    have hle := Nat.div_le_div_right (c := m) (sum_sublist hs)
    omega
  unfold excludes at h
  have hh := List.all_eq_true.mp h _ hk
  rw [e, bit_sublist hs] at hh
  simp [show ¬ xs.sum < lower by omega] at hh

def smooth (upper : Nat) : List Nat :=
  ((List.range 11).flatMap fun j =>
    (List.range 17).map fun i => 2^i * 3^j).filter fun x => x ≤ upper

theorem mem_smooth_mul_pow {i j upper : Nat} (hu : upper ≤ 70938)
    (h : 2^i * 3^j ≤ upper) : 2^i * 3^j ∈ smooth upper := by
  have hp2 : 0 < 2^i := Nat.pow_pos (by decide)
  have hp3 : 0 < 3^j := Nat.pow_pos (by decide)
  have hi : i < 17 := by
    by_cases h' : i < 17
    · exact h'
    ·
      have ha : 2^17 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 2^i ≤ 2^i * 3^j := by
        simpa using Nat.mul_le_mul_left (2^i) (show 1 ≤ 3^j by omega)
      have hc : 2^17 > 70938 := by decide
      omega
  have hj : j < 11 := by
    by_cases h' : j < 11
    · exact h'
    ·
      have ha : 3^11 ≤ 3^j := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : 3^j ≤ 2^i * 3^j := by
        simpa using Nat.mul_le_mul_right (3^j) (show 1 ≤ 2^i by omega)
      have hc : 3^11 > 70938 := by decide
      omega
  apply List.mem_filter.mpr
  refine ⟨?_, by simpa using h⟩
  exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

theorem choose_row_digit {p t B M : Nat} (hp : 0 < p) (hB : p ≤ B+1)
    (ht : t ≤ B+p*M) :
    ∃ d u : Nat, d ≤ B ∧ u ≤ M ∧ d+p*u=t := by
  by_cases h : t/p ≤ M
  · refine ⟨t%p, t/p, ?_, h, Nat.mod_add_div ..⟩
    have hh := Nat.mod_lt t hp
    omega
  · have hm : M ≤ t/p := by omega
    have hk := (Nat.le_div_iff_mul_le hp).mp hm
    rw [Nat.mul_comm] at hk
    refine ⟨t-p*M, M, ?_, Nat.le_refl _, ?_⟩
    · omega
    · omega

def window (upper lo : Nat) : List Nat :=
  (smooth upper).filter fun t => lo ≤ t && t*16384 < 59049*lo

def testLow : Bool :=
  (smooth 59049).all fun a => excludes (window 59049 a) 19683 (353515%19683) 353515

def testHigh : Bool :=
  ((smooth 70938).filter (16385 ≤ ·)).all fun a =>
    excludes (window 70938 a) 19683 (353515%19683) 0

def cutoffWindow : List Nat :=
  (smooth 59049).filter (19683 < ·)

def testCutoff : Bool :=
  let b := bits cutoffWindow
  (List.range (353515 / 32768 + 1)).all fun k =>
    !b.testBit (353515%32768 + 32768*k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testLow_verified : testLow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testHigh_verified : testHigh = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem testCutoff_verified : testCutoff = true := by decide +kernel

theorem cutoff_sound {xs : List Nat} (hs : xs.Sublist cutoffWindow)
    (hr : xs.sum % 32768 = 353515 % 32768) (hhi : xs.sum ≤ 353515) : False := by
  have e : 353515 % 32768 + 32768*(xs.sum/32768) = xs.sum := by
    rw [← hr]; exact Nat.mod_add_div _ _
  have hk : xs.sum / 32768 ∈ List.range (353515/32768 + 1) := by
    apply List.mem_range.mpr
    have hle := Nat.div_le_div_right (c := 32768) hhi
    omega
  have hv := testCutoff_verified
  unfold testCutoff at hv
  have hh := List.all_eq_true.mp hv _ hk
  rw [e, bit_sublist hs] at hh
  contradiction

theorem low_sound {a : Nat} {xs : List Nat} (ha : a ∈ smooth 59049)
    (hs : xs.Sublist (window 59049 a))
    (hr : xs.sum % 19683 = 353515 % 19683) (hl : 353515 ≤ xs.sum) : False := by
  have hv := testLow_verified
  unfold testLow at hv
  exact excludes_sound (List.all_eq_true.mp hv a ha) hs hr hl

theorem high_sound {a : Nat} {xs : List Nat}
    (ha : a ∈ (smooth 70938).filter (16385 ≤ ·))
    (hs : xs.Sublist (window 70938 a))
    (hr : xs.sum % 19683 = 353515 % 19683) : False := by
  have hv := testHigh_verified
  unfold testHigh at hv
  exact excludes_sound (List.all_eq_true.mp hv a ha) hs hr (Nat.zero_le _)

#print axioms mem_smooth_mul_pow
#print axioms choose_row_digit
#print axioms testLow_verified
#print axioms testHigh_verified
#print axioms testCutoff_verified
#print axioms low_sound
#print axioms high_sound
#print axioms cutoff_sound
end Snug845
