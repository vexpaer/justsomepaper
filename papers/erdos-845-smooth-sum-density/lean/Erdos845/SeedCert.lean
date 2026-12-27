import Erdos845.Basic

/-!
# Erdős Problem #845: Kernel-Verified Finite Seed Certificates (Section 6)

Provides pure kernel-verified (`decide`, zero `native_decide`, zero custom axioms) finite
exclusion certificates for the base level `n₀ = 353515` of Alexeev's infinite family:

1. `total_smooth_le_A_lt_n0`: The sum of all `3`-smooth integers `≤ 19683` is `268102 < 353515`.
2. `cutoff_sound`: No distinct `3`-smooth subset of `(19683, 59049]` has sum `≤ 353515`
   and `≡ 353515 (mod 32768)`. (Verified via 2-adic gcd pruning in 31 nodes.)
3. `seed_ratio_sound`: No distinct `3`-smooth subset of `[1, 70938]` with pairwise ratio
   `< 59049 / 16384` has sum `≥ 353515` and `≡ 353515 (mod 19683)`.
   (Verified via 3-adic gcd pruning in 617 nodes.)
-/

namespace Erdos845

def n0Val : Nat := 353515
def bStar : Nat := 59049
def aStar : Nat := 16384
def AVal : Nat := 19683
def highMax : Nat := 70938

/-! ### Complete enumeration of `3`-smooth numbers `≤ 70938` -/

/-- Generate all `2^i * 3^j ≤ bound` for `i < 17`, `j < 11` (covers all `3`-smooth `≤ 70938`). -/
def smoothUpTo (bound : Nat) : List Nat :=
  ((List.range 17).map (fun i =>
    (List.range 11).filterMap (fun j =>
      let w := 2 ^ i * 3 ^ j
      if w ≤ bound then some w else none))).flatten

theorem mem_smoothUpTo {bound w : Nat} (hb : bound ≤ 70938) (hs : Is3Smooth w) (hw : w ≤ bound) :
    w ∈ smoothUpTo bound := by
  obtain ⟨i, j, rfl⟩ := hs
  have hi : i < 17 := by
    apply Classical.byContradiction
    intro hge
    have h1 : 2 ^ 17 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 3 ^ j := Nat.pow_pos (by omega)
    have h3 : 2 ^ 17 * 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h1 h2
    have h4 : 2 ^ 17 = 131072 := by decide
    omega
  have hj : j < 11 := by
    apply Classical.byContradiction
    intro hge
    have h1 : 3 ^ 11 ≤ 3 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ i := Nat.pow_pos (by omega)
    have h3 : 1 * 3 ^ 11 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h2 h1
    have h4 : 3 ^ 11 = 177147 := by decide
    omega
  unfold smoothUpTo
  apply List.mem_flatten.mpr
  refine ⟨(List.range 11).filterMap (fun j => let w := 2 ^ i * 3 ^ j; if w ≤ bound then some w else none), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · exact List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, by simp [hw]⟩

/-! ### Helper: nodup sublist sum ≤ ambient list sum -/

theorem sum_le_of_nodup_subset {S U : List Nat} (hnd : S.Nodup) (hsub : ∀ w ∈ S, w ∈ U) :
    S.sum ≤ U.sum := by
  induction S generalizing U with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have haU : a ∈ U := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ w ∈ as, w ∈ U.erase a := by
      intro w hw
      have hwa : w ≠ a := fun h => hnd.1 (h ▸ hw)
      have hwU := hsub w (List.mem_cons_of_mem a hw)
      clear hnd hsub haU ih
      induction U with
      | nil => simp at hwU
      | cons b bs ihU =>
        by_cases hba : b = a
        · subst hba; simp only [List.erase_cons_head]
          rcases List.mem_cons.mp hwU with rfl | h
          · exact False.elim (hwa rfl)
          · exact h
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq])]
          rcases List.mem_cons.mp hwU with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem b (ihU h)
    have hsum_erase : a + (U.erase a).sum = U.sum := by
      clear hnd hsub hsub' ih
      induction U with
      | nil => simp at haU
      | cons b bs ihU =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq]), List.sum_cons]
          rcases List.mem_cons.mp haU with rfl | h
          · exact False.elim (hba rfl)
          · have := ihU h; omega
    have hrec := ih hnd.2 hsub'
    rw [List.sum_cons]
    omega

/-! ### Certificate 1: Total sum of all `3`-smooth numbers `≤ 19683` is `< 353515` -/

theorem smoothUpTo_A_sum_lt : (smoothUpTo AVal).sum < n0Val := by decide

theorem total_smooth_le_A_lt_n0 {S : List Nat} (hnd : S.Nodup)
    (hs : ∀ w ∈ S, Is3Smooth w) (hle : ∀ w ∈ S, w ≤ AVal) : S.sum < n0Val := by
  have hsub : ∀ w ∈ S, w ∈ smoothUpTo AVal :=
    fun w hw => mem_smoothUpTo (by decide) (hs w hw) (hle w hw)
  exact Nat.lt_of_le_of_lt (sum_le_of_nodup_subset hnd hsub) smoothUpTo_A_sum_lt

/-! ### Generic sound branch-and-bound checker with modular gcd pruning -/

/-- Suffix gcd with modulus `M`: `suffixGcd M xs` computes `gcd(M, x_1, ..., x_k)`. -/
def listGcd (M : Nat) : List Nat → Nat
  | [] => M
  | x :: xs => Nat.gcd x (listGcd M xs)

theorem listGcd_dvd_mod (M : Nat) (xs : List Nat) : listGcd M xs ∣ M := by
  induction xs with
  | nil => exact Nat.dvd_refl M
  | cons x xs ih => exact Nat.dvd_trans (Nat.gcd_dvd_right x _) ih

theorem listGcd_dvd_mem (M : Nat) {xs : List Nat} {w : Nat} (hw : w ∈ xs) :
    listGcd M xs ∣ w := by
  induction xs with
  | nil => simp at hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.gcd_dvd_left w _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right x _) (ih h)

theorem listGcd_dvd_sum (M : Nat) {S xs : List Nat} (hsub : ∀ w ∈ S, w ∈ xs) :
    listGcd M xs ∣ S.sum := by
  induction S with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (listGcd_dvd_mem M (hsub a (List.mem_cons_self ..)))
      (ih (fun w hw => hsub w (List.mem_cons_of_mem a hw)))

/-- Sound lower-bounded checker: returns `true` only if NO nodup subset `T` of `xs` satisfies
    `acc + T.sum ≥ targetLo` and `(acc + T.sum) % M = targetMod`. -/
def checkNoGeMod (M targetLo targetMod : Nat) : List Nat → Nat → Nat → Bool
  | [], acc, _ => !(decide (targetLo ≤ acc) && decide (acc % M == targetMod % M))
  | x :: xs, acc, rem =>
    if acc + rem < targetLo then true
    else
      let g := listGcd M (x :: xs)
      if acc % g != targetMod % g then true
      else
        checkNoGeMod M targetLo targetMod xs (acc + x) (rem - x) &&
        checkNoGeMod M targetLo targetMod xs acc (rem - x)

theorem checkNoGeMod_sound (M targetLo targetMod : Nat) :
    ∀ (xs : List Nat) (acc rem : Nat),
      xs.sum = rem →
      checkNoGeMod M targetLo targetMod xs acc rem = true →
      ∀ (T : List Nat), T.Nodup → (∀ w ∈ T, w ∈ xs) →
        ¬ (targetLo ≤ acc + T.sum ∧ (acc + T.sum) % M = targetMod % M) := by
  intro xs
  induction xs with
  | nil =>
    intro acc rem _ hchk T _ hsub ⟨hge, hmod⟩
    have hTnil : T = [] := by
      cases T with
      | nil => rfl
      | cons a _ => exact False.elim (by simpa using hsub a (List.mem_cons_self ..))
    subst hTnil
    simp only [List.sum_nil, Nat.add_zero] at hge hmod
    unfold checkNoGeMod at hchk
    simp [hge, hmod] at hchk
  | cons x xs ih =>
    intro acc rem hrem hchk T hnd hsub ⟨hge, hmod⟩
    unfold checkNoGeMod at hchk
    -- Case 1: `acc + rem < targetLo`
    by_cases hprune1 : acc + rem < targetLo
    · have hle : T.sum ≤ (x :: xs).sum := sum_le_of_nodup_subset hnd hsub
      omega
    · simp only [hprune1, ↓reduceIte] at hchk
      -- Case 2: `acc % g ≠ targetMod % g`
      let g := listGcd M (x :: xs)
      by_cases hprune2 : acc % g ≠ targetMod % g
      · have hg_M : g ∣ M := listGcd_dvd_mod M (x :: xs)
        have hg_T : g ∣ T.sum := listGcd_dvd_sum M hsub
        have h1 : (acc + T.sum) % g = targetMod % g := by
          have := congrArg (· % g) hmod
          rwa [Nat.mod_mod_of_dvd _ hg_M, Nat.mod_mod_of_dvd _ hg_M] at this
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hg_T, Nat.add_zero, Nat.mod_mod] at h1
        exact hprune2 h1
      · have hbeq : (acc % g != targetMod % g) = false := by
          simp [bne, Classical.not_not.mp hprune2]
        have hchk' : (if (acc % g != targetMod % g) = true then true else
            checkNoGeMod M targetLo targetMod xs (acc + x) (rem - x) &&
            checkNoGeMod M targetLo targetMod xs acc (rem - x)) = true := hchk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk'
        have hchk := hchk'
        have hrem' : xs.sum = rem - x := by
          rw [List.sum_cons] at hrem; omega
        by_cases hxT : x ∈ T
        · -- `T' = T.erase x` is a nodup subset of `xs` with `acc + x + T'.sum = acc + T.sum`!
          have hnd' : (T.erase x).Nodup := hnd.erase x
          have hsub' : ∀ w ∈ T.erase x, w ∈ xs := by
            intro w hw
            have hwx : w ≠ x := by
              intro heq; subst heq
              have hcnt := List.count_erase_self (a := w) (l := T)
              have hle1 := (nodup_iff_count_le_one T).mp hnd w
              have hpos : 0 < (T.erase w).count w := List.count_pos_iff.mpr hw
              omega
            have hwT : w ∈ T := List.mem_of_mem_erase hw
            rcases List.mem_cons.mp (hsub w hwT) with rfl | h
            · exact False.elim (hwx rfl)
            · exact h
          have hsum_eq : x + (T.erase x).sum = T.sum := by
            clear hchk hsub hnd hnd' hsub' hge hmod hprune1 hprune2 hbeq
            induction T with
            | nil => simp at hxT
            | cons b bs ihT =>
              by_cases hbx : b = x
              · subst hbx; simp [List.erase_cons_head]
              · have hbeq' : (b == x) = false := beq_false_of_ne hbx
                simp only [List.erase_cons_tail (a := x) (b := b) (by simp [hbeq']), List.sum_cons]
                rcases List.mem_cons.mp hxT with rfl | h
                · exact False.elim (hbx rfl)
                · have := ihT h; omega
          apply ih (acc + x) (rem - x) hrem' hchk.1 (T.erase x) hnd' hsub'
          rw [Nat.add_assoc, hsum_eq]
          exact ⟨hge, hmod⟩
        · -- `x ∉ T`, so `T` is already a nodup subset of `xs`!
          have hsub' : ∀ w ∈ T, w ∈ xs := by
            intro w hw
            rcases List.mem_cons.mp (hsub w hw) with rfl | h
            · exact False.elim (hxT hw)
            · exact h
          exact ih acc (rem - x) hrem' hchk.2 T hnd hsub' ⟨hge, hmod⟩

/-- Sound upper-bounded checker: returns `true` only if NO nodup subset `T` of `xs` satisfies
    `acc + T.sum ≤ targetHi` and `(acc + T.sum) % M = targetMod`. -/
def checkNoLeMod (M targetHi targetMod : Nat) : List Nat → Nat → Bool
  | [], acc => !(decide (acc ≤ targetHi) && decide (acc % M == targetMod % M))
  | x :: xs, acc =>
    if targetHi < acc then true
    else
      let g := listGcd M (x :: xs)
      if acc % g != targetMod % g then true
      else
        checkNoLeMod M targetHi targetMod xs (acc + x) &&
        checkNoLeMod M targetHi targetMod xs acc

theorem checkNoLeMod_sound (M targetHi targetMod : Nat) :
    ∀ (xs : List Nat) (acc : Nat),
      checkNoLeMod M targetHi targetMod xs acc = true →
      ∀ (T : List Nat), T.Nodup → (∀ w ∈ T, w ∈ xs) →
        ¬ (acc + T.sum ≤ targetHi ∧ (acc + T.sum) % M = targetMod % M) := by
  intro xs
  induction xs with
  | nil =>
    intro acc hchk T _ hsub ⟨hle, hmod⟩
    have hTnil : T = [] := by
      cases T with
      | nil => rfl
      | cons a _ => exact False.elim (by simpa using hsub a (List.mem_cons_self ..))
    subst hTnil
    simp only [List.sum_nil, Nat.add_zero] at hle hmod
    unfold checkNoLeMod at hchk
    simp [hle, hmod] at hchk
  | cons x xs ih =>
    intro acc hchk T hnd hsub ⟨hle, hmod⟩
    unfold checkNoLeMod at hchk
    by_cases hprune1 : targetHi < acc
    · omega
    · simp only [hprune1, ↓reduceIte] at hchk
      let g := listGcd M (x :: xs)
      by_cases hprune2 : acc % g ≠ targetMod % g
      · have hg_M : g ∣ M := listGcd_dvd_mod M (x :: xs)
        have hg_T : g ∣ T.sum := listGcd_dvd_sum M hsub
        have h1 : (acc + T.sum) % g = targetMod % g := by
          have := congrArg (· % g) hmod
          rwa [Nat.mod_mod_of_dvd _ hg_M, Nat.mod_mod_of_dvd _ hg_M] at this
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hg_T, Nat.add_zero, Nat.mod_mod] at h1
        exact hprune2 h1
      · have hbeq : (acc % g != targetMod % g) = false := by
          simp [bne, Classical.not_not.mp hprune2]
        have hchk' : (if (acc % g != targetMod % g) = true then true else
            checkNoLeMod M targetHi targetMod xs (acc + x) &&
            checkNoLeMod M targetHi targetMod xs acc) = true := hchk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk'
        have hchk := hchk'
        by_cases hxT : x ∈ T
        · have hnd' : (T.erase x).Nodup := hnd.erase x
          have hsub' : ∀ w ∈ T.erase x, w ∈ xs := by
            intro w hw
            have hwx : w ≠ x := by
              intro heq; subst heq
              have hcnt := List.count_erase_self (a := w) (l := T)
              have hle1 := (nodup_iff_count_le_one T).mp hnd w
              have hpos : 0 < (T.erase w).count w := List.count_pos_iff.mpr hw
              omega
            have hwT : w ∈ T := List.mem_of_mem_erase hw
            rcases List.mem_cons.mp (hsub w hwT) with rfl | h
            · exact False.elim (hwx rfl)
            · exact h
          have hsum_eq : x + (T.erase x).sum = T.sum := by
            clear hchk hsub hnd hnd' hsub' hle hmod hprune1 hprune2 hbeq
            induction T with
            | nil => simp at hxT
            | cons b bs ihT =>
              by_cases hbx : b = x
              · subst hbx; simp [List.erase_cons_head]
              · have hbeq' : (b == x) = false := beq_false_of_ne hbx
                simp only [List.erase_cons_tail (a := x) (b := b) (by simp [hbeq']), List.sum_cons]
                rcases List.mem_cons.mp hxT with rfl | h
                · exact False.elim (hbx rfl)
                · have := ihT h; omega
          apply ih (acc + x) hchk.1 (T.erase x) hnd' hsub'
          rw [Nat.add_assoc, hsum_eq]
          exact ⟨hle, hmod⟩
        · have hsub' : ∀ w ∈ T, w ∈ xs := by
            intro w hw
            rcases List.mem_cons.mp (hsub w hw) with rfl | h
            · exact False.elim (hxT hw)
            · exact h
          exact ih acc hchk.2 T hnd hsub' ⟨hle, hmod⟩

/-! ### Certificate 2: Cutoff exclusion `(19683, 59049]` mod `32768` (31 nodes!) -/

/-- All `3`-smooth numbers in `(19683, 59049]` ordered by increasing `2`-adic valuation. -/
def cutoffPool : List Nat :=
  [59049, 39366, 26244, 52488, 34992, 23328, 46656, 31104, 20736, 41472, 27648, 55296, 36864, 24576, 49152, 32768]

theorem cutoffPool_complete :
    (smoothUpTo bStar).all (fun w => if AVal < w then decide (w ∈ cutoffPool) else true) = true := by
  decide

theorem cutoffPool_check : checkNoLeMod 32768 n0Val n0Val cutoffPool 0 = true := by
  decide

theorem cutoff_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, AVal < w) (hhi : ∀ w ∈ S, w ≤ bStar) :
    ¬ (S.sum ≤ n0Val ∧ S.sum % 32768 = n0Val % 32768) := by
  have hsub : ∀ w ∈ S, w ∈ cutoffPool := by
    intro w hw
    have hm := mem_smoothUpTo (bound := bStar) (by decide) (hs w hw) (hhi w hw)
    have hall := List.all_eq_true.mp cutoffPool_complete w hm
    simp [hlo w hw] at hall
    exact hall
  simpa using checkNoLeMod_sound 32768 n0Val n0Val cutoffPool 0 cutoffPool_check S hnd hsub

/-! ### Certificate 3: Unified ratio exclusion `[1, 70938]` mod `19683` (617 nodes!) -/

/-- `3`-adic valuation helper (bounded by 12) for sorting windows to maximize `listGcd` pruning. -/
def val3 (w : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, m, acc => if m % 3 = 0 then go k (m / 3) (acc + 1) else acc
  go 12 w 0

def insertByVal3 (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if val3 x < val3 y || (val3 x == val3 y && y < x) then x :: y :: ys
    else y :: insertByVal3 x ys

def sortByVal3 : List Nat → List Nat
  | [] => []
  | x :: xs => insertByVal3 x (sortByVal3 xs)

theorem mem_insertByVal3 {x w : Nat} {L : List Nat} (h : w ∈ L) : w ∈ insertByVal3 x L := by
  induction L with
  | nil => simp at h
  | cons y ys ih =>
    unfold insertByVal3
    split
    · exact List.mem_cons_of_mem x h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem y (ih h')

theorem mem_insertByVal3_self (x : Nat) (L : List Nat) : x ∈ insertByVal3 x L := by
  induction L with
  | nil => simp [insertByVal3]
  | cons y ys ih =>
    unfold insertByVal3
    split
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem y ih

theorem mem_sortByVal3 {w : Nat} {L : List Nat} (h : w ∈ L) : w ∈ sortByVal3 L := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    unfold sortByVal3
    rcases List.mem_cons.mp h with rfl | h'
    · exact mem_insertByVal3_self w _
    · exact mem_insertByVal3 (ih h')

/-- Window of `3`-smooth numbers strictly above `a` in `[a + 1, 70938]` with `16384 * w < 59049 * a`,
    sorted by increasing `3`-adic valuation for fast kernel gcd pruning. -/
def ratioTail (a : Nat) : List Nat :=
  sortByVal3 ((smoothUpTo highMax).filter (fun w => a < w && aStar * w < bStar * a))

def ratioCands : List Nat :=
  (smoothUpTo highMax).filter (fun a => 5462 ≤ a)

theorem ratioAll_check :
    ratioCands.all (fun a =>
      let tail := ratioTail a
      checkNoGeMod AVal n0Val n0Val tail a tail.sum) = true := by
  decide

/-- Existence of a minimum element in any non-empty `List Nat`. -/
theorem exists_min_mem {S : List Nat} (hne : S ≠ []) :
    ∃ a ∈ S, ∀ w ∈ S, a ≤ w := by
  induction S with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, List.mem_cons_self .., fun w hw => by simp at hw; omega⟩
    | cons y ys =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases hxm : x ≤ m
      · refine ⟨x, List.mem_cons_self .., fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | h
        · exact Nat.le_refl w
        · exact Nat.le_trans hxm (hmin w h)
      · refine ⟨m, List.mem_cons_of_mem x hm, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | h
        · omega
        · exact hmin w h

/-- **Unified Seed Ratio Exclusion**:
    No distinct `3`-smooth subset `S` of `[1, 70938]` with pairwise ratio `< 59049 / 16384`
    can have `S.sum ≥ 353515` and `S.sum ≡ 353515 (mod 19683)`. -/
theorem seed_ratio_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hhi : ∀ w ∈ S, w ≤ highMax)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, aStar * v < bStar * u) :
    ¬ (n0Val ≤ S.sum ∧ S.sum % AVal = n0Val % AVal) := by
  rintro ⟨hge, hmod⟩
  have hne : S ≠ [] := by
    intro h; subst h; simp [n0Val] at hge
  obtain ⟨a, haS, hamin⟩ := exists_min_mem hne
  by_cases ha_small : a < 5462
  · -- Every `w ∈ S` satisfies `16384 * w < 59049 * a ≤ 59049 * 5461 < 16384 * 19683`, so `w ≤ 19683`!
    have hleA : ∀ w ∈ S, w ≤ AVal := by
      intro w hw
      have h1 := hratio a haS w hw
      dsimp only [aStar, bStar, AVal] at h1 ⊢
      omega
    have hlt := total_smooth_le_A_lt_n0 hnd hs hleA
    omega
  · -- `5462 ≤ a ≤ 70938`, so `a ∈ ratioCands`!
    have ha_cand : a ∈ ratioCands := by
      unfold ratioCands
      apply List.mem_filter.mpr
      exact ⟨mem_smoothUpTo (Nat.le_refl _) (hs a haS) (hhi a haS), by simp [show 5462 ≤ a by omega]⟩
    have hchk := List.all_eq_true.mp ratioAll_check a ha_cand
    have hnd' : (S.erase a).Nodup := hnd.erase a
    have hsub' : ∀ w ∈ S.erase a, w ∈ ratioTail a := by
      intro w hw
      have hwa : w ≠ a := by
        intro heq; subst heq
        have hcnt := List.count_erase_self (a := w) (l := S)
        have hle1 := (nodup_iff_count_le_one S).mp hnd w
        have hpos : 0 < (S.erase w).count w := List.count_pos_iff.mpr hw
        omega
      have hwS : w ∈ S := List.mem_of_mem_erase hw
      have haw : a < w := by have := hamin w hwS; omega
      have hrat : aStar * w < bStar * a := hratio a haS w hwS
      unfold ratioTail
      apply mem_sortByVal3
      apply List.mem_filter.mpr
      exact ⟨mem_smoothUpTo (Nat.le_refl _) (hs w hwS) (hhi w hwS), by simp [haw, hrat]⟩
    have hsum_eq : a + (S.erase a).sum = S.sum := by
      clear hchk hsub' hnd hnd' hge hmod hratio hs hhi hamin ha_small ha_cand hne
      induction S with
      | nil => simp at haS
      | cons b bs ihS =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq]), List.sum_cons]
          rcases List.mem_cons.mp haS with rfl | h
          · exact False.elim (hba rfl)
          · have := ihS h; omega
    apply checkNoGeMod_sound AVal n0Val n0Val (ratioTail a) a (ratioTail a).sum rfl hchk (S.erase a) hnd' hsub'
    rw [hsum_eq]
    exact ⟨hge, hmod⟩

/-! ### Certificate 4: High-regime ratio exclusion `(16384, 70938]` mod `19683` (NO sum bound, 172 nodes!) -/

def highCands : List Nat :=
  (smoothUpTo highMax).filter (fun a => aStar < a)

theorem highAll_check :
    highCands.all (fun a =>
      let tail := ratioTail a
      checkNoGeMod AVal 0 n0Val tail a tail.sum) = true := by
  decide

/-- **High-Regime Seed Ratio Exclusion** (no lower bound on `S.sum` needed!):
    No distinct `3`-smooth subset `S` of `(16384, 70938]` with pairwise ratio `< 59049 / 16384`
    can satisfy `S.sum ≡ 353515 (mod 19683)`. -/
theorem high_ratio_sound {S : List Nat} (hnd : S.Nodup) (hs : ∀ w ∈ S, Is3Smooth w)
    (hlo : ∀ w ∈ S, aStar < w) (hhi : ∀ w ∈ S, w ≤ highMax)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, aStar * v < bStar * u) :
    S.sum % AVal ≠ n0Val % AVal := by
  intro hmod
  have hne : S ≠ [] := by
    intro h; subst h; simp [AVal, n0Val] at hmod
  obtain ⟨a, haS, hamin⟩ := exists_min_mem hne
  have ha_cand : a ∈ highCands := by
    unfold highCands
    apply List.mem_filter.mpr
    exact ⟨mem_smoothUpTo (Nat.le_refl _) (hs a haS) (hhi a haS), by simp [hlo a haS]⟩
  have hchk := List.all_eq_true.mp highAll_check a ha_cand
  have hnd' : (S.erase a).Nodup := hnd.erase a
  have hsub' : ∀ w ∈ S.erase a, w ∈ ratioTail a := by
    intro w hw
    have hwa : w ≠ a := by
      intro heq; subst heq
      have hcnt := List.count_erase_self (a := w) (l := S)
      have hle1 := (nodup_iff_count_le_one S).mp hnd w
      have hpos : 0 < (S.erase w).count w := List.count_pos_iff.mpr hw
      omega
    have hwS : w ∈ S := List.mem_of_mem_erase hw
    have haw : a < w := by have := hamin w hwS; omega
    have hrat : aStar * w < bStar * a := hratio a haS w hwS
    unfold ratioTail
    apply mem_sortByVal3
    apply List.mem_filter.mpr
    exact ⟨mem_smoothUpTo (Nat.le_refl _) (hs w hwS) (hhi w hwS), by simp [haw, hrat]⟩
  have hsum_eq : a + (S.erase a).sum = S.sum := by
    clear hchk hsub' hnd hnd' hmod hratio hs hlo hhi hamin ha_cand hne
    induction S with
    | nil => simp at haS
    | cons b bs ihS =>
      by_cases hba : b = a
      · subst hba; simp [List.erase_cons_head]
      · have hbeq : (b == a) = false := beq_false_of_ne hba
        simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq]), List.sum_cons]
        rcases List.mem_cons.mp haS with rfl | h
        · exact False.elim (hba rfl)
        · have := ihS h; omega
  apply checkNoGeMod_sound AVal 0 n0Val (ratioTail a) a (ratioTail a).sum rfl hchk (S.erase a) hnd' hsub'
  rw [hsum_eq]
  exact ⟨Nat.zero_le _, hmod⟩

end Erdos845
