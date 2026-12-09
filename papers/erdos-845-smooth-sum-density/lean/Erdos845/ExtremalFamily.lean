import Erdos845.AlexeevFamily
import Erdos845.ExtremalSeedCert

/-!
# Erdős Problem #845: Infinite Extremal Family Requiring Spread `8192 / 2187` (`extremal.tex`, v1.3.0)

Formalizes the complete end-to-end infinite parity-descent proof of Theorem 1 (`thm:main`)
of `extremal.tex` (v1.3.0) for ALL `t : Nat`, together with exact threshold-ordering and
knot-disjointness theorems from `stronger-density-obstruction.tex` (v1.5.0):

- `xSeqExt t`: largest power of `3` at most `2^t * bExt` (`xSeqExt 0 = 3^40 = PExt`).
- `nSeqExt t`: `n_0 = 591400663683884607830`, `n_{t+1} = 2 * n_t + x_{t+1}`.
- `extremal_upper_rep`: For every `t : Nat`, `nSeqExt t` admits a distinct `3`-smooth
  representation with least term `2^t * aExt` and largest term `2^t * bExt`
  (ratio exactly `8192 / 2187`).
- `extremal_maxLeastTerm_le`: For every `t : Nat`, `M_{3,2}(nSeqExt t) ≤ 2^t * AExt`.
- `extremal_no_smaller_ratio`: For every `t : Nat`, NO distinct `3`-smooth representation of
  `nSeqExt t` has pairwise ratio strictly less than `8192 / 2187`.
- `thm_extremal_exact_ratio`: Combined statement of Theorem 1 of `extremal.tex` for all `t : Nat`.
- `thm_threshold_ordering`: Exact strict ordering
  `59049 / 16384 < 8192 / 2187 < 3^46 / 2^71 < 2^21 / 3^12 < 4`.
- `thm_knot_disjointness_18_5`: At `C = 18 / 5`, `C * (C - 2) = 144 / 25` is not a `(2, 3)`-unit,
  establishing disjointness of `(1/C) W` and `(C - 2) W` (core of Theorem 2 of v1.5.0).
-/

namespace Erdos845

/-! ### Extremal infinite sequence `(x_t, n_t)` (`extremal.tex`, Theorem 1) -/

/-- Exponent `k_t` of the largest power of `3` at most `2^t * bExt`. -/
def xExpExt : Nat → Nat
  | 0 => 40
  | t + 1 =>
    if 3 ^ (xExpExt t + 1) ≤ 2 ^ (t + 1) * bExt then xExpExt t + 1 else xExpExt t

/-- `x_t = 3^{k_t}`: largest power of `3` at most `2^t * bExt`. -/
def xSeqExt (t : Nat) : Nat := 3 ^ xExpExt t

/-- Extremal sequence: `n_0 = 591400663683884607830`, `n_{t+1} = 2 * n_t + x_{t+1}`. -/
def nSeqExt : Nat → Nat
  | 0 => n0Ext
  | t + 1 => 2 * nSeqExt t + xSeqExt (t + 1)

theorem xExpExt_ge_40 (t : Nat) : 40 ≤ xExpExt t := by
  induction t with
  | zero => exact Nat.le_refl 40
  | succ t ih =>
    unfold xExpExt
    split <;> omega

theorem xExpExt_mono {s t : Nat} (h : s ≤ t) : xExpExt s ≤ xExpExt t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hstep : xExpExt m ≤ xExpExt (m + 1) := by
      conv => rhs; unfold xExpExt
      split <;> omega
    exact Nat.le_trans ih hstep

theorem xSeqExt_bounds (t : Nat) : 2 ^ t * AExt < xSeqExt t ∧ xSeqExt t ≤ 2 ^ t * bExt := by
  induction t with
  | zero =>
    unfold xSeqExt xExpExt AExt bExt
    constructor <;> decide
  | succ t ih =>
    unfold xSeqExt xExpExt
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    have hbA : bExt = 3 * AExt := by decide
    split
    · rename_i hle
      refine ⟨?_, hle⟩
      rw [hpow2, Nat.pow_succ 3, Nat.mul_assoc]
      have h1 : 2 ^ t * AExt < 3 ^ xExpExt t := ih.1
      omega
    · rename_i hgt
      refine ⟨?_, ?_⟩
      · rw [hbA] at hgt
        have h1 : 3 ^ (xExpExt t + 1) = 3 * 3 ^ xExpExt t := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1] at hgt
        have h2 : 2 ^ (t + 1) * (3 * AExt) = 3 * (2 ^ (t + 1) * AExt) := by
          rw [Nat.mul_left_comm]
        rw [h2] at hgt
        omega
      · rw [hpow2, Nat.mul_assoc]
        have h2 : 3 ^ xExpExt t ≤ 2 ^ t * bExt := ih.2
        omega

theorem xSeqExt_smooth (t : Nat) : Is3Smooth (xSeqExt t) :=
  ⟨0, xExpExt t, by simp [xSeqExt]⟩

theorem xSeqExt_odd (t : Nat) : xSeqExt t % 2 = 1 := pow3_odd (xExpExt t)

theorem PExt_dvd_xSeqExt (t : Nat) : PExt ∣ xSeqExt t := by
  have hge := xExpExt_ge_40 t
  refine ⟨3 ^ (xExpExt t - 40), ?_⟩
  have hP : PExt = 3 ^ 40 := by decide
  unfold xSeqExt; rw [hP, ← Nat.pow_add, show 40 + (xExpExt t - 40) = xExpExt t by omega]

theorem xSeqExt_dvd_xSeqExt {s t : Nat} (h : s ≤ t) : xSeqExt s ∣ xSeqExt t := by
  have hm := xExpExt_mono h
  refine ⟨3 ^ (xExpExt t - xExpExt s), ?_⟩
  unfold xSeqExt; rw [← Nat.pow_add]; congr 1; omega

theorem nSeqExt_pos (t : Nat) : 1 ≤ nSeqExt t := by
  induction t with
  | zero => decide
  | succ t ih => unfold nSeqExt; omega

theorem nSeqExt_succ_odd (t : Nat) : nSeqExt (t + 1) % 2 = 1 := by
  unfold nSeqExt
  rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  exact xSeqExt_odd (t + 1)

/-- Uniqueness of the odd `3`-smooth number in `(2^t * AExt, 2^t * bExt]`: it must be `xSeqExt t`. -/
theorem odd_3smooth_in_band_eq_xSeqExt {t w : Nat} (hs : Is3Smooth w) (hodd : w % 2 = 1)
    (hlo : 2 ^ t * AExt < w) (hhi : w ≤ 2 ^ t * bExt) : w = xSeqExt t := by
  obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 hs hodd
  have hx := xSeqExt_bounds t
  have hbA : bExt = 3 * AExt := by decide
  rw [hbA] at hhi hx
  apply Classical.byContradiction
  intro hne
  unfold xSeqExt at hne hx
  have hk_ne : k ≠ xExpExt t := fun h => hne (by rw [h])
  rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
  · have h3 : 3 ^ (k + 1) ≤ 3 ^ xExpExt t := Nat.pow_le_pow_right (by omega) hlt
    rw [Nat.pow_succ, Nat.mul_comm] at h3
    have hmul : 3 * (2 ^ t * AExt) < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left hlo (by omega)
    have hre : 2 ^ t * (3 * AExt) = 3 * (2 ^ t * AExt) := by rw [Nat.mul_left_comm]
    omega
  · have h3 : 3 ^ (xExpExt t + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hgt
    rw [Nat.pow_succ, Nat.mul_comm] at h3
    have hmul : 3 * (2 ^ t * AExt) < 3 * 3 ^ xExpExt t := Nat.mul_lt_mul_of_pos_left hx.1 (by omega)
    have hre : 2 ^ t * (3 * AExt) = 3 * (2 ^ t * AExt) := by rw [Nat.mul_left_comm]
    omega

/-! ### Part 1: Explicit upper-bound construction achieving ratio `8192 / 2187` -/

/-- Explicit 36-term exponent list `(i, j)` for the seed representation of `n0Ext` on `[aExt, bExt]`. -/
def seedUpperExtPairs : List (Nat × Nat) :=
  [ (31, 20), (12, 32), (58, 3),  (39, 15), (20, 27), (1, 39),
    (9, 34),  (36, 17), (63, 0),  (6, 36),  (33, 19), (14, 31),
    (11, 33), (8, 35),  (54, 6),  (24, 25), (51, 8),  (48, 10),
    (56, 5),  (18, 29), (45, 12), (26, 24), (53, 7),  (61, 2),
    (42, 14), (23, 26), (50, 9),  (31, 21), (12, 33), (39, 16),
    (20, 28), (47, 11), (36, 18), (17, 30), (63, 1),  (44, 13) ]

def seedUpperExt : List Nat :=
  seedUpperExtPairs.map (fun p => 2 ^ p.1 * 3 ^ p.2)

theorem seedUpperExt_valid :
    IsDistinct3SmoothRep n0Ext seedUpperExt ∧
    aExt ∈ seedUpperExt ∧ bExt ∈ seedUpperExt ∧
    AllGe aExt seedUpperExt ∧ AllLe bExt seedUpperExt := by
  have hge_all : seedUpperExt.all (fun w => decide (aExt ≤ w)) = true := by decide
  have hle_all : seedUpperExt.all (fun w => decide (w ≤ bExt)) = true := by decide
  refine ⟨⟨by decide, ?_, by decide⟩, by decide, by decide, ?_, ?_⟩
  · intro w hw
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨p.1, p.2, rfl⟩
  · intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp hge_all w hw)
  · intro w hw
    exact of_decide_eq_true (List.all_eq_true.mp hle_all w hw)

def upperRepExt : Nat → List Nat
  | 0 => seedUpperExt
  | t + 1 => xSeqExt (t + 1) :: (upperRepExt t).map (2 * ·)

/-- **Theorem 1 (Upper-Bound Construction, `extremal.tex`)**: For every `t : Nat`, `nSeqExt t`
    admits a distinct `3`-smooth representation with least term `2^t * aExt` and largest term
    `2^t * bExt` (exact spread `8192 / 2187`). -/
theorem extremal_upper_rep (t : Nat) :
    IsDistinct3SmoothRep (nSeqExt t) (upperRepExt t) ∧
    2 ^ t * aExt ∈ upperRepExt t ∧
    2 ^ t * bExt ∈ upperRepExt t ∧
    AllGe (2 ^ t * aExt) (upperRepExt t) ∧
    AllLe (2 ^ t * bExt) (upperRepExt t) := by
  induction t with
  | zero => simpa [upperRepExt, nSeqExt] using seedUpperExt_valid
  | succ t ih =>
    obtain ⟨⟨hnd, hsm, hsum⟩, ha_in, hb_in, hge, hle⟩ := ih
    have hxb := xSeqExt_bounds (t + 1)
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [upperRepExt, List.nodup_cons]
      refine ⟨?_, map_two_nodup hnd⟩
      intro hmem
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
      have hodd := xSeqExt_odd (t + 1)
      omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact xSeqExt_smooth (t + 1)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw'
        obtain ⟨i, j, rfl⟩ := hsm u hu
        exact ⟨i + 1, j, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]⟩
    · rw [upperRepExt, List.sum_cons, map_two_sum, hsum, nSeqExt]; omega
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨2 ^ t * aExt, ha_in, by rw [hpow2, Nat.mul_assoc]⟩
    · apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      exact ⟨2 ^ t * bExt, hb_in, by rw [hpow2, Nat.mul_assoc]⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · have : aExt < AExt := by decide
        have : 2 ^ (t + 1) * aExt ≤ 2 ^ (t + 1) * AExt := Nat.mul_le_mul_left _ (by omega)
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

/-! ### Part 2: Cutoff upper bound `M_{3,2}(nSeqExt t) ≤ 2^t * AExt` -/

/-- Parity descent for cutoff exclusion: for ALL `t`, no distinct `3`-smooth subset of
    `(2^t * AExt, 2^t * bExt]` has sum `≤ nSeqExt t` and `≡ nSeqExt t (mod 2^t * 2^64)`. -/
theorem ext_cutoff_descent : ∀ t : Nat, ∀ S : List Nat,
    S.Nodup → (∀ w ∈ S, Is3Smooth w) →
    (∀ w ∈ S, 2 ^ t * AExt < w) → (∀ w ∈ S, w ≤ 2 ^ t * bExt) →
    ¬ (S.sum ≤ nSeqExt t ∧ S.sum % (2 ^ t * s0Ext) = nSeqExt t % (2 ^ t * s0Ext)) := by
  intro t
  induction t with
  | zero =>
    intro S hnd hsm hlo hhi
    simpa [nSeqExt] using ext_cutoff_sound hnd hsm (fun w hw => by simpa using hlo w hw)
      (fun w hw => by simpa using hhi w hw)
  | succ t ih =>
    intro S hnd hsm hlo hhi ⟨hle, hmod⟩
    have h2dvd : 2 ∣ 2 ^ (t + 1) * s0Ext :=
      ⟨2 ^ t * s0Ext, by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]⟩
    have hS_odd : S.sum % 2 = 1 := by
      have := congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.mod_mod_of_dvd _ h2dvd, nSeqExt_succ_odd t] at this
      exact this
    have hodd_eq : ∀ w ∈ stripOdd S, w = xSeqExt (t + 1) := by
      intro w hw
      obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
      exact odd_3smooth_in_band_eq_xSeqExt (hsm w hwS) hwodd (hlo w hwS) (hhi w hwS)
    have hstrip_ne : stripOdd S ≠ [] := by
      intro hemp
      have := sum_eq_stripOdd_add_two_evenHalf S
      rw [hemp, List.sum_nil, Nat.zero_add] at this
      omega
    have hstrip_eq : stripOdd S = [xSeqExt (t + 1)] := by
      have hnd_odd := stripOdd_nodup hnd
      cases hst : stripOdd S with
      | nil => exact False.elim (hstrip_ne hst)
      | cons a as =>
        have ha : a = xSeqExt (t + 1) := hodd_eq a (by rw [hst]; exact List.mem_cons_self ..)
        subst ha
        cases as with
        | nil => rfl
        | cons b bs =>
          have hb : b = xSeqExt (t + 1) :=
            hodd_eq b (by rw [hst]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
          subst hb
          rw [hst, List.nodup_cons] at hnd_odd
          exact False.elim (hnd_odd.1 (List.mem_cons_self ..))
    have hsum_eq := sum_eq_stripOdd_add_two_evenHalf S
    rw [hstrip_eq, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_eq
    have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    apply ih (evenHalf S) (evenHalf_nodup hnd) (evenHalf_smooth hsm)
    · intro w hw
      have h1 := hlo (2 * w) (mem_evenHalf.mp hw)
      rw [hpow2, Nat.mul_assoc] at h1; omega
    · intro w hw
      have h1 := hhi (2 * w) (mem_evenHalf.mp hw)
      rw [hpow2, Nat.mul_assoc] at h1; omega
    · refine ⟨?_, ?_⟩
      · unfold nSeqExt at hle; omega
      · rw [hsum_eq, nSeqExt] at hmod
        let M := 2 ^ t * s0Ext
        have h2M : 2 ^ (t + 1) * s0Ext = 2 * M := by
          dsimp only [M]; rw [hpow2, Nat.mul_assoc]
        rw [h2M] at hmod
        have hmod2 : (2 * (evenHalf S).sum) % (2 * M) = (2 * nSeqExt t) % (2 * M) := by
          rw [Nat.add_comm (xSeqExt (t + 1))] at hmod
          have hMpos : 0 < 2 * M := by
            dsimp only [M, s0Ext]; have := Nat.pow_pos (a := 2) (n := t) (by omega); omega
          have ha := Nat.mod_lt (2 * (evenHalf S).sum) hMpos
          have hb := Nat.mod_lt (2 * nSeqExt t) hMpos
          have hx := Nat.mod_lt (xSeqExt (t + 1)) hMpos
          rw [Nat.add_mod (2 * (evenHalf S).sum), Nat.add_mod (2 * nSeqExt t)] at hmod
          by_cases h1 : (2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) < 2 * M <;>
          by_cases h2 : (2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) < 2 * M
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · rw [Nat.mod_eq_of_lt h1] at hmod
            have hsub : ((2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M)) % (2 * M) =
                (2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M := by
              have : (2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) =
                  ((2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod; omega
          · rw [Nat.mod_eq_of_lt h2] at hmod
            have hsub : ((2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M)) % (2 * M) =
                (2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M := by
              have : (2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) =
                  ((2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod; omega
          · have hsub1 : ((2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M)) % (2 * M) =
                (2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M := by
              have : (2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) =
                  ((2 * (evenHalf S).sum) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hsub2 : ((2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M)) % (2 * M) =
                (2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M := by
              have : (2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) =
                  ((2 * nSeqExt t) % (2 * M) + xSeqExt (t + 1) % (2 * M) - 2 * M) + 2 * M := by omega
              conv => lhs; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1, hsub2] at hmod; omega
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod2
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) hmod2

/-- **Cutoff Upper Bound**: For every `t : Nat`, `nSeqExt t` has NO representation using only
    summands `> 2^t * AExt`, so `M_{3,2}(nSeqExt t) ≤ 2^t * AExt`. -/
theorem extremal_maxLeastTerm_le (t : Nat) :
    maxLeastTerm 3 2 (nSeqExt t) (by omega) (nSeqExt_pos t) ≤ 2 ^ t * AExt := by
  have hcop : Nat.Coprime 3 2 := by decide
  have hspec := maxLeastTerm_spec (p := 3) (q := 2) (n := nSeqExt t) (by omega) (nSeqExt_pos t)
  have hno_above : ¬ ∃ S, IsPQRep 3 2 (nSeqExt t) S ∧ AllGe (2 ^ t * AExt + 1) S := by
    intro hex
    have hm_le : canonicalVal 3 2 (2 ^ t * AExt + 1) (by omega) (by omega) hcop (nSeqExt t) ≤ nSeqExt t :=
      (exists_pqRep_ge_iff (by omega) (by omega) hcop).mp hex
    let S := canonicalRep 3 2 (2 ^ t * AExt + 1) (by omega) (by omega) hcop (nSeqExt t)
    have hvalid := canonicalRep_valid 3 2 (2 ^ t * AExt + 1) (by omega) (by omega) hcop (nSeqExt t)
    have hnd : S.Nodup := ((isPQRep_two_iff_nodup 3 _ S).mp hvalid).1
    have hsm : ∀ w ∈ S, Is3Smooth w := hvalid.1
    have hlo : ∀ w ∈ S, 2 ^ t * AExt < w := fun w hw => by
      have := (canonicalRep_mem_bounds 3 2 (2 ^ t * AExt + 1) (by omega) (by omega) hcop (nSeqExt t) w hw).2.1
      omega
    have hhi : ∀ w ∈ S, w ≤ 2 ^ t * bExt := fun w hw => by
      have h1 := (canonicalRep_mem_bounds 3 2 (2 ^ t * AExt + 1) (by omega) (by omega) hcop (nSeqExt t) w hw).2.2
      rw [show 2 ^ t * AExt + 1 - 1 = 2 ^ t * AExt by omega] at h1
      have hbA : bExt = 3 * AExt := by decide
      rw [hbA, Nat.mul_left_comm]
      exact h1
    have hdvd_s0 : 2 ^ t * s0Ext ∣ rowS 3 2 (2 ^ t * AExt + 1) 0 := by
      have h64 : s0Ext = 2 ^ 64 := by decide
      rw [h64, ← Nat.pow_add]
      unfold rowS
      have hexp_ge : t + 64 ≤ rowExp 3 2 (2 ^ t * AExt + 1) 0 := by
        apply Classical.byContradiction
        intro hlt
        have hle63 : rowExp 3 2 (2 ^ t * AExt + 1) 0 ≤ t + 63 := by omega
        have h1 := rowL_ge_cutoff (p := 3) (q := 2) (x := 2 ^ t * AExt + 1) (j := 0) (by omega) (by omega)
        unfold rowL rowS at h1
        rw [Nat.pow_zero, Nat.one_mul] at h1
        have h2 : 2 ^ rowExp 3 2 (2 ^ t * AExt + 1) 0 ≤ 2 ^ (t + 63) := Nat.pow_le_pow_right (by omega) hle63
        rw [Nat.pow_add] at h2
        have h63 : 2 ^ 63 = 9223372036854775808 := by decide
        rw [h63] at h2
        have : 2 ^ t * 9223372036854775808 < 2 ^ t * AExt :=
          Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by omega))
        omega
      refine ⟨2 ^ (rowExp 3 2 (2 ^ t * AExt + 1) 0 - (t + 64)), ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hmod_s0 : S.sum % rowS 3 2 (2 ^ t * AExt + 1) 0 = nSeqExt t % rowS 3 2 (2 ^ t * AExt + 1) 0 := by
      rw [canonicalRep_sum]; exact canonicalVal_mod ..
    have hmod : S.sum % (2 ^ t * s0Ext) = nSeqExt t % (2 ^ t * s0Ext) := by
      have := congrArg (· % (2 ^ t * s0Ext)) hmod_s0
      rwa [Nat.mod_mod_of_dvd _ hdvd_s0, Nat.mod_mod_of_dvd _ hdvd_s0] at this
    apply ext_cutoff_descent t S hnd hsm hlo hhi
    exact ⟨by rw [canonicalRep_sum]; exact hm_le, hmod⟩
  apply Classical.byContradiction
  intro hgt
  obtain ⟨S, hSrep, hSge⟩ := hspec.2.2.1
  exact hno_above ⟨S, hSrep, fun w hw => Nat.le_trans (by omega) (hSge w hw)⟩

/-! ### Part 3: Strict Lower Bound — No representation of `nSeqExt t` has ratio `< 8192 / 2187` -/

/-- Key odd-stripping dichotomy for Case 1 (`∀ w ∈ S, w ≤ 2^s * bExt`):
    either `(stripOdd S).sum ≤ xSeqExt s`, OR `(stripOdd S).sum = xSeqExt s + xSeqExt s / 3`
    and `xSeqExt s ∈ S`. -/
theorem ext_stripOdd_dichotomy {s : Nat} {S : List Nat} (hnd : S.Nodup)
    (hsm : ∀ w ∈ S, Is3Smooth w) (hhi : ∀ w ∈ S, w ≤ 2 ^ s * bExt)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, 2187 * v < 8192 * u) :
    (stripOdd S).sum ≤ xSeqExt s ∨
    ((stripOdd S).sum = xSeqExt s + xSeqExt s / 3 ∧ xSeqExt s ∈ S) := by
  have hx_ge : 40 ≤ xExpExt s := xExpExt_ge_40 s
  have hpow3 : ∀ w ∈ stripOdd S, ∃ k ≤ xExpExt s, w = 3 ^ k := by
    intro w hw
    obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
    obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (hsm w hwS) hwodd
    refine ⟨k, ?_, rfl⟩
    apply Classical.byContradiction
    intro hgt
    have h1 : 3 ^ (xExpExt s + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hxb := (xSeqExt_bounds s).1
    unfold xSeqExt at hxb
    have hbA : bExt = 3 * AExt := by decide
    have h2 : 2 ^ s * bExt < 3 ^ (xExpExt s + 1) := by
      rw [hbA, Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (3 ^ xExpExt s) 3]
      exact Nat.mul_lt_mul_of_pos_left hxb (by omega)
    have h3 := hhi (3 ^ k) hwS
    have h4 := Nat.lt_of_lt_of_le h2 h1
    omega
  by_cases hx_in : xSeqExt s ∈ S
  · have hx_sub : ∀ w ∈ stripOdd S, w = xSeqExt s ∨ w = xSeqExt s / 3 := by
      intro w hw
      obtain ⟨k, hkle, rfl⟩ := hpow3 w hw
      by_cases hkeq : k = xExpExt s
      · left; rw [hkeq]; rfl
      · by_cases hkp : k = xExpExt s - 1
        · right
          unfold xSeqExt
          have heq : xExpExt s = (xExpExt s - 1) + 1 := by omega
          conv => rhs; rw [heq, Nat.pow_succ]
          rw [Nat.mul_div_cancel _ (by omega : 0 < 3), hkp]
        · have hk2 : k + 2 ≤ xExpExt s := by omega
          have h9 : 3 ^ (k + 2) ≤ xSeqExt s := Nat.pow_le_pow_right (by omega) hk2
          have hpow9 : 3 ^ (k + 2) = 9 * 3 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
          rw [hpow9] at h9
          have hrat := hratio (3 ^ k) (mem_stripOdd.mp hw).1 (xSeqExt s) hx_in
          have hmul : 2187 * (9 * 3 ^ k) ≤ 2187 * xSeqExt s := Nat.mul_le_mul_left 2187 h9
          omega
    have hx_odd_in : xSeqExt s ∈ stripOdd S := mem_stripOdd.mpr ⟨hx_in, xSeqExt_odd s⟩
    have hnd_odd := stripOdd_nodup hnd
    have hsub_pair : ∀ w ∈ stripOdd S, w ∈ [xSeqExt s, xSeqExt s / 3] := by
      intro w hw
      rcases hx_sub w hw with rfl | rfl <;> simp
    by_cases hdiv_in : xSeqExt s / 3 ∈ stripOdd S
    · right
      refine ⟨?_, hx_in⟩
      have hne : xSeqExt s ≠ xSeqExt s / 3 := by
        unfold xSeqExt
        have hpos : 3 ^ 40 ≤ 3 ^ xExpExt s := Nat.pow_le_pow_right (by omega) hx_ge
        have : 3 ^ 40 = 12157665459056928801 := by decide
        omega
      have hle1 : (stripOdd S).sum ≤ ([xSeqExt s, xSeqExt s / 3] : List Nat).sum :=
        sum_le_of_nodup_subset hnd_odd hsub_pair
      have hle2 : ([xSeqExt s, xSeqExt s / 3] : List Nat).sum ≤ (stripOdd S).sum := by
        apply sum_le_of_nodup_subset (by simp [hne])
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact hx_odd_in
        · exact hdiv_in
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hle1 hle2
      omega
    · left
      have hsub1 : ∀ w ∈ stripOdd S, w ∈ [xSeqExt s] := by
        intro w hw
        rcases hx_sub w hw with rfl | rfl
        · simp
        · exact False.elim (hdiv_in hw)
      have hle1 := sum_le_of_nodup_subset hnd_odd hsub1
      simpa using hle1
  · left
    have hlt := sum_distinct_pow3_lt (xExpExt s) (stripOdd S) (stripOdd_nodup hnd) (fun w hw => by
      obtain ⟨k, hkle, rfl⟩ := hpow3 w hw
      have hne : k ≠ xExpExt s := fun h =>
        hx_in (by unfold xSeqExt; rw [← h]; exact (mem_stripOdd.mp hw).1)
      exact ⟨k, by omega, rfl⟩)
    unfold xSeqExt; omega

/-- Modular descent invariant for `nSeqExt`: if `m` is odd and divides all stripped odd sums
    and `xSeqExt r` for `s < r ≤ t`, then `(iterHalf (t - s) S).sum % m = nSeqExt s % m`. -/
theorem ext_descent_mod_invariant {t m : Nat} (hm : m % 2 = 1) (S : List Nat)
    (hsum : S.sum = nSeqExt t) :
    ∀ s ≤ t,
      (∀ r, s < r → r ≤ t → m ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ m ∣ xSeqExt r) →
      (iterHalf (t - s) S).sum % m = nSeqExt s % m := by
  have haux : ∀ d ≤ t,
      (∀ r, t - d < r → r ≤ t → m ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ m ∣ xSeqExt r) →
      (iterHalf d S).sum % m = nSeqExt (t - d) % m := by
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
      have hn_step : nSeqExt r = 2 * nSeqExt (t - (d + 1)) + xSeqExt r := by
        have : r = (t - (d + 1)) + 1 := by omega
        conv => lhs; rw [this, nSeqExt]
        rw [← this]
      have hmod_r : (2 * (iterHalf (d + 1) S).sum) % m = (2 * nSeqExt (t - (d + 1))) % m := by
        have h1 : ((stripOdd (iterHalf d S)).sum + 2 * (iterHalf (d + 1) S).sum) % m =
            (2 * nSeqExt (t - (d + 1)) + xSeqExt r) % m := by
          rw [← hstep, ← hn_step]; exact hprev
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hodd_dvd, Nat.zero_add, Nat.mod_mod] at h1
        rw [Nat.add_mod (2 * nSeqExt (t - (d + 1))), Nat.mod_eq_zero_of_dvd hx_dvd] at h1
        simp only [Nat.add_zero, Nat.mod_mod] at h1
        exact h1
      exact mod_eq_of_mul_two_mod_eq hm hmod_r
  intro s hs hall
  have := haux (t - s) (by omega) (fun r h1 h2 => hall r (by omega) h2)
  rwa [show t - (t - s) = s by omega] at this

/-- **Theorem 1 (Strict Lower Bound, `extremal.tex`)**: For EVERY `t : Nat`, NO distinct
    `3`-smooth representation of `nSeqExt t` has pairwise ratio strictly less than `8192 / 2187`. -/
theorem extremal_no_smaller_ratio (t : Nat) {S : List Nat}
    (hrep : IsDistinct3SmoothRep (nSeqExt t) S)
    (hratio : ∀ u ∈ S, ∀ v ∈ S, 2187 * v < 8192 * u) : False := by
  obtain ⟨hnd, hsm, hsum⟩ := hrep
  have hne : S ≠ [] := by
    intro h; subst h; have := nSeqExt_pos t; simp at hsum; omega
  obtain ⟨minS, hminS_in, hminS_le⟩ := exists_min_mem hne
  have hminS_bound : minS ≤ 2 ^ t * AExt := by
    apply Classical.byContradiction
    intro hgt
    have hge : AllGe (2 ^ t * AExt + 1) S := fun w hw => by have := hminS_le w hw; omega
    have hmax := extremal_maxLeastTerm_le t
    have hspec := (maxLeastTerm_spec (p := 3) (q := 2) (n := nSeqExt t) (by omega) (nSeqExt_pos t)).2.2.2
    exact hspec ⟨S, (isDistinct3SmoothRep_iff _ _).mp ⟨hnd, hsm, hsum⟩,
      fun w hw => Nat.le_trans (by omega) (hge w hw)⟩
  have hS_upper : ∀ w ∈ S, 2187 * w < 8192 * (2 ^ t * AExt) := fun w hw =>
    Nat.lt_of_lt_of_le (hratio minS hminS_in w hw) (Nat.mul_le_mul_left 8192 hminS_bound)
  have hS0_hi : ∀ w ∈ iterHalf t S, w ≤ highMaxExt := by
    intro w hw
    have h1 := hS_upper (2 ^ t * w) ((mem_iterHalf t S w).mp hw)
    have hre1 : 2187 * (2 ^ t * w) = 2 ^ t * (2187 * w) := by rw [Nat.mul_left_comm]
    have hre2 : 8192 * (2 ^ t * AExt) = 2 ^ t * (8192 * AExt) := by rw [Nat.mul_left_comm]
    rw [hre1, hre2] at h1
    have h2 : 2187 * w < 8192 * AExt := Nat.lt_of_mul_lt_mul_left h1
    dsimp only [AExt, highMaxExt] at h2 ⊢
    omega
  have hratio_k : ∀ k, ∀ u ∈ iterHalf k S, ∀ v ∈ iterHalf k S, 2187 * v < 8192 * u := by
    intro k u hu v hv
    have h1 := hratio (2 ^ k * u) ((mem_iterHalf k S u).mp hu) (2 ^ k * v) ((mem_iterHalf k S v).mp hv)
    have hre1 : 2187 * (2 ^ k * v) = 2 ^ k * (2187 * v) := by rw [Nat.mul_left_comm]
    have hre2 : 8192 * (2 ^ k * u) = 2 ^ k * (8192 * u) := by rw [Nat.mul_left_comm]
    rw [hre1, hre2] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  by_cases hcase2 : ∃ w ∈ S, 2 ^ t * bExt < w
  · -- **Case 2**: `∃ w ∈ S, 2^t * bExt < w`, so every `u ∈ S` satisfies `2^t * aExt < u`!
    obtain ⟨w₀, hw₀_in, hw₀_gt⟩ := hcase2
    have hS_lo : ∀ u ∈ S, 2 ^ t * aExt < u := by
      intro u hu
      have h1 := hratio u hu w₀ hw₀_in
      have h2 : 2187 * (2 ^ t * bExt) < 2187 * w₀ := Nat.mul_lt_mul_of_pos_left hw₀_gt (by omega)
      have h3 : 2187 * (2 ^ t * bExt) < 8192 * u := Nat.lt_trans h2 h1
      have hba : 2187 * bExt = 8192 * aExt := by decide
      have hre : 2187 * (2 ^ t * bExt) = 8192 * (2 ^ t * aExt) := by
        rw [Nat.mul_left_comm, hba, Nat.mul_left_comm]
      rw [hre] at h3
      exact Nat.lt_of_mul_lt_mul_left h3
    have hSr_lo : ∀ r ≤ t, ∀ u ∈ iterHalf (t - r) S, 2 ^ r * aExt < u := by
      intro r hr u hu
      have h1 := hS_lo (2 ^ (t - r) * u) ((mem_iterHalf (t - r) S u).mp hu)
      have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hmod_0 : (iterHalf t S).sum % PExt = n0Ext % PExt := by
      have h := ext_descent_mod_invariant (t := t) (m := PExt) (by decide) S hsum 0 (Nat.zero_le t)
      have hall : ∀ r, 0 < r → r ≤ t → PExt ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ PExt ∣ xSeqExt r := by
        intro r hr1 hr2
        refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, PExt_dvd_xSeqExt r⟩
        obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
        obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
        have hlo := hSr_lo r hr2 (3 ^ k) hwS
        have h2r : 2 ≤ 2 ^ r := by
          have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
          simpa using this
        have hge40 : 40 ≤ k := by
          apply Classical.byContradiction
          intro hlt
          have h3k : 3 ^ k ≤ 3 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
          have h39 : 3 ^ 39 = 4052555153018976267 := by decide
          have h2a : 2 * aExt ≤ 2 ^ r * aExt := Nat.mul_le_mul_right aExt h2r
          dsimp only [aExt] at h2a hlo
          omega
        refine ⟨3 ^ (k - 40), ?_⟩
        have hP : PExt = 3 ^ 40 := by decide
        rw [hP, ← Nat.pow_add]; congr 1; omega
      simpa [nSeqExt] using h hall
    exact ext_upper_ratio_sound (iterHalf_nodup t hnd) (iterHalf_smooth t hsm)
      (fun u hu => by simpa using hSr_lo 0 (Nat.zero_le t) u hu) hS0_hi (hratio_k t) hmod_0
  · -- **Case 1**: `∀ w ∈ S, w ≤ 2^t * bExt`!
    have hS_hi : ∀ w ∈ S, w ≤ 2 ^ t * bExt := fun w hw => by
      apply Classical.byContradiction
      intro hgt
      exact hcase2 ⟨w, hw, by omega⟩
    have hSr_hi : ∀ r ≤ t, ∀ w ∈ iterHalf (t - r) S, w ≤ 2 ^ r * bExt := by
      intro r hr w hw
      have h1 := hS_hi (2 ^ (t - r) * w) ((mem_iterHalf (t - r) S w).mp hw)
      have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
    have hge_all : ∀ d ≤ t, nSeqExt (t - d) ≤ (iterHalf d S).sum := by
      intro d; induction d with
      | zero => intro _; simp [iterHalf, hsum]
      | succ d ih =>
        intro hd
        let s := t - d
        have hprev : nSeqExt s ≤ (iterHalf d S).sum := ih (by omega)
        have hs1 : 1 ≤ s := by omega
        have hs_le : s ≤ t := by omega
        have hsub_s : t - s = d := by omega
        have hstep := sum_eq_stripOdd_add_two_evenHalf (iterHalf d S)
        have hiter : evenHalf (iterHalf d S) = iterHalf (d + 1) S := rfl
        rw [hiter] at hstep
        have hn_step : nSeqExt s = 2 * nSeqExt (t - (d + 1)) + xSeqExt s := by
          have : s = (t - (d + 1)) + 1 := by omega
          conv => lhs; rw [this, nSeqExt]
          rw [← this]
        have hdich := ext_stripOdd_dichotomy (s := s) (iterHalf_nodup d hnd) (iterHalf_smooth d hsm)
          (fun w hw => hSr_hi s hs_le w (by rwa [hsub_s])) (hratio_k d)
        rcases hdich with hle_x | ⟨heq_x, hx_in⟩
        · omega
        · have hxs_in_S : 2 ^ d * xSeqExt s ∈ S := (mem_iterHalf d S (xSeqExt s)).mp hx_in
          have hmod_xs : (iterHalf d S).sum % xSeqExt s = nSeqExt s % xSeqExt s := by
            have h := ext_descent_mod_invariant (t := t) (m := xSeqExt s) (xSeqExt_odd s) S hsum s hs_le
            have hall : ∀ r, s < r → r ≤ t → xSeqExt s ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ xSeqExt s ∣ xSeqExt r := by
              intro r hr1 hr2
              refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, xSeqExt_dvd_xSeqExt (by omega)⟩
              obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
              obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
              have hw_in_S : 2 ^ (t - r) * 3 ^ k ∈ S := (mem_iterHalf (t - r) S (3 ^ k)).mp hwS
              have hrat := hratio (2 ^ (t - r) * 3 ^ k) hw_in_S (2 ^ d * xSeqExt s) hxs_in_S
              have hpow_d : 2 ^ d = 2 ^ (t - r) * 2 ^ (r - s) := by
                rw [← Nat.pow_add]; congr 1; omega
              rw [hpow_d, Nat.mul_assoc] at hrat
              have hre1 : 2187 * (2 ^ (t - r) * (2 ^ (r - s) * xSeqExt s)) =
                  2 ^ (t - r) * (2187 * (2 ^ (r - s) * xSeqExt s)) := by rw [Nat.mul_left_comm]
              have hre2 : 8192 * (2 ^ (t - r) * 3 ^ k) = 2 ^ (t - r) * (8192 * 3 ^ k) := by
                rw [Nat.mul_left_comm]
              rw [hre1, hre2] at hrat
              have hrat' := Nat.lt_of_mul_lt_mul_left hrat
              have h2rs : 2 ≤ 2 ^ (r - s) := by
                have : 2 ^ 1 ≤ 2 ^ (r - s) := Nat.pow_le_pow_right (by omega) (by omega)
                simpa using this
              have hk_ge : xExpExt s ≤ k := by
                apply Classical.byContradiction
                intro hlt
                have h3 : 3 ^ (k + 1) ≤ xSeqExt s := Nat.pow_le_pow_right (by omega) (by omega)
                rw [Nat.pow_succ, Nat.mul_comm] at h3
                have hmul1 : 2 * xSeqExt s ≤ 2 ^ (r - s) * xSeqExt s := Nat.mul_le_mul_right _ h2rs
                have hmul2 : 2187 * (2 * xSeqExt s) ≤ 2187 * (2 ^ (r - s) * xSeqExt s) :=
                  Nat.mul_le_mul_left _ hmul1
                omega
              refine ⟨3 ^ (k - xExpExt s), ?_⟩
              unfold xSeqExt; rw [← Nat.pow_add]; congr 1; omega
            simpa [hsub_s] using h hall
          have hdvd_D : xSeqExt s ∣ (iterHalf d S).sum - nSeqExt s :=
            dvd_sub_of_mod_eq hprev hmod_xs
          have hdiv3_odd : (xSeqExt s / 3) % 2 = 1 := by
            unfold xSeqExt
            have hge := xExpExt_ge_40 s
            have heq : xExpExt s = (xExpExt s - 1) + 1 := by omega
            conv => lhs; rw [heq, Nat.pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 3)]
            exact pow3_odd (xExpExt s - 1)
          have hD_pos : 0 < (iterHalf d S).sum - nSeqExt s := by omega
          have hD_ge : xSeqExt s ≤ (iterHalf d S).sum - nSeqExt s := Nat.le_of_dvd hD_pos hdvd_D
          omega
    have hS0_ge : n0Ext ≤ (iterHalf t S).sum := by
      have := hge_all t (Nat.le_refl t)
      simpa [nSeqExt] using this
    by_cases hsub1b : ∃ w ∈ S, 2 ^ t * AExt < w
    · -- **Subcase 1b**: `∃ w ∈ S, 2^t * AExt < w`, so every `u ∈ S` satisfies `2^t * aExt < 3 * u`!
      obtain ⟨w₀, hw₀_in, hw₀_gt⟩ := hsub1b
      have hS_lo3 : ∀ u ∈ S, 2 ^ t * aExt < 3 * u := by
        intro u hu
        have h1 := hratio u hu w₀ hw₀_in
        have h2 : 2187 * (2 ^ t * AExt) < 2187 * w₀ := Nat.mul_lt_mul_of_pos_left hw₀_gt (by omega)
        have h3 : 2187 * (2 ^ t * AExt) < 8192 * u := Nat.lt_trans h2 h1
        have h3' : 3 * (2187 * (2 ^ t * AExt)) < 3 * (8192 * u) := Nat.mul_lt_mul_of_pos_left h3 (by omega)
        have hba : 3 * (2187 * AExt) = 8192 * aExt := by decide
        have hre1 : 3 * (2187 * (2 ^ t * AExt)) = 8192 * (2 ^ t * aExt) := by
          calc 3 * (2187 * (2 ^ t * AExt))
              = 2 ^ t * (3 * (2187 * AExt)) := by
                rw [Nat.mul_left_comm 2187, Nat.mul_left_comm 3]
            _ = 2 ^ t * (8192 * aExt) := by rw [hba]
            _ = 8192 * (2 ^ t * aExt) := Nat.mul_left_comm ..
        have hre2 : 3 * (8192 * u) = 8192 * (3 * u) := Nat.mul_left_comm ..
        rw [hre1, hre2] at h3'
        exact Nat.lt_of_mul_lt_mul_left h3'
      have hSr_lo3 : ∀ r ≤ t, ∀ u ∈ iterHalf (t - r) S, 2 ^ r * aExt < 3 * u := by
        intro r hr u hu
        have h1 := hS_lo3 (2 ^ (t - r) * u) ((mem_iterHalf (t - r) S u).mp hu)
        have hpow : 2 ^ t = 2 ^ (t - r) * 2 ^ r := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.mul_left_comm 3] at h1
        exact Nat.lt_of_mul_lt_mul_left h1
      have hmod_0 : (iterHalf t S).sum % PExt = n0Ext % PExt := by
        have h := ext_descent_mod_invariant (t := t) (m := PExt) (by decide) S hsum 0 (Nat.zero_le t)
        have hall : ∀ r, 0 < r → r ≤ t → PExt ∣ (stripOdd (iterHalf (t - r) S)).sum ∧ PExt ∣ xSeqExt r := by
          intro r hr1 hr2
          refine ⟨dvd_sum_of_dvd_all fun w hw => ?_, PExt_dvd_xSeqExt r⟩
          obtain ⟨hwS, hwodd⟩ := mem_stripOdd.mp hw
          obtain ⟨k, rfl⟩ := odd_3smooth_is_pow3 (iterHalf_smooth (t - r) hsm w hwS) hwodd
          have hlo := hSr_lo3 r hr2 (3 ^ k) hwS
          have h2r : 2 ≤ 2 ^ r := by
            have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
            simpa using this
          have hge40 : 40 ≤ k := by
            apply Classical.byContradiction
            intro hlt
            have h3k : 3 ^ k ≤ 3 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
            have h39 : 3 ^ 39 = 4052555153018976267 := by decide
            have h2a : 2 * aExt ≤ 2 ^ r * aExt := Nat.mul_le_mul_right aExt h2r
            dsimp only [aExt] at h2a hlo
            omega
          refine ⟨3 ^ (k - 40), ?_⟩
          have hP : PExt = 3 ^ 40 := by decide
          rw [hP, ← Nat.pow_add]; congr 1; omega
        simpa [nSeqExt] using h hall
      have hS0_lo : ∀ u ∈ iterHalf t S, aExt / 3 < u := by
        intro u hu
        have h1 : aExt < 3 * u := by simpa using hSr_lo3 0 (Nat.zero_le t) u hu
        omega
      have hS0_bExt : ∀ w ∈ iterHalf t S, w ≤ bExt := fun w hw => by
        simpa using hSr_hi 0 (Nat.zero_le t) w (by simpa using hw)
      exact ext_lower_ratio_sound (iterHalf_nodup t hnd) (iterHalf_smooth t hsm)
        hS0_lo hS0_bExt (hratio_k t) ⟨hS0_ge, hmod_0⟩
    · -- **Subcase 1a**: `∀ w ∈ S, w ≤ 2^t * AExt`, contradicting `ext_total_smooth_le_A_lt_n0`!
      have hS0_leA : ∀ w ∈ iterHalf t S, w ≤ AExt := by
        intro w hw
        have h1 : 2 ^ t * w ≤ 2 ^ t * AExt := by
          apply Classical.byContradiction
          intro hgt
          exact hsub1b ⟨2 ^ t * w, (mem_iterHalf t S w).mp hw, by omega⟩
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
      have hlt := ext_total_smooth_le_A_lt_n0 (iterHalf_nodup t hnd) (iterHalf_smooth t hsm) hS0_leA
      omega

/-- **Theorem 1 (`thm:main` of `extremal.tex`, v1.3.0)**:
    For every `t : Nat`, the extremal integer `nSeqExt t` has:
    1. Cutoff upper bound `M_{3,2}(nSeqExt t) ≤ 2^t * AExt`,
    2. An explicit distinct `3`-smooth representation with least term `2^t * aExt` and
       largest term `2^t * bExt` (ratio exactly `8192 / 2187`), and
    3. No distinct `3`-smooth representation with pairwise ratio strictly less than `8192 / 2187`. -/
theorem thm_extremal_exact_ratio (t : Nat) :
    maxLeastTerm 3 2 (nSeqExt t) (by omega) (nSeqExt_pos t) ≤ 2 ^ t * AExt ∧
    (∃ S : List Nat,
      IsDistinct3SmoothRep (nSeqExt t) S ∧
      2 ^ t * aExt ∈ S ∧ 2 ^ t * bExt ∈ S ∧
      AllGe (2 ^ t * aExt) S ∧ AllLe (2 ^ t * bExt) S) ∧
    (∀ S : List Nat, IsDistinct3SmoothRep (nSeqExt t) S →
      ∃ u ∈ S, ∃ v ∈ S, 8192 * u ≤ 2187 * v) := by
  refine ⟨extremal_maxLeastTerm_le t, ⟨upperRepExt t, extremal_upper_rep t⟩, ?_⟩
  intro S hrep
  apply Classical.byContradiction
  intro hnot
  have hratio : ∀ u ∈ S, ∀ v ∈ S, 2187 * v < 8192 * u := by
    intro u hu v hv
    apply Classical.byContradiction
    intro hge
    exact hnot ⟨u, hu, v, hv, by omega⟩
  exact extremal_no_smaller_ratio t hrep hratio

/-! ### Exact Threshold Ordering & Knot Disjointness (`stronger-density-obstruction.tex`, v1.5.0) -/

/-- Exact rational ordering of the density-transition thresholds:
    `59049 / 16384 < 8192 / 2187 < 3^46 / 2^71 < 2^21 / 3^12 < 4`. -/
theorem thm_threshold_ordering :
    59049 * 2187 < 8192 * 16384 ∧
    8192 * 2 ^ 71 < 3 ^ 46 * 2187 ∧
    3 ^ 46 * 3 ^ 12 < 2 ^ 21 * 2 ^ 71 ∧
    2 ^ 21 < 4 * 3 ^ 12 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem pow2_mul_pow3_mod5_ne_zero (i j : Nat) : (2 ^ i * 3 ^ j) % 5 ≠ 0 := by
  have h2 : ∀ k : Nat, 2 ^ k % 5 ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have := Nat.mod_lt (2 ^ k) (by omega : 0 < 5)
      omega
  have h3 : ∀ k : Nat, 3 ^ k % 5 ≠ 0 := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      have := Nat.mod_lt (3 ^ k) (by omega : 0 < 5)
      omega
  rw [Nat.mul_mod]
  have h2lt := Nat.mod_lt (2 ^ i) (by omega : 0 < 5)
  have h3lt := Nat.mod_lt (3 ^ j) (by omega : 0 < 5)
  have h2ne := h2 i
  have h3ne := h3 j
  have hfin : ∀ a b : Nat, 0 < a → a < 5 → 0 < b → b < 5 → (a * b) % 5 ≠ 0 := by
    intro a b ha1 ha2 hb1 hb2
    rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl | rfl <;>
    decide
  exact hfin _ _ (by omega) h2lt (by omega) h3lt

/-- **Knot Disjointness at `C = 18 / 5` (`thm:jump`, `stronger-density-obstruction.tex` v1.5.0)**:
    Since `C * (C - 2) = 144 / 25` has factor `5` in its denominator while `5 ∤ 144`,
    no two `3`-smooth integers `w₁, w₂` satisfy `w₁ / C = (C - 2) * w₂` (i.e., `25 * w₁ = 144 * w₂`). -/
theorem thm_knot_disjointness_18_5 {w₁ w₂ : Nat} (_h₁ : Is3Smooth w₁) (h₂ : Is3Smooth w₂) :
    25 * w₁ ≠ 144 * w₂ := by
  intro heq
  obtain ⟨i₂, j₂, rfl⟩ := h₂
  have hmod : (25 * w₁) % 5 = (144 * (2 ^ i₂ * 3 ^ j₂)) % 5 := congrArg (· % 5) heq
  have hlhs : (25 * w₁) % 5 = 0 := by
    rw [show 25 * w₁ = 5 * (5 * w₁) by omega, Nat.mul_mod_right]
  rw [hlhs, Nat.mul_mod] at hmod
  have hne := pow2_mul_pow3_mod5_ne_zero i₂ j₂
  have hlt := Nat.mod_lt (2 ^ i₂ * 3 ^ j₂) (by omega : 0 < 5)
  omega

end Erdos845
