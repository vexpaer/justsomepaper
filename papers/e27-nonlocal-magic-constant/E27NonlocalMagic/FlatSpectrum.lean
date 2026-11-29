import E27NonlocalMagic.PauliFunctional
import E27NonlocalMagic.ComputationalBasis
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Concrete Proof of Theorem 2: Universal Bound for All Flat Schmidt Spectra

This module proves **Theorem 2 (`flat_spectrum_universal_bound`)** concretely on
`F_star n (flatSpec n r)` and `F_CB n (flatSpec n r)` for EVERY `n ≥ 1` and EVERY
rank `1 ≤ r ≤ 2 ^ n`, using ONLY:
- Our unconditional `F_star_eighth_root_subadd`, `F_star_perm_eq`, `F_CB_zeroPad_eq`,
  `F_CB_tensor_ones`, `F_CB_mono`, `F_CB_flat_9_eq`, `F_CB_flat_small_values`;
- Sierant's prior Theorem 1 (`DyadicStaircaseOptimality`) and entrywise monotonicity (`FStarMono`).
-/

namespace E27NonlocalMagic

open Finset Real

/-- Predicate: `ν : Fin (2 ^ n) → ℝ` is a nonnegative dyadic staircase (constant on each
dyadic shell `D_j = [2^(j-1), 2^j)` and nonincreasing). -/
def IsDyadicStaircase (n : ℕ) (ν : Fin (2 ^ n) → ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ x y : Fin (2 ^ n),
    2 ^ (j - 1) ≤ x.1 → x.1 < 2 ^ j → 2 ^ (j - 1) ≤ y.1 → y.1 < 2 ^ j → ν x = ν y) ∧
  (∀ x y : Fin (2 ^ n), x.1 ≤ y.1 → ν y ≤ ν x)

/-- Sierant (arXiv:2609.13106v2, Theorem 1): computational-basis optimality on all
nonnegative dyadic staircases. -/
def SierantStaircaseOptimality : Prop :=
  ∀ (n : ℕ) (ν : Fin (2 ^ n) → ℝ), IsDyadicStaircase n ν → F_star n ν = F_CB n ν

/-- Sierant (arXiv:2609.13106v2, Lemma 1): entrywise monotonicity of `F_star` on
nonnegative spectra. -/
def SierantMonotonicity : Prop :=
  ∀ (n : ℕ) (μ ν : Fin (2 ^ n) → ℝ),
    (∀ x, 0 ≤ μ x) → (∀ x, μ x ≤ ν x) → F_star n μ ≤ F_star n ν

/-- `flatSpec n (2 ^ k)` is a nonnegative dyadic staircase for any `k ≤ n`. -/
lemma isDyadicStaircase_flatSpec_pow2 (n k : ℕ) :
    IsDyadicStaircase n (flatSpec n (2 ^ k)) := by
  refine ⟨fun x => by unfold flatSpec; split_ifs <;> norm_num, ?_, ?_⟩
  · intro j hj1 _ x y hx1 hx2 hy1 hy2
    unfold flatSpec
    by_cases hjk : j ≤ k
    · have hpow : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
      rw [if_pos (lt_of_lt_of_le hx2 hpow), if_pos (lt_of_lt_of_le hy2 hpow)]
    · have hpow : 2 ^ k ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [if_neg (by omega), if_neg (by omega)]
  · intro x y hxy
    unfold flatSpec
    split_ifs <;> linarith

/-- Exact value `F_CB n (flatSpec n (2 ^ k)) = ((2 ^ k : ℕ) : ℝ) ^ 4` for all `k ≤ n`. -/
lemma flatSpec_nonneg (n r : ℕ) : ∀ x, 0 ≤ flatSpec n r x := fun x => by
  unfold flatSpec; split_ifs <;> norm_num

lemma flatSpec_mono {n a b : ℕ} (hab : a ≤ b) : ∀ x, flatSpec n a x ≤ flatSpec n b x := fun x => by
  unfold flatSpec; split_ifs <;> linarith

theorem F_CB_flatSpec_pow2 (n k : ℕ) (hkn : k ≤ n) :
    F_CB n (flatSpec n (2 ^ k)) = ((2 ^ k : ℕ) : ℝ) ^ 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hzp : flatSpec (k + d) (2 ^ k) = zeroPad k d (fun _ => (1 : ℝ)) := by
    ext x
    unfold flatSpec zeroPad
    split_ifs <;> rfl
  rw [hzp, F_CB_zeroPad_eq]
  -- Now evaluate F_CB k (fun _ => 1) = (2^k)^4 directly
  unfold F_CB S_cb
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Zero-padding a flat spectrum preserves `F_CB`: for `r ≤ 2 ^ m` and `m ≤ n`,
`F_CB n (flatSpec n r) = F_CB m (flatSpec m r)`. -/
lemma F_CB_flatSpec_eq_of_le {m n r : ℕ} (hmn : m ≤ n) (hrm : r ≤ 2 ^ m) :
    F_CB n (flatSpec n r) = F_CB m (flatSpec m r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hzp : flatSpec (m + d) r = zeroPad m d (flatSpec m r) := by
    ext x
    unfold flatSpec zeroPad
    by_cases hx : x.1 < 2 ^ m
    · rw [dif_pos hx]
    · rw [dif_neg hx, if_neg (by omega)]
  rw [hzp, F_CB_zeroPad_eq]

/-- **Exact Rational Certificate 1 (Theorem 2, Flat Spectra)**:
`(1 + 2^(-3/2))^8 < (11/8)^8 < 65536 / 4209`. -/
theorem flat_rational_cert :
    (1 + ((2 : ℝ) ^ (-((3 : ℝ) / 2)))) ^ 8 < (65536 : ℝ) / 4209 := by
  have h1 : (2 : ℝ) ^ (-((3 : ℝ) / 2)) < 3 / 8 := by
    have hpos : 0 ≤ (2 : ℝ) ^ (-((3 : ℝ) / 2)) := by positivity
    have hsq : ((2 : ℝ) ^ (-((3 : ℝ) / 2))) ^ 2 < (3 / 8 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith
  have h2 : (1 + (2 : ℝ) ^ (-((3 : ℝ) / 2))) ^ 8 < (11 / 8 : ℝ) ^ 8 := by
    have hpos : 0 ≤ 1 + (2 : ℝ) ^ (-((3 : ℝ) / 2)) := by positivity
    exact pow_lt_pow_left₀ (by linarith) hpos (by norm_num)
  have h3 : (11 / 8 : ℝ) ^ 8 < (65536 : ℝ) / 4209 := by norm_num
  linarith

/-- **Theorem 2 (Concrete Universal Bound for All Flat Schmidt Spectra)**:
For EVERY `n ≥ 1` and EVERY rank `1 ≤ r ≤ 2 ^ n`,
  `F_star n (flatSpec n r) ≤ (65536 / 4209) * F_CB n (flatSpec n r)`. -/
theorem flat_spectrum_universal_bound
    (hStair : SierantStaircaseOptimality)
    (hMono : SierantMonotonicity)
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ 2 ^ n) :
    F_star n (flatSpec n r) ≤ (65536 / 4209 : ℝ) * F_CB n (flatSpec n r) := by
  by_cases hpow : r = 2 ^ n
  · -- Full rank `r = 2^n`: already a dyadic staircase
    subst hpow
    rw [hStair n (flatSpec n (2 ^ n)) (isDyadicStaircase_flatSpec_pow2 n n)]
    have hnn := F_CB_nonneg n (flatSpec n (2 ^ n))
    linarith
  · -- Strict `1 ≤ r < 2^n`: let `m = Nat.log 2 r`, so `2^m ≤ r < 2^(m+1)` and `m + 1 ≤ n`
    have hrlt : r < 2 ^ n := lt_of_le_of_ne hrn hpow
    set m := Nat.log 2 r
    have hm_le : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hm_lt : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    have hmn : m + 1 ≤ n := by
      by_contra hgt
      push Not at hgt
      have : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    by_cases hpowm : r = 2 ^ m
    · -- Power of two `r = 2^m`: already a dyadic staircase
      rw [hpowm, hStair n (flatSpec n (2 ^ m)) (isDyadicStaircase_flatSpec_pow2 n m)]
      have hnn := F_CB_nonneg n (flatSpec n (2 ^ m))
      linarith
    · -- Non-power-of-two: `2^m < r < 2^(m+1)`
      by_cases hm3 : m < 3
      · -- Small ranks `r ∈ {3, 5, 6, 7}`: bounded directly by upper staircase `2^(m+1)` and exact `F_CB`
        have hFstar_le : F_star n (flatSpec n r) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) ^ 4 := by
          calc F_star n (flatSpec n r)
              ≤ F_star n (flatSpec n (2 ^ (m + 1))) :=
                hMono n _ _ (flatSpec_nonneg n r) (flatSpec_mono (le_of_lt hm_lt))
            _ = F_CB n (flatSpec n (2 ^ (m + 1))) :=
                hStair n _ (isDyadicStaircase_flatSpec_pow2 n (m + 1))
            _ = ((2 ^ (m + 1) : ℕ) : ℝ) ^ 4 := F_CB_flatSpec_pow2 n (m + 1) hmn
        obtain ⟨hsm3, hsm5, hsm6, hsm7, _⟩ := F_CB_flat_small_values
        have hr_cases : r = 3 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
          have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
          rcases this with h0 | h1 | h2
          · rw [h0] at hm_le hm_lt hpowm; norm_num at hm_le hm_lt hpowm; omega
          · rw [h1] at hm_le hm_lt hpowm; norm_num at hm_le hm_lt hpowm; omega
          · rw [h2] at hm_le hm_lt hpowm; norm_num at hm_le hm_lt hpowm; omega
        rcases hr_cases with rfl | rfl | rfl | rfl
        · have hm1 : m = 1 := by decide
          rw [hm1] at hFstar_le hmn
          have hcb : F_CB n (flatSpec n 3) = 45 := by
            rw [F_CB_flatSpec_eq_of_le (m := 2) hmn (by norm_num)]
            have h32 : F_CB 3 (flatSpec 3 3) = F_CB 2 (flatSpec 2 3) :=
              F_CB_flatSpec_eq_of_le (by norm_num) (by norm_num)
            linarith
          rw [hcb]; norm_num at hFstar_le ⊢; linarith
        · have hm2 : m = 2 := by decide
          rw [hm2] at hFstar_le hmn
          have hcb : F_CB n (flatSpec n 5) = 313 := by
            rw [F_CB_flatSpec_eq_of_le (m := 3) hmn (by norm_num)]; exact hsm5
          rw [hcb]; norm_num at hFstar_le ⊢; linarith
        · have hm2 : m = 2 := by decide
          rw [hm2] at hFstar_le hmn
          have hcb : F_CB n (flatSpec n 6) = 720 := by
            rw [F_CB_flatSpec_eq_of_le (m := 3) hmn (by norm_num)]; exact hsm6
          rw [hcb]; norm_num at hFstar_le ⊢; linarith
        · have hm2 : m = 2 := by decide
          rw [hm2] at hFstar_le hmn
          have hcb : F_CB n (flatSpec n 7) = 1477 := by
            rw [F_CB_flatSpec_eq_of_le (m := 3) hmn (by norm_num)]; exact hsm7
          rw [hcb]; norm_num at hFstar_le ⊢; linarith
      · -- General rank `m ≥ 3`: split at `9 * 2^(m - 3) = 2^m + 2^(m - 3)`
        push Not at hm3
        set t := m - 3
        have hmt : m = t + 3 := by omega
        have h2m : 2 ^ m = 8 * 2 ^ t := by rw [hmt, pow_add]; ring
        have h2m1 : 2 ^ (m + 1) = 16 * 2 ^ t := by rw [hmt, show t + 3 + 1 = t + 4 by omega, pow_add]; ring
        by_cases hsplit : r < 9 * 2 ^ t
        · -- Case A: `2^m < r < 2^m + 2^t` => 8th-root subadditivity beats `(11/8)^8 < 65536/4209`!
          let δ : Fin (2 ^ n) → ℝ := fun x => if 2 ^ m ≤ x.1 ∧ x.1 < r then 1 else 0
          have hadd : flatSpec n r = fun x => flatSpec n (2 ^ m) x + δ x := by
            ext x
            unfold flatSpec δ
            by_cases h1 : x.1 < 2 ^ m
            · rw [if_pos (lt_of_lt_of_le h1 hm_le), if_pos h1, if_neg (by omega), add_zero]
            · by_cases h2 : x.1 < r
              · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩, zero_add]
              · rw [if_neg h2, if_neg h1, if_neg (by omega), add_zero]
          -- Explicit involution swapping `[0, 2^t)` and `[2^m, 2^m + 2^t)` inside `Fin (2^n)`
          have h2t_pos : 0 < 2 ^ t := by positivity
          have hbound_hi : 2 ^ m + 2 ^ t ≤ 2 ^ n := by
            have h1 : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hmn
            omega
          let swap : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
            { toFun := fun x =>
                if h1 : x.1 < 2 ^ t then ⟨x.1 + 2 ^ m, by omega⟩
                else if h2 : 2 ^ m ≤ x.1 ∧ x.1 < 2 ^ m + 2 ^ t then ⟨x.1 - 2 ^ m, by omega⟩
                else x
              invFun := fun x =>
                if h1 : x.1 < 2 ^ t then ⟨x.1 + 2 ^ m, by omega⟩
                else if h2 : 2 ^ m ≤ x.1 ∧ x.1 < 2 ^ m + 2 ^ t then ⟨x.1 - 2 ^ m, by omega⟩
                else x
              left_inv := fun x => by
                dsimp only
                by_cases h1 : x.1 < 2 ^ t
                · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
                  ext; dsimp only; omega
                · by_cases h2 : 2 ^ m ≤ x.1 ∧ x.1 < 2 ^ m + 2 ^ t
                  · rw [dif_neg h1, dif_pos h2]; dsimp only; rw [dif_pos (by omega)]
                    ext; dsimp only; omega
                  · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
              right_inv := fun x => by
                dsimp only
                by_cases h1 : x.1 < 2 ^ t
                · rw [dif_pos h1]; dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]
                  ext; dsimp only; omega
                · by_cases h2 : 2 ^ m ≤ x.1 ∧ x.1 < 2 ^ m + 2 ^ t
                  · rw [dif_neg h1, dif_pos h2]; dsimp only; rw [dif_pos (by omega)]
                    ext; dsimp only; omega
                  · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2] }
          have hδ_le : ∀ x : Fin (2 ^ n), (δ ∘ swap) x ≤ flatSpec n (2 ^ t) x := by
            intro x
            dsimp only [Function.comp_apply, δ, flatSpec, swap, Equiv.coe_fn_mk]
            by_cases h1 : x.1 < 2 ^ t
            · rw [dif_pos h1, if_pos h1]; split_ifs <;> norm_num
            · rw [if_neg h1, dif_neg h1]
              by_cases h2 : 2 ^ m ≤ x.1 ∧ x.1 < 2 ^ m + 2 ^ t
              · rw [dif_pos h2]; dsimp only; rw [if_neg (by omega)]
              · rw [dif_neg h2, if_neg (by omega)]
          have hFstar_δ : F_star n δ ≤ ((2 ^ t : ℕ) : ℝ) ^ 4 := by
            calc F_star n δ
                = F_star n (δ ∘ swap) := (F_star_perm_eq n δ swap).symm
              _ ≤ F_star n (flatSpec n (2 ^ t)) :=
                  hMono n _ _ (fun x => by dsimp [δ]; split_ifs <;> norm_num) hδ_le
              _ = F_CB n (flatSpec n (2 ^ t)) :=
                  hStair n _ (isDyadicStaircase_flatSpec_pow2 n t)
              _ = ((2 ^ t : ℕ) : ℝ) ^ 4 := F_CB_flatSpec_pow2 n t (by omega)
          have hFstar_2m : F_star n (flatSpec n (2 ^ m)) = ((2 ^ m : ℕ) : ℝ) ^ 4 := by
            rw [hStair n _ (isDyadicStaircase_flatSpec_pow2 n m), F_CB_flatSpec_pow2 n m (by omega)]
          have hFCB_ge : ((2 ^ m : ℕ) : ℝ) ^ 4 ≤ F_CB n (flatSpec n r) := by
            rw [← F_CB_flatSpec_pow2 n m (by omega)]
            exact F_CB_mono (flatSpec_nonneg n (2 ^ m)) (flatSpec_mono hm_le)
          -- Apply Theorem 1 (`F_star_eighth_root_subadd`)!
          have hsub := F_star_eighth_root_subadd n (flatSpec n (2 ^ m)) δ
          rw [← hadd, hFstar_2m] at hsub
          have h2m_rpow : (((2 ^ m : ℕ) : ℝ) ^ 4) ^ ((1 : ℝ) / 8) = ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m,
                ← Real.rpow_natCast ((2 : ℝ) ^ (m : ℝ)) 4, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          have h2t_rpow : (((2 ^ t : ℕ) : ℝ) ^ 4) ^ ((1 : ℝ) / 8) =
              ((2 : ℝ) ^ (-((3 : ℝ) / 2))) * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) t,
                ← Real.rpow_natCast ((2 : ℝ) ^ (t : ℝ)) 4, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1
            have htR : (m : ℝ) = (t : ℝ) + 3 := by exact_mod_cast hmt
            linarith
          have hδ_rpow : (F_star n δ) ^ ((1 : ℝ) / 8) ≤
              ((2 : ℝ) ^ (-((3 : ℝ) / 2))) * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
            rw [← h2t_rpow]
            exact Real.rpow_le_rpow (F_star_nonneg n δ) hFstar_δ (by norm_num)
          have hcomb : (F_star n (flatSpec n r)) ^ ((1 : ℝ) / 8) ≤
              (1 + (2 : ℝ) ^ (-((3 : ℝ) / 2))) * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
            rw [h2m_rpow] at hsub
            linarith
          have hpow8 := pow_le_pow_left₀ (Real.rpow_nonneg (F_star_nonneg n _) _) hcomb 8
          have hlhs : ((F_star n (flatSpec n r)) ^ ((1 : ℝ) / 8)) ^ (8 : ℕ) = F_star n (flatSpec n r) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (F_star_nonneg n _)]; norm_num
          have hrhs : ((1 + (2 : ℝ) ^ (-((3 : ℝ) / 2))) * ((2 : ℝ) ^ ((m : ℝ) / 2))) ^ (8 : ℕ) =
              (1 + (2 : ℝ) ^ (-((3 : ℝ) / 2))) ^ 8 * ((2 ^ m : ℕ) : ℝ) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 8,
                ← Real.rpow_mul (by norm_num)]
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
            congr 1; push_cast; ring
          rw [hlhs, hrhs] at hpow8
          have hcert := le_of_lt flat_rational_cert
          calc F_star n (flatSpec n r)
              ≤ (1 + (2 : ℝ) ^ (-((3 : ℝ) / 2))) ^ 8 * ((2 ^ m : ℕ) : ℝ) ^ 4 := hpow8
            _ ≤ (65536 / 4209 : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 4 :=
                mul_le_mul_of_nonneg_right hcert (by positivity)
            _ ≤ (65536 / 4209 : ℝ) * F_CB n (flatSpec n r) :=
                mul_le_mul_of_nonneg_left hFCB_ge (by positivity)
        · -- Case B: `9 * 2^t ≤ r < 16 * 2^t = 2^(m+1)` => inflate `flatSpec 4 9` by `t`!
          push Not at hsplit
          have hFstar_le : F_star n (flatSpec n r) ≤ ((2 ^ t : ℕ) : ℝ) ^ 4 * 65536 := by
            calc F_star n (flatSpec n r)
                ≤ F_star n (flatSpec n (2 ^ (m + 1))) :=
                  hMono n _ _ (flatSpec_nonneg n r) (flatSpec_mono (le_of_lt hm_lt))
              _ = F_CB n (flatSpec n (2 ^ (m + 1))) :=
                  hStair n _ (isDyadicStaircase_flatSpec_pow2 n (m + 1))
              _ = ((2 ^ (m + 1) : ℕ) : ℝ) ^ 4 := F_CB_flatSpec_pow2 n (m + 1) hmn
              _ = ((2 ^ t : ℕ) : ℝ) ^ 4 * 65536 := by
                  rw [h2m1, Nat.cast_mul, mul_pow]; norm_num; ring
          have hinf_eq : flatSpec (4 + t) (9 * 2 ^ t) = inflate 4 t (flatSpec 4 9) := by
            ext x
            dsimp only [flatSpec, inflate]
            have hpos : 0 < 2 ^ t := by positivity
            have hiff : x.1 < 9 * 2 ^ t ↔ x.1 / 2 ^ t < 9 :=
              (Nat.div_lt_iff_lt_mul hpos).symm
            simp only [hiff]
          have hFCB_ge : ((2 ^ t : ℕ) : ℝ) ^ 4 * 4209 ≤ F_CB n (flatSpec n r) := by
            have h4t_le : 4 + t ≤ n := by omega
            calc ((2 ^ t : ℕ) : ℝ) ^ 4 * 4209
                = ((2 ^ t : ℕ) : ℝ) ^ 4 * F_CB 4 (flatSpec 4 9) := by rw [F_CB_flat_9_eq]
              _ = F_CB (4 + t) (inflate 4 t (flatSpec 4 9)) := (F_CB_tensor_ones 4 t (flatSpec 4 9)).symm
              _ = F_CB (4 + t) (flatSpec (4 + t) (9 * 2 ^ t)) := by rw [hinf_eq]
              _ = F_CB n (flatSpec n (9 * 2 ^ t)) :=
                  (F_CB_flatSpec_eq_of_le h4t_le (by rw [pow_add]; norm_num)).symm
              _ ≤ F_CB n (flatSpec n r) :=
                  F_CB_mono (flatSpec_nonneg n (9 * 2 ^ t)) (flatSpec_mono hsplit)
          have h1 : (4209 : ℝ) * F_star n (flatSpec n r) ≤ 65536 * F_CB n (flatSpec n r) := by
            nlinarith
          linarith

/-- **Logarithmic Corollary for Flat Spectra (Theorem 2)**:
For EVERY `n ≥ 1` and EVERY `1 ≤ r ≤ 2 ^ n`,
  `log_2(F_star n (flatSpec n r) / F_CB n (flatSpec n r)) ≤ log_2(65536 / 4209) < 4`. -/
theorem flat_c1_strictly_lt_four
    (hStair : SierantStaircaseOptimality)
    (hMono : SierantMonotonicity)
    (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r ≤ 2 ^ n) :
    Real.logb 2 (F_star n (flatSpec n r) / F_CB n (flatSpec n r)) ≤ Real.logb 2 (65536 / 4209) ∧
    Real.logb 2 (65536 / 4209) < 4 := by
  have hcb_pos : 0 < F_CB n (flatSpec n r) := by
    have h1 : F_CB n (flatSpec n 1) ≤ F_CB n (flatSpec n r) :=
F_CB_mono (flatSpec_nonneg n 1) (flatSpec_mono hr1)
    have h0 : F_CB n (flatSpec n 1) = 1 := by
      have := F_CB_flatSpec_pow2 n 0 (Nat.zero_le n)
      simpa using this
    linarith
  have hstar_pos : 0 < F_star n (flatSpec n r) :=
    lt_of_lt_of_le hcb_pos (F_star_ge_F_CB n _)
  have hle := flat_spectrum_universal_bound hStair hMono n r hr1 hrn
  have hdiv : F_star n (flatSpec n r) / F_CB n (flatSpec n r) ≤ 65536 / 4209 :=
    (div_le_iff₀ hcb_pos).mpr hle
  constructor
  · exact Real.logb_le_logb_of_le (by norm_num) (div_pos hstar_pos hcb_pos) hdiv
  · have hlog16 : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← hlog16]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

end E27NonlocalMagic
