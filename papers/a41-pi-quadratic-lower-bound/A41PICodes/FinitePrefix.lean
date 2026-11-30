import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import A41PICodes.Basic
import A41PICodes.WeightsMoments

/-!
# Pure-Kernel Finite Prefix Verification (`8 ≤ N ≤ 2689`) (A41)

This module proves, purely inside the Lean 4 kernel (NO `native_decide`, NO `sorry`), that for
every integer `N = n + 1 ∈ [8, 2689]` and every `M ≥ 3` with `100 * N ≤ 158 * M²`, there exists
`M'` with `3 ≤ M' ≤ M` and `2 * M' - 2 < n` such that for all `t ≤ 2 * M' - 2`:
  `alphaWeight M' t < (2 / ((n : ℝ) + 1)) * ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n`.
-/

namespace A41PICodes

open Finset

/-! ### 1. Denominator-Free Integer Numerators for `wWeight` and `S₀..S₃` -/

def wNumZ (M t : ℕ) : ℤ :=
  (2 * (M : ℤ) - (t : ℤ) - 1) * (2 * (M : ℤ) - (t : ℤ)) *
    ((t : ℤ) ^ 2 + (4 * (M : ℤ) + 1) * (t : ℤ) + 2 * (M : ℤ) + 1)

def S0NumZ (M : ℕ) : ℤ := 16 * (M : ℤ) ^ 5 - (M : ℤ)
def S1NumZ (M : ℕ) : ℤ :=
  2 * (M : ℤ) * ((M : ℤ) ^ 2 - 1) * (4 * (M : ℤ) ^ 2 - 1) * (12 * (M : ℤ) ^ 2 + 1)
def S2NumZ (M : ℕ) : ℤ :=
  4 * (M : ℤ) * ((M : ℤ) ^ 2 - 1) * (4 * (M : ℤ) ^ 2 - 9) * (4 * (M : ℤ) ^ 2 - 1) * (20 * (M : ℤ) ^ 2 + 1)
def S3NumZ (M : ℕ) : ℤ :=
  4 * (M : ℤ) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 1) * (4 * (M : ℤ) ^ 2 - 9) * (4 * (M : ℤ) ^ 2 - 1) * (28 * (M : ℤ) ^ 2 + 1)

lemma wWeight_eq_wNumZ (M t : ℕ) : wWeight M t = (wNumZ M t : ℝ) / 6 := by
  unfold wWeight wNumZ; push_cast; ring

lemma S0_eq_S0NumZ (M : ℕ) : S0 M = (S0NumZ M : ℝ) / 15 := by
  unfold S0 S0NumZ; push_cast; ring

lemma S1_eq_S1NumZ (M : ℕ) : S1 M = (S1NumZ M : ℝ) / 105 := by
  unfold S1 S1NumZ; push_cast; ring

lemma S2_eq_S2NumZ (M : ℕ) : S2 M = (S2NumZ M : ℝ) / 945 := by
  unfold S2 S2NumZ; push_cast; ring

lemma S3_eq_S3NumZ (M : ℕ) : S3 M = (S3NumZ M : ℝ) / 693 := by
  unfold S3 S3NumZ; push_cast; ring

/-! ### 2. Denominator-Free Exact `₄F₃` Checker for the 12 Small Points -/

def racahDenAux (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => racahDenAux n k * (((k : ℤ) + 1) ^ 2 * ((n : ℤ) - k) * ((n : ℤ) + 2 + k))

def racahNumAux (l t : ℕ) : ℕ → ℤ
  | 0 => 1
  | r + 1 => racahNumAux l t r * (((l : ℤ) - r) * ((l : ℤ) + 1 + r) * ((t : ℤ) - r) * ((t : ℤ) + 1 + r))

def racahTailAux (n r : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 =>
    let s := r + m
    racahTailAux n r m * (((s : ℤ) + 1) ^ 2 * ((n : ℤ) - s) * ((n : ℤ) + 2 + s))

def racahPScaledAux (K l t n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
    let term := racahNumAux l t m * racahTailAux n m (K - m)
    racahPScaledAux K l t n m + (if m % 2 = 0 then term else -term)

def racahPScaled (K l t n : ℕ) : ℤ :=
  racahPScaledAux K l t n (min l t + 1)

def sumWRacahScaledAux (M K t n : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => sumWRacahScaledAux M K t n m + wNumZ M m * racahPScaled K m t n

def checkExact4F3T (M N : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let K := 2 * M - 2
    let n := N - 1
    let D := racahDenAux n K
    let s := sumWRacahScaledAux M K m n (K + 1)
    let lhs := (N : ℤ) * wNumZ M m * D
    let rhs := 2 * (2 * (m : ℤ) + 1) * s
    decide (lhs < rhs) && checkExact4F3T M N m

def checkExact4F3Point (M N : ℕ) : Bool :=
  decide (3 ≤ M) && decide (2 * M - 2 < N - 1) &&
  (decide (M = 3) || decide (158 * (M - 1) ^ 2 < 100 * N)) &&
  checkExact4F3T M N (2 * M - 1)

lemma racahDenAux_pos (n k : ℕ) (hk : k ≤ n) : (0 : ℝ) < (racahDenAux n k : ℝ) := by
  induction k with
  | zero => simp [racahDenAux]
  | succ m ih =>
    unfold racahDenAux
    push_cast
    have hih := ih (by omega)
    have hnm : (0 : ℝ) < (n : ℝ) - m := by
      have : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
      linarith
    positivity

lemma racahDenAux_add (n r m : ℕ) :
    racahDenAux n (r + m) = racahDenAux n r * racahTailAux n r m := by
  induction m with
  | zero => simp [racahTailAux]
  | succ k ih =>
    have hadd : r + (k + 1) = (r + k) + 1 := by omega
    rw [hadd, racahDenAux, racahTailAux, ih]
    push_cast
    ring

lemma racahNumAux_eq (l t n r : ℕ) (hr : r ≤ n) :
    (racahNumAux l t r : ℝ) = racahTerm l t n r * (racahDenAux n r : ℝ) := by
  induction r with
  | zero => simp [racahNumAux, racahTerm, racahDenAux]
  | succ k ih =>
    have hih := ih (by omega)
    have hdk : (racahDenAux n k : ℝ) ≠ 0 := ne_of_gt (racahDenAux_pos n k (by omega))
    have hnk : (n : ℝ) - k ≠ 0 := by
      have : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
      linarith
    have hnk2 : (n : ℝ) + 2 + k ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    unfold racahNumAux racahTerm racahDenAux
    push_cast
    rw [hih]
    field_simp

lemma racahTermScaled_eq (K l t n r : ℕ) (hrK : r ≤ K) (hKn : K ≤ n) :
    ((racahNumAux l t r * racahTailAux n r (K - r) : ℤ) : ℝ) =
      racahTerm l t n r * (racahDenAux n K : ℝ) := by
  have hKeq : r + (K - r) = K := by omega
  have hden := racahDenAux_add n r (K - r)
  rw [hKeq] at hden
  push_cast
  rw [racahNumAux_eq l t n r (by omega), hden]
  push_cast
  ring

lemma racahPScaledAux_eq (K l t n m : ℕ) (hmK : m ≤ K + 1) (hKn : K ≤ n) :
    (racahPScaledAux K l t n m : ℝ) =
      (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r * racahTerm l t n r) * (racahDenAux n K : ℝ) := by
  induction m with
  | zero => simp [racahPScaledAux]
  | succ k ih =>
    unfold racahPScaledAux
    rw [Finset.sum_range_succ, add_mul, Int.cast_add]
    have hih := ih (by omega)
    have hterm := racahTermScaled_eq K l t n k (by omega) hKn
    have hsign : ((if k % 2 = 0 then racahNumAux l t k * racahTailAux n k (K - k)
        else -(racahNumAux l t k * racahTailAux n k (K - k)) : ℤ) : ℝ) =
        (-1 : ℝ) ^ k * ((racahNumAux l t k * racahTailAux n k (K - k) : ℤ) : ℝ) := by
      rcases Nat.even_or_odd' k with ⟨q, hq | hq⟩
      · simp [hq, pow_mul]
      · simp [hq, pow_add, pow_mul]
    rw [hih, hsign, hterm]
    ring

lemma sumWRacahScaledAux_eq (M K t n m : ℕ) (hmK : m ≤ K + 1) (htK : t ≤ K) (hKn : K ≤ n) :
    (sumWRacahScaledAux M K t n m : ℝ) =
      6 * (∑ l ∈ Finset.range m, wWeight M l * racahP l t n) * (racahDenAux n K : ℝ) := by
  induction m with
  | zero => simp [sumWRacahScaledAux]
  | succ k ih =>
    unfold sumWRacahScaledAux
    rw [Finset.sum_range_succ, mul_add, add_mul]
    have hih := ih (by omega)
    have hmin : min k t + 1 ≤ K + 1 := by omega
    have hP := racahPScaledAux_eq K k t n (min k t + 1) hmin hKn
    have hw := wWeight_eq_wNumZ M k
    push_cast
    rw [hih]
    unfold racahPScaled racahP
    rw [hP, hw]
    ring

lemma checkExact4F3T_sound (M N m : ℕ) (hm : m ≤ 2 * M - 1) (hM : 3 ≤ M) (hN : 2 * M - 2 < N - 1)
    (hchk : checkExact4F3T M N m = true) :
    ∀ t < m,
      alphaWeight M t <
        (2 / ((N - 1 : ℕ) + 1 : ℝ)) *
          ∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t (N - 1) := by
  induction m with
  | zero => intro t ht; omega
  | succ k ih =>
    unfold checkExact4F3T at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hineq, hrest⟩
    intro t ht
    by_cases htk : t < k
    · exact ih (by omega) hrest t htk
    · have hteq : t = k := by omega
      subst hteq
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have : (N - 1) + 1 = N := by omega
        exact_mod_cast this
      rw [hNcast]
      have hDpos : (0 : ℝ) < (racahDenAux (N - 1) (2 * M - 2) : ℝ) :=
        racahDenAux_pos (N - 1) (2 * M - 2) (by omega)
      have hsum := sumWRacahScaledAux_eq M (2 * M - 2) t (N - 1) (2 * M - 1)
        (by omega) (by omega) (by omega)
      have hK1 : 2 * M - 2 + 1 = 2 * M - 1 := by omega
      have hineqR : ((N : ℤ) * wNumZ M t * racahDenAux (N - 1) (2 * M - 2) : ℝ) <
          (2 * (2 * (t : ℤ) + 1) * sumWRacahScaledAux M (2 * M - 2) t (N - 1) (2 * M - 2 + 1) : ℝ) := by
        exact_mod_cast hineq
      rw [hK1] at hineqR
      push_cast at hineqR
      rw [hsum] at hineqR
      have hw := wWeight_eq_wNumZ M t
      unfold alphaWeight
      rw [hw]
      have h2t1 : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
      rw [div_div, div_lt_iff₀ (by positivity)]
      have hmul : (wNumZ M t : ℝ) * ((N : ℝ) * (racahDenAux (N - 1) (2 * M - 2) : ℝ)) <
          (2 / (N : ℝ)) * (∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t (N - 1)) *
            (6 * (2 * (t : ℝ) + 1)) * ((N : ℝ) * (racahDenAux (N - 1) (2 * M - 2) : ℝ)) := by
        have h1 : (2 / (N : ℝ)) * (∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t (N - 1)) *
            (6 * (2 * (t : ℝ) + 1)) * ((N : ℝ) * (racahDenAux (N - 1) (2 * M - 2) : ℝ)) =
            2 * (2 * (t : ℝ) + 1) * (6 * (∑ l ∈ Finset.range (2 * M - 1), wWeight M l * racahP l t (N - 1)) *
              (racahDenAux (N - 1) (2 * M - 2) : ℝ)) := by field_simp
        rw [h1]; linarith
      exact lt_of_mul_lt_mul_right hmul (by positivity)

/-! ### 3. Denominator-Free Decoupled `R = 3` Interval Checker -/

def checkR3IntervalT (M A B : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let D2 : ℤ := 4 * ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 - 4)
    let D3overD1 : ℤ := 36 * ((A : ℤ) ^ 2 - 4) * ((A : ℤ) ^ 2 - 9)
    let D3 : ℤ := ((A : ℤ) ^ 2 - 1) * D3overD1
    let t2 : ℤ := (m : ℤ) * ((m : ℤ) + 1)
    let t4 : ℤ := ((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2)
    let t6 : ℤ := ((m : ℤ) - 2) * ((m : ℤ) - 1) * (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) * ((m : ℤ) + 3)
    let lhs : ℤ := 3465 * (B : ℤ) * wNumZ M m * D2 * D3
    let rhs : ℤ := 2 * (2 * (m : ℤ) + 1) * (
      1386 * S0NumZ M * D2 * D3
      - 198 * t2 * S1NumZ M * D2 * D3overD1
      + 22 * t4 * S2NumZ M * D3
      - 30 * t6 * S3NumZ M * D2)
    decide (lhs < rhs) && checkR3IntervalT M A B m

def checkR3Interval (M A B : ℕ) : Bool :=
  decide (3 ≤ M) && decide (10 ≤ A) && decide (A ≤ B) &&
  decide (2 * M - 2 < A - 1) && decide (M ^ 4 + 16 ≤ A ^ 2) &&
  (decide (M = 3) || decide (158 * (M - 1) ^ 2 < 100 * A)) &&
  checkR3IntervalT M A B (2 * M - 1)

lemma S1_nonneg_of_ge3 (M : ℕ) (hM : 3 ≤ M) : 0 ≤ S1 M := by
  unfold S1
  have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 1 := by nlinarith
  positivity

lemma S2_nonneg_of_ge3 (M : ℕ) (hM : 3 ≤ M) : 0 ≤ S2 M := by
  unfold S2
  have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 9 := by nlinarith
  have h3 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 1 := by nlinarith
  positivity

lemma S3_nonneg_of_ge3 (M : ℕ) (hM : 3 ≤ M) : 0 ≤ S3 M := by
  unfold S3
  have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 4 := by nlinarith
  have h2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  have h3 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 9 := by nlinarith
  have h4 : (0 : ℝ) ≤ 4 * (M : ℝ) ^ 2 - 1 := by nlinarith
  positivity

lemma checkR3IntervalT_sound (M A B m n : ℕ) (hm : m ≤ 2 * M - 1)
    (hM : 3 ≤ M) (hA10 : 10 ≤ A) (_hAB : A ≤ B) (hAn : A ≤ n + 1) (hnB : n + 1 ≤ B)
    (hchk : checkR3IntervalT M A B m = true) :
    ∀ t < m, alphaWeight M t < (2 / ((n : ℝ) + 1)) * lb3Sum M t n := by
  induction m with
  | zero => intro t ht; omega
  | succ k ih =>
    unfold checkR3IntervalT at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hineq, hrest⟩
    intro t ht
    by_cases htk : t < k
    · exact ih (by omega) hrest t htk
    · have hteq : t = k := by omega
      subst hteq
      set N : ℝ := (n : ℝ) + 1
      have hAR : (10 : ℝ) ≤ A := by exact_mod_cast hA10
      have hAN : (A : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hAn
      have hNB : N ≤ (B : ℝ) := by dsimp only [N]; exact_mod_cast hnB
      have hAB_R : (A : ℝ) ≤ B := by linarith
      have hNpos : 0 < N := by linarith
      have hBpos : (0 : ℝ) < B := by linarith
      have hA2_1 : (0 : ℝ) < (A : ℝ) ^ 2 - 1 := by nlinarith
      have hA2_4 : (0 : ℝ) < (A : ℝ) ^ 2 - 4 := by nlinarith
      have hA2_9 : (0 : ℝ) < (A : ℝ) ^ 2 - 9 := by nlinarith
      have hN2_1 : (A : ℝ) ^ 2 - 1 ≤ N ^ 2 - 1 := by nlinarith
      have hN2_4 : (A : ℝ) ^ 2 - 4 ≤ N ^ 2 - 4 := by nlinarith
      have hN2_9 : (A : ℝ) ^ 2 - 9 ≤ N ^ 2 - 9 := by nlinarith
      have hB2_1 : N ^ 2 - 1 ≤ (B : ℝ) ^ 2 - 1 := by nlinarith
      have hB2_4 : N ^ 2 - 4 ≤ (B : ℝ) ^ 2 - 4 := by nlinarith
      have hN2_1_pos : 0 < N ^ 2 - 1 := by linarith
      have hN2_4_pos : 0 < N ^ 2 - 4 := by linarith
      have hN2_9_pos : 0 < N ^ 2 - 9 := by linarith
      have hB2_1_pos : (0 : ℝ) < (B : ℝ) ^ 2 - 1 := by linarith
      have hB2_4_pos : (0 : ℝ) < (B : ℝ) ^ 2 - 4 := by linarith
      have hT1_le : ((t : ℝ) * ((t : ℝ) + 1) / (N ^ 2 - 1)) * S1 M ≤
          ((t : ℝ) * ((t : ℝ) + 1) / ((A : ℝ) ^ 2 - 1)) * S1 M := by
        apply mul_le_mul_of_nonneg_right _ (S1_nonneg_of_ge3 M hM)
        exact div_le_div_of_nonneg_left (by positivity) hA2_1 hN2_1
      have hT2_ge : ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
            (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4))) * S2 M ≤
          ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
            (4 * (N ^ 2 - 1) * (N ^ 2 - 4))) * S2 M := by
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
          have hnum_nn : 0 ≤ ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) := by
            have : 0 ≤ (t : ℝ) - 1 := by linarith
            positivity
          apply mul_le_mul_of_nonneg_right _ (S2_nonneg_of_ge3 M hM)
          apply div_le_div_of_nonneg_left hnum_nn (by positivity)
          have hmul := mul_le_mul hB2_1 hB2_4 (le_of_lt hN2_4_pos) (le_of_lt hB2_1_pos)
          linarith
      have hT3_le : ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
            (36 * (N ^ 2 - 1) * (N ^ 2 - 4) * (N ^ 2 - 9))) * S3 M ≤
          ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
            (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) * S3 M := by
        by_cases ht2 : t ≤ 2
        · have hz : ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) = 0 := by
            have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
            rcases this with rfl | rfl | rfl <;> norm_num
          have hnum0 : ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) = 0 := by
            calc _ = (((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ)) * (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := by ring
              _ = 0 := by rw [hz, zero_mul]
          rw [hnum0, zero_div, zero_div]
        · have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
          have hnum_nn : 0 ≤ ((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) := by
            have h1 : 0 ≤ (t : ℝ) - 2 := by linarith
            have h2 : 0 ≤ (t : ℝ) - 1 := by linarith
            positivity
          apply mul_le_mul_of_nonneg_right _ (S3_nonneg_of_ge3 M hM)
          apply div_le_div_of_nonneg_left hnum_nn (by positivity)
          have hm1 := mul_le_mul hN2_1 hN2_4 (le_of_lt hA2_4) (le_of_lt hN2_1_pos)
          have hm2 := mul_le_mul hm1 hN2_9 (le_of_lt hA2_9) (by positivity)
          linarith
      have hD2_pos : (0 : ℝ) < 4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4) := by positivity
      have hD3_pos : (0 : ℝ) < 36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9) := by positivity
      have h2t1_pos : (0 : ℝ) < 2 * (t : ℝ) + 1 := by positivity
      have hscale_pos : (0 : ℝ) < 20790 * (2 * (t : ℝ) + 1) *
          (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
          (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9)) := by positivity
      have hineqR :
          ((3465 * (B : ℤ) * wNumZ M t * (4 * ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 - 4)) *
            (((A : ℤ) ^ 2 - 1) * (36 * ((A : ℤ) ^ 2 - 4) * ((A : ℤ) ^ 2 - 9))) : ℤ) : ℝ) <
          ((2 * (2 * (t : ℤ) + 1) * (
            1386 * S0NumZ M * (4 * ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 - 4)) *
              (((A : ℤ) ^ 2 - 1) * (36 * ((A : ℤ) ^ 2 - 4) * ((A : ℤ) ^ 2 - 9)))
            - 198 * ((t : ℤ) * ((t : ℤ) + 1)) * S1NumZ M * (4 * ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 - 4)) *
              (36 * ((A : ℤ) ^ 2 - 4) * ((A : ℤ) ^ 2 - 9))
            + 22 * (((t : ℤ) - 1) * (t : ℤ) * ((t : ℤ) + 1) * ((t : ℤ) + 2)) * S2NumZ M *
              (((A : ℤ) ^ 2 - 1) * (36 * ((A : ℤ) ^ 2 - 4) * ((A : ℤ) ^ 2 - 9)))
            - 30 * (((t : ℤ) - 2) * ((t : ℤ) - 1) * (t : ℤ) * ((t : ℤ) + 1) * ((t : ℤ) + 2) * ((t : ℤ) + 3)) * S3NumZ M *
              (4 * ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 - 4))) : ℤ) : ℝ) := by
        exact_mod_cast hineq
      have hB_lt : (B : ℝ) * alphaWeight M t <
          2 * (S0 M
            - ((t : ℝ) * ((t : ℝ) + 1) / ((A : ℝ) ^ 2 - 1)) * S1 M
            + ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
                (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4))) * S2 M
            - ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
                (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) * S3 M) := by
        apply lt_of_mul_lt_mul_right _ (le_of_lt hscale_pos)
        unfold alphaWeight
        rw [wWeight_eq_wNumZ, S0_eq_S0NumZ, S1_eq_S1NumZ, S2_eq_S2NumZ, S3_eq_S3NumZ]
        push_cast at hineqR
        have hlhs_eq : (B : ℝ) * ((wNumZ M t : ℝ) / 6 / (2 * (t : ℝ) + 1)) *
            (20790 * (2 * (t : ℝ) + 1) * (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
              (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) =
            3465 * (B : ℝ) * (wNumZ M t : ℝ) * (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
              (((A : ℝ) ^ 2 - 1) * (36 * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) := by
          field_simp; ring
        have hrhs_eq : 2 * ((S0NumZ M : ℝ) / 15
            - ((t : ℝ) * ((t : ℝ) + 1) / ((A : ℝ) ^ 2 - 1)) * ((S1NumZ M : ℝ) / 105)
            + ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
                (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4))) * ((S2NumZ M : ℝ) / 945)
            - ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
                (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) * ((S3NumZ M : ℝ) / 693)) *
            (20790 * (2 * (t : ℝ) + 1) * (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
              (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) =
            2 * (2 * (t : ℝ) + 1) * (
              1386 * (S0NumZ M : ℝ) * (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
                (((A : ℝ) ^ 2 - 1) * (36 * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9)))
              - 198 * ((t : ℝ) * ((t : ℝ) + 1)) * (S1NumZ M : ℝ) * (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4)) *
                (36 * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))
              + 22 * (((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) * (S2NumZ M : ℝ) *
                (((A : ℝ) ^ 2 - 1) * (36 * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9)))
              - 30 * (((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) * (S3NumZ M : ℝ) *
                (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4))) := by
          field_simp; ring
        rw [hlhs_eq, hrhs_eq]
        exact hineqR
      have ha_nn : 0 ≤ alphaWeight M t := by
        unfold alphaWeight
        exact div_nonneg (wWeight_nonneg M t (by omega) (by omega)) (by positivity)
      have hN_le_B : N * alphaWeight M t ≤ (B : ℝ) * alphaWeight M t :=
        mul_le_mul_of_nonneg_right hNB ha_nn
      have hlb3_ge : S0 M
            - ((t : ℝ) * ((t : ℝ) + 1) / ((A : ℝ) ^ 2 - 1)) * S1 M
            + ((((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) /
                (4 * ((B : ℝ) ^ 2 - 1) * ((B : ℝ) ^ 2 - 4))) * S2 M
            - ((((t : ℝ) - 2) * ((t : ℝ) - 1) * (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) /
                (36 * ((A : ℝ) ^ 2 - 1) * ((A : ℝ) ^ 2 - 4) * ((A : ℝ) ^ 2 - 9))) * S3 M ≤
          lb3Sum M t n := by
        unfold lb3Sum; linarith
      have hN_lt : N * alphaWeight M t < 2 * lb3Sum M t n := by linarith
      have hdiv : alphaWeight M t < (2 / N) * lb3Sum M t n := by
        have h1 : (2 / N) * lb3Sum M t n = (2 * lb3Sum M t n) / N := by ring
        rw [h1, lt_div_iff₀ hNpos]
        linarith
      exact hdiv

/-! ### 4. Complete Finite Prefix Lists & Pure-Kernel Verification -/

def exact4F3Points : List (ℕ × ℕ) := [
  (3, 8), (3, 9),
  (4, 15), (4, 16),
  (5, 26), (5, 27), (5, 28),
  (6, 41), (6, 42),
  (7, 58), (7, 59),
  (8, 79)
]

def r3Chunk0 : List (ℕ × ℕ × ℕ) := [
  (3, 10, 10),
  (3, 11, 12),
  (3, 13, 14),
  (4, 17, 17),
  (4, 18, 18),
  (4, 19, 19),
  (4, 20, 21),
  (4, 22, 25),
  (5, 29, 29),
  (5, 30, 30),
  (5, 31, 31),
  (5, 32, 33),
  (5, 34, 36),
  (5, 37, 40),
  (6, 43, 43),
  (6, 44, 44),
  (6, 45, 45),
  (6, 46, 47),
  (6, 48, 50),
  (6, 51, 55),
  (6, 56, 57),
  (7, 60, 60),
  (7, 61, 61),
  (7, 62, 62),
  (7, 63, 64),
  (7, 65, 66),
  (7, 67, 70),
  (7, 71, 77),
  (7, 78, 78),
  (8, 80, 80)
]

def r3Chunk1 : List (ℕ × ℕ × ℕ) := [
  (8, 81, 81),
  (8, 82, 82),
  (8, 83, 84),
  (8, 85, 86),
  (8, 87, 89),
  (8, 90, 94),
  (8, 95, 102),
  (9, 103, 103),
  (9, 104, 104),
  (9, 105, 105),
  (9, 106, 107),
  (9, 108, 109),
  (9, 110, 112),
  (9, 113, 117),
  (9, 118, 125),
  (9, 126, 129),
  (10, 130, 130),
  (10, 131, 131),
  (10, 132, 133),
  (10, 134, 136),
  (10, 137, 140),
  (10, 141, 146),
  (10, 147, 156),
  (10, 157, 160),
  (11, 161, 162),
  (11, 163, 165),
  (11, 166, 169),
  (11, 170, 175),
  (11, 176, 185),
  (11, 186, 193)
]

def r3Chunk2 : List (ℕ × ℕ × ℕ) := [
  (12, 194, 196),
  (12, 197, 200),
  (12, 201, 206),
  (12, 207, 215),
  (12, 216, 230),
  (13, 231, 234),
  (13, 235, 240),
  (13, 241, 249),
  (13, 250, 263),
  (13, 264, 270),
  (14, 271, 275),
  (14, 276, 282),
  (14, 283, 293),
  (14, 294, 312),
  (14, 313, 313),
  (15, 314, 319),
  (15, 320, 328),
  (15, 329, 342),
  (15, 343, 360),
  (16, 361, 368),
  (16, 369, 380),
  (16, 381, 400),
  (16, 401, 409),
  (17, 410, 419),
  (17, 420, 434),
  (17, 435, 459),
  (17, 460, 462),
  (18, 463, 474),
  (18, 475, 493),
  (18, 494, 518)
]

def r3Chunk3 : List (ℕ × ℕ × ℕ) := [
  (19, 519, 532),
  (19, 533, 554),
  (19, 555, 577),
  (20, 578, 594),
  (20, 595, 621),
  (20, 622, 640),
  (21, 641, 660),
  (21, 661, 692),
  (21, 693, 705),
  (22, 706, 727),
  (22, 728, 763),
  (22, 764, 774),
  (23, 775, 800),
  (23, 801, 842),
  (23, 843, 846),
  (24, 847, 875),
  (24, 876, 921),
  (25, 922, 953),
  (25, 954, 1000),
  (26, 1001, 1036),
  (26, 1037, 1081),
  (27, 1082, 1121),
  (27, 1122, 1166),
  (28, 1167, 1210),
  (28, 1211, 1254),
  (29, 1255, 1303),
  (29, 1304, 1345),
  (30, 1346, 1398),
  (30, 1399, 1440),
  (31, 1441, 1498)
]

def r3Chunk4 : List (ℕ × ℕ × ℕ) := [
  (31, 1499, 1537),
  (32, 1538, 1600),
  (32, 1601, 1638),
  (33, 1639, 1706),
  (33, 1707, 1742),
  (34, 1743, 1816),
  (34, 1817, 1849),
  (35, 1850, 1928),
  (35, 1929, 1960),
  (36, 1961, 2046),
  (36, 2047, 2073),
  (37, 2074, 2164),
  (37, 2165, 2190),
  (38, 2191, 2288),
  (38, 2289, 2310),
  (39, 2311, 2414),
  (39, 2415, 2433),
  (40, 2434, 2544),
  (40, 2545, 2560),
  (41, 2561, 2678),
  (41, 2679, 2689)
]

def r3Intervals : List (ℕ × ℕ × ℕ) :=
  r3Chunk0 ++ r3Chunk1 ++ r3Chunk2 ++ r3Chunk3 ++ r3Chunk4

theorem exact4F3Points_valid :
    exact4F3Points.all (fun p => checkExact4F3Point p.1 p.2) = true := by
  decide

theorem r3Chunk0_valid : r3Chunk0.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by decide
theorem r3Chunk1_valid : r3Chunk1.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by decide
theorem r3Chunk2_valid : r3Chunk2.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by decide
theorem r3Chunk3_valid : r3Chunk3.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by decide
theorem r3Chunk4_valid : r3Chunk4.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by decide

theorem r3Intervals_valid :
    r3Intervals.all (fun p => checkR3Interval p.1 p.2.1 p.2.2) = true := by
  unfold r3Intervals
  simp [List.all_append, r3Chunk0_valid, r3Chunk1_valid, r3Chunk2_valid, r3Chunk3_valid, r3Chunk4_valid]

/-- Verify contiguous coverage of `[lo, hi]` by a list of `(A, B)` pairs. -/
def checkContiguous : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | lo, hi, [] => decide (hi < lo)
  | lo, hi, (A, B) :: rest =>
    decide (A ≤ lo) && decide (lo ≤ B) && checkContiguous (B + 1) hi rest

lemma checkContiguous_sound (lo hi : ℕ) (L : List (ℕ × ℕ)) (h : checkContiguous lo hi L = true) :
    ∀ N, lo ≤ N → N ≤ hi → ∃ p ∈ L, p.1 ≤ N ∧ N ≤ p.2 := by
  induction L generalizing lo with
  | nil =>
    unfold checkContiguous at h
    simp only [decide_eq_true_eq] at h
    intro N h1 h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨A, B⟩
    unfold checkContiguous at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hA, hB⟩, hrest⟩
    intro N hlo hhi
    by_cases hNB : N ≤ B
    · exact ⟨(A, B), List.mem_cons_self, by omega, hNB⟩
    · rcases ih (B + 1) hrest N (by omega) hhi with ⟨p, hp, hp1, hp2⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

/-- Contiguous sub-ranges for the 5 chunks + 12 exact points covering `[8, 2689]`. -/
def segList0 : List (ℕ × ℕ) :=
  [(8, 8), (9, 9)] ++ (r3Chunk0.take 4).map (fun p => (p.2.1, p.2.2)) ++
  [(15, 15), (16, 16)] ++ ((r3Chunk0.drop 4).take 5).map (fun p => (p.2.1, p.2.2)) ++
  [(26, 26), (27, 27), (28, 28)] ++ ((r3Chunk0.drop 9).take 6).map (fun p => (p.2.1, p.2.2)) ++
  [(41, 41), (42, 42)] ++ ((r3Chunk0.drop 15).take 6).map (fun p => (p.2.1, p.2.2)) ++
  [(58, 58), (59, 59)] ++ ((r3Chunk0.drop 21).take 6).map (fun p => (p.2.1, p.2.2)) ++
  [(79, 79)] ++ (r3Chunk0.drop 27).map (fun p => (p.2.1, p.2.2))

/-- Even simpler: check coverage directly on the 5 chunks' ranges! -/
def r3Bounds (L : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun p => (p.2.1, p.2.2))

theorem seg_r3_chunk0_cover :
    checkContiguous 8 102 (
      [(8, 8), (9, 9)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 3))) ++
      [(15, 15), (16, 16)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 4))) ++
      [(26, 26), (27, 27), (28, 28)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 5))) ++
      [(41, 41), (42, 42)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 6))) ++
      [(58, 58), (59, 59)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 7))) ++
      [(79, 79)] ++
      r3Bounds (r3Chunk0.filter (fun p => decide (p.1 = 8))) ++
      r3Bounds (r3Chunk1.filter (fun p => decide (p.1 = 8)))) = true := by decide

theorem seg_r3_tail_cover :
    checkContiguous 103 2689 (
      r3Bounds (r3Chunk1.filter (fun p => decide (9 ≤ p.1))) ++
      r3Bounds r3Chunk2 ++ r3Bounds r3Chunk3 ++ r3Bounds r3Chunk4) = true := by decide

lemma finite_prefix_mem (N : ℕ) (hlo : 8 ≤ N) (hhi : N ≤ 2689) :
    (∃ p ∈ exact4F3Points, p.2 = N) ∨ (∃ p ∈ r3Intervals, p.2.1 ≤ N ∧ N ≤ p.2.2) := by
  by_cases h102 : N ≤ 102
  · rcases checkContiguous_sound 8 102 _ seg_r3_chunk0_cover N hlo h102 with ⟨⟨A, B⟩, hmem, hA, hB⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, r3Bounds,
      List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(3, 8), by simp [exact4F3Points], by omega⟩
      · exact ⟨(3, 9), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(4, 15), by simp [exact4F3Points], by omega⟩
      · exact ⟨(4, 16), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(5, 26), by simp [exact4F3Points], by omega⟩
      · exact ⟨(5, 27), by simp [exact4F3Points], by omega⟩
      · exact ⟨(5, 28), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(6, 41), by simp [exact4F3Points], by omega⟩
      · exact ⟨(6, 42), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · left
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(7, 58), by simp [exact4F3Points], by omega⟩
      · exact ⟨(7, 59), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · left
      rcases h with ⟨rfl, rfl⟩
      exact ⟨(8, 79), by simp [exact4F3Points], by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · right
      rcases h with ⟨p, ⟨hp, _⟩, hpeq⟩
      have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
  · right
    rcases checkContiguous_sound 103 2689 _ seg_r3_tail_cover N (by omega) hhi with ⟨⟨A, B⟩, hmem, hA, hB⟩
    simp only [List.mem_append, r3Bounds, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    rcases hmem with ((⟨p, ⟨hp, _⟩, hpeq⟩ | ⟨p, hp, hpeq⟩) | ⟨p, hp, hpeq⟩) | ⟨p, hp, hpeq⟩
    · have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩
    · have : p.2.1 = A ∧ p.2.2 = B := by cases hpeq; exact ⟨rfl, rfl⟩
      exact ⟨p, by simp [r3Intervals, hp], by omega, by omega⟩

/-- **Theorem 5 (`finite_prefix_certificate`)**:
For EVERY `M ≥ 3` and EVERY `n : ℕ` with `8 ≤ n + 1 ≤ 2689` and `100 * (n + 1) ≤ 158 * M²`,
there exists `M'` with `3 ≤ M' ≤ M` and `2 * M' - 2 < n` such that for every `t ≤ 2 * M' - 2`,
  `alphaWeight M' t < (2 / ((n : ℝ) + 1)) * ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n`. -/
theorem finite_prefix_certificate (M n : ℕ) (hM : 3 ≤ M)
    (hN_lo : 8 ≤ n + 1) (hN_hi : n + 1 ≤ 2689) (hN_bound : 100 * (n + 1) ≤ 158 * M ^ 2) :
    ∃ M' : ℕ, 3 ≤ M' ∧ M' ≤ M ∧ 2 * M' - 2 < n ∧
      ∀ t ≤ 2 * M' - 2,
        alphaWeight M' t <
          (2 / ((n : ℝ) + 1)) *
            ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n := by
  rcases finite_prefix_mem (n + 1) hN_lo (by omega) with ⟨⟨M', N'⟩, hmem, hNeq⟩ | ⟨⟨M', A, B⟩, hmem, hA, hB⟩
  · have hall := List.all_eq_true.mp exact4F3Points_valid (M', N') hmem
    unfold checkExact4F3Point at hall
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨hM'3, h2M'lt⟩, hmono⟩, hT⟩
    have hM'leM : M' ≤ M := by
      rcases hmono with rfl | hgt
      · omega
      · have hsq : (M' - 1) ^ 2 < M ^ 2 := by nlinarith
        have : M' - 1 < M := by nlinarith
        omega
    have hn_eq : N' - 1 = n := by omega
    refine ⟨M', hM'3, hM'leM, by omega, ?_⟩
    intro t ht
    have hres := checkExact4F3T_sound M' N' (2 * M' - 1) le_rfl hM'3 h2M'lt hT t (by omega)
    rw [hn_eq] at hres
    exact hres
  · dsimp only at hA hB
    have hall := List.all_eq_true.mp r3Intervals_valid (M', A, B) hmem
    unfold checkR3Interval at hall
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨⟨⟨⟨hM'3, hA10⟩, hAB⟩, h2M'lt⟩, hsq⟩, hmono⟩, hT⟩
    have hM'leM : M' ≤ M := by
      rcases hmono with rfl | hgt
      · omega
      · have hsq' : (M' - 1) ^ 2 < M ^ 2 := by nlinarith
        have : M' - 1 < M := by nlinarith
        omega
    have hnsq : M' ^ 4 + 16 ≤ (n + 1) ^ 2 := by nlinarith
    refine ⟨M', hM'3, hM'leM, by omega, ?_⟩
    intro t ht
    have hlb := checkR3IntervalT_sound M' A B (2 * M' - 1) n le_rfl hM'3 hA10 hAB hA hB hT t (by omega)
    have hsum := sum_wWeight_racahP_ge_lb3Sum M' t n (by omega) ht (by omega) hnsq
    have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hscaled : (2 / ((n : ℝ) + 1)) * lb3Sum M' t n ≤
        (2 / ((n : ℝ) + 1)) * ∑ l ∈ Finset.range (2 * M' - 1), wWeight M' l * racahP l t n :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    exact lt_of_lt_of_le hlb hscaled

end A41PICodes
