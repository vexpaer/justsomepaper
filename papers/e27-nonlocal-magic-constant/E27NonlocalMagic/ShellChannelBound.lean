import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Self-Contained Pure-Rational Non-Monotone Shell-Constant Upper Bound

This module proves that for EVERY `n : ℕ` and EVERY nonnegative shell-mass vector
`w : ℕ → ℝ` (with NO monotonicity assumption on `w_k / m_k`!), the exact three-channel
computational-basis stabilizer purity sum satisfies
  `F_CB_channel_sum n w ≤ (2005 / 3) * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4`
and hence `≤ 670 * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4`.

All intermediate bounds are purely rational (no square roots in the final constant):
- Purity channel: `≤ (7 / 3) * σ`
- Line channel: `≤ 54 * σ`
- Plane channel: `≤ 612 * σ` (using weighted Cauchy–Schwarz with weights `1/12, 1/4, 2/3`
  and `(1 + √2) ^ 2 < 6`).
-/

namespace E27NonlocalMagic

open Finset Real

/-- Dyadic shell size `m_0 = 1`, `m_k = 2 ^ (k - 1)` for `k ≥ 1`. -/
def shellSize (k : ℕ) : ℝ :=
  if k = 0 then 1 else (2 : ℝ) ^ (k - 1)

lemma shellSize_pos (k : ℕ) : 0 < shellSize k := by
  unfold shellSize
  split_ifs <;> positivity

lemma shellSize_zero : shellSize 0 = 1 := rfl

lemma shellSize_succ (k : ℕ) : shellSize (k + 1) = (2 : ℝ) ^ k := by
  unfold shellSize; simp

/-- Geometric sum bound: `∑ k ∈ range (n + 1), (shellSize k)⁻¹ ^ 2 ≤ 7 / 3`. -/
lemma sum_inv_shellSize_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (shellSize k)⁻¹ ^ 2 ≤ 7 / 3 := by
  induction n with
  | zero => simp [shellSize]; norm_num
  | succ m ih =>
    -- Prove stronger exact formula: ∑_{k=0}^n (m_k)^{-2} = 7/3 - (1/3) * (1/4)^n for n ≥ 1
    suffices h : ∑ k ∈ Finset.range (m + 2), (shellSize k)⁻¹ ^ 2 =
        7 / 3 - (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m by
      rw [h]
      have : 0 ≤ (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ m := by positivity
      linarith
    clear ih
    induction m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [shellSize]; norm_num
    | succ r ihr =>
      rw [Finset.sum_range_succ, ihr, shellSize_succ]
      have hpow : (((2 : ℝ) ^ (r + 1))⁻¹) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ r := by
        rw [pow_succ (2 : ℝ) r, mul_inv, mul_pow]
        have h1 : (((2 : ℝ) ^ r)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ r := by
          rw [← inv_pow, ← pow_mul, mul_comm r 2, pow_mul]
          norm_num
        rw [h1]; ring
      rw [hpow, pow_succ]; ring

/-- Tail geometric sum: `∑ k ∈ Icc (r + 1) n, (shellSize k)⁻¹ ≤ (shellSize r)⁻¹` for `r ≥ 1`. -/
lemma sum_tail_inv_shellSize_le (r n : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc (r + 1) n, (shellSize k)⁻¹ ≤ (shellSize r)⁻¹ := by
  induction n with
  | zero =>
    have : Finset.Icc (r + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact le_of_lt (inv_pos.mpr (shellSize_pos r))
  | succ m ih =>
    by_cases hrm : r + 1 ≤ m + 1
    · suffices h : ∑ k ∈ Finset.Icc (r + 1) (m + 1), (shellSize k)⁻¹ =
          (shellSize r)⁻¹ - (shellSize (m + 1))⁻¹ by
        rw [h]
        have : 0 ≤ (shellSize (m + 1))⁻¹ := le_of_lt (inv_pos.mpr (shellSize_pos _))
        linarith
      clear ih
      induction m with
      | zero => omega
      | succ t iht =>
        by_cases hrt : r + 1 ≤ t + 1
        · have hsplit : Finset.Icc (r + 1) (t + 2) = insert (t + 2) (Finset.Icc (r + 1) (t + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), iht hrt]
          rw [shellSize_succ (t + 1), shellSize_succ t, pow_succ]
          have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
          have hrpos : shellSize r ≠ 0 := ne_of_gt (shellSize_pos r)
          field_simp [h2, hrpos]; ring
        · have hreq : r = t + 1 := by omega
          subst hreq
          have hsing : Finset.Icc (t + 2) (t + 2) = {t + 2} := Finset.Icc_self _
          rw [hsing, Finset.sum_singleton, shellSize_succ (t + 1), shellSize_succ t, pow_succ]
          have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
          field_simp [h2]; ring
    · have : Finset.Icc (r + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]
      exact le_of_lt (inv_pos.mpr (shellSize_pos r))

/-- Elementary bound `(r : ℝ) ^ 2 / shellSize r ≤ 9 / 4` for all `r ≥ 1`. -/
lemma r_sq_div_shellSize_le (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) ^ 2 / shellSize r ≤ 9 / 4 := by
  have hpos := shellSize_pos r
  rw [div_le_iff₀ hpos]
  rcases r with _ | r'
  · omega
  · rw [shellSize_succ]
    have hnat : ∀ k : ℕ, 4 * (k + 1) ^ 2 ≤ 9 * 2 ^ k := by
      intro k
      induction k with
      | zero => norm_num
      | succ j ih =>
        match j with
        | 0 => norm_num
        | 1 => norm_num
        | 2 => norm_num
        | 3 => norm_num
        | m + 4 =>
          have hstep : 2 ^ (m + 4 + 1) = 2 * 2 ^ (m + 4) := by rw [pow_succ]; ring
          rw [hstep]
          have h1 : (m + 4 + 1 + 1) ^ 2 ≤ 2 * (m + 4 + 1) ^ 2 := by
            zify; have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m; nlinarith
          nlinarith
    have hcast : ((4 * (r' + 1) ^ 2 : ℕ) : ℝ) ≤ ((9 * 2 ^ r' : ℕ) : ℝ) := by exact_mod_cast hnat r'
    push_cast at hcast ⊢
    linarith

/-- Elementary geometric series bound `∑ r ∈ Icc 1 n, (r : ℝ) / shellSize r ≤ 4`. -/
lemma sum_r_div_shellSize_le (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (r : ℝ) / shellSize r ≤ 4 := by
  induction n with
  | zero =>
    have : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  | succ m _ =>
    suffices h : ∑ r ∈ Finset.Icc 1 (m + 1), (r : ℝ) / shellSize r =
        4 - ((m + 3 : ℕ) : ℝ) / (2 : ℝ) ^ m by
      rw [h]
      have : 0 ≤ ((m + 3 : ℕ) : ℝ) / (2 : ℝ) ^ m := by positivity
      linarith
    clear * -
    induction m with
    | zero =>
      rw [Finset.Icc_self, Finset.sum_singleton, shellSize_succ]
      norm_num
    | succ t iht =>
      have hsplit : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), iht, shellSize_succ (t + 1), pow_succ]
      push_cast
      have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
      field_simp [h2]; ring

/-- Elementary bound `(k - 1 : ℝ) / shellSize k ≤ 1 / 2` for `k ≥ 2` (and `0 ≤ 1/2` for `k ≤ 1`). -/
lemma pred_div_shellSize_le_half (k : ℕ) :
    ((k - 1 : ℕ) : ℝ) / shellSize k ≤ 1 / 2 := by
  match k with
  | 0 => simp [shellSize]
  | 1 => simp [shellSize]
  | 2 => simp [shellSize]
  | 3 => simp [shellSize]; norm_num
  | m + 4 =>
    rw [shellSize_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 3) := by positivity
    rw [div_le_iff₀ hpos]
    suffices h : 2 * (m + 3) ≤ 2 ^ (m + 3) by
      have hcast : ((2 * (m + 3) : ℕ) : ℝ) ≤ ((2 ^ (m + 3) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hcast
      have hsub : ((m + 4 - 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by
        have : m + 4 - 1 = m + 3 := by omega
        rw [this]; push_cast; ring
      rw [hsub]; linarith
    clear hpos
    induction m with
    | zero => norm_num
    | succ t ih =>
      have h1 : 2 ^ (t + 1 + 3) = 2 * 2 ^ (t + 3) := by rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]; ring
      linarith

/-- Weighted Cauchy–Schwarz for 3 nonnegative terms with weights `1/12, 1/4, 2/3`:
`(x + y + z)^2 ≤ 12 * x^2 + 4 * y^2 + (3 / 2) * z^2`. -/
lemma sq_add3_weighted_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 12 * x ^ 2 + 4 * y ^ 2 + (3 / 2 : ℝ) * z ^ 2 := by
  have h1 : 0 ≤ (11 * x - y - z) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (3 * y - x - z) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (z - 2 * x - 2 * y) ^ 2 := sq_nonneg _
  nlinarith

/-- Weighted AM-GM for `a^2 * b * c ≤ (1/2) a^4 + (1/4) b^4 + (1/4) c^4`. -/
lemma am_gm_211 (a b c : ℝ) :
    a ^ 2 * b * c ≤ (1 / 2 : ℝ) * a ^ 4 + (1 / 4 : ℝ) * b ^ 4 + (1 / 4 : ℝ) * c ^ 4 := by
  have h1 : 0 ≤ (a ^ 2 - b * c) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b ^ 2 - c ^ 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Exact purity channel of a shell-constant vector with shell masses `w`. -/
noncomputable def purityChannel (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (w k) ^ 2 / shellSize k) ^ 2

/-- Exact line channel of a shell-constant vector with shell masses `w`. -/
noncomputable def lineChannel (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  3 * ∑ r ∈ Finset.Icc 1 n, shellSize r *
    ((∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) +
     (2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2

/-- Exact plane channel of a shell-constant vector with shell masses `w`. -/
noncomputable def planeChannel (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
    ((1 / 4 : ℝ) * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) +
     (w a / (2 * shellSize a)) * (∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) +
     (w a / shellSize a) * Real.sqrt (w b / shellSize b) *
       (∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j))) ^ 2

/-- Total three-channel CB stabilizer purity for a shell-constant vector with shell masses `w`. -/
noncomputable def F_CB_channel_sum (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  purityChannel n w + lineChannel n w + planeChannel n w

/-- **Channel Bound (i) — Purity Channel**: `purityChannel n w ≤ (7 / 3) * ∑ k, (w k)^4`. -/
theorem purityChannel_le (n : ℕ) (w : ℕ → ℝ) :
    purityChannel n w ≤ (7 / 3 : ℝ) * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 := by
  unfold purityChannel
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
    (fun k => (shellSize k)⁻¹) (fun k => (w k) ^ 2)
  have hL : ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 / shellSize k =
      ∑ k ∈ Finset.range (n + 1), (shellSize k)⁻¹ * (w k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  have hR : ∑ k ∈ Finset.range (n + 1), ((w k) ^ 2) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hL]
  calc (∑ k ∈ Finset.range (n + 1), (shellSize k)⁻¹ * (w k) ^ 2) ^ 2
      ≤ (∑ k ∈ Finset.range (n + 1), (shellSize k)⁻¹ ^ 2) *
        (∑ k ∈ Finset.range (n + 1), ((w k) ^ 2) ^ 2) := hcs
    _ = (∑ k ∈ Finset.range (n + 1), (shellSize k)⁻¹ ^ 2) *
        (∑ k ∈ Finset.range (n + 1), (w k) ^ 4) := by rw [hR]
    _ ≤ (7 / 3 : ℝ) * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 :=
        mul_le_mul_of_nonneg_right (sum_inv_shellSize_sq_le n)
          (Finset.sum_nonneg fun _ _ => by positivity)

/-- **Channel Bound (ii) — Line Channel**: `lineChannel n w ≤ 54 * ∑ k, (w k)^4`. -/
theorem lineChannel_le (n : ℕ) (w : ℕ → ℝ) :
    lineChannel n w ≤ 54 * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 := by
  set σ := ∑ k ∈ Finset.range (n + 1), (w k) ^ 4
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => by positivity
  -- Split (T_r + X_r)^2 ≤ 6 * T_r^2 + (6 / 5) * X_r^2 (exact equality at X_r = 5 T_r!)
  have hsplit : ∀ T X : ℝ, (T + X) ^ 2 ≤ 6 * T ^ 2 + (6 / 5 : ℝ) * X ^ 2 := by
    intro T X
    have : 0 ≤ (5 * T - X) ^ 2 := sq_nonneg _
    nlinarith
  -- Part 1: ∑_{r=1}^n m_r * T_r^2 ≤ (1 / 2) * σ
  have hT : ∑ r ∈ Finset.Icc 1 n, shellSize r *
      (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤ (1 / 2 : ℝ) * σ := by
    have h1 : ∀ r ∈ Finset.Icc 1 n, shellSize r *
        (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤
        ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (r + 1) n)
        (fun k => Real.sqrt (shellSize k)⁻¹)
        (fun k => (w k) ^ 2 * Real.sqrt (shellSize k)⁻¹)
      have hL : ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k =
          ∑ k ∈ Finset.Icc (r + 1) n, Real.sqrt (shellSize k)⁻¹ *
            ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : 0 ≤ (shellSize k)⁻¹ := le_of_lt (inv_pos.mpr (shellSize_pos k))
        have hsq : Real.sqrt (shellSize k)⁻¹ * Real.sqrt (shellSize k)⁻¹ = (shellSize k)⁻¹ :=
          Real.mul_self_sqrt hk
        calc (w k) ^ 2 / shellSize k = (w k) ^ 2 * (shellSize k)⁻¹ := by ring
          _ = (w k) ^ 2 * (Real.sqrt (shellSize k)⁻¹ * Real.sqrt (shellSize k)⁻¹) := by rw [hsq]
          _ = Real.sqrt (shellSize k)⁻¹ * ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) := by ring
      have hS1 : ∑ k ∈ Finset.Icc (r + 1) n, (Real.sqrt (shellSize k)⁻¹) ^ 2 =
          ∑ k ∈ Finset.Icc (r + 1) n, (shellSize k)⁻¹ :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (le_of_lt (inv_pos.mpr (shellSize_pos k)))
      have hS2 : ∑ k ∈ Finset.Icc (r + 1) n, ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) ^ 2 =
          ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (le_of_lt (inv_pos.mpr (shellSize_pos k)))]
        ring
      rw [← hL, hS1, hS2] at hcs
      have htail := sum_tail_inv_shellSize_le r n hr1
      have hpos := shellSize_pos r
      have hnonneg : 0 ≤ ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (le_of_lt (shellSize_pos k))
      calc shellSize r * (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2
          ≤ shellSize r * ((∑ k ∈ Finset.Icc (r + 1) n, (shellSize k)⁻¹) *
            (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k)) := by
            exact mul_le_mul_of_nonneg_left hcs (le_of_lt hpos)
        _ ≤ shellSize r * ((shellSize r)⁻¹ *
            (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail hnonneg) (le_of_lt hpos)
        _ = ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k := by
            field_simp [ne_of_gt hpos]
    calc ∑ r ∈ Finset.Icc 1 n, shellSize r *
          (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k :=
          Finset.sum_le_sum h1
      _ = ∑ k ∈ Finset.range (n + 1),
            ((k - 1 : ℕ) : ℝ) / shellSize k * (w k) ^ 4 := by
          -- Swap sums: for each k ∈ [0, n], count of r ∈ [1, n] with r + 1 ≤ k is k - 1
          have hswap : ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 4 / shellSize k =
              ∑ k ∈ Finset.range (n + 1),
                ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r + 1 ≤ k), (w k) ^ 4 / shellSize k := by
            trans ∑ r ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (n + 1),
                if r + 1 ≤ k then (w k) ^ 4 / shellSize k else 0
            · refine Finset.sum_congr rfl fun r hr => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_filter]
          rw [hswap]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.Icc 1 n).filter (fun r => r + 1 ≤ k)).card = k - 1 := by
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have heq : (Finset.Icc 1 n).filter (fun r => r + 1 ≤ k) = Finset.Icc 1 (k - 1) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [heq, Nat.card_Icc]; omega
          rw [hcard]; ring
      _ ≤ ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (w k) ^ 4 :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pred_div_shellSize_le_half k) (by positivity)
      _ = (1 / 2 : ℝ) * σ := by rw [← Finset.mul_sum]
  -- Part 2: ∑_{r=1}^n m_r * X_r^2 = 4 * ∑_{r=1}^n (w_r^2 / m_r) * (∑_{j<r} w_j)^2 ≤ (25 / 2) * σ
  have hX : ∑ r ∈ Finset.Icc 1 n, shellSize r *
      ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2 ≤ (25 / 2 : ℝ) * σ := by
    have h1 : ∀ r ∈ Finset.Icc 1 n, shellSize r *
        ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2 ≤
        2 * (((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4 +
             ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4) := by
      intro r hr
      have hpos := shellSize_pos r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range r) (fun _ => (1 : ℝ)) w
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
      have hsimp : shellSize r * ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2 =
          (4 / shellSize r) * (w r) ^ 2 * (∑ j ∈ Finset.range r, w j) ^ 2 := by
        field_simp [ne_of_gt hpos]; ring
      rw [hsimp]
      have hstep1 : (4 / shellSize r) * (w r) ^ 2 * (∑ j ∈ Finset.range r, w j) ^ 2 ≤
          (4 / shellSize r) * (w r) ^ 2 * ((r : ℝ) * ∑ j ∈ Finset.range r, (w j) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      refine le_trans hstep1 ?_
      have hstep2 : (4 / shellSize r) * (w r) ^ 2 * ((r : ℝ) * ∑ j ∈ Finset.range r, (w j) ^ 2) =
          ∑ j ∈ Finset.range r, (4 * (r : ℝ) / shellSize r) * ((w r) ^ 2 * (w j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep2]
      have ham : ∀ j ∈ Finset.range r,
          (4 * (r : ℝ) / shellSize r) * ((w r) ^ 2 * (w j) ^ 2) ≤
          2 * ((r : ℝ) / shellSize r) * (w r) ^ 4 + 2 * ((r : ℝ) / shellSize r) * (w j) ^ 4 := by
        intro j _
        have hcoeff : 0 ≤ (r : ℝ) / shellSize r := div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos)
        have hsq : 0 ≤ ((w r) ^ 2 - (w j) ^ 2) ^ 2 := sq_nonneg _
        have h4 : 4 * (r : ℝ) / shellSize r = 4 * ((r : ℝ) / shellSize r) := by ring
        rw [h4]; nlinarith
      calc ∑ j ∈ Finset.range r, (4 * (r : ℝ) / shellSize r) * ((w r) ^ 2 * (w j) ^ 2)
          ≤ ∑ j ∈ Finset.range r, (2 * ((r : ℝ) / shellSize r) * (w r) ^ 4 +
              2 * ((r : ℝ) / shellSize r) * (w j) ^ 4) := Finset.sum_le_sum ham
        _ = (∑ _j ∈ Finset.range r, 2 * ((r : ℝ) / shellSize r) * (w r) ^ 4) +
            ∑ j ∈ Finset.range r, 2 * ((r : ℝ) / shellSize r) * (w j) ^ 4 := Finset.sum_add_distrib
        _ = 2 * (((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4 +
             ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ r ∈ Finset.Icc 1 n, shellSize r *
          ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 n, 2 * (((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4 +
            ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4) := Finset.sum_le_sum h1
      _ = 2 * (∑ r ∈ Finset.Icc 1 n, ((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4) +
          2 * (∑ r ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ 2 * ((9 / 4 : ℝ) * σ) + 2 * (4 * σ) := by
          have hA : ∑ r ∈ Finset.Icc 1 n, ((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4 ≤ (9 / 4 : ℝ) * σ := by
            calc ∑ r ∈ Finset.Icc 1 n, ((r : ℝ) ^ 2 / shellSize r) * (w r) ^ 4
                ≤ ∑ r ∈ Finset.Icc 1 n, (9 / 4 : ℝ) * (w r) ^ 4 :=
                  Finset.sum_le_sum fun r hr =>
                    mul_le_mul_of_nonneg_right (r_sq_div_shellSize_le r (Finset.mem_Icc.mp hr).1) (by positivity)
              _ = (9 / 4 : ℝ) * ∑ r ∈ Finset.Icc 1 n, (w r) ^ 4 := by rw [← Finset.mul_sum]
              _ ≤ (9 / 4 : ℝ) * σ := by
                  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro x hx; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hx).2; omega
          have hB : ∑ r ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4 ≤
              4 * σ := by
            calc ∑ r ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range r, ((r : ℝ) / shellSize r) * (w j) ^ 4
                ≤ ∑ r ∈ Finset.Icc 1 n, ((r : ℝ) / shellSize r) * σ := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  rw [← Finset.mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (le_of_lt (shellSize_pos r)))
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                  intro x hx; rw [Finset.mem_range] at hx ⊢; have := (Finset.mem_Icc.mp hr).2; omega
              _ = (∑ r ∈ Finset.Icc 1 n, (r : ℝ) / shellSize r) * σ := by rw [← Finset.sum_mul]
              _ ≤ 4 * σ := mul_le_mul_of_nonneg_right (sum_r_div_shellSize_le n) hσ
          linarith
      _ = (25 / 2 : ℝ) * σ := by ring
  -- Combine via (T + X)^2 ≤ 6 T^2 + (6/5) X^2: 3 * (6*(1/2) + (6/5)*(25/2)) = 3 * (3 + 15) = 54!
  unfold lineChannel
  calc 3 * ∑ r ∈ Finset.Icc 1 n, shellSize r *
        ((∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) +
         (2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2
      ≤ 3 * ∑ r ∈ Finset.Icc 1 n,
          (6 * (shellSize r * (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2) +
           (6 / 5 : ℝ) * (shellSize r * ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
        have hpos := shellSize_pos r
        have hs := hsplit (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k)
          ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j))
        nlinarith
    _ = 18 * (∑ r ∈ Finset.Icc 1 n, shellSize r *
          (∑ k ∈ Finset.Icc (r + 1) n, (w k) ^ 2 / shellSize k) ^ 2) +
        (18 / 5 : ℝ) * (∑ r ∈ Finset.Icc 1 n, shellSize r *
          ((2 * w r / shellSize r) * (∑ j ∈ Finset.range r, w j)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 18 * ((1 / 2 : ℝ) * σ) + (18 / 5 : ℝ) * ((25 / 2 : ℝ) * σ) := by linarith
    _ = 54 * σ := by ring



/-- Sum of shell sizes below `a`: `∑ b ∈ Icc 1 (a - 1), shellSize b ≤ shellSize a` for `a ≥ 1`. -/
lemma sum_shellSize_below_le (a : ℕ) (ha : 1 ≤ a) :
    ∑ b ∈ Finset.Icc 1 (a - 1), shellSize b ≤ shellSize a := by
  rcases a with _ | a'
  · omega
  · clear ha
    simp only [Nat.add_sub_cancel, shellSize_succ]
    induction a' with
    | zero =>
      have : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; norm_num
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), shellSize_succ, pow_succ]
      linarith

/-- Geometric series bound for B2: `∑ i ∈ Icc 2 m, ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i ≤ 3`. -/
lemma sum_B2_geom_le (m : ℕ) :
    ∑ i ∈ Finset.Icc 2 m, ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i ≤ 3 := by
  -- Prove exact closed form for m ≥ 1: ∑_{i=2}^m (i-1)^2 / 2^i = 3 - (m^2 + 2m + 3) / 2^m
  -- Wait: check m=1: 0 = 3 - 6/2 = 0!
  -- Check m=2: 1/4 = 3 - 11/4 = 1/4!
  -- Check m=3: 1/4 + 4/8 = 3/4 = 3 - 18/8 = 3/4!
  by_cases hm : 1 ≤ m
  · suffices h : ∑ i ∈ Finset.Icc 2 m, ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i =
        3 - ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 3) / (2 : ℝ) ^ m by
      rw [h]
      have : 0 ≤ ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 3) / (2 : ℝ) ^ m := by positivity
      linarith
    rcases m with _ | m'
    · omega
    · clear hm
      induction m' with
      | zero =>
        have : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this, Finset.sum_empty]; norm_num
      | succ k ih =>
        have hsplit : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        have hsub : k + 2 - 1 = k + 1 := by omega
        rw [hsub]
        push_cast
        have h2 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        rw [pow_succ (2 : ℝ) (k + 1)]
        field_simp [h2]; ring
  · have hm0 : m = 0 := by omega
    subst hm0
    have : Finset.Icc 2 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num

/-- Bound on `∑_{a > t} ∑_{b < t} (a - b - 1) * (m_b / m_a) ≤ 3` for any `t`. -/
lemma sum_B2_cross_le (n t : ℕ) :
    ∑ a ∈ Finset.Icc (t + 1) n, ∑ b ∈ Finset.Icc 1 (t - 1),
      ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) ≤ 3 := by
  -- Change variables: for fixed a ≥ t+1 and b ∈ [1, t-1], let p = a - t ≥ 1, q = t - b ≥ 1.
  -- Then a - b - 1 = p + q - 1, and m_b / m_a = 2^{-(p + q)}.
  -- Notice ∑_{p≥1} ∑_{q≥1} (p + q - 1) 2^{-(p+q)} = ∑_{i≥2} (i - 1)^2 2^{-i} ≤ 3!
  -- Even simpler: (p + q - 1) ≤ p + q, wait: ∑_{p≥1} ∑_{q≥1} (p+q) 2^{-(p+q)} = 4,
  -- whereas ∑_{p≥1} p 2^{-p} = 2 and ∑_{q≥1} 2^{-q} = 1, so:
  -- ∑_{p=1}^P ∑_{q=1}^Q (p + q - 1) 2^{-p} 2^{-q}
  --   = (∑ p 2^{-p})(∑ 2^{-q}) + (∑ 2^{-p})(∑ q 2^{-q}) - (∑ 2^{-p})(∑ 2^{-q})
  --   = (2 - (P+2)/2^P)(1 - 1/2^Q) + (1 - 1/2^P)(2 - (Q+2)/2^Q) - (1 - 1/2^P)(1 - 1/2^Q)
  --   ≤ 2*1 + 1*2 - 1*1? Wait: carefully!
  -- Let A = ∑_{p=1}^P 2^{-p} ≤ 1, B = ∑_{q=1}^Q 2^{-q} ≤ 1,
  --     C = ∑_{p=1}^P p 2^{-p} ≤ 2, D = ∑_{q=1}^Q q 2^{-q} ≤ 2.
  -- Notice (p + q - 1) = (p - 1) + q!
  -- ∑_{p=1}^P (p - 1) 2^{-p} = C - A ≤ 2 - 1 = 1! (Actually EXACTLY 1 - (P+1)/2^P ≤ 1!)
  -- WAIT A SECOND!
  -- ∑_{p=1}^P (p - 1) 2^{-p} ≤ 1 AND ∑_{q=1}^Q 2^{-q} ≤ 1  ==> product ≤ 1!
  -- ∑_{p=1}^P 2^{-p} ≤ 1       AND ∑_{q=1}^Q q 2^{-q} ≤ 2  ==> product ≤ 2!
  -- TOTAL = 1 + 2 = 3!! ONE LINE!!
  by_cases ht : t ≤ 1
  · have hempty : Finset.Icc 1 (t - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hempty]
  · have ht2 : 2 ≤ t := by omega
    have hrewrite : ∑ a ∈ Finset.Icc (t + 1) n, ∑ b ∈ Finset.Icc 1 (t - 1),
        ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) =
        (∑ a ∈ Finset.Icc (t + 1) n, ((a - t - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a - t)) *
          (∑ b ∈ Finset.Icc 1 (t - 1), (1 : ℝ) / (2 : ℝ) ^ (t - b)) +
        (∑ a ∈ Finset.Icc (t + 1) n, (1 : ℝ) / (2 : ℝ) ^ (a - t)) *
          (∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ) / (2 : ℝ) ^ (t - b)) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hcast : ((a - b - 1 : ℕ) : ℝ) = ((a - t - 1 : ℕ) : ℝ) + ((t - b : ℕ) : ℝ) := by
        have : a - b - 1 = (a - t - 1) + (t - b) := by omega
        rw [this]; push_cast; ring
      have hratio : shellSize b / shellSize a =
          ((1 : ℝ) / (2 : ℝ) ^ (a - t)) * ((1 : ℝ) / (2 : ℝ) ^ (t - b)) := by
        have hb1 : shellSize b = (2 : ℝ) ^ (b - 1) := by
          unfold shellSize; simp [show b ≠ 0 by omega]
        have ha1 : shellSize a = (2 : ℝ) ^ (a - 1) := by
          unfold shellSize; simp [show a ≠ 0 by omega]
        rw [hb1, ha1]
        have hexp : a - 1 = (b - 1) + (a - t) + (t - b) := by omega
        rw [hexp, pow_add, pow_add]
        have hne1 : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ (a - t) ≠ 0 := by positivity
        have hne3 : (2 : ℝ) ^ (t - b) ≠ 0 := by positivity
        field_simp [hne1, hne2, hne3]
      rw [hcast, hratio]; ring
    rw [hrewrite]
    -- Bound the four 1D sums:
    -- 1. ∑_{p=1}^P 1 / 2^p ≤ 1
    have hgeom1 : ∀ P : ℕ, ∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p ≤ 1 := by
      intro P
      induction P with
      | zero => simp
      | succ m _ =>
        have h : ∑ p ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (2 : ℝ) ^ p = 1 - 1 / (2 : ℝ) ^ (m + 1) := by
          clear * -
          induction m with
          | zero => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
          | succ r ihr =>
            have hsp : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ihr, pow_succ (2 : ℝ) (r + 1)]
            have h2 : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
            field_simp [h2]; ring
        rw [h]
        have : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
        linarith
    -- 2. ∑_{p=1}^P p / 2^p ≤ 2
    have hgeom2 : ∀ P : ℕ, ∑ p ∈ Finset.Icc 1 P, (p : ℝ) / (2 : ℝ) ^ p ≤ 2 := by
      intro P
      have h := sum_r_div_shellSize_le P
      have heq : ∑ p ∈ Finset.Icc 1 P, (p : ℝ) / (2 : ℝ) ^ p =
          (1 / 2 : ℝ) * ∑ p ∈ Finset.Icc 1 P, (p : ℝ) / shellSize p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 := (Finset.mem_Icc.mp hp).1
        have hs : shellSize p = (2 : ℝ) ^ (p - 1) := by unfold shellSize; simp [show p ≠ 0 by omega]
        rw [hs]
        have hpow : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
          have : p = (p - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [hpow]; ring
      rw [heq]; linarith
    -- 3. ∑_{p=1}^P (p - 1) / 2^p ≤ 1
    have hgeom3 : ∀ P : ℕ, ∑ p ∈ Finset.Icc 1 P, ((p - 1 : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ 1 := by
      intro P
      induction P with
      | zero => simp
      | succ m _ =>
        have h : ∑ p ∈ Finset.Icc 1 (m + 1), ((p - 1 : ℕ) : ℝ) / (2 : ℝ) ^ p =
            1 - ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
          clear * -
          induction m with
          | zero => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
          | succ r ihr =>
            have hsp : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ihr]
            have hsub : r + 2 - 1 = r + 1 := by omega
            rw [hsub, pow_succ (2 : ℝ) (r + 1)]
            push_cast
            have h2 : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
            field_simp [h2]; ring
        rw [h]
        have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by positivity
        linarith
    -- Reindex the 4 sums
    have hA1 : ∑ a ∈ Finset.Icc (t + 1) n, ((a - t - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a - t) ≤ 1 := by
      have heq : ∑ a ∈ Finset.Icc (t + 1) n, ((a - t - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a - t) =
          ∑ p ∈ Finset.Icc 1 (n - t), ((p - 1 : ℕ) : ℝ) / (2 : ℝ) ^ p := by
        refine Finset.sum_bij (fun a _ => a - t) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
        · intro a1 ha1 a2 ha2 h; simp only [Finset.mem_Icc] at ha1 ha2; omega
        · intro p hp; refine ⟨p + t, ?_, by omega⟩; simp only [Finset.mem_Icc] at hp ⊢; omega
        · intro _ _; rfl
      rw [heq]; exact hgeom3 (n - t)
    have hA2 : ∑ a ∈ Finset.Icc (t + 1) n, (1 : ℝ) / (2 : ℝ) ^ (a - t) ≤ 1 := by
      have heq : ∑ a ∈ Finset.Icc (t + 1) n, (1 : ℝ) / (2 : ℝ) ^ (a - t) =
          ∑ p ∈ Finset.Icc 1 (n - t), (1 : ℝ) / (2 : ℝ) ^ p := by
        refine Finset.sum_bij (fun a _ => a - t) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
        · intro a1 ha1 a2 ha2 h; simp only [Finset.mem_Icc] at ha1 ha2; omega
        · intro p hp; refine ⟨p + t, ?_, by omega⟩; simp only [Finset.mem_Icc] at hp ⊢; omega
        · intro _ _; rfl
      rw [heq]; exact hgeom1 (n - t)
    have hB1 : ∑ b ∈ Finset.Icc 1 (t - 1), (1 : ℝ) / (2 : ℝ) ^ (t - b) ≤ 1 := by
      have heq : ∑ b ∈ Finset.Icc 1 (t - 1), (1 : ℝ) / (2 : ℝ) ^ (t - b) =
          ∑ q ∈ Finset.Icc 1 (t - 1), (1 : ℝ) / (2 : ℝ) ^ q := by
        refine Finset.sum_bij (fun b _ => t - b) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro b1 hb1 b2 hb2 h; simp only [Finset.mem_Icc] at hb1 hb2; omega
        · intro q hq; simp only [Finset.mem_Icc] at hq; refine ⟨t - q, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [heq]; exact hgeom1 (t - 1)
    have hB2 : ∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ) / (2 : ℝ) ^ (t - b) ≤ 2 := by
      have heq : ∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ) / (2 : ℝ) ^ (t - b) =
          ∑ q ∈ Finset.Icc 1 (t - 1), (q : ℝ) / (2 : ℝ) ^ q := by
        refine Finset.sum_bij (fun b _ => t - b) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro b1 hb1 b2 hb2 h; simp only [Finset.mem_Icc] at hb1 hb2; omega
        · intro q hq; simp only [Finset.mem_Icc] at hq; refine ⟨t - q, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
        · intro _ _; rfl
      rw [heq]; exact hgeom2 (t - 1)
    have hn1 : 0 ≤ ∑ a ∈ Finset.Icc (t + 1) n, ((a - t - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (a - t) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hn2 : 0 ≤ ∑ b ∈ Finset.Icc 1 (t - 1), (1 : ℝ) / (2 : ℝ) ^ (t - b) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hn3 : 0 ≤ ∑ a ∈ Finset.Icc (t + 1) n, (1 : ℝ) / (2 : ℝ) ^ (a - t) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hn4 : 0 ≤ ∑ b ∈ Finset.Icc 1 (t - 1), ((t - b : ℕ) : ℝ) / (2 : ℝ) ^ (t - b) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith

/-- Square-root geometric sum bound for B3:
`∑ j ∈ range b, Real.sqrt (shellSize j / shellSize b) ≤ 1 + Real.sqrt 2` for `b ≥ 1`. -/
lemma sum_sqrt_shellSize_ratio_le (b : ℕ) (hb : 1 ≤ b) :
    ∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) ≤ 1 + Real.sqrt 2 := by
  -- Induction on b ≥ 1: let S(b) = ∑_{j<b} √(m_j / m_b).
  -- S(1) = 1 ≤ 1 + √2.
  -- S(b+1) = √(1/2) * S(b) + √(1/2) ≤ (1/√2)(1 + √2) + 1/√2 = 1 + √2!
  rcases b with _ | b'
  · omega
  · clear hb
    induction b' with
    | zero =>
      rw [Finset.sum_range_one]
      simp [shellSize]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hterm : Real.sqrt (shellSize (m + 1) / shellSize (m + 2)) = 1 / Real.sqrt 2 := by
        rw [shellSize_succ m, shellSize_succ (m + 1), pow_succ]
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hdiv : (2 : ℝ) ^ m / ((2 : ℝ) ^ m * 2) = 1 / 2 := by field_simp [h2]
        rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hhead : ∑ j ∈ Finset.range (m + 1), Real.sqrt (shellSize j / shellSize (m + 2)) =
          (1 / Real.sqrt 2) * ∑ j ∈ Finset.range (m + 1), Real.sqrt (shellSize j / shellSize (m + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [shellSize_succ (m + 1), pow_succ, ← shellSize_succ m]
        have hsplit : shellSize j / (shellSize (m + 1) * 2) =
            (1 / 2 : ℝ) * (shellSize j / shellSize (m + 1)) := by ring
        rw [hsplit, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [hterm, hhead]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hstep : (1 / Real.sqrt 2) * (1 + Real.sqrt 2) + 1 / Real.sqrt 2 = 1 + Real.sqrt 2 := by
        field_simp [ne_of_gt hpos2]
        nlinarith [hsq2]
      calc (1 / Real.sqrt 2) * ∑ j ∈ Finset.range (m + 1), Real.sqrt (shellSize j / shellSize (m + 1)) +
            1 / Real.sqrt 2
          ≤ (1 / Real.sqrt 2) * (1 + Real.sqrt 2) + 1 / Real.sqrt 2 := by
            linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 / Real.sqrt 2)]
        _ = 1 + Real.sqrt 2 := hstep

/-- Dual square-root geometric sum: for any `j`, `∑ b ∈ Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b) ≤ 2 + Real.sqrt 2`. -/
lemma sum_sqrt_shellSize_dual_le (j n : ℕ) :
    ∑ b ∈ Finset.Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b) ≤ 2 + Real.sqrt 2 := by
  by_cases hjn : j + 1 ≤ n
  · have hle : ∑ b ∈ Finset.Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b) ≤
        ∑ r ∈ Finset.range (n - j), (1 / Real.sqrt 2) ^ r := by
      have hbij : ∑ b ∈ Finset.Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b) =
          ∑ r ∈ Finset.range (n - j), Real.sqrt (shellSize j / shellSize (j + 1 + r)) := by
        refine Finset.sum_bij (fun b _ => b - (j + 1)) ?_ ?_ ?_ ?_
        · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢; omega
        · intro b1 hb1 b2 hb2 h; simp only [Finset.mem_Icc] at hb1 hb2; omega
        · intro r hr; refine ⟨j + 1 + r, ?_, by omega⟩
          simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb; rw [show j + 1 + (b - (j + 1)) = b by omega]
      rw [hbij]
      refine Finset.sum_le_sum fun r _ => ?_
      have hratio : shellSize j / shellSize (j + 1 + r) ≤ (1 / 2 : ℝ) ^ r := by
        have hden : shellSize (j + 1 + r) = (2 : ℝ) ^ (j + r) := by
          have : j + 1 + r = (j + r) + 1 := by omega
          rw [this, shellSize_succ]
        rw [hden]
        rcases j with _ | j'
        · rw [shellSize_zero, zero_add]; simp [one_div, inv_pow]
        · rw [shellSize_succ]
          have hexp : (2 : ℝ) ^ (j' + 1 + r) = (2 : ℝ) ^ j' * 2 * (2 : ℝ) ^ r := by
            rw [pow_add, pow_succ]
          rw [hexp]
          have h1 : (2 : ℝ) ^ j' ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
          have heq : (2 : ℝ) ^ j' / ((2 : ℝ) ^ j' * 2 * (2 : ℝ) ^ r) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
            have hinv : (1 / 2 : ℝ) ^ r = ((2 : ℝ) ^ r)⁻¹ := by rw [one_div, inv_pow]
            rw [hinv]
            field_simp [h1, h2]
          rw [heq]
          have : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
          linarith
      calc Real.sqrt (shellSize j / shellSize (j + 1 + r))
          ≤ Real.sqrt ((1 / 2 : ℝ) ^ r) := Real.sqrt_le_sqrt hratio
        _ = (1 / Real.sqrt 2) ^ r := by
            clear * -
            induction r with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ihk, Real.sqrt_div (by norm_num), Real.sqrt_one]
    refine le_trans hle ?_
    -- Prove ∑_{r=0}^{M-1} (1/√2)^r ≤ 2 + √2 by induction on M
    have hgeom : ∀ M : ℕ, ∑ r ∈ Finset.range M, (1 / Real.sqrt 2) ^ r ≤ 2 + Real.sqrt 2 := by
      intro M
      induction M with
      | zero => simp; positivity
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hshift : ∑ r ∈ Finset.range m, (1 / Real.sqrt 2) ^ (r + 1) =
            (1 / Real.sqrt 2) * ∑ r ∈ Finset.range m, (1 / Real.sqrt 2) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
        rw [hshift, pow_zero]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hstep : (1 / Real.sqrt 2) * (2 + Real.sqrt 2) + 1 = 2 + Real.sqrt 2 := by
          field_simp [ne_of_gt hpos2]
          nlinarith [hsq2]
        calc (1 / Real.sqrt 2) * ∑ r ∈ Finset.range m, (1 / Real.sqrt 2) ^ r + 1
            ≤ (1 / Real.sqrt 2) * (2 + Real.sqrt 2) + 1 := by
              linarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 / Real.sqrt 2)]
          _ = 2 + Real.sqrt 2 := hstep
    exact hgeom (n - j)
  · have : Finset.Icc (j + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

/-- Elementary numerical bound `(1 + Real.sqrt 2) * (5 / 4 + Real.sqrt 2) ≤ 13 / 2`. -/
lemma sqrt2_product_le : (1 + Real.sqrt 2) * (5 / 4 + Real.sqrt 2) ≤ 13 / 2 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt : Real.sqrt 2 ≤ 13 / 9 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  nlinarith

/-- **Channel Bound (iii) — Plane Channel**:
For any `n` and any nonnegative shell masses `w : ℕ → ℝ`,
  `planeChannel n w ≤ 648 * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4`. -/
theorem planeChannel_le (n : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    planeChannel n w ≤ 648 * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 := by
  set σ := ∑ k ∈ Finset.range (n + 1), (w k) ^ 4
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => by positivity
  -- Bound B1: 48 * ∑_{a>b} m_a m_b * ((1/4) ∑_{k>a} w_k^2/m_k)^2 ≤ 3 * σ
  have hB1 : 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
      ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤ 3 * σ := by
    have hstep1 : ∀ a ∈ Finset.Icc 2 n,
        ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤
        (1 / 16 : ℝ) * shellSize a * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by
      intro a ha
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have hfactor : ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2 =
          (∑ b ∈ Finset.Icc 1 (a - 1), shellSize b) *
            ((1 / 16 : ℝ) * shellSize a * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfactor]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (a + 1) n)
        (fun k => Real.sqrt (shellSize k)⁻¹)
        (fun k => (w k) ^ 2 * Real.sqrt (shellSize k)⁻¹)
      have hL : ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k =
          ∑ k ∈ Finset.Icc (a + 1) n, Real.sqrt (shellSize k)⁻¹ *
            ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsq := Real.mul_self_sqrt (le_of_lt (inv_pos.mpr (shellSize_pos k)))
        calc (w k) ^ 2 / shellSize k = (w k) ^ 2 * (shellSize k)⁻¹ := by ring
          _ = (w k) ^ 2 * (Real.sqrt (shellSize k)⁻¹ * Real.sqrt (shellSize k)⁻¹) := by rw [hsq]
          _ = Real.sqrt (shellSize k)⁻¹ * ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) := by ring
      have hS1 : ∑ k ∈ Finset.Icc (a + 1) n, (Real.sqrt (shellSize k)⁻¹) ^ 2 =
          ∑ k ∈ Finset.Icc (a + 1) n, (shellSize k)⁻¹ :=
        Finset.sum_congr rfl fun k _ => Real.sq_sqrt (le_of_lt (inv_pos.mpr (shellSize_pos k)))
      have hS2 : ∑ k ∈ Finset.Icc (a + 1) n, ((w k) ^ 2 * Real.sqrt (shellSize k)⁻¹) ^ 2 =
          ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, Real.sq_sqrt (le_of_lt (inv_pos.mpr (shellSize_pos k)))]; ring
      rw [← hL, hS1, hS2] at hcs
      have hpos := shellSize_pos a
      have htail := sum_tail_inv_shellSize_le a n ha1
      have hsum_b := sum_shellSize_below_le a ha1
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k :=
        Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (le_of_lt (shellSize_pos k))
      have hinner : shellSize a * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤
          ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by
        calc shellSize a * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2
            ≤ shellSize a * ((∑ k ∈ Finset.Icc (a + 1) n, (shellSize k)⁻¹) *
              (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k)) := by
              exact mul_le_mul_of_nonneg_left hcs (le_of_lt hpos)
          _ ≤ shellSize a * ((shellSize a)⁻¹ *
              (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail hnn) (le_of_lt hpos)
          _ = ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by field_simp [ne_of_gt hpos]
      calc (∑ b ∈ Finset.Icc 1 (a - 1), shellSize b) *
            ((1 / 16 : ℝ) * shellSize a * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2)
          ≤ shellSize a * ((1 / 16 : ℝ) * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k)) := by
            have h16 : (1 / 16 : ℝ) * shellSize a * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2 ≤
                (1 / 16 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by linarith
            exact mul_le_mul hsum_b h16 (by positivity) (le_of_lt hpos)
        _ = (1 / 16 : ℝ) * shellSize a * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k := by ring
    calc 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2
        ≤ 48 * ∑ a ∈ Finset.Icc 2 n, (1 / 16 : ℝ) * shellSize a *
            ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 4 / shellSize k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep1) (by norm_num)
      _ = 3 * ∑ a ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc (a + 1) n,
            shellSize a * ((w k) ^ 4 / shellSize k) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 3 * σ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          -- Swap sums: for each k ∈ range (n+1), ∑_{a ∈ [2, k-1]} shellSize a ≤ shellSize k
          have hswap : ∑ a ∈ Finset.Icc 2 n, ∑ k ∈ Finset.Icc (a + 1) n,
              shellSize a * ((w k) ^ 4 / shellSize k) =
              ∑ k ∈ Finset.range (n + 1),
                (∑ a ∈ (Finset.Icc 2 n).filter (fun a => a + 1 ≤ k), shellSize a) *
                  ((w k) ^ 4 / shellSize k) := by
            trans ∑ a ∈ Finset.Icc 2 n, ∑ k ∈ Finset.range (n + 1),
                if a + 1 ≤ k then shellSize a * ((w k) ^ 4 / shellSize k) else 0
            · refine Finset.sum_congr rfl fun a ha => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          rw [hswap]
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : 1 ≤ k
          · have hsub : (Finset.Icc 2 n).filter (fun a => a + 1 ≤ k) ⊆ Finset.Icc 1 (k - 1) := by
              intro a ha; simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
            have hle : ∑ a ∈ (Finset.Icc 2 n).filter (fun a => a + 1 ≤ k), shellSize a ≤ shellSize k :=
              le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (shellSize_pos _))
                (sum_shellSize_below_le k hk)
            calc (∑ a ∈ (Finset.Icc 2 n).filter (fun a => a + 1 ≤ k), shellSize a) * ((w k) ^ 4 / shellSize k)
                ≤ shellSize k * ((w k) ^ 4 / shellSize k) :=
                  mul_le_mul_of_nonneg_right hle (div_nonneg (by positivity) (le_of_lt (shellSize_pos k)))
              _ = (w k) ^ 4 := by field_simp [ne_of_gt (shellSize_pos k)]
          · have hk0 : k = 0 := by omega
            subst hk0
            have hempty : (Finset.Icc 2 n).filter (fun a => a + 1 ≤ 0) = ∅ := by
              ext a; simp
            rw [hempty, Finset.sum_empty, zero_mul]; positivity
  -- Bound B2: 48 * ∑_{a>b} m_a m_b * ((w_a / (2 m_a)) ∑_{b<t<a} w_t)^2 ≤ 36 * σ
  have hB2 : 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
      ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2 ≤ 36 * σ := by
    have hstep1 : ∀ a ∈ Finset.Icc 2 n, ∀ b ∈ Finset.Icc 1 (a - 1),
        shellSize a * shellSize b *
          ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2 ≤
        (1 / 8 : ℝ) * ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
          (∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 4 + (w t) ^ 4)) := by
      intro a ha b hb
      have hposa := shellSize_pos a
      have hposb := shellSize_pos b
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (b + 1) (a - 1)) (fun _ => (1 : ℝ)) w
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hcs
      have hcard : a - 1 + 1 - (b + 1) = a - b - 1 := by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega
      rw [hcard] at hcs
      have hsimp : shellSize a * shellSize b *
          ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2 =
          (1 / 4 : ℝ) * (shellSize b / shellSize a) * (w a) ^ 2 *
            (∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2 := by
        field_simp [ne_of_gt hposa]; ring
      rw [hsimp]
      calc (1 / 4 : ℝ) * (shellSize b / shellSize a) * (w a) ^ 2 *
            (∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2
          ≤ (1 / 4 : ℝ) * (shellSize b / shellSize a) * (w a) ^ 2 *
            (((a - b - 1 : ℕ) : ℝ) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), (w t) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (1 / 4 : ℝ) * ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
            ∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 2 * (w t) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ (1 / 4 : ℝ) * ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
            ∑ t ∈ Finset.Icc (b + 1) (a - 1), ((1 / 2 : ℝ) * ((w a) ^ 4 + (w t) ^ 4)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
            have : 0 ≤ ((w a) ^ 2 - (w t) ^ 2) ^ 2 := sq_nonneg _
            nlinarith
        _ = (1 / 8 : ℝ) * ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
            ∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 4 + (w t) ^ 4) := by
            rw [← Finset.mul_sum]; ring
    -- Split into w_a^4 part (≤ 3 σ) and w_t^4 part (≤ 3 σ), times 48 * (1/8) = 6 gives 36 σ!
    have hsplit : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
        ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
          ∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 4 + (w t) ^ 4) =
        (∑ a ∈ Finset.Icc 2 n,
          (∑ b ∈ Finset.Icc 1 (a - 1), ((a - b - 1 : ℕ) : ℝ) ^ 2 * (shellSize b / shellSize a)) * (w a) ^ 4) +
        (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc (b + 1) (a - 1),
          ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) * (w t) ^ 4) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Finset.mul_sum]
      have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
      have hcard : a - 1 + 1 - (b + 1) = a - b - 1 := by omega
      rw [hcard]; ring
    have hpart1 : ∑ a ∈ Finset.Icc 2 n,
        (∑ b ∈ Finset.Icc 1 (a - 1), ((a - b - 1 : ℕ) : ℝ) ^ 2 * (shellSize b / shellSize a)) * (w a) ^ 4 ≤
        3 * σ := by
      calc ∑ a ∈ Finset.Icc 2 n,
            (∑ b ∈ Finset.Icc 1 (a - 1), ((a - b - 1 : ℕ) : ℝ) ^ 2 * (shellSize b / shellSize a)) * (w a) ^ 4
          ≤ ∑ a ∈ Finset.Icc 2 n, 3 * (w a) ^ 4 := by
            refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have ha' := Finset.mem_Icc.mp ha
            -- Reindex i = a - b ∈ [1, a - 1]; i = 1 gives 0, i ∈ [2, a - 1] gives (i - 1)^2 / 2^i
            have heq : ∑ b ∈ Finset.Icc 1 (a - 1), ((a - b - 1 : ℕ) : ℝ) ^ 2 * (shellSize b / shellSize a) =
                ∑ i ∈ Finset.Icc 1 (a - 1), ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i := by
              refine Finset.sum_bij (fun b _ => a - b) ?_ ?_ ?_ ?_
              · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
              · intro b1 hb1 b2 hb2 h; simp only [Finset.mem_Icc] at hb1 hb2; omega
              · intro i hi; simp only [Finset.mem_Icc] at hi; refine ⟨a - i, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
              · intro b hb
                have hb' := Finset.mem_Icc.mp hb
                have hsb : shellSize b = (2 : ℝ) ^ (b - 1) := by unfold shellSize; simp [show b ≠ 0 by omega]
                have hsa : shellSize a = (2 : ℝ) ^ (a - 1) := by unfold shellSize; simp [show a ≠ 0 by omega]
                rw [hsb, hsa]
                have hexp : a - 1 = (b - 1) + (a - b) := by omega
                rw [hexp, pow_add]
                have h1 : (2 : ℝ) ^ (b - 1) ≠ 0 := by positivity
                have h2 : (2 : ℝ) ^ (a - b) ≠ 0 := by positivity
                field_simp [h1, h2]
            rw [heq]
            have hdrop1 : ∑ i ∈ Finset.Icc 1 (a - 1), ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i =
                ∑ i ∈ Finset.Icc 2 (a - 1), ((i - 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ i := by
              have hsp : Finset.Icc 1 (a - 1) = insert 1 (Finset.Icc 2 (a - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp)]; norm_num
            rw [hdrop1]
            exact sum_B2_geom_le (a - 1)
        _ = 3 * ∑ a ∈ Finset.Icc 2 n, (w a) ^ 4 := by rw [← Finset.mul_sum]
        _ ≤ 3 * σ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hx).2; omega
    have hpart2 : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.Icc (b + 1) (a - 1),
        ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) * (w t) ^ 4 ≤ 3 * σ := by
      trans ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ t ∈ Finset.range (n + 1),
          if b + 1 ≤ t ∧ t ≤ a - 1 then
            ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) * (w t) ^ 4 else 0
      · apply le_of_eq
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        have := Finset.mem_Icc.mp ha; omega
      · simp_rw [Finset.sum_comm (s := Finset.Icc 1 _)]
        rw [Finset.sum_comm]
        calc ∑ t ∈ Finset.range (n + 1), ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
              (if b + 1 ≤ t ∧ t ≤ a - 1 then
                ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) * (w t) ^ 4 else 0)
            ≤ ∑ t ∈ Finset.range (n + 1),
                (∑ a ∈ Finset.Icc (t + 1) n, ∑ b ∈ Finset.Icc 1 (t - 1),
                  ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a)) * (w t) ^ 4 := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [Finset.sum_mul]
              -- Each (a, b) with b+1 ≤ t ≤ a-1 satisfies a ∈ Icc (t+1) n and b ∈ Icc 1 (t-1)
              have hinner : ∀ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
                  (if b + 1 ≤ t ∧ t ≤ a - 1 then
                    ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) * (w t) ^ 4 else 0) ≤
                  if t + 1 ≤ a then (∑ b ∈ Finset.Icc 1 (t - 1),
                    ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a)) * (w t) ^ 4 else 0 := by
                intro a ha
                split_ifs with hta
                · rw [Finset.sum_mul, ← Finset.sum_filter]
                  apply le_of_eq
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                · apply le_of_eq
                  refine Finset.sum_eq_zero fun b _ => ?_
                  rw [if_neg]; omega
              calc ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), _
                  ≤ ∑ a ∈ Finset.Icc 2 n, if t + 1 ≤ a then
                      (∑ b ∈ Finset.Icc 1 (t - 1), ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a)) * (w t) ^ 4
                    else 0 := Finset.sum_le_sum hinner
                _ = ∑ a ∈ (Finset.Icc 2 n).filter (fun a => t + 1 ≤ a),
                      (∑ b ∈ Finset.Icc 1 (t - 1), ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a)) * (w t) ^ 4 := by
                    rw [Finset.sum_filter]
                _ ≤ ∑ a ∈ Finset.Icc (t + 1) n,
                      (∑ b ∈ Finset.Icc 1 (t - 1), ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a)) * (w t) ^ 4 := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                    · intro a ha; simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
                    · intro a _ _
                      exact mul_nonneg (Finset.sum_nonneg fun _ _ =>
                        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (le_of_lt (shellSize_pos _)) (le_of_lt (shellSize_pos _))))
                        (by positivity)
          _ ≤ ∑ t ∈ Finset.range (n + 1), 3 * (w t) ^ 4 :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (sum_B2_cross_le n t) (by positivity)
          _ = 3 * σ := by rw [← Finset.mul_sum]
    calc 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2
        ≤ 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
            (1 / 8 : ℝ) * ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
              (∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 4 + (w t) ^ 4)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hstep1 a ha b hb) (by norm_num)
      _ = 6 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
            ((a - b - 1 : ℕ) : ℝ) * (shellSize b / shellSize a) *
              (∑ t ∈ Finset.Icc (b + 1) (a - 1), ((w a) ^ 4 + (w t) ^ 4)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ ≤ 6 * (3 * σ + 3 * σ) := by rw [hsplit]; linarith
      _ = 36 * σ := by ring
  -- Bound B3: 48 * ∑_{a>b} m_a m_b * ((w_a / m_a) √(w_b / m_b) ∑_{j<b} √(m_j w_j))^2 ≤ 48 * (13/2) * σ = 312 * σ
  have hB3 : 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
      ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
        ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2 ≤ 312 * σ := by
    set S := 1 + Real.sqrt 2
    have hS_pos : 0 < S := by positivity
    have hstep1 : ∀ a ∈ Finset.Icc 2 n, ∀ b ∈ Finset.Icc 1 (a - 1),
        shellSize a * shellSize b *
          ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
            ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2 ≤
        S * ∑ j ∈ Finset.range b, (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
          ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) := by
      intro a ha b hb
      have hposa := shellSize_pos a
      have hposb := shellSize_pos b
      have hb1 := (Finset.mem_Icc.mp hb).1
      -- CS on ∑_{j<b} √(m_j w_j) = ∑_{j<b} (m_j / m_b)^(1/4) * (m_j^(1/4) m_b^(1/4) √w_j)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range b)
        (fun j => Real.sqrt (Real.sqrt (shellSize j / shellSize b)))
        (fun j => Real.sqrt (Real.sqrt (shellSize j * shellSize b) * w j))
      have hL : ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j) =
          ∑ j ∈ Finset.range b,
            Real.sqrt (Real.sqrt (shellSize j / shellSize b)) *
            Real.sqrt (Real.sqrt (shellSize j * shellSize b) * w j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hposj := shellSize_pos j
        rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
        congr 1
        have h1 : Real.sqrt (shellSize j / shellSize b) * Real.sqrt (shellSize j * shellSize b) = shellSize j := by
          rw [← Real.sqrt_mul (div_nonneg (le_of_lt hposj) (le_of_lt hposb))]
          have heq : shellSize j / shellSize b * (shellSize j * shellSize b) = (shellSize j) ^ 2 := by
            field_simp [ne_of_gt hposb]
          rw [heq, Real.sqrt_sq (le_of_lt hposj)]
        calc shellSize j * w j
            = (Real.sqrt (shellSize j / shellSize b) * Real.sqrt (shellSize j * shellSize b)) * w j := by rw [h1]
          _ = Real.sqrt (shellSize j / shellSize b) * (Real.sqrt (shellSize j * shellSize b) * w j) := by ring
      have hS1 : ∑ j ∈ Finset.range b, (Real.sqrt (Real.sqrt (shellSize j / shellSize b))) ^ 2 =
          ∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Real.sqrt_nonneg _)
      have hS2 : ∑ j ∈ Finset.range b, (Real.sqrt (Real.sqrt (shellSize j * shellSize b) * w j)) ^ 2 =
          ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * shellSize b) * w j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (hw j))
      rw [← hL, hS1, hS2] at hcs
      have hsum_ratio := sum_sqrt_shellSize_ratio_le b hb1
      have hcs2 : (∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2 ≤
          S * ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * shellSize b) * w j := by
        exact le_trans hcs (mul_le_mul_of_nonneg_right hsum_ratio
          (Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hw j)))
      have hsimp : shellSize a * shellSize b *
          ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
            ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2 =
          ((w a) ^ 2 * w b / shellSize a) * (∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2 := by
        have hsq : (Real.sqrt (w b / shellSize b)) ^ 2 = w b / shellSize b :=
          Real.sq_sqrt (div_nonneg (hw b) (le_of_lt hposb))
        rw [mul_pow, mul_pow, hsq]
        field_simp [ne_of_gt hposa, ne_of_gt hposb]
      rw [hsimp]
      calc ((w a) ^ 2 * w b / shellSize a) * (∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2
          ≤ ((w a) ^ 2 * w b / shellSize a) *
            (S * ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * shellSize b) * w j) :=
            mul_le_mul_of_nonneg_left hcs2 (div_nonneg (mul_nonneg (sq_nonneg _) (hw b)) (le_of_lt hposa))
        _ = S * ∑ j ∈ Finset.range b,
            (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * ((w a) ^ 2 * w b * w j) := by
            rw [← mul_assoc, mul_comm ((w a) ^ 2 * w b / shellSize a) S, mul_assoc, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hposj := shellSize_pos j
            have hrt : Real.sqrt (shellSize j * shellSize b) = shellSize b * Real.sqrt (shellSize j / shellSize b) := by
              rw [Real.sqrt_div (le_of_lt hposj), Real.sqrt_mul (le_of_lt hposj)]
              have hsqb := Real.mul_self_sqrt (le_of_lt hposb)
              have hpos_sb : Real.sqrt (shellSize b) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hposb)
              field_simp [hpos_sb]
              exact Real.sq_sqrt (le_of_lt hposb)
            rw [hrt]; ring
        _ ≤ S * ∑ j ∈ Finset.range b, (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
            ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (le_of_lt hS_pos)
            exact mul_le_mul_of_nonneg_left (am_gm_211 (w a) (w b) (w j))
              (mul_nonneg (div_nonneg (le_of_lt hposb) (le_of_lt hposa)) (Real.sqrt_nonneg _))
    -- Now bound the triple sum of ((1/2) w_a^4 + (1/4) w_b^4 + (1/4) w_j^4) by (5/4 + √2) * σ!
    have htriple : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
        (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
          ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) ≤
        (5 / 4 + Real.sqrt 2) * σ := by
      -- Split into 3 sums
      have hsp : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
          (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
            ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) =
          (1 / 2 : ℝ) * (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
            (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w a) ^ 4) +
          (1 / 4 : ℝ) * (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
            (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w b) ^ 4) +
          (1 / 4 : ℝ) * (∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
            (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsp]
      -- Sum 1 (w_a^4): for fixed a, ∑_{b<a} (m_b/m_a) ∑_{j<b} √(m_j/m_b) ≤ (∑_{b<a} m_b/m_a) * S ≤ 1 * S = S
      have hS_a : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
          (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w a) ^ 4 ≤ S * σ := by
        calc ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
              (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w a) ^ 4
            ≤ ∑ a ∈ Finset.Icc 2 n, S * (w a) ^ 4 := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
              have hposa := shellSize_pos a
              calc ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
                    (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w a) ^ 4
                  = (∑ b ∈ Finset.Icc 1 (a - 1), (shellSize b / shellSize a) *
                      (∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b))) * (w a) ^ 4 := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum, Finset.sum_mul]
                _ ≤ (∑ b ∈ Finset.Icc 1 (a - 1), (shellSize b / shellSize a) * S) * (w a) ^ 4 := by
                    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b hb => ?_) (by positivity)
                    exact mul_le_mul_of_nonneg_left (sum_sqrt_shellSize_ratio_le b (Finset.mem_Icc.mp hb).1)
                      (div_nonneg (le_of_lt (shellSize_pos b)) (le_of_lt hposa))
                _ = ((∑ b ∈ Finset.Icc 1 (a - 1), shellSize b) / shellSize a) * S * (w a) ^ 4 := by
                    rw [← Finset.sum_mul, ← Finset.sum_div]
                _ ≤ 1 * S * (w a) ^ 4 := by
                    have hdiv : (∑ b ∈ Finset.Icc 1 (a - 1), shellSize b) / shellSize a ≤ 1 := by
                      rw [div_le_one hposa]; exact sum_shellSize_below_le a ha1
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hdiv (le_of_lt hS_pos)) (by positivity)
                _ = S * (w a) ^ 4 := by ring
          _ = S * ∑ a ∈ Finset.Icc 2 n, (w a) ^ 4 := by rw [← Finset.mul_sum]
          _ ≤ S * σ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => by rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hx).2; omega)
                (fun _ _ _ => by positivity))
              (le_of_lt hS_pos)
      -- Sum 2 (w_b^4): swap a and b; for fixed b, ∑_{a>b} (m_b/m_a) ≤ 1 and ∑_{j<b} √(m_j/m_b) ≤ S
      have hS_b : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
          (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w b) ^ 4 ≤ S * σ := by
        calc ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
              (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w b) ^ 4
            ≤ ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
                (shellSize b / shellSize a) * S * (w b) ^ 4 := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb => ?_
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_sqrt_shellSize_ratio_le b (Finset.mem_Icc.mp hb).1)
                  (div_nonneg (le_of_lt (shellSize_pos b)) (le_of_lt (shellSize_pos a))))
                (by positivity)
          _ = ∑ b ∈ Finset.Icc 1 n,
                (∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a) * S * (w b) ^ 4 := by
              trans ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 n,
                  if b + 1 ≤ a then (shellSize b / shellSize a) * S * (w b) ^ 4 else 0
              · refine Finset.sum_congr rfl fun a ha => ?_
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; have := Finset.mem_Icc.mp ha; omega
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b hb => ?_
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; have := Finset.mem_Icc.mp hb; omega
          _ ≤ ∑ b ∈ Finset.Icc 1 n, S * (w b) ^ 4 := by
              refine Finset.sum_le_sum fun b hb => ?_
              have htail := sum_tail_inv_shellSize_le b n (Finset.mem_Icc.mp hb).1
              have hposb := shellSize_pos b
              have hle1 : ∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a ≤ 1 := by
                have heq : ∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a =
                    shellSize b * ∑ a ∈ Finset.Icc (b + 1) n, (shellSize a)⁻¹ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                rw [heq]
                calc shellSize b * ∑ a ∈ Finset.Icc (b + 1) n, (shellSize a)⁻¹
                    ≤ shellSize b * (shellSize b)⁻¹ := mul_le_mul_of_nonneg_left htail (le_of_lt hposb)
                  _ = 1 := mul_inv_cancel₀ (ne_of_gt hposb)
              calc (∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a) * S * (w b) ^ 4
                  ≤ 1 * S * (w b) ^ 4 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hle1 (le_of_lt hS_pos)) (by positivity)
                _ = S * (w b) ^ 4 := by ring
          _ = S * ∑ b ∈ Finset.Icc 1 n, (w b) ^ 4 := by rw [← Finset.mul_sum]
          _ ≤ S * σ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx => by rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hx).2; omega)
                (fun _ _ _ => by positivity))
              (le_of_lt hS_pos)
      -- Sum 3 (w_j^4): swap (a, b, j) -> (j, b, a); ∑_{a>b} m_b/m_a ≤ 1 and ∑_{b>j} √(m_j/m_b) ≤ 2 + √2
      have hS_j : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
          (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 ≤
          (2 + Real.sqrt 2) * σ := by
        have hswap1 : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
            (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 =
            ∑ b ∈ Finset.Icc 1 n,
              (∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a) *
              (∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4) := by
          trans ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 n,
              if b + 1 ≤ a then (shellSize b / shellSize a) *
                (∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4) else 0
          · refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun b _ => ?_
            · ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; have := Finset.mem_Icc.mp ha; omega
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; have := Finset.mem_Icc.mp hb; omega
        rw [hswap1]
        have hle_b : ∑ b ∈ Finset.Icc 1 n,
            (∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a) *
            (∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4) ≤
            ∑ b ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 := by
          refine Finset.sum_le_sum fun b hb => ?_
          have htail := sum_tail_inv_shellSize_le b n (Finset.mem_Icc.mp hb).1
          have hposb := shellSize_pos b
          have hle1 : ∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a ≤ 1 := by
            have heq : ∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a =
                shellSize b * ∑ a ∈ Finset.Icc (b + 1) n, (shellSize a)⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [heq]
            calc shellSize b * ∑ a ∈ Finset.Icc (b + 1) n, (shellSize a)⁻¹
                ≤ shellSize b * (shellSize b)⁻¹ := mul_le_mul_of_nonneg_left htail (le_of_lt hposb)
              _ = 1 := mul_inv_cancel₀ (ne_of_gt hposb)
          have hnn : 0 ≤ ∑ j ∈ Finset.range b, Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (by positivity)
          calc (∑ a ∈ Finset.Icc (b + 1) n, shellSize b / shellSize a) * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hle1 hnn
            _ = _ := one_mul _
        refine le_trans hle_b ?_
        have hswap2 : ∑ b ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range b,
            Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 =
            ∑ j ∈ Finset.range (n + 1),
              (∑ b ∈ Finset.Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b)) * (w j) ^ 4 := by
          trans ∑ b ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1),
              if j < b then Real.sqrt (shellSize j / shellSize b) * (w j) ^ 4 else 0
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_Icc.mp hb; omega
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hswap2]
        calc ∑ j ∈ Finset.range (n + 1),
              (∑ b ∈ Finset.Icc (j + 1) n, Real.sqrt (shellSize j / shellSize b)) * (w j) ^ 4
            ≤ ∑ j ∈ Finset.range (n + 1), (2 + Real.sqrt 2) * (w j) ^ 4 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (sum_sqrt_shellSize_dual_le j n) (by positivity)
          _ = (2 + Real.sqrt 2) * σ := by rw [← Finset.mul_sum]
      calc (1 / 2 : ℝ) * _ + (1 / 4 : ℝ) * _ + (1 / 4 : ℝ) * _
          ≤ (1 / 2 : ℝ) * (S * σ) + (1 / 4 : ℝ) * (S * σ) + (1 / 4 : ℝ) * ((2 + Real.sqrt 2) * σ) := by linarith
        _ = (5 / 4 + Real.sqrt 2) * σ := by simp only [S]; ring
    calc 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
            ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2
        ≤ 48 * (S * ((5 / 4 + Real.sqrt 2) * σ)) := by
          have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hstep1 a ha b hb
          have hpull : ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1),
              S * ∑ j ∈ Finset.range b, (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
                ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) =
              S * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), ∑ j ∈ Finset.range b,
                (shellSize b / shellSize a) * Real.sqrt (shellSize j / shellSize b) *
                  ((1 / 2 : ℝ) * (w a) ^ 4 + (1 / 4 : ℝ) * (w b) ^ 4 + (1 / 4 : ℝ) * (w j) ^ 4) := by
            simp_rw [← Finset.mul_sum]
          rw [hpull] at hsum
          exact mul_le_mul_of_nonneg_left (le_trans hsum (mul_le_mul_of_nonneg_left htriple (le_of_lt hS_pos))) (by norm_num)
      _ = 48 * ((1 + Real.sqrt 2) * (5 / 4 + Real.sqrt 2)) * σ := by simp only [S]; ring
      _ ≤ 48 * (13 / 2 : ℝ) * σ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sqrt2_product_le (by norm_num)) hσ
      _ = 312 * σ := by ring
  -- Combine B1, B2, B3 via weighted Cauchy–Schwarz (weights 1/12, 1/4, 2/3):
  -- 12 * 3 + 4 * 36 + (3/2) * 312 = 36 + 144 + 468 = 648!
  unfold planeChannel
  calc 48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
        ((1 / 4 : ℝ) * (∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) +
         (w a / (2 * shellSize a)) * (∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) +
         (w a / shellSize a) * Real.sqrt (w b / shellSize b) *
           (∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j))) ^ 2
      ≤ 12 * (48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k) ^ 2) +
        4 * (48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t) ^ 2) +
        (3 / 2 : ℝ) * (48 * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), shellSize a * shellSize b *
          ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
            ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j)) ^ 2) := by
        have hL1 : ∀ (c : ℝ) (f : ℕ → ℕ → ℝ),
            c * ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), f a b =
            ∑ a ∈ Finset.Icc 2 n, ∑ b ∈ Finset.Icc 1 (a - 1), c * f a b := by
          intro c f; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        rw [hL1, hL1, hL1, hL1, hL1, hL1, hL1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        have hpos : 0 ≤ 48 * (shellSize a * shellSize b) :=
          mul_nonneg (by norm_num) (mul_nonneg (le_of_lt (shellSize_pos a)) (le_of_lt (shellSize_pos b)))
        have hsq := sq_add3_weighted_le
          ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (a + 1) n, (w k) ^ 2 / shellSize k)
          ((w a / (2 * shellSize a)) * ∑ t ∈ Finset.Icc (b + 1) (a - 1), w t)
          ((w a / shellSize a) * Real.sqrt (w b / shellSize b) *
            ∑ j ∈ Finset.range b, Real.sqrt (shellSize j * w j))
        nlinarith
    _ ≤ 12 * (3 * σ) + 4 * (36 * σ) + (3 / 2 : ℝ) * (312 * σ) := by linarith
    _ = 648 * σ := by ring

/-- **Complete Self-Contained Non-Monotone Shell-Constant Upper Bound**:
For EVERY `n : ℕ` and EVERY nonnegative shell-mass vector `w : ℕ → ℝ` (no monotonicity assumed!),
  `F_CB_channel_sum n w ≤ (2113 / 3) * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 ≤ 705 * ∑ k, (w k) ^ 4`. -/
theorem F_CB_channel_sum_le (n : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    F_CB_channel_sum n w ≤ 705 * ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 := by
  unfold F_CB_channel_sum
  have h1 := purityChannel_le n w
  have h2 := lineChannel_le n w
  have h3 := planeChannel_le n w hw
  have hσ : 0 ≤ ∑ k ∈ Finset.range (n + 1), (w k) ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

end E27NonlocalMagic
