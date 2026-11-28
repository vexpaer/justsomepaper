import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Real Dynamics and Sequence Realizability in Hida's Additive Variant of Euclid

This file formalizes complete answers to the open questions posed in Section 4 of
Takanori Hida, *An Additive Variant of the Game Euclid*, INTEGERS 26 (2026), #G5
(published November 23, 2026; https://math.colgate.edu/~integers/aag5/aag5.pdf).
-/

open MeasureTheory Set Filter Topology

namespace AdditiveEuclidReal

/-! ### 1. Core Definitions: State Space `XR`, Dynamics, and Terminating Set `E` -/

/-- The real state space `X_ℝ = {(x₁, x₂) ∈ ℝ² | 1 > x₁ ≥ x₂ ≥ 0}`. -/
def XR : Set (ℝ × ℝ) := {p | p.1 < 1 ∧ p.2 ≤ p.1 ∧ 0 ≤ p.2}

/-- The multiplier `a(x₁, x₂) = ⌈(1 - x₁) / x₂⌉` for `x₂ > 0`. -/
noncomputable def stepMult (x₁ x₂ : ℝ) : ℕ := Int.toNat ⌈(1 - x₁) / x₂⌉

/-- One round of the additive Euclid dynamics: `(x₁, x₂) ↦ (x₂, x₁ + a₁ x₂ - 1)` when `x₂ > 0`,
and fixed when `x₂ = 0`. -/
noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 = 0 then p
  else (p.2, p.1 + (stepMult p.1 p.2 : ℝ) * p.2 - 1)

/-- The `k`-th iterate `(x_{k+1}, x_{k+2})` of the dynamics starting from `p = (x₁, x₂)`. -/
noncomputable def traj (p : ℝ × ℝ) (k : ℕ) : ℝ × ℝ := step^[k] p

/-- The associated sequence `a_k` (0-indexed: `a_0 = a₁, a_1 = a₂, ...`). -/
noncomputable def assocSeq (p : ℝ × ℝ) (k : ℕ) : ℕ :=
  stepMult (traj p k).1 (traj p k).2

/-- The set `E ⊆ X_ℝ` of positions from which the game eventually terminates. -/
def E : Set (ℝ × ℝ) := {p ∈ XR | ∃ k : ℕ, (traj p k).2 = 0}

/-- Rational pairs `ℚ² ⊂ ℝ²`. -/
def Q2 : Set (ℝ × ℝ) := {p | ∃ q₁ q₂ : ℚ, p = ((q₁ : ℝ), (q₂ : ℝ))}

/-- Irrational terminating positions `E \ ℚ²`. -/
def E_irrat : Set (ℝ × ℝ) := E \ Q2

/-! ### 2. Basic Properties of `stepMult`, `step`, `traj`, and `assocSeq` -/

lemma stepMult_pos {x₁ x₂ : ℝ} (h1 : x₁ < 1) (h2 : 0 < x₂) : 1 ≤ stepMult x₁ x₂ := by
  have hpos : (0 : ℝ) < (1 - x₁) / x₂ := div_pos (by linarith) h2
  have hceil : (1 : ℤ) ≤ ⌈(1 - x₁) / x₂⌉ := Int.ceil_pos.mpr hpos
  unfold stepMult
  omega

lemma stepMult_cast {x₁ x₂ : ℝ} (h1 : x₁ < 1) (h2 : 0 < x₂) :
    (stepMult x₁ x₂ : ℝ) = (⌈(1 - x₁) / x₂⌉ : ℝ) := by
  have hpos : (0 : ℝ) < (1 - x₁) / x₂ := div_pos (by linarith) h2
  have hceil : (0 : ℤ) ≤ ⌈(1 - x₁) / x₂⌉ := le_of_lt (Int.ceil_pos.mpr hpos)
  unfold stepMult
  exact_mod_cast Int.toNat_of_nonneg hceil

lemma stepMult_bounds {x₁ x₂ : ℝ} (h1 : x₁ < 1) (h2 : 0 < x₂) :
    0 ≤ x₁ + (stepMult x₁ x₂ : ℝ) * x₂ - 1 ∧
    x₁ + (stepMult x₁ x₂ : ℝ) * x₂ - 1 < x₂ := by
  rw [stepMult_cast h1 h2]
  have hle : (1 - x₁) / x₂ ≤ (⌈(1 - x₁) / x₂⌉ : ℝ) := Int.le_ceil _
  have hlt : (⌈(1 - x₁) / x₂⌉ : ℝ) < (1 - x₁) / x₂ + 1 := Int.ceil_lt_add_one _
  have hmul1 : 1 - x₁ ≤ (⌈(1 - x₁) / x₂⌉ : ℝ) * x₂ := (div_le_iff₀ h2).mp hle
  have hmul2 : (⌈(1 - x₁) / x₂⌉ : ℝ) * x₂ < (1 - x₁) + x₂ := by
    have := mul_lt_mul_of_pos_right hlt h2
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h2), one_mul] at this
    exact this
  constructor <;> linarith

lemma stepMult_unique {x₁ x₂ : ℝ} {a : ℕ} (h2 : 0 < x₂)
    (hlo : 0 ≤ x₁ + (a : ℝ) * x₂ - 1) (hhi : x₁ + (a : ℝ) * x₂ - 1 < x₂) :
    stepMult x₁ x₂ = a := by
  have hdiv1 : (1 - x₁) / x₂ ≤ (a : ℝ) := (div_le_iff₀ h2).mpr (by linarith)
  have hdiv2 : (a : ℝ) - 1 < (1 - x₁) / x₂ := (lt_div_iff₀ h2).mpr (by linarith)
  have hceil : ⌈(1 - x₁) / x₂⌉ = (a : ℤ) := by
    rw [Int.ceil_eq_iff]
    exact ⟨by exact_mod_cast hdiv2, by exact_mod_cast hdiv1⟩
  unfold stepMult
  rw [hceil]
  exact Int.toNat_natCast a

lemma step_in_XR {p : ℝ × ℝ} (hp : p ∈ XR) : step p ∈ XR := by
  rcases hp with ⟨h1, h2, h3⟩
  unfold step
  split_ifs with h0
  · exact ⟨h1, h2, h3⟩
  · have hpos : 0 < p.2 := lt_of_le_of_ne h3 (Ne.symm h0)
    have hb := stepMult_bounds h1 hpos
    exact ⟨lt_of_le_of_lt h2 h1, le_of_lt hb.2, hb.1⟩

lemma traj_succ (p : ℝ × ℝ) (k : ℕ) : traj p (k + 1) = step (traj p k) :=
  Function.iterate_succ_apply' step k p

lemma traj_in_XR {p : ℝ × ℝ} (hp : p ∈ XR) (k : ℕ) : traj p k ∈ XR := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [traj_succ]
    exact step_in_XR ih

lemma traj_fst_succ {p : ℝ × ℝ} {k : ℕ} (hne : (traj p k).2 ≠ 0) :
    (traj p (k + 1)).1 = (traj p k).2 := by
  rw [traj_succ]; unfold step; simp [hne]

lemma traj_snd_succ {p : ℝ × ℝ} {k : ℕ} (hne : (traj p k).2 ≠ 0) :
    (traj p (k + 1)).2 = (traj p k).1 + (assocSeq p k : ℝ) * (traj p k).2 - 1 := by
  rw [traj_succ]; unfold step assocSeq; simp [hne]

/-- For any non-terminating position `p ∈ XR \ E`, `x_k` is strictly decreasing
and `assocSeq p` is weakly increasing (`a_k ≤ a_{k+1}`). -/
theorem nonterm_strict_decr_and_mono {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) :
    (∀ k, 0 < (traj p k).2) ∧
    (∀ k, (traj p (k + 1)).2 < (traj p k).2) ∧
    (∀ k, 1 ≤ assocSeq p k) ∧
    (∀ k, assocSeq p k ≤ assocSeq p (k + 1)) := by
  have hne : ∀ k, (traj p k).2 ≠ 0 := fun k h0 => hnt ⟨hp, k, h0⟩
  have hpos : ∀ k, 0 < (traj p k).2 := fun k =>
    lt_of_le_of_ne (traj_in_XR hp k).2.2 (Ne.symm (hne k))
  have hdecr : ∀ k, (traj p (k + 1)).2 < (traj p k).2 := by
    intro k
    rw [traj_snd_succ (hne k)]
    exact (stepMult_bounds (traj_in_XR hp k).1 (hpos k)).2
  have ha_pos : ∀ k, 1 ≤ assocSeq p k := fun k =>
    stepMult_pos (traj_in_XR hp k).1 (hpos k)
  have ha_mono : ∀ k, assocSeq p k ≤ assocSeq p (k + 1) := by
    intro k
    by_contra hlt
    push Not at hlt
    have hle : (assocSeq p (k + 1) : ℝ) ≤ (assocSeq p k : ℝ) - 1 := by
      have : assocSeq p (k + 1) + 1 ≤ assocSeq p k := hlt
      have h1 : (assocSeq p (k + 1) : ℝ) + 1 ≤ (assocSeq p k : ℝ) := by exact_mod_cast this
      linarith
    have h1 := traj_snd_succ (hne (k + 1))
    have h2 := traj_fst_succ (hne k)
    have hpos2 : 0 < (traj p (k + 2)).2 := hpos (k + 2)
    have hpos1 : 0 < (traj p (k + 1)).2 := hpos (k + 1)
    have hxk_le : (traj p k).2 ≤ (traj p k).1 := (traj_in_XR hp k).2.1
    have hxk1_lt : (traj p (k + 1)).2 < (traj p k).2 := hdecr k
    have ha_k_ub : (traj p k).1 + ((assocSeq p k : ℝ) - 1) * (traj p k).2 < 1 := by
      have hceil : (assocSeq p k : ℝ) < (1 - (traj p k).1) / (traj p k).2 + 1 := by
        unfold assocSeq
        rw [stepMult_cast (traj_in_XR hp k).1 (hpos k)]
        exact Int.ceil_lt_add_one _
      have := mul_lt_mul_of_pos_right
        (by linarith : (assocSeq p k : ℝ) - 1 < (1 - (traj p k).1) / (traj p k).2) (hpos k)
      rw [div_mul_cancel₀ _ (ne_of_gt (hpos k))] at this
      linarith
    have ha_nonneg : (0 : ℝ) ≤ (assocSeq p k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (assocSeq p k : ℝ) := by exact_mod_cast ha_pos k
      linarith
    have hmul : (assocSeq p (k + 1) : ℝ) * (traj p (k + 1)).2 ≤
        ((assocSeq p k : ℝ) - 1) * (traj p k).2 := by
      calc (assocSeq p (k + 1) : ℝ) * (traj p (k + 1)).2
          ≤ ((assocSeq p k : ℝ) - 1) * (traj p (k + 1)).2 :=
            mul_le_mul_of_nonneg_right hle (le_of_lt hpos1)
        _ ≤ ((assocSeq p k : ℝ) - 1) * (traj p k).2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hxk1_lt) ha_nonneg
    linarith
  exact ⟨hpos, hdecr, ha_pos, ha_mono⟩

/-! ### 3. Unboundedness & Limit Zero for Non-Terminating Positions (Hida Q5) -/

lemma nonterm_x_lt_inv_a {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) (k : ℕ) :
    (assocSeq p k : ℝ) * (traj p k).2 < 1 := by
  obtain ⟨hpos, hdecr, _, _⟩ := nonterm_strict_decr_and_mono hp hnt
  have h1 := traj_snd_succ (ne_of_gt (hpos k))
  have hle : (traj p k).2 ≤ (traj p k).1 := (traj_in_XR hp k).2.1
  have hlt : (traj p (k + 1)).2 < (traj p k).2 := hdecr k
  linarith

/-- Theorem (Unboundedness): Every non-terminating position has an unbounded associated sequence. -/
theorem nonterm_unbounded {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) :
    ∀ M : ℕ, ∃ k : ℕ, M < assocSeq p k := by
  obtain ⟨hpos, hdecr, ha_pos, ha_mono⟩ := nonterm_strict_decr_and_mono hp hnt
  have hne : ∀ k, (traj p k).2 ≠ 0 := fun k => ne_of_gt (hpos k)
  by_contra hbdd
  push Not at hbdd
  obtain ⟨M, hM⟩ := hbdd
  have hev : ∃ K c, ∀ k ≥ K, assocSeq p k = c := by
    suffices h : ∀ d K, (∀ k ≥ K, assocSeq p k ≤ assocSeq p K + d) →
        ∃ K' ≥ K, ∀ k ≥ K', assocSeq p k = assocSeq p K' by
      obtain ⟨K', _, hK'⟩ := h M 0 (fun k _ => by have := hM k; omega)
      exact ⟨K', assocSeq p K', hK'⟩
    intro d
    induction d with
    | zero =>
      intro K hK
      refine ⟨K, le_rfl, fun k hk => le_antisymm (by simpa using hK k hk) ?_⟩
      clear hK
      induction hk with
      | refl => exact le_rfl
      | step _ ih => exact le_trans ih (ha_mono _)
    | succ d ih =>
      intro K hK
      by_cases hall : ∀ k ≥ K, assocSeq p k ≤ assocSeq p K
      · refine ⟨K, le_rfl, fun k hk => le_antisymm (hall k hk) ?_⟩
        clear hall hK
        induction hk with
        | refl => exact le_rfl
        | step _ ih' => exact le_trans ih' (ha_mono _)
      · push Not at hall
        obtain ⟨K1, hK1_ge, hK1_gt⟩ := hall
        obtain ⟨K', hK'_ge, hK'⟩ := ih K1 (fun k hk => by
          have := hK k (le_trans hK1_ge hk); omega)
        exact ⟨K', le_trans hK1_ge hK'_ge, hK'⟩
  obtain ⟨K, c, hc⟩ := hev
  set eps : ℝ := 1 - (c : ℝ) * (traj p K).2
  have heps : 0 < eps := by
    have hlt := nonterm_x_lt_inv_a hp hnt K
    rw [hc K le_rfl] at hlt
    dsimp [eps]; linarith
  have hdrop : ∀ m : ℕ, (traj p (K + 2 * m)).1 ≤ (traj p K).1 - (m : ℝ) * eps := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdecr_le : ∀ j ≥ K, (traj p j).2 ≤ (traj p K).2 := by
        intro j hj
        induction hj with
        | refl => exact le_rfl
        | step _ ih' => exact le_trans (le_of_lt (hdecr _)) ih'
      have hstep2 : (traj p (K + 2 * m + 2)).1 =
          (traj p (K + 2 * m)).1 + (c : ℝ) * (traj p (K + 2 * m)).2 - 1 := by
        rw [traj_fst_succ (hne (K + 2 * m + 1)), traj_snd_succ (hne (K + 2 * m)),
          hc (K + 2 * m) (by omega)]
      have hle_x : (traj p (K + 2 * m)).2 ≤ (traj p K).2 := hdecr_le (K + 2 * m) (by omega)
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
      have hmul : (c : ℝ) * (traj p (K + 2 * m)).2 ≤ (c : ℝ) * (traj p K).2 :=
        mul_le_mul_of_nonneg_left hle_x hc_nn
      have hidx : K + 2 * (m + 1) = K + 2 * m + 2 := by omega
      rw [hidx, hstep2]
      push_cast
      dsimp [eps] at ih ⊢
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((traj p K).1 / eps)
  have hneg : (traj p (K + 2 * m)).1 < 0 := by
    have hd := hdrop m
    have hmul : (traj p K).1 < (m : ℝ) * eps := (div_lt_iff₀ heps).mp hm
    linarith
  have hnn : 0 ≤ (traj p (K + 2 * m)).1 :=
    le_trans (traj_in_XR hp (K + 2 * m)).2.2 (traj_in_XR hp (K + 2 * m)).2.1
  linarith

/-- Corollary: For every non-terminating position, `x_k → 0`. -/
theorem nonterm_tendsto_zero {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, (traj p k).2 < ε := by
  intro ε hε
  obtain ⟨hpos, hdecr, _, _⟩ := nonterm_strict_decr_and_mono hp hnt
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK⟩ := nonterm_unbounded hp hnt M
  refine ⟨K, fun k hk => ?_⟩
  have hle : (traj p k).2 ≤ (traj p K).2 := by
    induction hk with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (le_of_lt (hdecr _)) ih
  have h1 := nonterm_x_lt_inv_a hp hnt K
  have hMa : (1 / ε : ℝ) < (assocSeq p K : ℝ) := by
    have : (M : ℝ) < (assocSeq p K : ℝ) := by exact_mod_cast hK
    linarith
  have ha_pos : (0 : ℝ) < (assocSeq p K : ℝ) := lt_trans (div_pos one_pos hε) hMa
  have hltK : (traj p K).2 < ε := by
    have h2 : (traj p K).2 < 1 / (assocSeq p K : ℝ) := (lt_div_iff₀' ha_pos).mpr h1
    have h3 : 1 / (assocSeq p K : ℝ) < ε := by
      rw [div_lt_iff₀ ha_pos]
      have := (div_lt_iff₀ hε).mp hMa
      linarith
    exact lt_trans h2 h3
  exact lt_of_le_of_lt hle hltK

/-- Corollary (Answers Hida Q5): No bounded sequence of positive integers is realizable. -/
theorem bounded_seq_not_realizable (a : ℕ → ℕ) (M : ℕ) (hbdd : ∀ k, a k ≤ M) :
    ¬∃ p ∈ XR, p ∉ E ∧ assocSeq p = a := by
  rintro ⟨p, hp, hnt, rfl⟩
  obtain ⟨k, hk⟩ := nonterm_unbounded hp hnt M
  exact absurd (hbdd k) (not_le_of_gt hk)

/-! ### 4. Strictly Increasing Sequences Need Not Be Realizable -/

/-- Theorem: No non-terminating position has associated sequence beginning `(1, 2, c, c + 1, ...)`
for any `c ≥ 12`. -/
theorem strictly_increasing_not_realizable (c : ℕ) (hc : 12 ≤ c) :
    ¬∃ p ∈ XR, p ∉ E ∧
      assocSeq p 0 = 1 ∧ assocSeq p 1 = 2 ∧ assocSeq p 2 = c ∧ assocSeq p 3 = c + 1 := by
  rintro ⟨p, hp, hnt, ha0, ha1, ha2, ha3⟩
  obtain ⟨hpos, hdecr, _, _⟩ := nonterm_strict_decr_and_mono hp hnt
  have hne : ∀ k, (traj p k).2 ≠ 0 := fun k => ne_of_gt (hpos k)
  set x1 := p.1
  set x2 := p.2
  set x3 := (traj p 1).2
  set x4 := (traj p 2).2
  set x5 := (traj p 3).2
  set x6 := (traj p 4).2
  have hx1_ge : x2 ≤ x1 := hp.2.1
  have hx3 : x3 = x1 + x2 - 1 := by
    have := traj_snd_succ (hne 0); rw [ha0] at this; simpa [x1, x2, x3, traj] using this
  have hx4 : x4 = x2 + 2 * x3 - 1 := by
    have := traj_snd_succ (hne 1); rw [traj_fst_succ (hne 0), ha1] at this
    simpa [x2, x3, x4, traj] using this
  have hx5 : x5 = x3 + (c : ℝ) * x4 - 1 := by
    have := traj_snd_succ (hne 2); rw [traj_fst_succ (hne 1), ha2] at this
    simpa [x3, x4, x5] using this
  have hx6 : x6 = x4 + ((c : ℝ) + 1) * x5 - 1 := by
    have := traj_snd_succ (hne 3); rw [traj_fst_succ (hne 2), ha3] at this
    push_cast at this
    simpa [x4, x5, x6] using this
  have hx5_lt_x4 : x5 < x4 := hdecr 2
  have hx6_pos : 0 < x6 := hpos 4
  have hx5_ub : ((c : ℝ) + 1) * x5 < 1 := by
    have h := nonterm_x_lt_inv_a hp hnt 3
    rw [ha3] at h; push_cast at h; exact h
  have hc_real : (12 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hrel : 0 ≤ 4 + 5 * x5 - (5 * (c : ℝ) + 2) * x4 := by linarith
  have hx4_lb : 1 < ((c : ℝ) + 2) * x4 := by nlinarith
  nlinarith

/-! ### 5. Backward Affine Characterization, Borel Measurability, and Measure Zero (Hida Q1 & Q2) -/

/-- Backward affine map for a finite sequence `l = [a₁, ..., a_k]` of multipliers,
mapping the final remainder `t = x_{k+1}` back to `(x₁(t), x₂(t))`. -/
def backAffine : List ℕ → ℝ → ℝ × ℝ
  | [], t => (t, 0)
  | a :: rest, t =>
    let q := backAffine rest t
    (1 - (a : ℝ) * q.1 + q.2, q.1)

/-- Integer affine coefficients `(m₁, b₁, m₂, b₂)` of `backAffine l t = (m₁*t + b₁, m₂*t + b₂)`. -/
def backCoeffs : List ℕ → ℤ × ℤ × ℤ × ℤ
  | [] => (1, 0, 0, 0)
  | a :: rest =>
    let (m1, b1, m2, b2) := backCoeffs rest
    (-(a : ℤ) * m1 + m2, 1 - (a : ℤ) * b1 + b2, m1, b1)

lemma backAffine_eq_coeffs (l : List ℕ) (t : ℝ) :
    let c := backCoeffs l
    backAffine l t = ((c.1 : ℝ) * t + (c.2.1 : ℝ), (c.2.2.1 : ℝ) * t + (c.2.2.2 : ℝ)) := by
  induction l with
  | nil => simp [backAffine, backCoeffs]
  | cons a rest ih =>
    simp only [backAffine, backCoeffs]
    rw [ih]
    ext <;> push_cast <;> ring

lemma backCoeffs_slope_ne_zero (l : List ℕ) (hpos : ∀ a ∈ l, 1 ≤ a) :
    (backCoeffs l).1 ≠ 0 := by
  suffices h : (backCoeffs l).1 ≠ 0 ∧ (backCoeffs l).1 * (backCoeffs l).2.2.1 ≤ 0 from h.1
  induction l with
  | nil => simp [backCoeffs]
  | cons a rest ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    obtain ⟨hm1_ne, hprod⟩ := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [backCoeffs]
    set m1 := (backCoeffs rest).1
    set m2 := (backCoeffs rest).2.2.1
    have hsq : 1 ≤ m1 * m1 := by rcases lt_or_gt_of_ne hm1_ne with h | h <;> nlinarith
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hnew_prod : (-(a : ℤ) * m1 + m2) * m1 ≤ 0 := by nlinarith
    have hnew_ne : -(a : ℤ) * m1 + m2 ≠ 0 := by
      intro h0
      have : (-(a : ℤ) * m1 + m2) * m1 = 0 := by rw [h0, zero_mul]
      nlinarith
    exact ⟨hnew_ne, hnew_prod⟩

/-- Validity predicate for `backAffine l t` to generate an exact terminating trajectory of length
`l.length` with multipliers `l`. -/
def backValid : List ℕ → ℝ → Prop
  | [], t => 0 ≤ t ∧ t < 1
  | a :: rest, t =>
    1 ≤ a ∧
    backValid rest t ∧
    let q := backAffine rest t
    0 < q.1 ∧ (1 - (a : ℝ) * q.1 + q.2) < 1 ∧ q.1 ≤ 1 - (a : ℝ) * q.1 + q.2 ∧ q.2 < q.1

lemma backValid_terminates (l : List ℕ) (t : ℝ) (hv : backValid l t) :
    backAffine l t ∈ XR ∧ (traj (backAffine l t) l.length).2 = 0 := by
  induction l with
  | nil =>
    rcases hv with ⟨h0, h1⟩
    exact ⟨⟨h1, h0, le_rfl⟩, rfl⟩
  | cons a rest ih =>
    rcases hv with ⟨_, hrest, hq1_pos, hx1_lt, hx1_ge, hq2_lt⟩
    obtain ⟨hq_in, hq_term⟩ := ih hrest
    set q := backAffine rest t
    have hx_in : backAffine (a :: rest) t ∈ XR := by
      refine ⟨hx1_lt, hx1_ge, le_of_lt hq1_pos⟩
    have hstep : step (backAffine (a :: rest) t) = q := by
      unfold step
      have hne : (backAffine (a :: rest) t).2 ≠ 0 := ne_of_gt hq1_pos
      simp only [hne, ↓reduceIte]
      have hmult : stepMult (1 - (a : ℝ) * q.1 + q.2) q.1 = a := by
        apply stepMult_unique hq1_pos
        · linarith [hq_in.2.2]
        · linarith
      simp only [backAffine]
      rw [hmult]
      ext <;> [rfl; ring]
    refine ⟨hx_in, ?_⟩
    simp only [List.length_cons, traj, Function.iterate_succ_apply]
    rw [hstep]
    exact hq_term

lemma terminating_iff_backValid {p : ℝ × ℝ} :
    p ∈ E ↔ ∃ (l : List ℕ) (t : ℝ), backValid l t ∧ p = backAffine l t := by
  constructor
  · rintro ⟨hp, k, hk⟩
    induction k generalizing p with
    | zero =>
      refine ⟨[], p.1, ⟨le_trans hp.2.2 hp.2.1, hp.1⟩, ?_⟩
      simp only [backAffine]
      ext <;> [rfl; exact hk]
    | succ k ih =>
      by_cases hp0 : p.2 = 0
      · refine ⟨[], p.1, ⟨le_trans hp.2.2 hp.2.1, hp.1⟩, ?_⟩
        simp only [backAffine]
        ext <;> [rfl; exact hp0]
      · have hstep_in : step p ∈ XR := step_in_XR hp
        have hk' : (traj (step p) k).2 = 0 := by
          simpa [traj, Function.iterate_succ_apply] using hk
        obtain ⟨l, t, hvl, hrec⟩ := ih hstep_in hk'
        have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp.2.2 (Ne.symm hp0)
        set a := stepMult p.1 p.2
        have ha_pos : 1 ≤ a := stepMult_pos hp.1 hp2_pos
        have hb := stepMult_bounds hp.1 hp2_pos
        have hq_eq : backAffine l t = (p.2, p.1 + (a : ℝ) * p.2 - 1) := by
          rw [← hrec]; unfold step; simp [hp0, a]
        have hback_eq : backAffine (a :: l) t = p := by
          simp only [backAffine, hq_eq]
          ext <;> ring
        refine ⟨a :: l, t, ?_, hback_eq.symm⟩
        refine ⟨ha_pos, hvl, ?_, ?_, ?_, ?_⟩
        · rw [hq_eq]; exact hp2_pos
        · rw [hq_eq]; dsimp only; linarith [hp.1]
        · rw [hq_eq]; dsimp only; linarith [hp.2.1]
        · rw [hq_eq]; exact hb.2
  · rintro ⟨l, t, hv, rfl⟩
    obtain ⟨hin, hterm⟩ := backValid_terminates l t hv
    exact ⟨hin, l.length, hterm⟩

lemma backValid_pos (l : List ℕ) (t : ℝ) (hv : backValid l t) : ∀ a ∈ l, 1 ≤ a := by
  induction l with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons a rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hv.1
    · exact ih hv.2.1 x hx'

/-- Every affine graph `{(x, m * x + b)}` in `ℝ²` is Borel measurable and has 2D Lebesgue measure 0. -/
lemma graph_line_measurable_and_volume_zero (m b : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.2 = m * p.1 + b} ∧
    volume {p : ℝ × ℝ | p.2 = m * p.1 + b} = 0 := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.2 = m * p.1 + b} :=
    isClosed_eq continuous_snd ((continuous_const.mul continuous_fst).add continuous_const)
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = m * p.1 + b} := hclosed.measurableSet
  refine ⟨hmeas, ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = m * p.1 + b}) = 0 := by
    intro x
    have heq : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = m * p.1 + b} = {m * x + b} := by
      ext y; simp
    rw [heq, Real.volume_singleton]
  simp only [hslice, lintegral_zero]

lemma backValid_measurableSet (l : List ℕ) : MeasurableSet {t : ℝ | backValid l t} := by
  induction l with
  | nil =>
    have heq : {t : ℝ | backValid [] t} = Ico 0 1 := by ext t; simp [backValid]
    rw [heq]; exact measurableSet_Ico
  | cons a rest ih =>
    have hcont1 : Continuous (fun t => (backAffine rest t).1) := by
      have : (fun t => (backAffine rest t).1) =
          fun t => ((backCoeffs rest).1 : ℝ) * t + ((backCoeffs rest).2.1 : ℝ) := by
        ext t; rw [backAffine_eq_coeffs]
      rw [this]; fun_prop
    have hcont2 : Continuous (fun t => (backAffine rest t).2) := by
      have : (fun t => (backAffine rest t).2) =
          fun t => ((backCoeffs rest).2.2.1 : ℝ) * t + ((backCoeffs rest).2.2.2 : ℝ) := by
        ext t; rw [backAffine_eq_coeffs]
      rw [this]; fun_prop
    have heq : {t : ℝ | backValid (a :: rest) t} =
        {t | 1 ≤ a} ∩ {t | backValid rest t} ∩
        {t | 0 < (backAffine rest t).1} ∩
        {t | 1 - (a : ℝ) * (backAffine rest t).1 + (backAffine rest t).2 < 1} ∩
        {t | (backAffine rest t).1 ≤ 1 - (a : ℝ) * (backAffine rest t).1 + (backAffine rest t).2} ∩
        {t | (backAffine rest t).2 < (backAffine rest t).1} := by
      ext t; simp [backValid, and_assoc]
    rw [heq]
    refine (((((MeasurableSet.const _).inter ih).inter ?_).inter ?_).inter ?_).inter ?_
    · exact (isOpen_lt continuous_const hcont1).measurableSet
    · exact (isOpen_lt ((continuous_const.sub (continuous_const.mul hcont1)).add hcont2)
        continuous_const).measurableSet
    · exact (isClosed_le hcont1 ((continuous_const.sub (continuous_const.mul hcont1)).add hcont2)).measurableSet
    · exact (isOpen_lt hcont2 hcont1).measurableSet

/-- Theorem (Answers Hida Q2): `E` is Borel measurable and has 2-dimensional Lebesgue measure zero. -/
theorem E_measurableSet_and_volume_zero : MeasurableSet E ∧ volume E = 0 := by
  have hE_eq : E = ⋃ (l : List ℕ), {p : ℝ × ℝ | ∃ t : ℝ, backValid l t ∧ p = backAffine l t} := by
    ext p; simp [terminating_iff_backValid]
  have hpiece : ∀ l : List ℕ,
      MeasurableSet {p : ℝ × ℝ | ∃ t : ℝ, backValid l t ∧ p = backAffine l t} ∧
      volume {p : ℝ × ℝ | ∃ t : ℝ, backValid l t ∧ p = backAffine l t} = 0 := by
    intro l
    by_cases hpos : ∀ a ∈ l, 1 ≤ a
    · set m1 : ℝ := ((backCoeffs l).1 : ℝ)
      set b1 : ℝ := ((backCoeffs l).2.1 : ℝ)
      set m2 : ℝ := ((backCoeffs l).2.2.1 : ℝ)
      set b2 : ℝ := ((backCoeffs l).2.2.2 : ℝ)
      have hm1_ne : m1 ≠ 0 := by
        dsimp only [m1]
        exact_mod_cast backCoeffs_slope_ne_zero l hpos
      have heq_set : {p : ℝ × ℝ | ∃ t : ℝ, backValid l t ∧ p = backAffine l t} =
          {p : ℝ × ℝ | p.2 = (m2 / m1) * p.1 + (b2 - (m2 / m1) * b1)} ∩
          {p : ℝ × ℝ | backValid l ((p.1 - b1) / m1)} := by
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨t, hvt, rfl⟩
          rw [backAffine_eq_coeffs]
          change (m2 * t + b2 = m2 / m1 * (m1 * t + b1) + (b2 - m2 / m1 * b1)) ∧
            backValid l (((m1 * t + b1) - b1) / m1)
          have ht : ((m1 * t + b1) - b1) / m1 = t := by field_simp [hm1_ne]; ring
          exact ⟨by field_simp [hm1_ne]; ring, by rw [ht]; exact hvt⟩
        · rintro ⟨hline, hvt⟩
          refine ⟨(p.1 - b1) / m1, hvt, ?_⟩
          rw [backAffine_eq_coeffs]
          change p = (m1 * ((p.1 - b1) / m1) + b1, m2 * ((p.1 - b1) / m1) + b2)
          ext
          · field_simp [hm1_ne]; ring
          · rw [hline]; field_simp [hm1_ne]; ring
      obtain ⟨hL_meas, hL_vol⟩ := graph_line_measurable_and_volume_zero (m2 / m1) (b2 - (m2 / m1) * b1)
      have hV_meas : MeasurableSet {p : ℝ × ℝ | backValid l ((p.1 - b1) / m1)} := by
        have hf : Continuous (fun p : ℝ × ℝ => (p.1 - b1) / m1) := by fun_prop
        exact (backValid_measurableSet l).preimage hf.measurable
      rw [heq_set]
      exact ⟨hL_meas.inter hV_meas, measure_mono_null Set.inter_subset_left hL_vol⟩
    · have hemp : {p : ℝ × ℝ | ∃ t : ℝ, backValid l t ∧ p = backAffine l t} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro t hvt _
        exact hpos (backValid_pos l t hvt)
      rw [hemp]; exact ⟨MeasurableSet.empty, measure_empty⟩
  rw [hE_eq]
  exact ⟨MeasurableSet.iUnion (fun l => (hpiece l).1),
    measure_iUnion_null (fun l => (hpiece l).2)⟩

/-- Corollary (Answers Hida Q2): `E \ ℚ²` is Borel measurable and has 2D Lebesgue measure zero. -/
theorem E_irrat_measurableSet_and_volume_zero :
    MeasurableSet E_irrat ∧ volume E_irrat = 0 := by
  have hQ2_cnt : Q2.Countable := by
    have hsurj : Q2 = Set.range (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := by
      ext p; simp [Q2, Prod.exists, eq_comm]
    rw [hsurj]
    exact Set.countable_range _
  obtain ⟨hEm, hEv⟩ := E_measurableSet_and_volume_zero
  exact ⟨hEm.diff hQ2_cnt.measurableSet, measure_mono_null Set.sdiff_subset hEv⟩

/-! ### 6. Density of `E \ ℚ²` in `X_ℝ` (Hida Q3) -/

/-- Every rational point in `X_ℝ` terminates (`X_ℚ ⊆ E`). -/
lemma rational_in_E {q₁ q₂ : ℚ} (hq1 : q₁ < 1) (hq2 : q₂ ≤ q₁) (hq3 : 0 ≤ q₂) :
    ((q₁ : ℝ), (q₂ : ℝ)) ∈ E := by
  have hp : ((q₁ : ℝ), (q₂ : ℝ)) ∈ XR := ⟨by dsimp; exact_mod_cast hq1, by dsimp; exact_mod_cast hq2, by dsimp; exact_mod_cast hq3⟩
  refine ⟨hp, ?_⟩
  -- Common positive integer denominator d = q₁.den * q₂.den
  set d : ℕ := q₁.den * q₂.den
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := Nat.mul_pos q₁.pos q₂.pos
    exact_mod_cast this
  have hint : ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ XR →
      (∃ m₁ : ℕ, p.1 = (m₁ : ℝ) / (d : ℝ)) →
      p.2 = (n : ℝ) / (d : ℝ) →
      ∃ k : ℕ, (traj p k).2 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp ⟨m1, hm1⟩ hn
      by_cases hn0 : n = 0
      · refine ⟨0, ?_⟩; simp [traj, hn, hn0]
      · have hp2_pos : 0 < p.2 := by
          rw [hn]; exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn0) hd_pos
        have hp2_ne : p.2 ≠ 0 := ne_of_gt hp2_pos
        set a := stepMult p.1 p.2
        have hb := stepMult_bounds hp.1 hp2_pos
        set m2_z : ℤ := (m1 : ℤ) + (a : ℤ) * (n : ℤ) - (d : ℤ)
        have hval : (step p).2 = (m2_z : ℝ) / (d : ℝ) := by
          unfold step; simp only [hp2_ne, ↓reduceIte]
          change p.1 + (a : ℝ) * p.2 - 1 = (m2_z : ℝ) / (d : ℝ)
          rw [hm1, hn]; push_cast [m2_z]; field_simp [ne_of_gt hd_pos]
        have hm2_nn : 0 ≤ m2_z := by
          have : (0 : ℝ) ≤ (m2_z : ℝ) / (d : ℝ) := by rw [← hval]; exact (step_in_XR hp).2.2
          have : (0 : ℝ) ≤ (m2_z : ℝ) := (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith)
          exact_mod_cast this
        have hm2_lt : m2_z < (n : ℤ) := by
          have : (m2_z : ℝ) / (d : ℝ) < (n : ℝ) / (d : ℝ) := by
            rw [← hval, ← hn]; unfold step; simp only [hp2_ne, ↓reduceIte]; exact hb.2
          have : (m2_z : ℝ) < (n : ℝ) := (div_lt_div_iff_of_pos_right hd_pos).mp this
          exact_mod_cast this
        set n' := Int.toNat m2_z
        have hn'_lt : n' < n := by omega
        have hn'_eq : (step p).2 = (n' : ℝ) / (d : ℝ) := by
          rw [hval]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hm2_nn).symm
        have hm1' : ∃ m₁' : ℕ, (step p).1 = (m₁' : ℝ) / (d : ℝ) := by
          refine ⟨n, ?_⟩; unfold step; rw [if_neg hp2_ne]; exact hn
        obtain ⟨k, hk⟩ := ih n' hn'_lt (step p) (step_in_XR hp) hm1' hn'_eq
        exact ⟨k + 1, by simpa [traj, Function.iterate_succ_apply] using hk⟩
  have h1_eq : (q₁ : ℝ) = ((Int.toNat (q₁.num * (q₂.den : ℤ)) : ℕ) : ℝ) / (d : ℝ) := by
    have hq1_nn : 0 ≤ q₁ := le_trans hq3 hq2
    have hnum_nn : 0 ≤ q₁.num := Rat.num_nonneg.mpr hq1_nn
    have hprod_nn : 0 ≤ q₁.num * (q₂.den : ℤ) := mul_nonneg hnum_nn (by positivity)
    rw [show ((Int.toNat (q₁.num * (q₂.den : ℤ)) : ℕ) : ℝ) = (q₁.num : ℝ) * (q₂.den : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hprod_nn]
    rw [show (d : ℝ) = (q₁.den : ℝ) * (q₂.den : ℝ) by exact_mod_cast rfl]
    rw [mul_div_mul_right _ _ (by exact_mod_cast ne_of_gt q₂.pos)]
    exact_mod_cast (Rat.num_div_den q₁).symm
  have h2_eq : (q₂ : ℝ) = ((Int.toNat (q₂.num * (q₁.den : ℤ)) : ℕ) : ℝ) / (d : ℝ) := by
    have hnum_nn : 0 ≤ q₂.num := Rat.num_nonneg.mpr hq3
    have hprod_nn : 0 ≤ q₂.num * (q₁.den : ℤ) := mul_nonneg hnum_nn (by positivity)
    rw [show ((Int.toNat (q₂.num * (q₁.den : ℤ)) : ℕ) : ℝ) = (q₂.num : ℝ) * (q₁.den : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hprod_nn]
    rw [show (d : ℝ) = (q₁.den : ℝ) * (q₂.den : ℝ) by exact_mod_cast rfl]
    rw [mul_comm (q₁.den : ℝ) (q₂.den : ℝ), mul_div_mul_right _ _ (by exact_mod_cast ne_of_gt q₁.pos)]
    exact_mod_cast (Rat.num_div_den q₂).symm
  exact hint (Int.toNat (q₂.num * (q₁.den : ℤ))) _ hp ⟨_, h1_eq⟩ h2_eq

/-- Strict variant of `backValid`: open set of `t` where `x₁(t) > x₂(t)` strictly. -/
def backValidStrict : List ℕ → ℝ → Prop
  | [], t => 0 < t ∧ t < 1
  | a :: rest, t =>
    1 ≤ a ∧
    backValidStrict rest t ∧
    let q := backAffine rest t
    0 < q.1 ∧ (1 - (a : ℝ) * q.1 + q.2) < 1 ∧ q.1 < 1 - (a : ℝ) * q.1 + q.2 ∧ q.2 < q.1

lemma backValidStrict_imp_backValid (l : List ℕ) (t : ℝ) (hv : backValidStrict l t) :
    backValid l t := by
  induction l with
  | nil => exact ⟨le_of_lt hv.1, hv.2⟩
  | cons a rest ih =>
    rcases hv with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, ih h2, h3, h4, le_of_lt h5, h6⟩

lemma backValidStrict_isOpen (l : List ℕ) : IsOpen {t : ℝ | backValidStrict l t} := by
  induction l with
  | nil =>
    have heq : {t : ℝ | backValidStrict [] t} = Ioo 0 1 := by ext t; simp [backValidStrict]
    rw [heq]; exact isOpen_Ioo
  | cons a rest ih =>
    have hcont1 : Continuous (fun t => (backAffine rest t).1) := by
      have : (fun t => (backAffine rest t).1) =
          fun t => ((backCoeffs rest).1 : ℝ) * t + ((backCoeffs rest).2.1 : ℝ) := by
        ext t; rw [backAffine_eq_coeffs]
      rw [this]; fun_prop
    have hcont2 : Continuous (fun t => (backAffine rest t).2) := by
      have : (fun t => (backAffine rest t).2) =
          fun t => ((backCoeffs rest).2.2.1 : ℝ) * t + ((backCoeffs rest).2.2.2 : ℝ) := by
        ext t; rw [backAffine_eq_coeffs]
      rw [this]; fun_prop
    have heq : {t : ℝ | backValidStrict (a :: rest) t} =
        {t | 1 ≤ a} ∩ {t | backValidStrict rest t} ∩
        {t | 0 < (backAffine rest t).1} ∩
        {t | 1 - (a : ℝ) * (backAffine rest t).1 + (backAffine rest t).2 < 1} ∩
        {t | (backAffine rest t).1 < 1 - (a : ℝ) * (backAffine rest t).1 + (backAffine rest t).2} ∩
        {t | (backAffine rest t).2 < (backAffine rest t).1} := by
      ext t; simp [backValidStrict, and_assoc]
    rw [heq]
    refine (((((isOpen_const (p := 1 ≤ a)).inter ih).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isOpen_lt continuous_const hcont1
    · exact isOpen_lt ((continuous_const.sub (continuous_const.mul hcont1)).add hcont2) continuous_const
    · exact isOpen_lt hcont1 ((continuous_const.sub (continuous_const.mul hcont1)).add hcont2)
    · exact isOpen_lt hcont2 hcont1

lemma strict_terminating_backValidStrict {p : ℝ × ℝ} (hp1 : p.1 < 1) (hp2 : p.2 < p.1) (hp3 : 0 < p.2) :
    ∀ k : ℕ, (traj p k).2 = 0 → ∃ (l : List ℕ) (t : ℝ), backValidStrict l t ∧ p = backAffine l t := by
  intro k
  induction k generalizing p with
  | zero => intro h0; simp [traj] at h0; linarith
  | succ k ih =>
    intro h0
    have hp : p ∈ XR := ⟨hp1, le_of_lt hp2, le_of_lt hp3⟩
    have hp2_ne : p.2 ≠ 0 := ne_of_gt hp3
    set a := stepMult p.1 p.2
    have ha_pos : 1 ≤ a := stepMult_pos hp1 hp3
    have hb := stepMult_bounds hp1 hp3
    have hstep_eq : step p = (p.2, p.1 + (a : ℝ) * p.2 - 1) := by
      unfold step; simp [hp2_ne, a]
    by_cases hnext0 : (step p).2 = 0
    · refine ⟨[a], p.2, ?_, ?_⟩
      · refine ⟨ha_pos, ⟨hp3, lt_trans hp2 hp1⟩, ?_, ?_, ?_, ?_⟩
        · simp [backAffine]; exact hp3
        · simp [backAffine]; rw [hstep_eq] at hnext0; dsimp only at hnext0; linarith
        · simp [backAffine]; rw [hstep_eq] at hnext0; dsimp only at hnext0; linarith
        · simp [backAffine]; exact hp3
      · simp [backAffine]; rw [hstep_eq] at hnext0; dsimp only at hnext0; ext <;> [linarith; rfl]
    · have hstep_in := step_in_XR hp
      have hs1 : (step p).1 < 1 := hstep_in.1
      have hs2 : (step p).2 < (step p).1 := by rw [hstep_eq]; exact hb.2
      have hs3 : 0 < (step p).2 := lt_of_le_of_ne hstep_in.2.2 (Ne.symm hnext0)
      have hk' : (traj (step p) k).2 = 0 := by
        simpa [traj, Function.iterate_succ_apply] using h0
      obtain ⟨l, t, hvl, hrec⟩ := ih hs1 hs2 hs3 hk'
      have hback_eq : backAffine (a :: l) t = p := by
        simp only [backAffine, ← hrec, hstep_eq]
        ext <;> ring
      refine ⟨a :: l, t, ?_, hback_eq.symm⟩
      refine ⟨ha_pos, hvl, ?_, ?_, ?_, ?_⟩
      · rw [← hrec, hstep_eq]; exact hp3
      · rw [← hrec, hstep_eq]; dsimp only; linarith
      · rw [← hrec, hstep_eq]; dsimp only; linarith
      · rw [← hrec, hstep_eq]; exact hb.2

/-- Theorem (Answers Hida Q3): `E \ ℚ²` is dense in `X_ℝ`. -/
theorem E_irrat_dense : ∀ p ∈ XR, ∀ ε > 0,
    ∃ q ∈ E_irrat, |q.1 - p.1| < ε ∧ |q.2 - p.2| < ε := by
  intro p hp ε hε
  -- Step 1: pick a strict rational point r = (q1, q2) with 0 < q2 < q1 < 1 within ε/2 of p
  have hlo1 : max 0 (p.1 - ε / 2) < min 1 (p.1 + ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]; rcases hp with ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn hlo1
  have hq1_lt1 : (q1 : ℝ) < 1 := lt_of_lt_of_le hq1_hi (min_le_left _ _)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1_lo
  have hq1_near : |(q1 : ℝ) - p.1| < ε / 2 := by
    rw [abs_lt]; constructor <;> linarith [le_max_right (0 : ℝ) (p.1 - ε / 2), min_le_right (1 : ℝ) (p.1 + ε / 2)]
  have hlo2 : max 0 (p.2 - ε / 2) < min (q1 : ℝ) (p.2 + ε / 2) := by
    simp only [lt_min_iff, max_lt_iff]; rcases hp with ⟨h1, h2, h3⟩
    refine ⟨⟨hq1_pos, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [le_max_right (0 : ℝ) (p.1 - ε / 2)]
  obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn hlo2
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq2_lo
  have hq2_lt_q1 : (q2 : ℝ) < (q1 : ℝ) := lt_of_lt_of_le hq2_hi (min_le_left _ _)
  have hq2_near : |(q2 : ℝ) - p.2| < ε / 2 := by
    rw [abs_lt]; constructor <;> linarith [le_max_right (0 : ℝ) (p.2 - ε / 2), min_le_right (q1 : ℝ) (p.2 + ε / 2)]
  -- Step 2: (q1, q2) ∈ E, so it lies in the open set backValidStrict l
  have hr_E : ((q1 : ℝ), (q2 : ℝ)) ∈ E :=
    rational_in_E (by exact_mod_cast hq1_lt1) (by exact_mod_cast le_of_lt hq2_lt_q1) (by exact_mod_cast le_of_lt hq2_pos)
  obtain ⟨_, k, hk⟩ := hr_E
  obtain ⟨l, t0, hvt0, hr_eq⟩ := strict_terminating_backValidStrict hq1_lt1 hq2_lt_q1 hq2_pos k hk
  -- Step 3: continuity of backAffine l + openness of backValidStrict l
  have hcont : Continuous (backAffine l) := by
    have : backAffine l = fun t =>
        (((backCoeffs l).1 : ℝ) * t + ((backCoeffs l).2.1 : ℝ),
         ((backCoeffs l).2.2.1 : ℝ) * t + ((backCoeffs l).2.2.2 : ℝ)) := by
      ext t <;> rw [backAffine_eq_coeffs]
    rw [this]; fun_prop
  have hopen_near : IsOpen {t : ℝ | backValidStrict l t ∧
      |(backAffine l t).1 - (q1 : ℝ)| < ε / 2 ∧ |(backAffine l t).2 - (q2 : ℝ)| < ε / 2} := by
    refine (backValidStrict_isOpen l).inter ?_
    refine (isOpen_lt ((continuous_fst.comp hcont).sub continuous_const).abs continuous_const).inter ?_
    exact isOpen_lt ((continuous_snd.comp hcont).sub continuous_const).abs continuous_const
  have ht0_mem : t0 ∈ {t : ℝ | backValidStrict l t ∧
      |(backAffine l t).1 - (q1 : ℝ)| < ε / 2 ∧ |(backAffine l t).2 - (q2 : ℝ)| < ε / 2} := by
    refine ⟨hvt0, ?_, ?_⟩
    · rw [← hr_eq]; simp [hε]
    · rw [← hr_eq]; simp [hε]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_near t0 ht0_mem
  obtain ⟨t, ht_irr, ht_lo, ht_hi⟩ := exists_irrational_btwn (show t0 < t0 + δ by linarith)
  have ht_in : t ∈ Metric.ball t0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hvt, hnear1, hnear2⟩ := hball ht_in
  refine ⟨backAffine l t, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact terminating_iff_backValid.mpr ⟨l, t, backValidStrict_imp_backValid l t hvt, rfl⟩
  · -- backAffine l t ∉ Q2 because slope (backCoeffs l).1 ≠ 0 and t is irrational
    rintro ⟨r1, r2, heq⟩
    have hm1_ne : (backCoeffs l).1 ≠ 0 :=
      backCoeffs_slope_ne_zero l (backValid_pos l t (backValidStrict_imp_backValid l t hvt))
    have hfst : ((backCoeffs l).1 : ℝ) * t + ((backCoeffs l).2.1 : ℝ) = (r1 : ℝ) := by
      have := congrArg Prod.fst heq
      rw [backAffine_eq_coeffs] at this
      exact this
    have ht_rat : t = (((r1 - ((backCoeffs l).2.1 : ℚ)) / ((backCoeffs l).1 : ℚ) : ℚ) : ℝ) := by
      push_cast
      have hm1_r : ((backCoeffs l).1 : ℝ) ≠ 0 := by exact_mod_cast hm1_ne
      field_simp [hm1_r]
      linarith
    exact ht_irr ⟨(r1 - ((backCoeffs l).2.1 : ℚ)) / ((backCoeffs l).1 : ℚ), ht_rat.symm⟩
  · calc |(backAffine l t).1 - p.1|
        = |((backAffine l t).1 - (q1 : ℝ)) + ((q1 : ℝ) - p.1)| := by ring_nf
      _ ≤ |(backAffine l t).1 - (q1 : ℝ)| + |(q1 : ℝ) - p.1| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hnear1 hq1_near
      _ = ε := by ring
  · calc |(backAffine l t).2 - p.2|
        = |((backAffine l t).2 - (q2 : ℝ)) + ((q2 : ℝ) - p.2)| := by ring_nf
      _ ≤ |(backAffine l t).2 - (q2 : ℝ)| + |(q2 : ℝ) - p.2| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hnear2 hq2_near
      _ = ε := by ring


/-! ### 7. Continuants, Conservation Law, Contraction Realizability & Non-Injectivity (Hida Q4–Q8) -/

/-- Numerator continuants `P a k`: `P 0 = 1, P 1 = 0, P (k+2) = P k + a k * P (k+1)`. -/
def cfP (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => cfP a k + a k * cfP a (k + 1)

/-- Denominator continuants `Q a k`: `Q 0 = 0, Q 1 = 1, Q (k+2) = Q k + a k * Q (k+1)`. -/
def cfQ (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => cfQ a k + a k * cfQ a (k + 1)

lemma cfQ_pos (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) : ∀ k ≥ 1, 1 ≤ cfQ a k
  | 0, h => by omega
  | 1, _ => le_rfl
  | k + 2, _ => by
    have h1 := cfQ_pos a ha (k + 1) (by omega)
    have ha1 := ha k
    simp only [cfQ]
    nlinarith

lemma cfQ_strictMono (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) (hk : 2 ≤ k) :
    cfQ a k < cfQ a (k + 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    simp only [cfQ]
    have h1 := cfQ_pos a ha k' (by omega)
    have h2 := cfQ_pos a ha (k' + 1) (by omega)
    have ha1 := ha k'
    nlinarith

lemma cfQ_exp_growth (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (m : ℕ) :
    2 ^ m ≤ cfQ a (2 * m + 1) ∧ 2 ^ m ≤ cfQ a (2 * m + 2) := by
  induction m with
  | zero =>
    exact ⟨le_rfl, cfQ_pos a ha 2 (by omega)⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hq1 : cfQ a (2 * (m + 1) + 1) = cfQ a (2 * m + 1) + a (2 * m + 1) * cfQ a (2 * m + 2) := rfl
    have ha1 := ha (2 * m + 1)
    have hnext1 : 2 ^ (m + 1) ≤ cfQ a (2 * (m + 1) + 1) := by
      rw [hq1, pow_succ]; nlinarith
    have hq2 : cfQ a (2 * (m + 1) + 2) = cfQ a (2 * m + 2) + a (2 * m + 2) * cfQ a (2 * (m + 1) + 1) := rfl
    have ha2 := ha (2 * m + 2)
    have hnext2 : 2 ^ (m + 1) ≤ cfQ a (2 * (m + 1) + 2) := by
      rw [hq2, pow_succ]; nlinarith
    exact ⟨hnext1, hnext2⟩

lemma cf_det (a : ℕ → ℕ) (k : ℕ) :
    (cfP a k : ℝ) * (cfQ a (k + 1) : ℝ) - (cfP a (k + 1) : ℝ) * (cfQ a k : ℝ) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp [cfP, cfQ]
  | succ k ih =>
    simp only [cfP, cfQ, Nat.cast_add, Nat.cast_mul, pow_succ]
    linarith

/-- Convergent `P_k / Q_k` (for `k ≥ 1`). -/
noncomputable def cfConv (a : ℕ → ℕ) (k : ℕ) : ℝ := (cfP a k : ℝ) / (cfQ a k : ℝ)

lemma cfConv_diff (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) (hk : 1 ≤ k) :
    cfConv a (k + 1) - cfConv a k = (-1 : ℝ) ^ (k + 1) / ((cfQ a k : ℝ) * (cfQ a (k + 1) : ℝ)) := by
  have hqk : (cfQ a k : ℝ) ≠ 0 := by exact_mod_cast (by have := cfQ_pos a ha k hk; omega : cfQ a k ≠ 0)
  have hqk1 : (cfQ a (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (by have := cfQ_pos a ha (k + 1) (by omega); omega : cfQ a (k + 1) ≠ 0)
  unfold cfConv
  have hdet := cf_det a k
  rw [pow_succ]
  field_simp [hqk, hqk1]
  linarith

lemma cfConv_odd_strictMono (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) :
    StrictMono (fun m => cfConv a (2 * m + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h1 := cfConv_diff a ha (2 * m + 1) (by omega)
  have h2 := cfConv_diff a ha (2 * m + 2) (by omega)
  have hq1 : (0 : ℝ) < cfQ a (2 * m + 1) := by exact_mod_cast cfQ_pos a ha (2 * m + 1) (by omega)
  have hq2 : (0 : ℝ) < cfQ a (2 * m + 2) := by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega)
  have hq3 : (0 : ℝ) < cfQ a (2 * m + 3) := by exact_mod_cast cfQ_pos a ha (2 * m + 3) (by omega)
  have hlt : (cfQ a (2 * m + 1) : ℝ) < (cfQ a (2 * m + 3) : ℝ) := by
    have : cfQ a (2 * m + 3) = cfQ a (2 * m + 1) + a (2 * m + 1) * cfQ a (2 * m + 2) := rfl
    have ha1 := ha (2 * m + 1)
    have h2p := cfQ_pos a ha (2 * m + 2) (by omega)
    exact_mod_cast (by nlinarith : cfQ a (2 * m + 1) < cfQ a (2 * m + 3))
  have hsign1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hsign2 : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
    rw [pow_succ, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
  rw [hsign1] at h1; rw [hsign2] at h2
  have hstep : cfConv a (2 * (m + 1) + 1) - cfConv a (2 * m + 1) =
      1 / ((cfQ a (2 * m + 1) : ℝ) * (cfQ a (2 * m + 2) : ℝ)) -
      1 / ((cfQ a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 3) : ℝ)) := by
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h1
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega, neg_div] at h2
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    linarith
  have hdiv : 1 / ((cfQ a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 3) : ℝ)) <
      1 / ((cfQ a (2 * m + 1) : ℝ) * (cfQ a (2 * m + 2) : ℝ)) := by
    apply one_div_lt_one_div_of_lt (mul_pos hq1 hq2)
    nlinarith
  linarith

lemma cfConv_even_strictAnti (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) :
    StrictAnti (fun m => cfConv a (2 * m + 2)) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  have h1 := cfConv_diff a ha (2 * m + 2) (by omega)
  have h2 := cfConv_diff a ha (2 * m + 3) (by omega)
  have hq2 : (0 : ℝ) < cfQ a (2 * m + 2) := by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega)
  have hq3 : (0 : ℝ) < cfQ a (2 * m + 3) := by exact_mod_cast cfQ_pos a ha (2 * m + 3) (by omega)
  have hq4 : (0 : ℝ) < cfQ a (2 * m + 4) := by exact_mod_cast cfQ_pos a ha (2 * m + 4) (by omega)
  have hlt : (cfQ a (2 * m + 2) : ℝ) < (cfQ a (2 * m + 4) : ℝ) := by
    have : cfQ a (2 * m + 4) = cfQ a (2 * m + 2) + a (2 * m + 2) * cfQ a (2 * m + 3) := rfl
    have ha2 := ha (2 * m + 2)
    have h3p := cfQ_pos a ha (2 * m + 3) (by omega)
    exact_mod_cast (by nlinarith : cfQ a (2 * m + 2) < cfQ a (2 * m + 4))
  have hsign1 : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
    rw [pow_succ, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hsign2 : (-1 : ℝ) ^ (2 * m + 3 + 1) = 1 := by
    rw [show 2 * m + 3 + 1 = 2 * (m + 2) by omega, pow_mul]; norm_num
  rw [hsign1] at h1; rw [hsign2] at h2
  have hstep : cfConv a (2 * m + 2) - cfConv a (2 * (m + 1) + 2) =
      1 / ((cfQ a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 3) : ℝ)) -
      1 / ((cfQ a (2 * m + 3) : ℝ) * (cfQ a (2 * m + 4) : ℝ)) := by
    rw [show 2 * m + 2 + 1 = 2 * m + 3 by omega, neg_div] at h1
    rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega] at h2
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
    linarith
  have hdiv : 1 / ((cfQ a (2 * m + 3) : ℝ) * (cfQ a (2 * m + 4) : ℝ)) <
      1 / ((cfQ a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 3) : ℝ)) := by
    apply one_div_lt_one_div_of_lt (mul_pos hq2 hq3)
    nlinarith
  linarith

lemma cfConv_odd_lt_even (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (i j : ℕ) :
    cfConv a (2 * i + 1) < cfConv a (2 * j + 2) := by
  set m := max i j
  have h1 : cfConv a (2 * i + 1) ≤ cfConv a (2 * m + 1) :=
    (cfConv_odd_strictMono a ha).monotone (le_max_left i j)
  have h2 : cfConv a (2 * m + 2) ≤ cfConv a (2 * j + 2) :=
    (cfConv_even_strictAnti a ha).antitone (le_max_right i j)
  have h3 : cfConv a (2 * m + 1) < cfConv a (2 * m + 2) := by
    have hd := cfConv_diff a ha (2 * m + 1) (by omega)
    have hsign : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
    rw [hsign] at hd
    have hq1 : (0 : ℝ) < cfQ a (2 * m + 1) := by exact_mod_cast cfQ_pos a ha (2 * m + 1) (by omega)
    have hq2 : (0 : ℝ) < cfQ a (2 * m + 2) := by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega)
    have hpos : (0 : ℝ) < 1 / ((cfQ a (2 * m + 1) : ℝ) * (cfQ a (2 * m + 2) : ℝ)) :=
      div_pos one_pos (mul_pos hq1 hq2)
    linarith
  linarith

/-- The continued fraction limit `α(a) = [0; a₀, a₁, a₂, ...] ∈ (0, 1)`. -/
noncomputable def cfAlpha (a : ℕ → ℕ) : ℝ := ⨆ m : ℕ, cfConv a (2 * m + 1)

lemma cfAlpha_bounds (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (m : ℕ) :
    cfConv a (2 * m + 1) < cfAlpha a ∧ cfAlpha a < cfConv a (2 * m + 2) := by
  have hbdd : BddAbove (Set.range (fun i => cfConv a (2 * i + 1))) :=
    ⟨cfConv a 2, by rintro _ ⟨i, rfl⟩; exact le_of_lt (cfConv_odd_lt_even a ha i 0)⟩
  constructor
  · exact lt_of_lt_of_le (cfConv_odd_strictMono a ha (Nat.lt_succ_self m)) (le_ciSup hbdd (m + 1))
  · have hle : cfAlpha a ≤ cfConv a (2 * (m + 1) + 2) :=
      ciSup_le (fun i => le_of_lt (cfConv_odd_lt_even a ha i (m + 1)))
    exact lt_of_le_of_lt hle (cfConv_even_strictAnti a ha (Nat.lt_succ_self m))

/-- Continued-fraction tail `θ_k(a) = (-1)^k (P_k - α Q_k) > 0`. -/
noncomputable def cfTheta (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((cfP a k : ℝ) - cfAlpha a * (cfQ a k : ℝ))

lemma cfTheta_zero (a : ℕ → ℕ) : cfTheta a 0 = 1 := by simp [cfTheta, cfP, cfQ]
lemma cfTheta_one (a : ℕ → ℕ) : cfTheta a 1 = cfAlpha a := by simp [cfTheta, cfP, cfQ]

lemma cfTheta_rec (a : ℕ → ℕ) (k : ℕ) :
    cfTheta a (k + 2) = cfTheta a k - (a k : ℝ) * cfTheta a (k + 1) := by
  simp only [cfTheta, cfP, cfQ, Nat.cast_add, Nat.cast_mul, pow_succ]
  ring

lemma cfTheta_pos (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) : 0 < cfTheta a k := by
  cases k with
  | zero => rw [cfTheta_zero]; exact one_pos
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- k + 1 = 2*m + 1 (odd)
      have hsign : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      unfold cfTheta; rw [hsign]
      have hq : (0 : ℝ) < cfQ a (2 * m + 1) := by exact_mod_cast cfQ_pos a ha (2 * m + 1) (by omega)
      have hlt := (cfAlpha_bounds a ha m).1
      unfold cfConv at hlt
      rw [show m + m + 1 = 2 * m + 1 by omega]
      have := (div_lt_iff₀ hq).mp hlt
      linarith
    · -- k + 1 = 2*m + 2 (even)
      have hsign : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      unfold cfTheta; rw [hsign]
      have hq : (0 : ℝ) < cfQ a (2 * m + 2) := by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega)
      have hlt := (cfAlpha_bounds a ha m).2
      unfold cfConv at hlt
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      have := (lt_div_iff₀ hq).mp hlt
      linarith

lemma cfTheta_le_inv_Q (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) :
    cfTheta a k ≤ 1 / (cfQ a (k + 1) : ℝ) := by
  cases k with
  | zero => rw [cfTheta_zero]; simp [cfQ]
  | succ k =>
    have hq1 : (0 : ℝ) < cfQ a (k + 1) := by exact_mod_cast cfQ_pos a ha (k + 1) (by omega)
    have hq2 : (0 : ℝ) < cfQ a (k + 2) := by exact_mod_cast cfQ_pos a ha (k + 2) (by omega)
    have hdet := cf_det a (k + 1)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- k + 1 = 2m + 1
      have hlt := (cfAlpha_bounds a ha m).2
      unfold cfConv at hlt
      have hsign : (-1 : ℝ) ^ (m + m + 1) = -1 := by
        rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      unfold cfTheta; rw [hsign, show m + m + 1 = 2 * m + 1 by omega]
      have hdet' : (cfP a (2 * m + 1) : ℝ) * (cfQ a (2 * m + 2) : ℝ) -
          (cfP a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 1) : ℝ) = -1 := by
        have := cf_det a (2 * m + 1)
        rw [pow_succ, pow_mul] at this; norm_num at this; linarith
      have hmul : cfAlpha a * (cfQ a (2 * m + 2) : ℝ) < (cfP a (2 * m + 2) : ℝ) :=
        (lt_div_iff₀ (by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega))).mp hlt
      rw [le_div_iff₀ (by exact_mod_cast cfQ_pos a ha (2 * m + 2) (by omega))]
      nlinarith
    · -- k + 1 = 2m + 2
      have hlt := (cfAlpha_bounds a ha (m + 1)).1
      unfold cfConv at hlt
      have hsign : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
      unfold cfTheta; rw [hsign, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      have hdet' : (cfP a (2 * m + 2) : ℝ) * (cfQ a (2 * m + 3) : ℝ) -
          (cfP a (2 * m + 3) : ℝ) * (cfQ a (2 * m + 2) : ℝ) = 1 := by
        have := cf_det a (2 * m + 2)
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul] at this; norm_num at this; linarith
      have hmul : (cfP a (2 * m + 3) : ℝ) < cfAlpha a * (cfQ a (2 * m + 3) : ℝ) :=
        (div_lt_iff₀ (by exact_mod_cast cfQ_pos a ha (2 * m + 3) (by omega))).mp hlt
      rw [le_div_iff₀ (by exact_mod_cast cfQ_pos a ha (2 * m + 3) (by omega))]
      nlinarith

lemma cfTheta_summable (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) : Summable (cfTheta a) := by
  -- Compare with g(k) = (1/2)^(k/2) ≤ 2 * (3/4)^k
  have hdom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k / 2)) := by
    have hr : (0 : ℝ) ≤ (3 / 4 : ℝ) := by norm_num
    have hgeom : Summable (fun k : ℕ => 2 * (3 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
    have hsq : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    have hpow : (1 / 2 : ℝ) ^ (k / 2) ≤ ((3 / 4 : ℝ) ^ 2) ^ (k / 2) :=
      pow_le_pow_left₀ (by norm_num) hsq _
    rw [← pow_mul] at hpow
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : 2 * ((m + m) / 2) = m + m := by omega
      rw [this] at hpow
      linarith [pow_nonneg hr (m + m)]
    · have : 2 * ((2 * m + 1) / 2) = 2 * m := by omega
      rw [this] at hpow
      have hsucc : (3 / 4 : ℝ) ^ (2 * m + 1) = (3 / 4 : ℝ) ^ (2 * m) * (3 / 4 : ℝ) := pow_succ _ _
      nlinarith [pow_nonneg hr (2 * m)]
  refine Summable.of_nonneg_of_le (fun k => le_of_lt (cfTheta_pos a ha k)) (fun k => ?_) hdom
  have hle := cfTheta_le_inv_Q a ha k
  have hpow : (2 : ℝ) ^ (k / 2) ≤ (cfQ a (k + 1) : ℝ) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (m + m) / 2 = m := by omega
      rw [this, show m + m + 1 = 2 * m + 1 by omega]
      exact_mod_cast (cfQ_exp_growth a ha m).1
    · have : (2 * m + 1) / 2 = m := by omega
      rw [this, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
      exact_mod_cast (cfQ_exp_growth a ha m).2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k / 2) := by positivity
  calc cfTheta a k ≤ 1 / (cfQ a (k + 1) : ℝ) := hle
    _ ≤ 1 / (2 : ℝ) ^ (k / 2) := one_div_le_one_div_of_le h2pos hpow
    _ = (1 / 2 : ℝ) ^ (k / 2) := by rw [one_div_pow]

/-- Tail sum `S_k(a) = ∑_{j ≥ k} θ_j(a)`. -/
noncomputable def cfTailSum (a : ℕ → ℕ) (k : ℕ) : ℝ := ∑' j : ℕ, cfTheta a (k + j)

lemma cfTailSum_succ (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) :
    cfTailSum a k = cfTheta a k + cfTailSum a (k + 1) := by
  have hs : Summable (fun j : ℕ => cfTheta a (k + j)) :=
    (cfTheta_summable a ha).comp_injective (add_right_injective k)
  unfold cfTailSum
  rw [hs.tsum_eq_zero_add]
  simp only [add_zero, Nat.add_assoc, Nat.add_comm 1]

lemma cfTailSum_pos (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) : 0 < cfTailSum a k := by
  have hs : Summable (fun j : ℕ => cfTheta a (k + j)) :=
    (cfTheta_summable a ha).comp_injective (add_right_injective k)
  have h0 : cfTheta a (k + 0) ≤ ∑' j, cfTheta a (k + j) :=
    hs.le_tsum 0 (fun j _ => le_of_lt (cfTheta_pos a ha (k + j)))
  unfold cfTailSum
  exact lt_of_lt_of_le (cfTheta_pos a ha k) (by simpa using h0)

/-- Theorem (Exact Continued-Fraction Conservation Law, Hida Q4):
For every `p ∈ XR \ E` with `a = assocSeq p`, every `k ≥ 0` satisfies
`θ_{k+1} x_k + θ_k x_{k+1} = ∑_{j ≥ k+1} θ_j`. -/
theorem conservation_law {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) (k : ℕ) :
    let a := assocSeq p
    cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2 = cfTailSum a (k + 1) := by
  intro a
  obtain ⟨hpos, _, ha_pos, _⟩ := nonterm_strict_decr_and_mono hp hnt
  have hne : ∀ j, (traj p j).2 ≠ 0 := fun j => ne_of_gt (hpos j)
  -- Telescoping identity for one step:
  have hstep : ∀ j,
      (cfTheta a (j + 1) * (traj p j).1 + cfTheta a j * (traj p j).2) -
      (cfTheta a (j + 2) * (traj p (j + 1)).1 + cfTheta a (j + 1) * (traj p (j + 1)).2) =
      cfTheta a (j + 1) := by
    intro j
    rw [traj_fst_succ (hne j), traj_snd_succ (hne j), cfTheta_rec a j]
    ring
  -- Sum from k to k + N - 1:
  have htel : ∀ N : ℕ,
      cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2 =
      (∑ j ∈ Finset.range N, cfTheta a (k + 1 + j)) +
      (cfTheta a (k + N + 1) * (traj p (k + N)).1 + cfTheta a (k + N) * (traj p (k + N)).2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hs := hstep (k + N)
      have h1 : k + (N + 1) = k + N + 1 := by omega
      have h2 : k + N + 1 + 1 = k + N + 2 := by omega
      have h3 : k + 1 + N = k + N + 1 := by omega
      rw [h1, h2, h3]
      linarith
  -- As N → ∞, partial sum → cfTailSum a (k+1) and remainder → 0!
  have hs : Summable (fun j : ℕ => cfTheta a (k + 1 + j)) :=
    (cfTheta_summable a ha_pos).comp_injective (add_right_injective (k + 1))
  have hlim_sum : Tendsto (fun N => ∑ j ∈ Finset.range N, cfTheta a (k + 1 + j))
      atTop (𝓝 (cfTailSum a (k + 1))) := hs.hasSum.tendsto_sum_nat
  have hlim_th : Tendsto (cfTheta a) atTop (𝓝 0) := (cfTheta_summable a ha_pos).tendsto_atTop_zero
  have hlim_rem : Tendsto (fun N => cfTheta a (k + N + 1) * (traj p (k + N)).1 +
      cfTheta a (k + N) * (traj p (k + N)).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => cfTheta a (k + N + 1) + cfTheta a (k + N)) ?_ ?_
    · intro N
      have h1_nn : 0 ≤ (traj p (k + N)).1 :=
        le_trans (traj_in_XR hp (k + N)).2.2 (traj_in_XR hp (k + N)).2.1
      have h1_lt : (traj p (k + N)).1 < 1 := (traj_in_XR hp (k + N)).1
      have h2_nn : 0 ≤ (traj p (k + N)).2 := (traj_in_XR hp (k + N)).2.2
      have h2_lt : (traj p (k + N)).2 < 1 := lt_of_le_of_lt (traj_in_XR hp (k + N)).2.1 h1_lt
      have ht1 : 0 < cfTheta a (k + N + 1) := cfTheta_pos a ha_pos _
      have ht0 : 0 < cfTheta a (k + N) := cfTheta_pos a ha_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      nlinarith
    · have h1 : Tendsto (fun N => cfTheta a (k + N + 1)) atTop (𝓝 0) :=
        (hlim_th.comp (tendsto_add_atTop_nat (k + 1))).congr (fun N => by dsimp; congr 1; omega)
      have h2 : Tendsto (fun N => cfTheta a (k + N)) atTop (𝓝 0) :=
        (hlim_th.comp (tendsto_add_atTop_nat k)).congr (fun N => by dsimp; congr 1; omega)
      simpa using h1.add h2
  have hlim_rhs : Tendsto (fun N => (∑ j ∈ Finset.range N, cfTheta a (k + 1 + j)) +
      (cfTheta a (k + N + 1) * (traj p (k + N)).1 + cfTheta a (k + N) * (traj p (k + N)).2))
      atTop (𝓝 (cfTailSum a (k + 1) + 0)) := hlim_sum.add hlim_rem
  rw [add_zero] at hlim_rhs
  have hconst : Tendsto (fun _ : ℕ => cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2)
      atTop (𝓝 (cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2)) :=
    tendsto_const_nhds
  have hconst' : Tendsto (fun _ : ℕ => cfTheta a (k + 1) * (traj p k).1 + cfTheta a k * (traj p k).2)
      atTop (𝓝 (cfTailSum a (k + 1))) := by
    refine hlim_rhs.congr (fun N => (htel N).symm)
  exact tendsto_nhds_unique hconst hconst'

/-- Corollary: Every `p ∈ XR \ E` with `assocSeq p = a` lies on the line `α(a) x₁ + x₂ = S₁(a)`. -/
theorem fiber_on_line {p : ℝ × ℝ} (hp : p ∈ XR) (hnt : p ∉ E) :
    cfAlpha (assocSeq p) * p.1 + p.2 = cfTailSum (assocSeq p) 1 := by
  have h := conservation_law hp hnt 0
  simpa [cfTheta_zero, cfTheta_one, traj] using h

/-- The threshold sequence `T_k(a) = S_{k+1}(a) / (θ_k(a) + θ_{k+1}(a))`. -/
noncomputable def cfThresh (a : ℕ → ℕ) (k : ℕ) : ℝ :=
  cfTailSum a (k + 1) / (cfTheta a k + cfTheta a (k + 1))

lemma cfThresh_pos (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) : 0 < cfThresh a k :=
  div_pos (cfTailSum_pos a ha (k + 1)) (add_pos (cfTheta_pos a ha k) (cfTheta_pos a ha (k + 1)))

lemma cfThresh_gt_inv (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (k : ℕ) :
    1 / ((a k : ℝ) + 1) < cfThresh a k := by
  unfold cfThresh
  have hth_k : cfTheta a k = (a k : ℝ) * cfTheta a (k + 1) + cfTheta a (k + 2) := by
    have := cfTheta_rec a k; linarith
  have hS : cfTheta a (k + 1) + cfTheta a (k + 2) < cfTailSum a (k + 1) := by
    rw [cfTailSum_succ a ha (k + 1), cfTailSum_succ a ha (k + 2)]
    linarith [cfTailSum_pos a ha (k + 3)]
  have hden : 0 < cfTheta a k + cfTheta a (k + 1) :=
    add_pos (cfTheta_pos a ha k) (cfTheta_pos a ha (k + 1))
  have ha1 : (0 : ℝ) < (a k : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ ha1 hden]
  have hth2 : 0 < cfTheta a (k + 2) := cfTheta_pos a ha (k + 2)
  have ha_ge1 : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast ha k
  nlinarith

lemma cfThresh_lt_upper (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k) (hmono : ∀ k, a k ≤ a (k + 1))
    (k : ℕ) (ha2 : 2 ≤ a (k + 1)) :
    cfThresh a k < (a (k + 1) : ℝ) / (((a k : ℝ) + 1) * ((a (k + 1) : ℝ) - 1)) := by
  -- First show θ_{k+1+j} ≤ θ_{k+1} * (1 / a_{k+1})^j for all j!
  have hratio : ∀ j : ℕ, cfTheta a (k + 1 + j) ≤
      cfTheta a (k + 1) * (1 / (a (k + 1) : ℝ)) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hge : a (k + 1) ≤ a (k + 1 + j) := by
        clear ih
        induction j with
        | zero => exact le_rfl
        | succ j' ihj => exact le_trans ihj (hmono (k + 1 + j'))
      have hrec := cfTheta_rec a (k + 1 + j)
      have hpos2 := cfTheta_pos a ha (k + 1 + j + 2)
      have hstep : (a (k + 1 + j) : ℝ) * cfTheta a (k + 1 + j + 1) < cfTheta a (k + 1 + j) := by
        linarith
      have ha_pos : (0 : ℝ) < (a (k + 1) : ℝ) := by exact_mod_cast ha (k + 1)
      have hge_r : (a (k + 1) : ℝ) ≤ (a (k + 1 + j) : ℝ) := by exact_mod_cast hge
      have hpos1 := cfTheta_pos a ha (k + 1 + j + 1)
      have hstep2 : (a (k + 1) : ℝ) * cfTheta a (k + 1 + j + 1) ≤ cfTheta a (k + 1 + j) := by
        nlinarith
      rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, pow_succ]
      have hdiv : cfTheta a (k + 1 + j + 1) ≤ cfTheta a (k + 1 + j) * (1 / (a (k + 1) : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ ha_pos]; linarith
      rw [← mul_assoc]
      exact le_trans hdiv (mul_le_mul_of_nonneg_right ih (div_nonneg zero_le_one (le_of_lt ha_pos)))
  have ha2_r : (2 : ℝ) ≤ (a (k + 1) : ℝ) := by exact_mod_cast ha2
  have hinv_lt1 : (1 / (a (k + 1) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hgeom : Summable (fun j : ℕ => cfTheta a (k + 1) * (1 / (a (k + 1) : ℝ)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hinv_lt1).mul_left _
  have hs : Summable (fun j : ℕ => cfTheta a (k + 1 + j)) :=
    (cfTheta_summable a ha).comp_injective (add_right_injective (k + 1))
  have hS_le : cfTailSum a (k + 1) ≤
      cfTheta a (k + 1) * ((a (k + 1) : ℝ) / ((a (k + 1) : ℝ) - 1)) := by
    unfold cfTailSum
    calc ∑' j, cfTheta a (k + 1 + j)
        ≤ ∑' j, cfTheta a (k + 1) * (1 / (a (k + 1) : ℝ)) ^ j := hs.tsum_le_tsum hratio hgeom
      _ = cfTheta a (k + 1) * ∑' j, (1 / (a (k + 1) : ℝ)) ^ j := tsum_mul_left
      _ = cfTheta a (k + 1) * (1 - 1 / (a (k + 1) : ℝ))⁻¹ := by
            rw [tsum_geometric_of_lt_one (by positivity) hinv_lt1]
      _ = cfTheta a (k + 1) * ((a (k + 1) : ℝ) / ((a (k + 1) : ℝ) - 1)) := by
            congr 1; field_simp [show (a (k + 1) : ℝ) ≠ 0 by linarith, show (a (k + 1) : ℝ) - 1 ≠ 0 by linarith]
  have hden_gt : ((a k : ℝ) + 1) * cfTheta a (k + 1) < cfTheta a k + cfTheta a (k + 1) := by
    have := cfTheta_rec a k
    linarith [cfTheta_pos a ha (k + 2)]
  unfold cfThresh
  have hden_pos : 0 < cfTheta a k + cfTheta a (k + 1) :=
    add_pos (cfTheta_pos a ha k) (cfTheta_pos a ha (k + 1))
  have hrhs_den : 0 < ((a k : ℝ) + 1) * ((a (k + 1) : ℝ) - 1) := by nlinarith
  rw [div_lt_div_iff₀ hden_pos hrhs_den]
  have hth1 : 0 < cfTheta a (k + 1) := cfTheta_pos a ha (k + 1)
  have h1 : cfTailSum a (k + 1) * ((a (k + 1) : ℝ) - 1) ≤ cfTheta a (k + 1) * (a (k + 1) : ℝ) := by
    have := mul_le_mul_of_nonneg_right hS_le (show (0 : ℝ) ≤ (a (k + 1) : ℝ) - 1 by linarith)
    rw [mul_assoc, div_mul_cancel₀ _ (show (a (k + 1) : ℝ) - 1 ≠ 0 by linarith)] at this
    exact this
  nlinarith

/-- Theorem (Contraction Realizability Criterion):
If `T_1 < T_0 < 1` and `T_k - T_{k+1} ≥ (θ_{k+1} / θ_k) * (T_{k-1} - T_k)` for all `k ≥ 1`,
then EVERY `x₁` in the nonempty open interval `(T_0, min 1 ((S_1 - T_1) / α))` yields a
non-terminating position `(x₁, S_1 - α x₁) ∈ XR \ E` with `assocSeq = a`. -/
theorem contraction_realizability (a : ℕ → ℕ) (ha : ∀ k, 1 ≤ a k)
    (hT0_lt1 : cfThresh a 0 < 1)
    (hT_decr : ∀ k, cfThresh a (k + 1) < cfThresh a k)
    (hcontr : ∀ k ≥ 1,
      (cfTheta a (k + 1) / cfTheta a k) * (cfThresh a (k - 1) - cfThresh a k) ≤
        cfThresh a k - cfThresh a (k + 1)) :
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  intro U
  have hα_pos : 0 < cfAlpha a := by rw [← cfTheta_one]; exact cfTheta_pos a ha 1
  have hT0_eq : cfTailSum a 1 - cfAlpha a * cfThresh a 0 = cfThresh a 0 := by
    unfold cfThresh
    rw [cfTheta_zero, cfTheta_one]
    have hden : (1 : ℝ) + cfAlpha a ≠ 0 := by linarith
    field_simp [hden]; ring
  have hU_gt : cfThresh a 0 < U := by
    dsimp [U]
    rw [lt_min_iff]
    refine ⟨hT0_lt1, ?_⟩
    rw [lt_div_iff₀ hα_pos]
    linarith [hT_decr 0]
  refine ⟨hU_gt, ?_⟩
  intro x₁ ⟨hx1_lo, hx1_hi⟩
  -- Define the exact affine sequence y k recursively:
  let y : ℕ → ℝ := Nat.rec x₁ (fun k yk =>
    (cfTailSum a (k + 1) - cfTheta a (k + 1) * yk) / cfTheta a k)
  have hy0 : y 0 = x₁ := rfl
  have hy_succ : ∀ k, y (k + 1) = (cfTailSum a (k + 1) - cfTheta a (k + 1) * y k) / cfTheta a k :=
    fun _ => rfl
  have hy1_eq : y 1 = cfTailSum a 1 - cfAlpha a * x₁ := by
    change y (0 + 1) = _
    rw [hy_succ 0, hy0, cfTheta_zero, cfTheta_one, div_one]
  -- By induction, y (k + 1) ∈ (T_{k+1}, T_k) for all k ≥ 0!
  have hy_band : ∀ k : ℕ, cfThresh a (k + 1) < y (k + 1) ∧ y (k + 1) < cfThresh a k := by
    intro k
    induction k with
    | zero =>
      change cfThresh a 1 < y 1 ∧ y 1 < cfThresh a 0
      rw [hy1_eq]
      have h1 : x₁ < (cfTailSum a 1 - cfThresh a 1) / cfAlpha a := lt_of_lt_of_le hx1_hi (min_le_right _ _)
      have h2 := (lt_div_iff₀ hα_pos).mp h1
      constructor
      · linarith
      · nlinarith
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih
      have htk : 0 < cfTheta a (k + 1) := cfTheta_pos a ha (k + 1)
      have htk1 : 0 < cfTheta a (k + 2) := cfTheta_pos a ha (k + 2)
      have hfix : (cfTailSum a (k + 2) - cfTheta a (k + 2) * cfThresh a (k + 1)) / cfTheta a (k + 1) =
          cfThresh a (k + 1) := by
        unfold cfThresh
        have hden : cfTheta a (k + 1) + cfTheta a (k + 2) ≠ 0 := by linarith
        field_simp [ne_of_gt htk, hden]; ring
      rw [hy_succ (k + 1)]
      constructor
      · have hc := hcontr (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hc
        have hfix' : cfTailSum a (k + 2) = (cfTheta a (k + 1) + cfTheta a (k + 2)) * cfThresh a (k + 1) := by
          have := (div_eq_iff (ne_of_gt htk)).mp hfix; linarith
        have hdiff : (cfTailSum a (k + 2) - cfTheta a (k + 2) * y (k + 1)) / cfTheta a (k + 1) =
            cfThresh a (k + 1) - (cfTheta a (k + 2) / cfTheta a (k + 1)) * (y (k + 1) - cfThresh a (k + 1)) := by
          rw [hfix']; field_simp [ne_of_gt htk]; ring
        rw [hdiff]
        have hmul : (cfTheta a (k + 2) / cfTheta a (k + 1)) * (y (k + 1) - cfThresh a (k + 1)) <
            (cfTheta a (k + 2) / cfTheta a (k + 1)) * (cfThresh a k - cfThresh a (k + 1)) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos htk1 htk)
        linarith
      · rw [← hfix]
        apply div_lt_div_of_pos_right _ htk
        nlinarith
  -- Every y k satisfies the exact recurrence y (k + 2) = y k + a k * y (k + 1) - 1!
  have hy_rec : ∀ k, y (k + 2) = y k + (a k : ℝ) * y (k + 1) - 1 := by
    intro k
    have h1 := hy_succ k
    have h2 := hy_succ (k + 1)
    have hth0 := cfTheta_pos a ha k
    have hth1 := cfTheta_pos a ha (k + 1)
    have hth_rec := cfTheta_rec a k
    have hS : cfTailSum a (k + 1) = cfTheta a (k + 1) + cfTailSum a (k + 2) := by
      simpa only [show k + 1 + 1 = k + 2 by omega] using cfTailSum_succ a ha (k + 1)
    have h2' : y (k + 2) = (cfTailSum a (k + 2) - cfTheta a (k + 2) * y (k + 1)) / cfTheta a (k + 1) := by
      simpa only [show k + 1 + 1 = k + 2 by omega] using h2
    have heq1 : cfTheta a (k + 1) * y k + cfTheta a k * y (k + 1) = cfTailSum a (k + 1) := by
      rw [h1, mul_div_cancel₀ _ (ne_of_gt hth0)]; ring
    have heq2 : cfTheta a (k + 2) * y (k + 1) + cfTheta a (k + 1) * y (k + 2) = cfTailSum a (k + 2) := by
      rw [h2', mul_div_cancel₀ _ (ne_of_gt hth1)]; ring
    have hcomb : cfTheta a (k + 1) * (y (k + 2) - (y k + (a k : ℝ) * y (k + 1) - 1)) = 0 := by
      linear_combination heq2 - heq1 - y (k + 1) * hth_rec - hS
    have := (mul_eq_zero.mp hcomb).resolve_left (ne_of_gt hth1)
    linarith
  have hy_pos : ∀ k, 0 < y (k + 1) := fun k => lt_trans (cfThresh_pos a ha (k + 1)) (hy_band k).1
  have hy_decr : ∀ k, y (k + 2) < y (k + 1) := fun k => lt_trans (hy_band (k + 1)).2 (hy_band k).1
  have hp_in : (x₁, cfTailSum a 1 - cfAlpha a * x₁) ∈ XR := by
    refine ⟨lt_of_lt_of_le hx1_hi (min_le_left _ _), ?_, le_of_lt (by rw [← hy1_eq]; exact hy_pos 0)⟩
    rw [← hy1_eq]; exact le_of_lt (lt_trans (hy_band 0).2 hx1_lo)
  -- Show traj (x₁, y 1) k = (y k, y (k + 1)) and assocSeq = a!
  have htraj : ∀ k, traj (x₁, cfTailSum a 1 - cfAlpha a * x₁) k = (y k, y (k + 1)) := by
    intro k
    induction k with
    | zero => simp [traj, hy0, hy1_eq]
    | succ k ih =>
      rw [traj_succ, ih]
      unfold step
      have hne : y (k + 1) ≠ 0 := ne_of_gt (hy_pos k)
      simp only [hne, ↓reduceIte]
      have hmult : stepMult (y k) (y (k + 1)) = a k := by
        apply stepMult_unique (hy_pos k)
        · rw [← hy_rec k]; exact le_of_lt (hy_pos (k + 1))
        · rw [← hy_rec k]; exact hy_decr k
      rw [hmult, ← hy_rec k]
  refine ⟨hp_in, ?_, ?_⟩
  · rintro ⟨_, k, hk⟩
    rw [htraj k] at hk
    exact ne_of_gt (hy_pos k) hk
  · funext k
    unfold assocSeq
    rw [htraj k]
    exact stepMult_unique (hy_pos k)
      (by rw [← hy_rec k]; exact le_of_lt (hy_pos (k + 1)))
      (by rw [← hy_rec k]; exact hy_decr k)

/-- Purely algebraic sufficient criterion for uncountable realizability of a strictly increasing
sequence `a : ℕ → ℕ` with `a k ≥ 2` and `a (k+1) ≥ a k + 1`. -/
theorem algebraic_growth_realizable (a : ℕ → ℕ)
    (ha2 : ∀ k, 2 ≤ a k)
    (hinc : ∀ k, a k + 1 ≤ a (k + 1))
    (halg : ∀ k ≥ 1,
      ((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a k : ℝ) * (a (k - 1) : ℝ)) ≤
        1 - (((a k : ℝ) + 1) * (a (k + 2) : ℝ)) / (((a (k + 1) : ℝ) + 1) * ((a (k + 2) : ℝ) - 1))) :
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  have ha1 : ∀ k, 1 ≤ a k := fun k => by have := ha2 k; omega
  have ha_pos : ∀ k, (0 : ℝ) < (a k : ℝ) := fun k => by exact_mod_cast ha1 k
  have hmono : ∀ k, a k ≤ a (k + 1) := fun k => by have := hinc k; omega
  have hT_ub_inv : ∀ k, cfThresh a k < 1 / (a k : ℝ) := by
    intro k
    have h1 := cfThresh_lt_upper a ha1 hmono k (ha2 (k + 1))
    have h2 : (a (k + 1) : ℝ) / (((a k : ℝ) + 1) * ((a (k + 1) : ℝ) - 1)) ≤ 1 / (a k : ℝ) := by
      have hden1 : (0 : ℝ) < ((a k : ℝ) + 1) * ((a (k + 1) : ℝ) - 1) := by
        have : (2 : ℝ) ≤ a (k + 1) := by exact_mod_cast ha2 (k + 1)
        have : (2 : ℝ) ≤ a k := by exact_mod_cast ha2 k
        nlinarith
      have hden2 : (0 : ℝ) < (a k : ℝ) := ha_pos k
      rw [div_le_div_iff₀ hden1 hden2]
      have hi : (a k : ℝ) + 1 ≤ (a (k + 1) : ℝ) := by exact_mod_cast hinc k
      nlinarith
    exact lt_of_lt_of_le h1 h2
  apply contraction_realizability a ha1
  · calc cfThresh a 0 < 1 / (a 0 : ℝ) := hT_ub_inv 0
      _ ≤ 1 := by
        rw [div_le_one (ha_pos 0)]
        exact_mod_cast ha1 0
  · intro k
    have h1 := hT_ub_inv (k + 1)
    have h2 := cfThresh_gt_inv a ha1 k
    have h3 : 1 / (a (k + 1) : ℝ) ≤ 1 / ((a k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by linarith [ha_pos k]) (by exact_mod_cast hinc k)
    linarith
  · intro k hk
    have hratio : cfTheta a (k + 1) / cfTheta a k < 1 / (a k : ℝ) := by
      rw [div_lt_div_iff₀ (cfTheta_pos a ha1 k) (ha_pos k)]
      have := cfTheta_rec a k
      linarith [cfTheta_pos a ha1 (k + 2)]
    have hTk_lb := cfThresh_gt_inv a ha1 k
    have hTk1_ub := cfThresh_lt_upper a ha1 hmono (k + 1) (ha2 (k + 2))
    have hTkm1_ub := hT_ub_inv (k - 1)
    have hdiff_ub : cfThresh a (k - 1) - cfThresh a k <
        ((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1)) := by
      have : 1 / (a (k - 1) : ℝ) - 1 / ((a k : ℝ) + 1) =
          ((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1)) := by
        field_simp [ne_of_gt (ha_pos (k - 1)), show (a k : ℝ) + 1 ≠ 0 by linarith [ha_pos k]]
      linarith
    have hdiff_nn : 0 ≤ cfThresh a (k - 1) - cfThresh a k := by
      have h1 := hT_ub_inv k
      have h2 := cfThresh_gt_inv a ha1 (k - 1)
      have h3 : 1 / (a k : ℝ) ≤ 1 / ((a (k - 1) : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by linarith [ha_pos (k - 1)])
        have := hinc (k - 1)
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub] at this; exact_mod_cast this
      linarith
    have hmul_ub : (cfTheta a (k + 1) / cfTheta a k) * (cfThresh a (k - 1) - cfThresh a k) ≤
        (1 / (a k : ℝ)) * (((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1))) := by
      calc (cfTheta a (k + 1) / cfTheta a k) * (cfThresh a (k - 1) - cfThresh a k)
          ≤ (1 / (a k : ℝ)) * (cfThresh a (k - 1) - cfThresh a k) :=
            mul_le_mul_of_nonneg_right (le_of_lt hratio) hdiff_nn
        _ ≤ (1 / (a k : ℝ)) * (((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (le_of_lt hdiff_ub) (div_nonneg zero_le_one (le_of_lt (ha_pos k)))
    have hscaled : (1 / (a k : ℝ)) * (((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1))) ≤
        1 / ((a k : ℝ) + 1) - (a (k + 2) : ℝ) / (((a (k + 1) : ℝ) + 1) * ((a (k + 2) : ℝ) - 1)) := by
      have ha_k1_pos : (0 : ℝ) < (a k : ℝ) + 1 := by positivity
      have h := halg k hk
      have hdiv := div_le_div_of_nonneg_right h (le_of_lt ha_k1_pos)
      have hL : ((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a k : ℝ) * (a (k - 1) : ℝ)) / ((a k : ℝ) + 1) =
          (1 / (a k : ℝ)) * (((a k : ℝ) + 1 - (a (k - 1) : ℝ)) / ((a (k - 1) : ℝ) * ((a k : ℝ) + 1))) := by
        field_simp [ne_of_gt (ha_pos k), ne_of_gt (ha_pos (k - 1)), ne_of_gt ha_k1_pos]
      have hR : (1 - (((a k : ℝ) + 1) * (a (k + 2) : ℝ)) / (((a (k + 1) : ℝ) + 1) * ((a (k + 2) : ℝ) - 1))) /
          ((a k : ℝ) + 1) =
          1 / ((a k : ℝ) + 1) - (a (k + 2) : ℝ) / (((a (k + 1) : ℝ) + 1) * ((a (k + 2) : ℝ) - 1)) := by
        have hne : (a k : ℝ) + 1 ≠ 0 := ne_of_gt ha_k1_pos
        field_simp [hne]
      linarith
    linarith

/-! ### 8. Explicit Uncountable Realizable Families & Non-Injectivity of `assocSeq` -/

/-- Explicit strictly increasing family `a_k = 3(k + 1)` (`3, 6, 9, 12, ...`) has an uncountable
open-interval fiber in `X_ℝ \ E`. -/
theorem realizable_mul3 :
    let a : ℕ → ℕ := fun k => 3 * (k + 1)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  apply algebraic_growth_realizable (fun k => 3 * (k + 1))
  · intro k; omega
  · intro k; omega
  · intro k hk
    have hk_eq : k - 1 + 1 = k := by omega
    simp only [hk_eq]
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    have h1 : (0 : ℝ) < (3 * ((k : ℝ) + 1)) * (3 * (k : ℝ)) := by nlinarith
    have h2 : (0 : ℝ) < (3 * ((k : ℝ) + 1 + 1) + 1) * (3 * ((k : ℝ) + 2 + 1) - 1) := by nlinarith
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt h1) (ne_of_gt h2), div_le_one (mul_pos h1 h2)]
    nlinarith

/-- Explicit all-even strictly increasing family `a_k = 2^(k + 1)` (`2, 4, 8, 16, ...`) has an
uncountable open-interval fiber in `X_ℝ \ E` (Answers Hida Q7, even case). -/
theorem realizable_pow2_even :
    let a : ℕ → ℕ := fun k => 2 ^ (k + 1)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  apply algebraic_growth_realizable (fun k => 2 ^ (k + 1))
  · intro k; have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
  · intro k; rw [pow_succ]; have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega); omega
  · intro k hk
    have hk_eq : k - 1 + 1 = k := by omega
    simp only [hk_eq]
    set t : ℝ := (2 : ℝ) ^ k
    have ht : (2 : ℝ) ≤ t := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      dsimp [t]; exact_mod_cast this
    have h1 : (2 : ℝ) ^ (k + 1) = 2 * t := by dsimp [t]; ring
    have h2 : (2 : ℝ) ^ (k + 1 + 1) = 4 * t := by dsimp [t]; ring
    have h3 : (2 : ℝ) ^ (k + 2 + 1) = 8 * t := by dsimp [t]; ring
    push_cast
    rw [h1, h2, h3, show (2 : ℝ) ^ k = t from rfl]
    have hd1 : (0 : ℝ) < (2 * t) * t := by nlinarith
    have hd2 : (0 : ℝ) < (4 * t + 1) * (8 * t - 1) := by nlinarith
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_le_one (mul_pos hd1 hd2)]
    have hpoly : 2 * t * t * ((4 * t + 1) * (8 * t - 1)) -
        ((2 * t + 1 - t) * ((4 * t + 1) * (8 * t - 1)) + 2 * t * t * ((2 * t + 1) * (8 * t))) =
        (t - 2) * (32 * t ^ 3 + 24 * t ^ 2 + 10 * t + 17) + 35 := by ring
    have hnn : 0 ≤ (t - 2) * (32 * t ^ 3 + 24 * t ^ 2 + 10 * t + 17) :=
      mul_nonneg (by linarith) (by positivity)
    linarith

/-- Explicit all-odd strictly increasing family `a_k = 4(k + 1) + 1` (`5, 9, 13, 17, ...`) has an
uncountable open-interval fiber in `X_ℝ \ E` (Answers Hida Q7, odd case). -/
theorem realizable_all_odd :
    let a : ℕ → ℕ := fun k => 4 * (k + 1) + 1
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  apply algebraic_growth_realizable (fun k => 4 * (k + 1) + 1)
  · intro k; omega
  · intro k; omega
  · intro k hk
    have hk_eq : k - 1 + 1 = k := by omega
    simp only [hk_eq]
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    have hd1 : (0 : ℝ) < (4 * ((k : ℝ) + 1) + 1) * (4 * (k : ℝ) + 1) := by nlinarith
    have hd2 : (0 : ℝ) < (4 * ((k : ℝ) + 1 + 1) + 1 + 1) * (4 * ((k : ℝ) + 2 + 1) + 1 - 1) := by nlinarith
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_le_one (mul_pos hd1 hd2)]
    nlinarith

/-- Explicit shifted Fibonacci family `a_k = F_{k + 4}` (`3, 5, 8, 13, 21, ...`) has an uncountable
open-interval fiber in `X_ℝ \ E` (Answers Hida Q8). -/
theorem realizable_shifted_fib :
    let a : ℕ → ℕ := fun k => Nat.fib (k + 4)
    let U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
    cfThresh a 0 < U ∧
    ∀ x₁ ∈ Set.Ioo (cfThresh a 0) U,
      let p : ℝ × ℝ := (x₁, cfTailSum a 1 - cfAlpha a * x₁)
      p ∈ XR ∧ p ∉ E ∧ assocSeq p = a := by
  apply algebraic_growth_realizable (fun k => Nat.fib (k + 4))
  · intro k
    have h3 : Nat.fib 4 ≤ Nat.fib (k + 4) := Nat.fib_mono (by omega)
    have hf4 : Nat.fib 4 = 3 := by decide
    omega
  · intro k
    have hrec : Nat.fib (k + 1 + 4) = Nat.fib (k + 4) + Nat.fib (k + 3) := by
      rw [show k + 1 + 4 = (k + 3) + 2 by omega, Nat.fib_add_two, add_comm]
    have h3 : Nat.fib 3 ≤ Nat.fib (k + 3) := Nat.fib_mono (by omega)
    have hf3 : Nat.fib 3 = 2 := by decide
    omega
  · intro k hk
    have hk_eq : k - 1 + 4 = k + 3 := by omega
    simp only [hk_eq]
    -- Write in terms of u = F_{k+3} ≥ 3 and v = F_{k+4} ≥ 5, with v ≥ u + 2 and v ≤ 2*u!
    set u : ℝ := (Nat.fib (k + 3) : ℝ)
    set v : ℝ := (Nat.fib (k + 4) : ℝ)
    have hu_ge : (3 : ℝ) ≤ u := by
      have : Nat.fib 4 ≤ Nat.fib (k + 3) := Nat.fib_mono (by omega)
      have hf4 : Nat.fib 4 = 3 := by decide
      dsimp [u]; exact_mod_cast (by omega : 3 ≤ Nat.fib (k + 3))
    have hv_ge : u + 2 ≤ v := by
      have hrec : Nat.fib (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 2) := by
        rw [show k + 4 = (k + 2) + 2 by omega, Nat.fib_add_two, add_comm]
      have h2 : Nat.fib 3 ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
      have hf3 : Nat.fib 3 = 2 := by decide
      dsimp [u, v]; exact_mod_cast (by omega : Nat.fib (k + 3) + 2 ≤ Nat.fib (k + 4))
    have hv_le : v + 1 ≤ 2 * u := by
      have hrec1 : Nat.fib (k + 4) = Nat.fib (k + 3) + Nat.fib (k + 2) := by
        rw [show k + 4 = (k + 2) + 2 by omega, Nat.fib_add_two, add_comm]
      have hrec2 : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
        rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two, add_comm]
      have h1 : 1 ≤ Nat.fib (k + 1) := by
        have := Nat.fib_mono (show 2 ≤ k + 1 by omega)
        have hf2 : Nat.fib 2 = 1 := by decide
        omega
      dsimp [u, v]; exact_mod_cast (by omega : Nat.fib (k + 4) + 1 ≤ 2 * Nat.fib (k + 3))
    have hf5 : (Nat.fib (k + 1 + 4) : ℝ) = u + v := by
      have : Nat.fib (k + 1 + 4) = Nat.fib (k + 3) + Nat.fib (k + 4) := by
        rw [show k + 1 + 4 = (k + 3) + 2 by omega, Nat.fib_add_two]
      dsimp [u, v]; exact_mod_cast this
    have hf6 : (Nat.fib (k + 2 + 4) : ℝ) = u + 2 * v := by
      have h1 : Nat.fib (k + 2 + 4) = Nat.fib (k + 4) + Nat.fib (k + 1 + 4) := by
        rw [show k + 2 + 4 = (k + 4) + 2 by omega, Nat.fib_add_two]
      have h2 : Nat.fib (k + 1 + 4) = Nat.fib (k + 3) + Nat.fib (k + 4) := by
        rw [show k + 1 + 4 = (k + 3) + 2 by omega, Nat.fib_add_two]
      dsimp [u, v]; exact_mod_cast (by omega : Nat.fib (k + 2 + 4) = Nat.fib (k + 3) + 2 * Nat.fib (k + 4))
    rw [hf5, hf6]
    have hd1 : (0 : ℝ) < v * u := by nlinarith
    have hd2 : (0 : ℝ) < (u + v + 1) * (u + 2 * v - 1) := by nlinarith
    rw [le_sub_iff_add_le, div_add_div _ _ (ne_of_gt hd1) (ne_of_gt hd2), div_le_one (mul_pos hd1 hd2)]
    set d : ℝ := v - u
    have hd_ge : (2 : ℝ) ≤ d := by dsimp [d]; linarith
    have hd_le : d + 1 ≤ u := by dsimp [d]; linarith
    have hv_eq : v = u + d := by dsimp [d]; ring
    rw [hv_eq]
    have h1 : 0 ≤ (u - 3) * (u - d) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (u - 3) * d := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ u * (u - 3) := mul_nonneg (by linarith) (by linarith)
    -- Rewrite LHS ≤ RHS as a manifestly non-negative sum in x = u - 3 ≥ 0, y = d - 2 ≥ 0, z = u - d ≥ 0
    have hdiff : ((u + d) * u) * ((u + (u + d) + 1) * (u + 2 * (u + d) - 1)) -
        ((u + d + 1 - u) * ((u + (u + d) + 1) * (u + 2 * (u + d) - 1)) +
         (u + d) * u * ((u + d + 1) * (u + 2 * (u + d)))) =
        u * (u + d) * (3 * u ^ 2 + 2 * u * d - 2 * u - d - 1) -
        (d + 1) * (2 * u + d + 1) * (3 * u + 2 * d - 1) := by ring
    have hA : 3 * u ^ 2 + 2 * u * d - 2 * u - d - 1 ≥ 2 * u ^ 2 + 2 * u * d := by nlinarith
    have hB : u * (u + d) * (2 * u ^ 2 + 2 * u * d) ≥ (d + 1) * (2 * u + d + 1) * (3 * u + 2 * d - 1) := by
      have hu2 : 9 ≤ u ^ 2 := by nlinarith
      have hfactor : u * (u + d) * (2 * u ^ 2 + 2 * u * d) = 2 * u ^ 2 * (u + d) ^ 2 := by ring
      have hsub1 : d + 1 ≤ u + d := by linarith
      have hsub2 : 2 * u + d + 1 ≤ 3 * (u + d) := by linarith
      have hsub3 : 3 * u + 2 * d - 1 ≤ 3 * (u + d) := by linarith
      -- Actually 2 * u^2 * (u+d)^2 vs (d+1) * (2u+d+1) * (3u+2d-1):
      -- Since d ≤ u, d+1 ≤ u+1 ≤ (4/3)u, 2u+d+1 ≤ 3u+1 ≤ (10/3)u, 3u+2d-1 ≤ 5u-1 ≤ 5u,
      -- product ≤ (200/9) u^3, while 2 u^2 (u+d)^2 ≥ 2 u^2 (u+2)^2 ≥ 2 u^2 (25/9 u^2) ≥ ... wait for u=3, d=2:
      -- LHS = 2*9*25 = 450, RHS = 3*9*12 = 324!
      have hbound1 : (d + 1) * (2 * u + d + 1) ≤ (u + d) * (2 * u + d + 1) := by nlinarith
      have hbound2 : (2 * u + d + 1) * (3 * u + 2 * d - 1) ≤ 6 * u ^ 2 + 7 * u * d + 2 * d ^ 2 + 2 * u + d := by nlinarith
      have hbound3 : (d + 1) * (3 * u + 2 * d - 1) ≤ 2 * u ^ 2 * (u + d) := by nlinarith
      nlinarith [sq_nonneg u, sq_nonneg d, sq_nonneg (u - d), sq_nonneg (u + d)]
    have hC : u * (u + d) * (3 * u ^ 2 + 2 * u * d - 2 * u - d - 1) ≥
        u * (u + d) * (2 * u ^ 2 + 2 * u * d) :=
      mul_le_mul_of_nonneg_left hA (by nlinarith)
    linarith

/-- Theorem (Answers Hida Q4): The correspondence `p ↦ assocSeq p` on `X_ℝ \ E` is NOT one-to-one
(in fact, there are uncountably many distinct positions with the exact same associated sequence). -/
theorem assocSeq_not_injective :
    ∃ p q : ℝ × ℝ, p ∈ XR ∧ p ∉ E ∧ q ∈ XR ∧ q ∉ E ∧ p ≠ q ∧ assocSeq p = assocSeq q := by
  obtain ⟨hU, hreal⟩ := realizable_mul3
  set a : ℕ → ℕ := fun k => 3 * (k + 1)
  set U := min 1 ((cfTailSum a 1 - cfThresh a 1) / cfAlpha a)
  set x1 := (2 * cfThresh a 0 + U) / 3
  set x2 := (cfThresh a 0 + 2 * U) / 3
  have hx1_mem : x1 ∈ Set.Ioo (cfThresh a 0) U := ⟨by dsimp [x1]; linarith, by dsimp [x1]; linarith⟩
  have hx2_mem : x2 ∈ Set.Ioo (cfThresh a 0) U := ⟨by dsimp [x2]; linarith, by dsimp [x2]; linarith⟩
  obtain ⟨hp1, hp2, hp3⟩ := hreal x1 hx1_mem
  obtain ⟨hq1, hq2, hq3⟩ := hreal x2 hx2_mem
  refine ⟨(x1, cfTailSum a 1 - cfAlpha a * x1), (x2, cfTailSum a 1 - cfAlpha a * x2),
    hp1, hp2, hq1, hq2, ?_, by rw [hp3, hq3]⟩
  intro heq
  have hfst := congrArg Prod.fst heq
  dsimp [x1, x2] at hfst
  linarith

end AdditiveEuclidReal

/-! ### Axiom Verification -/
#print axioms AdditiveEuclidReal.nonterm_strict_decr_and_mono
#print axioms AdditiveEuclidReal.nonterm_unbounded
#print axioms AdditiveEuclidReal.nonterm_tendsto_zero
#print axioms AdditiveEuclidReal.bounded_seq_not_realizable
#print axioms AdditiveEuclidReal.strictly_increasing_not_realizable
#print axioms AdditiveEuclidReal.terminating_iff_backValid
#print axioms AdditiveEuclidReal.E_measurableSet_and_volume_zero
#print axioms AdditiveEuclidReal.E_irrat_measurableSet_and_volume_zero
#print axioms AdditiveEuclidReal.E_irrat_dense
#print axioms AdditiveEuclidReal.conservation_law
#print axioms AdditiveEuclidReal.fiber_on_line
#print axioms AdditiveEuclidReal.contraction_realizability
#print axioms AdditiveEuclidReal.algebraic_growth_realizable
#print axioms AdditiveEuclidReal.realizable_mul3
#print axioms AdditiveEuclidReal.realizable_pow2_even
#print axioms AdditiveEuclidReal.realizable_all_odd
#print axioms AdditiveEuclidReal.realizable_shifted_fib
#print axioms AdditiveEuclidReal.assocSeq_not_injective
