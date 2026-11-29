import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Exact Enumeration and Asymptotic Density of P-Positions in Hida's Game of Flatten

This file formalizes a complete resolution of the first family of open questions in Section 4 of
Takanori Hida, *The Game of Flatten*, INTEGERS 26 (2026), #G6 (DOI: 10.5281/zenodo.24474225).

## Main Results
1. **Self-contained game formalization & Hida's Theorem 1** (`flatten_isPPos_iff`):
   Direct formalization of Hida's Definition 1 (`ValidMove`), well-foundedness (`validMove_wf`),
   game-theoretic P-positions (`IsPPos`), and a Pierce-expansion-free recurrence proof of
   `IsPPos λ ↔ (minPart λ : ℝ) / (λ.sum : ℝ) > cThresh λ.length` using `1 - k * c_k = c_{k+1}`
   and irrationality of `c_k`.
2. **Exact P-position counts** (`card_ppos_partsEq`, `card_ppos_partsLe`, `card_ppos_partsAll`):
   For all `n ≥ 1` and `k ≥ 1`,
   `#((partsEq n k).filter IsPPos) = p_{≤ k}(n - k * (⌊c_k n⌋ + 1))`
   (and `0` when the argument is negative), with summed exact formulas for `P(n, k)` and `P(n)`.
3. **Elementary Erdős–Lehner two-sided sandwich** (`partsLe_card_bounds`, `partsLe_asymptotic`):
   `choose (m + k - 1) (k - 1) ≤ k! * p_{≤ k}(m) ≤ choose (m + k*(k+1)/2 - 1) (k - 1)`,
   yielding `p_{≤ k}(m) ~ m^{k-1} / (k! (k-1)!)`.
4. **Exact P-position probability limits for fixed `k` and as `k → ∞`**
   (`prob_partsEq_tendsto`, `prob_partsLe_tendsto`, `limit_k_bounds`, `limit_k_tendsto_zero`):
   For every `k ≥ 1`, both `P(n, k) \ P(n, k - 1)` and `P(n, k)` have P-position probability
   converging to `L_k = (1 - k c_k)^{k-1} = c_{k+1}^{k-1}` as `n → ∞` (recovering Hida's
   `k = 2` limit `1 - 2 e⁻¹`), and `(k + 2)^{-(k - 1)} < L_k < (k + 1)^{-(k - 1)} → 0` as `k → ∞`.
5. **Global P-position density over all partitions `P(n)`** (`partsAll_card_ge_triples`,
   `prob_partsAll_tendsto_zero`):
   The probability that a uniformly random partition of `n` is a P-position converges to `0`
   as `n → ∞`, with an explicit `O(1/n)` upper bound via an elementary triple injection.
-/

open Filter Topology BigOperators

namespace FlattenGame

/-! ### 1. The Pierce–Euler Threshold Constants `c_k` -/

/-- The alternating partial sum `∑_{j=0}^{k-1} (-1)^j / j!`. -/
noncomputable def expNegPartial (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (j.factorial : ℝ)

/-- The Flatten P-position threshold constant
`c_k = (-1)^k * (k - 1)! * (e⁻¹ - ∑_{j=0}^{k-1} (-1)^j / j!)` for `k ≥ 1`. -/
noncomputable def cThresh (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * (Real.exp (-1) - expNegPartial k)

lemma expNegPartial_succ (k : ℕ) :
    expNegPartial (k + 1) = expNegPartial k + (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  unfold expNegPartial
  rw [Finset.sum_range_succ]

/-- Fundamental recurrence `1 - k * c_k = c_{k+1}` for all `k ≥ 1`. -/
theorem cThresh_rec (k : ℕ) (hk : 1 ≤ k) :
    1 - (k : ℝ) * cThresh k = cThresh (k + 1) := by
  unfold cThresh
  rw [expNegPartial_succ, Nat.add_sub_cancel]
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  rw [hpow, hfac]
  have hfm_ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hcancel : (k : ℝ) * ((k - 1).factorial : ℝ) * ((-1 : ℝ) ^ k / ((k : ℝ) * ((k - 1).factorial : ℝ))) =
      (-1 : ℝ) ^ k := mul_div_cancel₀ _ (mul_ne_zero hk_ne hfm_ne)
  have hrhs : -((-1 : ℝ) ^ k) * ((k : ℝ) * ((k - 1).factorial : ℝ)) *
      (Real.exp (-1) - (expNegPartial k + (-1 : ℝ) ^ k / ((k : ℝ) * ((k - 1).factorial : ℝ)))) =
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ k - (k : ℝ) * ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) *
        (Real.exp (-1) - expNegPartial k)) := by
    linear_combination (-1 : ℝ) ^ k * hcancel
  rw [hrhs, hsq]

/-- Alternating series identity for `Real.exp (-1)` via `NormedSpace.exp` / `Real.exp_eq_exp_ℝ`. -/
lemma exp_neg_one_hasSum :
    HasSum (fun j : ℕ => (-1 : ℝ) ^ j / (j.factorial : ℝ)) (Real.exp (-1)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)

/-- Remainder `(-1)^k * (e⁻¹ - ∑_{j<k} (-1)^j / j!)` as an alternating sum starting at `k`. -/
lemma exp_neg_one_tail (k : ℕ) :
    Real.exp (-1) - expNegPartial k =
      ∑' m : ℕ, (-1 : ℝ) ^ (k + m) / ((k + m).factorial : ℝ) := by
  have hs : Summable (fun j : ℕ => (-1 : ℝ) ^ j / (j.factorial : ℝ)) := exp_neg_one_hasSum.summable
  have hsum := hs.sum_add_tsum_nat_add k
  rw [exp_neg_one_hasSum.tsum_eq] at hsum
  unfold expNegPartial
  have hcomm : (∑' m : ℕ, (-1 : ℝ) ^ (m + k) / ((m + k).factorial : ℝ)) =
      ∑' m : ℕ, (-1 : ℝ) ^ (k + m) / ((k + m).factorial : ℝ) := by
    congr 1; ext m; rw [add_comm]
  linarith

/-- Alternating series bound: `0 < (-1)^k (e⁻¹ - expNegPartial k) < 1 / k!` for all `k ≥ 1`
(in fact, `1 / k! - 1 / (k + 1)! < (-1)^k (e⁻¹ - expNegPartial k) < 1 / k!`). -/
lemma exp_neg_one_tail_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 / (k.factorial : ℝ) - 1 / ((k + 1).factorial : ℝ) <
      (-1 : ℝ) ^ k * (Real.exp (-1) - expNegPartial k) ∧
    (-1 : ℝ) ^ k * (Real.exp (-1) - expNegPartial k) < 1 / (k.factorial : ℝ) := by
  have hterm : ∀ m : ℕ,
      (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + m) / ((k + m).factorial : ℝ)) =
      (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) := by
    intro m
    rw [pow_add]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ m / ((k + m).factorial : ℝ))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) := by rw [hsq, one_mul]
  have hs0 : Summable (fun j : ℕ => (-1 : ℝ) ^ j / (j.factorial : ℝ)) := exp_neg_one_hasSum.summable
  have hs_shift : Summable (fun m : ℕ => (-1 : ℝ) ^ (k + m) / ((k + m).factorial : ℝ)) :=
    hs0.comp_injective (add_right_injective k)
  have hrew : (-1 : ℝ) ^ k * (Real.exp (-1) - expNegPartial k) =
      ∑' m : ℕ, (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) := by
    rw [exp_neg_one_tail k, ← tsum_mul_left]
    congr 1; ext m; exact hterm m
  -- Pair consecutive terms `2*r` and `2*r+1`: each pair `1/(k+2r)! - 1/(k+2r+1)! > 0`!
  have hs_alt : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) := by
    simpa [hterm] using hs_shift.mul_left ((-1 : ℝ) ^ k)
  have hpair_pos : ∀ r : ℕ,
      0 < 1 / ((k + 2 * r).factorial : ℝ) - 1 / ((k + 2 * r + 1).factorial : ℝ) := by
    intro r
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (k + 2 * r).factorial < (k + 2 * r + 1).factorial := by
      rw [Nat.factorial_succ]
      have hpos : 0 < (k + 2 * r).factorial := Nat.factorial_pos _
      nlinarith
    exact_mod_cast this
  -- Group into even-odd pairs using `tsum_even_add_odd`? Better: partial sums of `2*N` and `2*N+1`!
  have hlim : Tendsto (fun N => ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m / ((k + m).factorial : ℝ))
      atTop (𝓝 (∑' m : ℕ, (-1 : ℝ) ^ m / ((k + m).factorial : ℝ))) :=
    hs_alt.hasSum.tendsto_sum_nat
  -- Even partial sums strictly increase, odd partial sums strictly decrease!
  have heven_ge : ∀ N : ℕ,
      1 / (k.factorial : ℝ) - 1 / ((k + 1).factorial : ℝ) +
        (1 / ((k + 2).factorial : ℝ) - 1 / ((k + 3).factorial : ℝ)) ≤
      ∑ m ∈ Finset.range (2 * (N + 2)), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, add_zero, pow_zero, pow_one]
      norm_num; ring_nf; linarith
    | succ N ih =>
      have hstep : ∑ m ∈ Finset.range (2 * (N + 1 + 2)), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) =
          (∑ m ∈ Finset.range (2 * (N + 2)), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) +
          (1 / ((k + 2 * (N + 2)).factorial : ℝ) - 1 / ((k + 2 * (N + 2) + 1).factorial : ℝ)) := by
        rw [show 2 * (N + 1 + 2) = 2 * (N + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * (N + 2)) = 1 := by rw [pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * (N + 2) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [h1, h2, show k + (2 * (N + 2) + 1) = k + 2 * (N + 2) + 1 by omega]
        ring
      rw [hstep]
      linarith [hpair_pos (N + 2)]
  have hodd_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range (2 * (N + 1) + 1), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) ≤
      1 / (k.factorial : ℝ) - (1 / ((k + 1).factorial : ℝ) - 1 / ((k + 2).factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, add_zero, pow_zero, pow_one]
      norm_num; ring_nf; linarith
    | succ N ih =>
      have hstep : ∑ m ∈ Finset.range (2 * (N + 1 + 1) + 1), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ) =
          (∑ m ∈ Finset.range (2 * (N + 1) + 1), (-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) -
          (1 / ((k + (2 * (N + 1) + 1)).factorial : ℝ) - 1 / ((k + (2 * (N + 1) + 1) + 1).factorial : ℝ)) := by
        rw [show 2 * (N + 1 + 1) + 1 = (2 * (N + 1) + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * (N + 1) + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * (N + 1) + 1 + 1) = 1 := by
          rw [show 2 * (N + 1) + 1 + 1 = 2 * (N + 2) by omega, pow_mul]; norm_num
        rw [h1, h2, show k + (2 * (N + 1) + 1 + 1) = k + (2 * (N + 1) + 1) + 1 by omega]
        ring
      rw [hstep]
      have hsub : 0 < 1 / ((k + (2 * (N + 1) + 1)).factorial : ℝ) -
          1 / ((k + (2 * (N + 1) + 1) + 1).factorial : ℝ) := by
        apply sub_pos.mpr
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (k + (2 * (N + 1) + 1)).factorial < (k + (2 * (N + 1) + 1) + 1).factorial := by
          rw [Nat.factorial_succ]; have := Nat.factorial_pos (k + (2 * (N + 1) + 1)); nlinarith
        exact_mod_cast this
      linarith
  rw [hrew]
  constructor
  · have hlim_even : Tendsto (fun N => ∑ m ∈ Finset.range (2 * (N + 2)),
        (-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) atTop
        (𝓝 (∑' m : ℕ, (-1 : ℝ) ^ m / ((k + m).factorial : ℝ))) :=
      hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hle := ge_of_tendsto hlim_even (Eventually.of_forall heven_ge)
    linarith [hpair_pos 1]
  · have hlim_odd : Tendsto (fun N => ∑ m ∈ Finset.range (2 * (N + 1) + 1),
        (-1 : ℝ) ^ m / ((k + m).factorial : ℝ)) atTop
        (𝓝 (∑' m : ℕ, (-1 : ℝ) ^ m / ((k + m).factorial : ℝ))) :=
      hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
    have hle := le_of_tendsto hlim_odd (Eventually.of_forall hodd_le)
    have hgap : 0 < 1 / ((k + 1).factorial : ℝ) - 1 / ((k + 2).factorial : ℝ) := by
      apply sub_pos.mpr
      apply one_div_lt_one_div_of_lt (by positivity)
      have : (k + 1).factorial < (k + 2).factorial := by
        have h1 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
        have h2 := Nat.factorial_pos (k + 1); nlinarith
      exact_mod_cast this
    linarith

/-- Sharp two-sided bounds `1 / (k + 1) < c_k < 1 / k` for all `k ≥ 1`. -/
theorem cThresh_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) < cThresh k ∧ cThresh k < 1 / (k : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_neg_one_tail_bounds k hk
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  have hfac_k : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hfac_k1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hct : cThresh k = ((k - 1).factorial : ℝ) * ((-1 : ℝ) ^ k * (Real.exp (-1) - expNegPartial k)) := by
    unfold cThresh; ring
  rw [hct]
  constructor
  · have hmul := mul_lt_mul_of_pos_left hlo hfac_pos
    have hcalc : ((k - 1).factorial : ℝ) * (1 / (k.factorial : ℝ) - 1 / ((k + 1).factorial : ℝ)) =
        1 / ((k : ℝ) + 1) := by
      rw [hfac_k1, hfac_k]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfm_ne : ((k - 1).factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
      field_simp [hk_ne, hk1_ne, hfm_ne]; ring
    linarith
  · have hmul := mul_lt_mul_of_pos_left hhi hfac_pos
    have hcalc : ((k - 1).factorial : ℝ) * (1 / (k.factorial : ℝ)) = 1 / (k : ℝ) := by
      rw [hfac_k]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hfm_ne : ((k - 1).factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
      field_simp [hk_ne, hfm_ne]
    linarith

lemma cThresh_pos (k : ℕ) (hk : 1 ≤ k) : 0 < cThresh k :=
  lt_trans (by positivity) (cThresh_bounds k hk).1

/-- `e⁻¹` is irrational (15-line Euler factorial proof from `cThresh_bounds`). -/
lemma exp_neg_one_irrational : Irrational (Real.exp (-1)) := by
  intro ⟨q, hq⟩
  set N : ℕ := max q.den 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hN_ge_den : q.den ≤ N := le_max_left _ _
  have hbd := cThresh_bounds (N + 1) (by omega)
  -- `N! * (e⁻¹ - expNegPartial (N + 1))` has absolute value `cThresh (N + 1) ∈ (0, 1/(N+1))`
  -- Yet `N! * q` and `N! * expNegPartial (N + 1)` are both integers!
  have hq_int : ∃ a : ℤ, (N.factorial : ℝ) * Real.exp (-1) = (a : ℝ) := by
    rw [← hq, Rat.cast_def]
    have hdvd : q.den ∣ N.factorial := Nat.dvd_factorial q.pos hN_ge_den
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨q.num * (m : ℤ), ?_⟩
    have hden_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
    have hm_r : (N.factorial : ℝ) = (q.den : ℝ) * (m : ℝ) := by exact_mod_cast hm
    rw [hm_r]; push_cast; field_simp [hden_ne]
  have hpart_int : ∃ b : ℤ, (N.factorial : ℝ) * expNegPartial (N + 1) = (b : ℝ) := by
    unfold expNegPartial
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        ∃ c : ℤ, (N.factorial : ℝ) * ((-1 : ℝ) ^ j / (j.factorial : ℝ)) = (c : ℝ) := by
      intro j hj
      have hj_le : j ≤ N := by rw [Finset.mem_range] at hj; omega
      obtain ⟨r, hr⟩ := Nat.factorial_dvd_factorial hj_le
      refine ⟨(-1 : ℤ) ^ j * (r : ℤ), ?_⟩
      have hjf_ne : (j.factorial : ℝ) ≠ 0 := by positivity
      have hr_r : (N.factorial : ℝ) = (j.factorial : ℝ) * (r : ℝ) := by exact_mod_cast hr
      rw [hr_r]; push_cast; field_simp [hjf_ne]
    choose f hf using hterm
    refine ⟨∑ j ∈ (Finset.range (N + 1)).attach, f j.1 j.2, ?_⟩
    push_cast
    rw [← Finset.sum_attach (Finset.range (N + 1))]
    exact Finset.sum_congr rfl fun j _ => hf j.1 j.2
  obtain ⟨a, ha⟩ := hq_int
  obtain ⟨b, hb⟩ := hpart_int
  have hct_int : cThresh (N + 1) = (((-1 : ℤ) ^ (N + 1) * (a - b) : ℤ) : ℝ) := by
    unfold cThresh
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination (-1 : ℝ) ^ (N + 1) * (ha - hb)
  set z : ℤ := (-1 : ℤ) ^ (N + 1) * (a - b)
  have hz_pos : (0 : ℝ) < (z : ℝ) := by rw [← hct_int]; exact cThresh_pos (N + 1) (by omega)
  have hz_lt1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by
    rw [← hct_int, Int.cast_one]
    have hlt : 1 / ((N + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < N + 1)
    exact lt_trans hbd.2 hlt
  have hz1 : (1 : ℤ) ≤ z := Int.cast_pos.mp hz_pos
  have hz2 : z < 1 := Int.cast_lt.mp hz_lt1
  omega

/-- Every threshold constant `c_k` (`k ≥ 1`) is irrational. -/
theorem cThresh_irrational (k : ℕ) (_hk : 1 ≤ k) : Irrational (cThresh k) := by
  intro ⟨q, hq⟩
  apply exp_neg_one_irrational
  have hpart_rat : ∃ r : ℚ, (r : ℝ) = expNegPartial k := by
    unfold expNegPartial
    refine ⟨∑ j ∈ Finset.range k, (-1 : ℚ) ^ j / (j.factorial : ℚ), ?_⟩
    push_cast; rfl
  obtain ⟨r, hr⟩ := hpart_rat
  have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hsign_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  refine ⟨q / ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ)) + r, ?_⟩
  push_cast
  rw [hq, hr]
  unfold cThresh
  field_simp [hsign_ne, hfac_ne]
  ring

/-! ### 2. Integer Partitions as Weakly Decreasing Positive Lists -/

/-- A list of positive integers sorted in weakly decreasing order represents an integer partition. -/
def isPart (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

instance decidableIsPart (l : List ℕ) : Decidable (isPart l) := by
  unfold isPart; infer_instance

/-- Smallest part `s(λ)` of a partition `λ` (last element of the weakly decreasing list, `0` if empty). -/
def minPart (l : List ℕ) : ℕ := l.getLastD 0

/-- Residual `r(λ) = |λ| - k * s(λ)`. -/
def res (l : List ℕ) : ℕ := l.sum - l.length * minPart l

lemma getLastD_eq_getLast_of_ne_nil {l : List ℕ} (hl : l ≠ []) :
    l.getLastD 0 = l.getLast hl := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih (List.cons_ne_nil _ _)

lemma getLastD_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : minPart l ∈ l := by
  unfold minPart
  rw [getLastD_eq_getLast_of_ne_nil hl]
  exact List.getLast_mem hl

lemma minPart_pos {l : List ℕ} (hp : isPart l) (hl : l ≠ []) : 0 < minPart l :=
  hp.2 _ (getLastD_mem_of_ne_nil hl)

lemma minPart_le_mem {l : List ℕ} (hp : isPart l) {x : ℕ} (hx : x ∈ l) : minPart l ≤ x := by
  induction l generalizing x with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp [minPart]
    | cons b t' =>
      have hpair := List.pairwise_cons.mp hp.1
      have hpt : isPart (b :: t') := ⟨hpair.2, fun y hy => hp.2 y (List.mem_cons_of_mem a hy)⟩
      have hmin_eq : minPart (a :: b :: t') = minPart (b :: t') := rfl
      rw [hmin_eq]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (ih hpt List.mem_cons_self) (hpair.1 b List.mem_cons_self)
      · exact ih hpt hx'

lemma list_mul_le_sum {m : ℕ} {l : List ℕ} (h : ∀ x ∈ l, m ≤ x) :
    l.length * m ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]
    have ha := h a List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    omega

lemma len_mul_minPart_le_sum {l : List ℕ} (hp : isPart l) :
    l.length * minPart l ≤ l.sum :=
  list_mul_le_sum (fun _ hx => minPart_le_mem hp hx)

lemma sum_eq_len_mul_minPart_add_res {l : List ℕ} (hp : isPart l) :
    l.sum = l.length * minPart l + res l := by
  unfold res
  exact (Nat.add_sub_of_le (len_mul_minPart_le_sum hp)).symm

lemma len_le_sum {l : List ℕ} (hp : isPart l) : l.length ≤ l.sum := by
  cases l with
  | nil => simp
  | cons a t =>
    have h1 := minPart_pos hp (List.cons_ne_nil _ _)
    have h2 := len_mul_minPart_le_sum hp
    nlinarith

lemma res_eq_zero_iff_all_eq {l : List ℕ} (hp : isPart l) :
    res l = 0 ↔ ∀ x ∈ l, x = minPart l := by
  constructor
  · intro hr x hx
    have hsum := sum_eq_len_mul_minPart_add_res hp
    rw [hr, add_zero] at hsum
    by_contra hne
    have hlt : minPart l < x := lt_of_le_of_ne (minPart_le_mem hp hx) (Ne.symm hne)
    -- Sum of `(y - minPart l)` over `l` is ≥ `x - minPart l ≥ 1`, contradicting `l.sum = l.length * minPart l`
    have hgt : l.length * minPart l < l.sum := by
      have : ∀ (m : List ℕ), (∀ y ∈ m, minPart l ≤ y) → (∃ y ∈ m, minPart l < y) →
          m.length * minPart l < m.sum := by
        intro m
        induction m with
        | nil => rintro _ ⟨_, h, _⟩; simp at h
        | cons a t ih =>
          intro hle ⟨y, hy, hylt⟩
          simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]
          rcases List.mem_cons.mp hy with rfl | hy'
          · have ht : t.length * minPart l ≤ t.sum :=
              list_mul_le_sum (fun z hz => hle z (List.mem_cons_of_mem y hz))
            omega
          · have ha : minPart l ≤ a := hle a (List.mem_cons_self)
            have ht := ih (fun z hz => hle z (List.mem_cons_of_mem a hz)) ⟨y, hy', hylt⟩
            omega
      exact this l (fun y hy => minPart_le_mem hp hy) ⟨x, hx, hlt⟩
    omega
  · intro hall
    unfold res
    have hsum : l.sum = l.length * minPart l := by
      have : l = List.replicate l.length (minPart l) := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      conv_lhs => rw [this]
      simp [List.sum_replicate, smul_eq_mul]
    omega

/-! ### 3. Exact Rules of Flatten (Hida Definition 1) and Self-Contained Proof of Hida's Theorem 1 -/

/-- Valid move in Hida's Game of Flatten (Definition 1 of INTEGERS 26 (2026) #G6). -/
def ValidMove (l l' : List ℕ) : Prop :=
  isPart l ∧ isPart l' ∧ l ≠ [] ∧ l' ≠ [] ∧
  l'.sum = l.sum ∧
  l.length < l'.length ∧
  (∀ i < l.length, l'.getD i 0 ≤ l.getD i 0) ∧
  (∀ i, l.length - 1 ≤ i → i < l'.length - 1 → l'.getD i 0 = minPart l) ∧
  (l'.getD (l'.length - 1) 0 < minPart l → ∀ i < l'.length - 1, l'.getD i 0 = minPart l)

/-- Well-foundedness of `ValidMove` (ending condition): `l.sum - l.length` strictly decreases. -/
theorem validMove_wf : WellFounded (fun l' l => ValidMove l l') := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun l : List ℕ => l.sum - l.length)) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro l' l h
  obtain ⟨hpl, hpl', _, _, hsum, hlen, _, _, _⟩ := h
  have hle' := len_le_sum hpl'
  show l'.sum - l'.length < l.sum - l.length
  omega

/-- Game-theoretic P-positions of Flatten, defined recursively via `validMove_wf`. -/
def IsPPos : List ℕ → Prop :=
  validMove_wf.fix (fun l ih => ∀ l', (h : ValidMove l l') → ¬ ih l' h)

lemma isPPos_iff (l : List ℕ) : IsPPos l ↔ ∀ l', ValidMove l l' → ¬ IsPPos l' := by
  unfold IsPPos
  rw [WellFounded.fix_eq]

/-- Hida's canonical flattening move `φ(λ)`:
if `s(λ) ∣ |λ|`, `(s(λ)^{|λ|/s(λ)})`; otherwise `(s(λ)^{⌊|λ|/s(λ)⌋}, |λ| % s(λ))`. -/
def phi (l : List ℕ) : List ℕ :=
  let s := minPart l
  let n := l.sum
  if n % s = 0 then List.replicate (n / s) s
  else List.replicate (n / s) s ++ [n % s]

lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD, hi]

lemma list_getLastD_eq_getD {l : List ℕ} (hl : l ≠ []) :
    l.getLastD 0 = l.getD (l.length - 1) 0 := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  rw [list_getD_eq_getElem (by omega), getLastD_eq_getLast_of_ne_nil hl, List.getLast_eq_getElem]

lemma isPart_replicate {k s : ℕ} (hs : 0 < s) : isPart (List.replicate k s) := by
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  intro x hx; rw [List.mem_replicate] at hx; omega

lemma isPart_replicate_append_singleton {k s r : ℕ} (hr0 : 0 < r) (hrs : r ≤ s) :
    isPart (List.replicate k s ++ [r]) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_replicate] at ha
    rw [List.mem_singleton] at hb
    omega
  · intro x hx
    rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> omega

lemma phi_isPart {l : List ℕ} (hp : isPart l) (hl : l ≠ []) : isPart (phi l) := by
  unfold phi
  dsimp only
  have hs := minPart_pos hp hl
  split_ifs with hmod
  · exact isPart_replicate hs
  · have hr0 : 0 < l.sum % minPart l := Nat.pos_of_ne_zero hmod
    have hrs : l.sum % minPart l ≤ minPart l := le_of_lt (Nat.mod_lt _ hs)
    exact isPart_replicate_append_singleton hr0 hrs

lemma phi_sum {l : List ℕ} (hp : isPart l) (hl : l ≠ []) : (phi l).sum = l.sum := by
  unfold phi
  dsimp only
  have hs := minPart_pos hp hl
  split_ifs with hmod
  · simp [List.sum_replicate, smul_eq_mul]
    have := Nat.div_add_mod l.sum (minPart l)
    rw [hmod, add_zero, mul_comm] at this
    exact this
  · simp [List.sum_append, List.sum_replicate, smul_eq_mul]
    have := Nat.div_add_mod l.sum (minPart l)
    rw [mul_comm] at this
    exact this

lemma phi_ne_nil {l : List ℕ} (hp : isPart l) (hl : l ≠ []) : phi l ≠ [] := by
  intro h
  have hsum := phi_sum hp hl
  rw [h, List.sum_nil] at hsum
  have hpos : 0 < l.sum := by
    have := len_le_sum hp
    have := List.length_pos_of_ne_nil hl
    omega
  omega

/-- If `res l > 0`, then `ValidMove l (phi l)` holds. -/
lemma validMove_phi {l : List ℕ} (hp : isPart l) (hl : l ≠ []) (hr : 0 < res l) :
    ValidMove l (phi l) := by
  have hs := minPart_pos hp hl
  have hsum_eq := sum_eq_len_mul_minPart_add_res hp
  have hphi_p := phi_isPart hp hl
  have hphi_s := phi_sum hp hl
  have hphi_ne := phi_ne_nil hp hl
  have hdiv_ge : l.length ≤ l.sum / minPart l := by
    rw [Nat.le_div_iff_mul_le hs]
    exact len_mul_minPart_le_sum hp
  have hlen_lt : l.length < (phi l).length := by
    unfold phi
    dsimp only
    split_ifs with hmod
    · simp only [List.length_replicate]
      have : l.length * minPart l < (l.sum / minPart l) * minPart l := by
        have hdm := Nat.div_add_mod l.sum (minPart l)
        rw [hmod, add_zero, mul_comm] at hdm
        omega
      exact Nat.lt_of_mul_lt_mul_right this
    · simp only [List.length_append, List.length_replicate, List.length_singleton]
      omega
  have hphi_getD : ∀ i < (phi l).length - 1, (phi l).getD i 0 = minPart l := by
    intro i hi
    unfold phi at hi ⊢
    dsimp only at hi ⊢
    split_ifs at hi ⊢ with hmod
    · simp only [List.length_replicate] at hi
      rw [list_getD_eq_getElem (by simp; omega), List.getElem_replicate]
    · simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
      rw [list_getD_eq_getElem (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
  refine ⟨hp, hphi_p, hl, hphi_ne, hphi_s, hlen_lt, ?_, ?_, ?_⟩
  · intro i hi
    rw [hphi_getD i (by omega), list_getD_eq_getElem hi]
    exact minPart_le_mem hp (List.getElem_mem hi)
  · intro i _ hi
    exact hphi_getD i hi
  · intro _ i hi
    exact hphi_getD i hi

/-- Hida Lemma 1(i): `res l = 0` iff there is no valid move from `l`. -/
lemma res_eq_zero_iff_no_move {l : List ℕ} (hp : isPart l) (hl : l ≠ []) :
    res l = 0 ↔ ∀ l', ¬ ValidMove l l' := by
  constructor
  · intro hr l' hm
    have hpl' := hm.2.1
    have hsum := hm.2.2.2.2.1
    have hlen := hm.2.2.2.2.2.1
    have hall := (res_eq_zero_iff_all_eq hp).mp hr
    -- Since every part of `l` is `minPart l`, every `l'[i] ≤ minPart l` for `i < l.length`
    -- Wait: `l'.sum = l.sum = l.length * minPart l`, and `l'.length > l.length`!
    -- For `i < l.length - 1`, `l'[i] ≤ l[i] = minPart l`;
    -- For `l.length - 1 ≤ i < l'.length - 1`, `l'[i] = minPart l`.
    -- Wait: if `l'[l'.length - 1] < minPart l`, then all previous entries are `minPart l`,
    -- so `l'.sum = (l'.length - 1) * minPart l + l'[l'.length - 1] ≥ l.length * minPart l + 1 > l.sum`!
    -- If `l'[l'.length - 1] ≥ minPart l`, since `l'` is sorted descending, EVERY entry of `l'` is `≥ minPart l`,
    -- so `l'.sum ≥ l'.length * minPart l ≥ (l.length + 1) * minPart l > l.sum`!
    have hs := minPart_pos hp hl
    have hsum_l : l.sum = l.length * minPart l := by
      have := sum_eq_len_mul_minPart_add_res hp; omega
    have hlast := hm.2.2.2.2.2.2.2.2
    by_cases hlt : l'.getD (l'.length - 1) 0 < minPart l
    · have hall' := hlast hlt
      have hpos_last : 0 < l'.getD (l'.length - 1) 0 := by
        rw [list_getD_eq_getElem (by omega)]
        exact hpl'.2 _ (List.getElem_mem (by omega))
      have hsum_ge : (l'.length - 1) * minPart l + l'.getD (l'.length - 1) 0 ≤ l'.sum := by
        have hdrop : l' = l'.dropLast ++ [l'.getD (l'.length - 1) 0] := by
          have hne : l' ≠ [] := hm.2.2.2.1
          rw [← list_getLastD_eq_getD hne, getLastD_eq_getLast_of_ne_nil hne]
          exact (List.dropLast_append_getLast hne).symm
        conv_rhs => rw [hdrop]
        rw [List.sum_append, List.sum_singleton]
        have hdl : l'.dropLast = List.replicate (l'.length - 1) (minPart l) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            rw [List.getElem_dropLast, List.getElem_replicate]
            have hi' : i < l'.length - 1 := by simpa using hi1
            have := hall' i hi'
            rwa [list_getD_eq_getElem (by omega)] at this
        rw [hdl, List.sum_replicate, smul_eq_mul]
      have hmul : l.length * minPart l ≤ (l'.length - 1) * minPart l :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hge : minPart l ≤ minPart l' := by
        have : minPart l' = l'.getD (l'.length - 1) 0 := list_getLastD_eq_getD hm.2.2.2.1
        omega
      have hsum_ge : l'.length * minPart l ≤ l'.sum :=
        le_trans (Nat.mul_le_mul_left _ hge) (len_mul_minPart_le_sum hpl')
      nlinarith
  · intro hno
    by_contra hr
    exact hno (phi l) (validMove_phi hp hl (Nat.pos_of_ne_zero hr))

/-- Hida Lemma 1(ii): If `0 < res l ≤ minPart l`, then `phi l` is the UNIQUE valid move from `l`. -/
lemma unique_move_of_res_le {l : List ℕ} (hp : isPart l) (hl : l ≠ [])
    (hr0 : 0 < res l) (hrle : res l ≤ minPart l) :
    ∀ l', ValidMove l l' → l' = phi l := by
  intro l' hm
  obtain ⟨_, hpl', _, hl', hsum, hlen, hle, hmid, hlast⟩ := hm
  have hs := minPart_pos hp hl
  have hsum_l := sum_eq_len_mul_minPart_add_res hp
  -- First show `l'.length = l.length + 1` and all first `l.length` entries are `minPart l`!
  -- Wait: if `l'.getD (l'.length - 1) 0 ≥ minPart l`, then `minPart l' ≥ minPart l`, so
  -- `l'.sum ≥ l'.length * minPart l ≥ (l.length + 1) * minPart l`.
  -- Since `l'.sum = l.sum = l.length * minPart l + res l ≤ (l.length + 1) * minPart l`,
  -- this can ONLY happen when `res l = minPart l`, `l'.length = l.length + 1`, and ALL entries of `l'` equal `minPart l`!
  -- If `l'.getD (l'.length - 1) 0 < minPart l`, then by `hlast`, all first `l'.length - 1` entries equal `minPart l`,
  -- so `l'.sum = (l'.length - 1) * minPart l + l'[last]`, which forces `l'.length - 1 = l.length` and `l'[last] = res l`!
  by_cases hlt : l'.getD (l'.length - 1) 0 < minPart l
  · have hall' := hlast hlt
    have hpos_last : 0 < l'.getD (l'.length - 1) 0 := by
      rw [list_getD_eq_getElem (by omega)]
      exact hpl'.2 _ (List.getElem_mem (by omega))
    have hdrop : l' = List.replicate (l'.length - 1) (minPart l) ++ [l'.getD (l'.length - 1) 0] := by
      have h1 : l' = l'.dropLast ++ [l'.getD (l'.length - 1) 0] := by
        rw [← list_getLastD_eq_getD hl', getLastD_eq_getLast_of_ne_nil hl']
        exact (List.dropLast_append_getLast hl').symm
      conv_lhs => rw [h1]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 _
      rw [List.getElem_dropLast, List.getElem_replicate]
      have hi' : i < l'.length - 1 := by simpa using hi1
      have := hall' i hi'
      rwa [list_getD_eq_getElem (by omega)] at this
    have hsum' : l'.sum = (l'.length - 1) * minPart l + l'.getD (l'.length - 1) 0 := by
      conv_lhs => rw [hdrop]
      simp [List.sum_append, List.sum_replicate, smul_eq_mul]
    have hlen_eq : l'.length - 1 = l.length := by nlinarith
    have hlast_eq : l'.getD (l'.length - 1) 0 = res l := by nlinarith
    have hr_lt : res l < minPart l := by omega
    have hmod : l.sum % minPart l = res l := by
      rw [hsum_l, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hdiv : l.sum / minPart l = l.length := by
      rw [hsum_l, mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr_lt, add_zero]
    unfold phi; dsimp only
    have hmod_ne : l.sum % minPart l ≠ 0 := by omega
    rw [if_neg hmod_ne, hdiv, hmod]
    rw [hdrop, hlast_eq, hlen_eq]
  · have hge : minPart l ≤ minPart l' := by
      have : minPart l' = l'.getD (l'.length - 1) 0 := list_getLastD_eq_getD hl'
      omega
    have hsum_ge : l'.length * minPart l ≤ l'.sum :=
      le_trans (Nat.mul_le_mul_left _ hge) (len_mul_minPart_le_sum hpl')
    have hlen_eq : l'.length = l.length + 1 := by nlinarith
    have hres_eq : res l = minPart l := by nlinarith
    have hmin_eq : minPart l' = minPart l := by
      have := len_mul_minPart_le_sum hpl'
      nlinarith
    have hres' : res l' = 0 := by
      unfold res; rw [hsum, hsum_l, hlen_eq, hmin_eq, hres_eq]; ring_nf; omega
    have hall' := (res_eq_zero_iff_all_eq hpl').mp hres'
    have hl'_eq : l' = List.replicate (l.length + 1) (minPart l) := by
      rw [List.eq_replicate_iff]
      exact ⟨hlen_eq, fun x hx => by rw [hall' x hx, hmin_eq]⟩
    have hsum_mul : l.sum = (l.length + 1) * minPart l := by
      rw [hsum_l, hres_eq]; ring
    have hmod0 : l.sum % minPart l = 0 := by rw [hsum_mul]; exact Nat.mul_mod_left _ _
    have hdiv : l.sum / minPart l = l.length + 1 := by
      rw [hsum_mul, Nat.mul_div_cancel _ hs]
    unfold phi; dsimp only
    simp only [hmod0, ↓reduceIte, hdiv]
    exact hl'_eq

/-- Helper to reduce a weakly decreasing list of integers `≥ s` by subtracting a total of `D`
(where `D ≤ res l`), keeping it weakly decreasing and `≥ s`. -/
def reduceList (s : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: t, D =>
      let take := min (x - s) D
      (x - take) :: reduceList s t (D - take)

-- Wait: `reduceList` from the front could break sortedness if we reduce `x` below `t.head`!
-- Reducing from the BACK (or taking `max s (x - ...)`? Even simpler: water-filling / greedy from the FRONT by reducing the MAXIMUM elements? No, greedy from the BACK? Wait:
-- If we reduce from the BACK (`x :: t`, recurse on `t` first, then reduce `x` by remaining `D`),
-- then EVERY element of `t` is reduced FIRST down to `s`, so `t'` is `≤ t` and sorted, and when we reduce `x`,
-- `x` is only reduced AFTER all of `t` has ALREADY been reduced all the way down to `s`!
-- SO `x - take ≥ s = t'.head` ALWAYS!!
-- OH!! THAT'S SO CLEAN!!

/-- Reduce elements from the back down to `s` until total reduction equals `D`. -/
def reduceFromBack (s : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], D => ([], D)
  | x :: t, D =>
      let (t', rem) := reduceFromBack s t D
      let take := min (x - s) rem
      ((x - take) :: t', rem - take)

lemma reduceFromBack_spec (s : ℕ) (l : List ℕ) (D : ℕ)
    (hsort : l.Pairwise (· ≥ ·)) (hge : ∀ x ∈ l, s ≤ x) :
    let (l', rem) := reduceFromBack s l D
    l'.length = l.length ∧
    l'.Pairwise (· ≥ ·) ∧
    (∀ x ∈ l', s ≤ x) ∧
    (∀ i < l.length, l'.getD i 0 ≤ l.getD i 0) ∧
    l'.sum + (D - rem) = l.sum ∧
    rem ≤ D ∧
    (0 < rem → ∀ x ∈ l', x = s) := by
  induction l generalizing D with
  | nil => simp [reduceFromBack]
  | cons a t ih =>
    have hpair := List.pairwise_cons.mp hsort
    have hge_t : ∀ x ∈ t, s ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hge_a : s ≤ a := hge a List.mem_cons_self
    obtain ⟨hlen, hsort', hge', hle', hsum', hrem_le, hall_s⟩ := ih D hpair.2 hge_t
    dsimp only [reduceFromBack]
    set res_t := reduceFromBack s t D
    set t' := res_t.1
    set rem := res_t.2
    set take := min (a - s) rem
    have htake_le1 : take ≤ a - s := min_le_left _ _
    have htake_le2 : take ≤ rem := min_le_right _ _
    refine ⟨by simp [hlen], ?_, ?_, ?_, ?_, by omega, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hsort'⟩
      intro y hy
      by_cases hrem0 : rem = 0
      · have htk0 : take = 0 := by omega
        rw [htk0, Nat.sub_zero]
        -- `y ∈ t'`, so `y = t'[j] ≤ t[j] ≤ a`!
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hlt_t : j < t.length := by omega
        have h1 := hle' j hlt_t
        rw [list_getD_eq_getElem hj, list_getD_eq_getElem hlt_t] at h1
        exact le_trans h1 (hpair.1 t[j] (List.getElem_mem hlt_t))
      · have hy_eq : y = s := hall_s (Nat.pos_of_ne_zero hrem0) y hy
        omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hge' x hx'
    · intro i hi
      cases i with
      | zero => simp [List.getD]
      | succ j =>
        have hj : j < t.length := by simp at hi; omega
        simpa [List.getD] using hle' j hj
    · simp only [List.sum_cons]
      omega
    · intro hrem_pos x hx
      have hrem_pos' : 0 < rem := by omega
      have htake_eq : take = a - s := by omega
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hall_s hrem_pos' x hx'

lemma reduceFromBack_rem_zero (s : ℕ) (l : List ℕ) (D : ℕ)
    (hsort : l.Pairwise (· ≥ ·)) (hge : ∀ x ∈ l, s ≤ x) (hD : D + l.length * s ≤ l.sum) :
    (reduceFromBack s l D).2 = 0 := by
  have h := reduceFromBack_spec s l D hsort hge
  obtain ⟨hlen, _, _, _, hsum, hrem_le, hall_s⟩ := h
  by_contra hne
  have hall := hall_s (Nat.pos_of_ne_zero hne)
  have hsum_eq : (reduceFromBack s l D).1.sum = l.length * s := by
    have : (reduceFromBack s l D).1 = List.replicate l.length s :=
      List.eq_replicate_iff.mpr ⟨hlen, hall⟩
    rw [this, List.sum_replicate, smul_eq_mul]
  omega

/-- Hida Lemma 2: If `minPart l < res l`, then `l` is an N-position (`¬ IsPPos l`). -/
lemma not_isPPos_of_minPart_lt_res {l : List ℕ} (hp : isPart l) (hl : l ≠ [])
    (hgt : minPart l < res l) : ¬ IsPPos l := by
  have hs := minPart_pos hp hl
  have hsum_l := sum_eq_len_mul_minPart_add_res hp
  -- Let `q = (res l - 1) / minPart l ≥ 1`, so `D = q * minPart l` satisfies `0 < res l - D ≤ minPart l`!
  set s := minPart l
  set q := (res l - 1) / s
  have hq_pos : 1 ≤ q := by
    dsimp [q]; rw [Nat.le_div_iff_mul_le hs]; dsimp [s] at hgt ⊢; omega
  set D := q * s
  have hD_lt : D < res l := by
    dsimp [D, q]
    have h1 := Nat.div_mul_le_self (res l - 1) s
    dsimp [s] at hgt h1 ⊢; omega
  have hrem_le_s : res l - D ≤ s := by
    dsimp [D, q]
    have hdm := Nat.div_add_mod (res l - 1) s
    have hml := Nat.mod_lt (res l - 1) hs
    have hmul : s * ((res l - 1) / s) = ((res l - 1) / s) * s := mul_comm _ _
    dsimp [s] at hgt hdm hml hmul ⊢; omega
  -- Construct `l' = (reduceFromBack s l D).1 ++ List.replicate q s`!
  set base := (reduceFromBack s l D).1
  set l' := base ++ List.replicate q s
  have hspec := reduceFromBack_spec s l D hp.1 (fun x hx => minPart_le_mem hp hx)
  have hrem0 : (reduceFromBack s l D).2 = 0 :=
    reduceFromBack_rem_zero s l D hp.1 (fun x hx => minPart_le_mem hp hx) (by omega)
  obtain ⟨hb_len, hb_sort, hb_ge, hb_le, hb_sum, _, _⟩ := hspec
  rw [hrem0, Nat.sub_zero] at hb_sum
  have hl'_part : isPart l' := by
    constructor
    · rw [List.pairwise_append]
      refine ⟨hb_sort, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at hb
      rw [hb.2]; exact hb_ge a ha
    · intro x hx
      rw [List.mem_append, List.mem_replicate] at hx
      rcases hx with hx' | ⟨_, rfl⟩
      · exact lt_of_lt_of_le hs (hb_ge x hx')
      · exact hs
  have hl'_ne : l' ≠ [] := by
    intro h; have := congrArg List.length h; simp [l'] at this; omega
  have hl'_sum : l'.sum = l.sum := by
    simp only [l', List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  have hl'_min : minPart l' = s := by
    unfold minPart
    rw [getLastD_eq_getLast_of_ne_nil hl'_ne]
    have hrep_ne : List.replicate q s ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hlast_eq : (base ++ List.replicate q s).getLast hl'_ne = (List.replicate q s).getLast hrep_ne :=
      List.getLast_append_of_ne_nil hl'_ne hrep_ne
    dsimp only [l'] at hlast_eq ⊢
    rw [hlast_eq, List.getLast_replicate]
  have hl'_len : l'.length = l.length + q := by
    dsimp only [l']; rw [List.length_append, List.length_replicate, hb_len]
  have hl'_res : res l' = res l - D := by
    unfold res
    rw [hl'_len, hl'_sum, hl'_min]
    have hmul : (l.length + q) * s = l.length * s + D := by dsimp [D]; ring
    rw [hmul, hsum_l]
    dsimp [s]; omega
  have hmove_l' : ValidMove l l' := by
    refine ⟨hp, hl'_part, hl, hl'_ne, hl'_sum, by omega, ?_, ?_, ?_⟩
    · intro i hi
      have hi_b : i < base.length := by rw [hb_len]; exact hi
      have hi_l' : i < l'.length := by omega
      have h1 : l'.getD i 0 = base.getD i 0 := by
        rw [list_getD_eq_getElem hi_l', list_getD_eq_getElem hi_b]
        dsimp only [l']
        exact List.getElem_append_left hi_b
      rw [h1]; exact hb_le i hi
    · intro i hi1 hi2
      by_cases hi_lt : i < l.length
      · have hi_b : i < base.length := by rw [hb_len]; exact hi_lt
        have hi_l' : i < l'.length := by omega
        have hi_eq : i = l.length - 1 := by omega
        have hle_s : base.getD i 0 ≤ s := by
          have h1 := hb_le i hi_lt
          have hlast_l : l.getD (l.length - 1) 0 = s := by
            rw [← list_getLastD_eq_getD hl]; rfl
          rw [hi_eq, hlast_l] at h1
          rw [hi_eq]; exact h1
        have hge_s : s ≤ base.getD i 0 := by
          rw [list_getD_eq_getElem hi_b]
          exact hb_ge _ (List.getElem_mem hi_b)
        have h1 : l'.getD i 0 = base.getD i 0 := by
          rw [list_getD_eq_getElem hi_l', list_getD_eq_getElem hi_b]
          dsimp only [l']
          exact List.getElem_append_left hi_b
        omega
      · have hi_l' : i < l'.length := by omega
        have hge_b : base.length ≤ i := by rw [hb_len]; omega
        rw [list_getD_eq_getElem hi_l']
        dsimp only [l']
        rw [List.getElem_append_right hge_b, List.getElem_replicate]
    · intro hlt
      have hlast' : l'.getD (l'.length - 1) 0 = s := by
        rw [← list_getLastD_eq_getD hl'_ne]; exact hl'_min
      dsimp [s] at hlast'; omega
  have hphi_eq : phi l' = phi l := by
    unfold phi; rw [hl'_sum, hl'_min]
  have hmove_phi : ValidMove l (phi l) := validMove_phi hp hl (by omega)
  have hmove_l'_phi : ValidMove l' (phi l') := validMove_phi hl'_part hl'_ne (by omega)
  have huniq : ∀ m, ValidMove l' m → m = phi l' :=
    unique_move_of_res_le hl'_part hl'_ne (by omega) (by omega)
  -- Either `IsPPos (phi l)` (so `l → phi l` wins) or `¬ IsPPos (phi l)` (so `IsPPos l'`, hence `l → l'` wins)!
  intro hP
  by_cases hPphi : IsPPos (phi l)
  · exact (isPPos_iff l).mp hP (phi l) hmove_phi hPphi
  · have hPl' : IsPPos l' := by
      rw [isPPos_iff]
      intro m hm
      rw [huniq m hm, hphi_eq]
      exact hPphi
    exact (isPPos_iff l).mp hP l' hmove_l' hPl'

/-- Self-contained proof of Hida's Theorem 1 (INTEGERS 26 (2026) #G6):
A partition `λ` of a positive integer is a P-position of Flatten if and only if
`s(λ) / |λ| > c_k`, where `k = λ.length`. -/
theorem flatten_isPPos_iff {l : List ℕ} (hp : isPart l) (hl : l ≠ []) :
    IsPPos l ↔ cThresh l.length < (minPart l : ℝ) / (l.sum : ℝ) := by
  -- Strong induction on `minPart l`!
  suffices h : ∀ s : ℕ, ∀ l : List ℕ, isPart l → l ≠ [] → minPart l = s →
      (IsPPos l ↔ cThresh l.length < (minPart l : ℝ) / (l.sum : ℝ)) from h (minPart l) l hp hl rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro l hp hl hs_eq
    have hs_pos : 0 < s := by rw [← hs_eq]; exact minPart_pos hp hl
    have hk_pos : 1 ≤ l.length := List.length_pos_of_ne_nil hl
    have hn_pos : (0 : ℝ) < (l.sum : ℝ) := by
      have := len_le_sum hp; exact_mod_cast (by omega : 0 < l.sum)
    have hsum_eq := sum_eq_len_mul_minPart_add_res hp
    have hbd := cThresh_bounds l.length hk_pos
    by_cases hr0 : res l = 0
    · -- Case 1: terminal position (`res l = 0`), so `IsPPos l` is True and `s / n = 1 / k > c_k`.
      have hP : IsPPos l := by
        rw [isPPos_iff]
        exact fun l' hm => ((res_eq_zero_iff_no_move hp hl).mp hr0 l' hm).elim
      have hratio : (minPart l : ℝ) / (l.sum : ℝ) = 1 / (l.length : ℝ) := by
        have hmul : (l.sum : ℝ) = (l.length : ℝ) * (minPart l : ℝ) := by
          rw [hsum_eq, hr0, add_zero]; push_cast; ring
        rw [hmul]
        have hm_ne : (minPart l : ℝ) ≠ 0 := by rw [hs_eq]; positivity
        have hk_ne : (l.length : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne, hk_ne]
      exact ⟨fun _ => by rw [hratio]; exact hbd.2, fun _ => hP⟩
    · by_cases hrle : res l ≤ minPart l
      · by_cases hreq : res l = minPart l
        · -- Case 2: `res l = s`, so unique move is `phi l` which is terminal (`IsPPos (phi l)`),
          -- hence `¬ IsPPos l`, and `s / n = 1 / (k + 1) < c_k`.
          have hmove := validMove_phi hp hl (Nat.pos_of_ne_zero hr0)
          have hphi_res0 : res (phi l) = 0 := by
            have hsum_mul : l.sum = (l.length + 1) * minPart l := by rw [hsum_eq, hreq]; ring
            have hmod0 : l.sum % minPart l = 0 := by rw [hsum_mul]; exact Nat.mul_mod_left _ _
            have hdiv : l.sum / minPart l = l.length + 1 := by
              rw [hsum_mul, Nat.mul_div_cancel _ (by omega)]
            unfold phi; dsimp only
            rw [if_pos hmod0, hdiv]
            unfold res minPart
            simp only [List.length_replicate, List.sum_replicate, smul_eq_mul]
            have hne_rep : List.replicate (l.length + 1) (l.getLastD 0) ≠ [] :=
              List.ne_nil_of_length_pos (by simp)
            rw [getLastD_eq_getLast_of_ne_nil hne_rep, List.getLast_replicate, Nat.sub_self]
          have hPphi : IsPPos (phi l) := by
            rw [isPPos_iff]
            exact fun m hm => ((res_eq_zero_iff_no_move (phi_isPart hp hl) (phi_ne_nil hp hl)).mp hphi_res0 m hm).elim
          have hnotP : ¬ IsPPos l := fun hP => (isPPos_iff l).mp hP (phi l) hmove hPphi
          have hratio : (minPart l : ℝ) / (l.sum : ℝ) = 1 / ((l.length : ℝ) + 1) := by
            have hmul : (l.sum : ℝ) = ((l.length : ℝ) + 1) * (minPart l : ℝ) := by
              have : l.sum = (l.length + 1) * minPart l := by rw [hsum_eq, hreq]; ring
              rw [this]; push_cast; ring
            rw [hmul]
            have hm_ne : (minPart l : ℝ) ≠ 0 := by rw [hs_eq]; positivity
            have hk1_ne : (l.length : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hm_ne, hk1_ne]
          exact ⟨fun hP => (hnotP hP).elim, fun hlt => by rw [hratio] at hlt; linarith [hbd.1]⟩
        · -- Case 3: `0 < res l < s`, unique move is `phi l` with length `k + 1` and `minPart (phi l) = res l < s`!
          have hr_lt : res l < minPart l := by omega
          have hmove := validMove_phi hp hl (Nat.pos_of_ne_zero hr0)
          have huniq := unique_move_of_res_le hp hl (Nat.pos_of_ne_zero hr0) hrle
          have hP_iff_not : IsPPos l ↔ ¬ IsPPos (phi l) := by
            rw [isPPos_iff]
            exact ⟨fun h => h (phi l) hmove, fun h l' hm => by rw [huniq l' hm]; exact h⟩
          have hmod : l.sum % minPart l = res l := by
            rw [hsum_eq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hdiv : l.sum / minPart l = l.length := by
            rw [hsum_eq, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
          have hphi_eq : phi l = List.replicate l.length (minPart l) ++ [res l] := by
            unfold phi; dsimp only; simp [hmod, hr0, hdiv]
          have hphi_len : (phi l).length = l.length + 1 := by simp [hphi_eq]
          have hphi_min : minPart (phi l) = res l := by
            unfold minPart
            rw [getLastD_eq_getLast_of_ne_nil (phi_ne_nil hp hl)]
            simp [hphi_eq]
          have hih := ih (res l) (by omega) (phi l) (phi_isPart hp hl) (phi_ne_nil hp hl) hphi_min
          rw [hP_iff_not, hih, hphi_len, hphi_min, phi_sum hp hl]
          -- Now `¬ (c_{k+1} < res l / n) ↔ c_k < s / n` using `1 - k * c_k = c_{k+1}` and `c_{k+1}` irrational!
          have hrec := cThresh_rec l.length hk_pos
          have hirr := cThresh_irrational (l.length + 1) (by omega)
          have hne_eq : cThresh (l.length + 1) ≠ (res l : ℝ) / (l.sum : ℝ) := by
            intro heq
            exact hirr ⟨(res l : ℚ) / (l.sum : ℚ), by
              rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; exact heq.symm⟩
          have hsum_r : (l.sum : ℝ) = (l.length : ℝ) * (minPart l : ℝ) + (res l : ℝ) := by
            exact_mod_cast hsum_eq
          have hdiv_eq : (res l : ℝ) / (l.sum : ℝ) = 1 - (l.length : ℝ) * ((minPart l : ℝ) / (l.sum : ℝ)) := by
            field_simp [ne_of_gt hn_pos]; linarith
          rw [hdiv_eq, ← hrec] at hne_eq ⊢
          have hk_r : (0 : ℝ) < (l.length : ℝ) := by positivity
          constructor
          · intro hnot
            have hle : 1 - (l.length : ℝ) * ((minPart l : ℝ) / (l.sum : ℝ)) ≤ 1 - (l.length : ℝ) * cThresh l.length :=
              not_lt.mp hnot
            have hlt : 1 - (l.length : ℝ) * ((minPart l : ℝ) / (l.sum : ℝ)) < 1 - (l.length : ℝ) * cThresh l.length :=
              lt_of_le_of_ne hle (Ne.symm hne_eq)
            nlinarith
          · intro hlt
            push Not
            nlinarith
      · -- Case 4: `minPart l < res l`, so `¬ IsPPos l` by Lemma 2, and `s / n < 1 / (k + 1) < c_k`!
        have hgt : minPart l < res l := by omega
        have hnotP := not_isPPos_of_minPart_lt_res hp hl hgt
        have hlt_ratio : (minPart l : ℝ) / (l.sum : ℝ) < 1 / ((l.length : ℝ) + 1) := by
          rw [div_lt_div_iff₀ hn_pos (by positivity)]
          have : (l.length + 1) * minPart l < l.sum := by nlinarith
          have hcast : ((l.length : ℝ) + 1) * (minPart l : ℝ) < (l.sum : ℝ) := by exact_mod_cast this
          linarith
        exact ⟨fun hP => (hnotP hP).elim, fun hlt => by linarith [hbd.1]⟩

/-! ### 4. Exact Enumerative Finsets and Shift Bijection -/

/-- Add `m` to every entry of a partition `l` (padded with zeros to length `k`). -/
def addMToAll (k m : ℕ) (l : List ℕ) : List ℕ :=
  (l ++ List.replicate (k - l.length) 0).map (· + m)

/-- Subtract `m` from every entry and drop zeros. -/
def subMFromAll (m : ℕ) (l : List ℕ) : List ℕ :=
  (l.map (· - m)).filter (· > 0)

lemma addMToAll_length (k m : ℕ) {l : List ℕ} (hl : l.length ≤ k) :
    (addMToAll k m l).length = k := by
  unfold addMToAll
  simp [Nat.add_sub_of_le hl]

lemma addMToAll_sum (k m : ℕ) {l : List ℕ} (hl : l.length ≤ k) :
    (addMToAll k m l).sum = l.sum + k * m := by
  unfold addMToAll
  rw [List.map_append, List.sum_append, List.map_replicate, zero_add, List.sum_replicate, smul_eq_mul]
  have h1 : ∀ t : List ℕ, (t.map (· + m)).sum = t.sum + t.length * m := by
    intro t; induction t with
    | nil => simp
    | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [h1 l]
  have : l.length * m + (k - l.length) * m = k * m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hl]
  omega

lemma addMToAll_isPart {k m : ℕ} (hm : 1 ≤ m) {l : List ℕ} (hp : isPart l) (_hl : l.length ≤ k) :
    isPart (addMToAll k m l) := by
  unfold addMToAll
  constructor
  · rw [List.pairwise_map]
    rw [List.pairwise_append]
    refine ⟨hp.1.imp (fun {a b} h => Nat.add_le_add_right h m),
      List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro a _ b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]; omega
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨y, _, rfl⟩
    omega

lemma addMToAll_minPart_ge {k m : ℕ} (hk : 1 ≤ k) {l : List ℕ} (hl : l.length ≤ k) :
    m ≤ minPart (addMToAll k m l) := by
  have hne : addMToAll k m l ≠ [] := by
    intro h; have := congrArg List.length h
    rw [addMToAll_length k m hl, List.length_nil] at this; omega
  have hmem := getLastD_mem_of_ne_nil hne
  change minPart (addMToAll k m l) ∈ addMToAll k m l at hmem
  unfold addMToAll at hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨y, _, hy⟩
  have heq : minPart (addMToAll k m l) = y + m := hy.symm
  omega

lemma subMFromAll_addMToAll {k m : ℕ} {l : List ℕ} (hp : isPart l) (_hl : l.length ≤ k) :
    subMFromAll m (addMToAll k m l) = l := by
  unfold subMFromAll addMToAll
  rw [List.map_map]
  have hcomp : ((fun x => x - m) ∘ (fun x => x + m)) = id := by
    funext x; simp
  rw [hcomp, List.map_id, List.filter_append]
  have h1 : l.filter (· > 0) = l := List.filter_eq_self.mpr (fun x hx => by simpa using hp.2 x hx)
  have h2 : (List.replicate (k - l.length) 0).filter (· > 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
  rw [h1, h2, List.append_nil]

lemma addMToAll_subMFromAll {k m : ℕ} {l : List ℕ} (hp : isPart l)
    (hlen : l.length = k) (hmin : m ≤ minPart l) :
    addMToAll k m (subMFromAll m l) = l := by
  -- Every element of `l` is `≥ m`; elements `> m` come before elements `= m` because `l` is sorted descending!
  have hge : ∀ x ∈ l, m ≤ x := fun x hx => le_trans hmin (minPart_le_mem hp hx)
  have hsplit : ∀ (t : List ℕ), t.Pairwise (· ≥ ·) → (∀ x ∈ t, m ≤ x) →
      t = (t.filter (· > m)) ++ List.replicate (t.length - (t.filter (· > m)).length) m := by
    intro t
    induction t with
    | nil => intros; simp
    | cons a r ih =>
      intro hsort hge_r
      have hpair := List.pairwise_cons.mp hsort
      have ha : m ≤ a := hge_r a List.mem_cons_self
      by_cases hgt : m < a
      · have hf : (a :: r).filter (· > m) = a :: r.filter (· > m) := by simp [hgt]
        rw [hf]
        simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append]
        congr 1
        exact ih hpair.2 (fun x hx => hge_r x (List.mem_cons_of_mem a hx))
      · have ha_eq : a = m := by omega
        have hall_m : ∀ x ∈ a :: r, x = m := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha_eq
          · have h1 := hpair.1 x hx'; have h2 := hge_r x (List.mem_cons_of_mem a hx'); omega
        have hf : (a :: r).filter (· > m) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp [hall_m x hx]
        rw [hf, List.length_nil, Nat.sub_zero, List.nil_append]
        exact List.eq_replicate_iff.mpr ⟨rfl, hall_m⟩
  have hsub_len : (subMFromAll m l).length = (l.filter (· > m)).length := by
    unfold subMFromAll
    rw [List.filter_map]
    simp only [List.length_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp_apply, gt_iff_lt, decide_eq_decide]
    omega
  have hsub_map : (subMFromAll m l).map (· + m) = l.filter (· > m) := by
    unfold subMFromAll
    rw [List.filter_map, List.map_map]
    have hfilt : l.filter ((fun x => decide (x > 0)) ∘ (fun x => x - m)) = l.filter (· > m) := by
      apply List.filter_congr; intro x _; simp only [Function.comp_apply, gt_iff_lt, decide_eq_decide]; omega
    rw [hfilt]
    conv_rhs => rw [← List.map_id (l.filter (· > m))]
    apply List.map_congr_left
    intro x hx
    rw [List.mem_filter] at hx
    have : m < x := by simpa using hx.2
    simp only [Function.comp_apply, id_eq]; omega
  unfold addMToAll
  rw [List.map_append, hsub_map, List.map_replicate, zero_add, hsub_len, ← hlen]
  exact (hsplit l hp.1 hge).symm

lemma subMFromAll_isPart {m : ℕ} {l : List ℕ} (hp : isPart l) :
    isPart (subMFromAll m l) := by
  unfold subMFromAll
  constructor
  · exact (List.pairwise_map.mpr (hp.1.imp (fun {a b} h => Nat.sub_le_sub_right h m))).filter _
  · intro x hx
    rw [List.mem_filter] at hx
    simpa using hx.2

lemma subMFromAll_length_le {m : ℕ} (l : List ℕ) : (subMFromAll m l).length ≤ l.length := by
  unfold subMFromAll
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma subMFromAll_sum {k m : ℕ} {l : List ℕ} (hp : isPart l)
    (hlen : l.length = k) (hmin : m ≤ minPart l) :
    (subMFromAll m l).sum = l.sum - k * m := by
  have hlen_le : (subMFromAll m l).length ≤ k := (subMFromAll_length_le l).trans_eq hlen
  have h := addMToAll_sum k m hlen_le
  rw [addMToAll_subMFromAll hp hlen hmin] at h
  omega

/-- Finset of all partitions of `n` into at most `k` parts. -/
def partsLe : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | _ + 1, 0 => ∅
  | n + 1, k + 1 =>
      partsLe (n + 1) k ∪
      if k ≤ n then (partsLe (n - k) (k + 1)).image (addMToAll (k + 1) 1) else ∅
termination_by n k => n + k

lemma mem_partsLe_iff (n k : ℕ) (l : List ℕ) :
    l ∈ partsLe n k ↔ isPart l ∧ l.sum = n ∧ l.length ≤ k := by
  -- Strong induction on `n + k`
  suffices h : ∀ s : ℕ, ∀ n k l, n + k = s →
      (l ∈ partsLe n k ↔ isPart l ∧ l.sum = n ∧ l.length ≤ k) from h (n + k) n k l rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n k l hnk
    cases n with
    | zero =>
      simp only [partsLe, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨List.Pairwise.nil, by simp⟩, rfl, Nat.zero_le _⟩
      · rintro ⟨hp, hsum, _⟩
        cases l with
        | nil => rfl
        | cons a t =>
          have ha := hp.2 a List.mem_cons_self
          simp at hsum; omega
    | succ n =>
      cases k with
      | zero =>
        simp only [partsLe, Finset.notMem_empty, false_iff]
        rintro ⟨_, hsum, hlen⟩
        have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst this; simp at hsum
      | succ k =>
        rw [partsLe, Finset.mem_union]
        have ih1 := ih (n + 1 + k) (by omega) (n + 1) k l rfl
        constructor
        · rintro (h1 | h2)
          · obtain ⟨hp, hs, hl⟩ := ih1.mp h1
            exact ⟨hp, hs, by omega⟩
          · split_ifs at h2 with hkn
            · rw [Finset.mem_image] at h2
              rcases h2 with ⟨l', hl', rfl⟩
              have ih2 := (ih ((n - k) + (k + 1)) (by omega) (n - k) (k + 1) l' rfl).mp hl'
              refine ⟨addMToAll_isPart (by omega) ih2.1 ih2.2.2, ?_, ?_⟩
              · rw [addMToAll_sum (k + 1) 1 ih2.2.2, ih2.2.1]; omega
              · rw [addMToAll_length (k + 1) 1 ih2.2.2]
            · simp at h2
        · rintro ⟨hp, hsum, hlen⟩
          by_cases hle : l.length ≤ k
          · exact Or.inl (ih1.mpr ⟨hp, hsum, hle⟩)
          · right
            have hlen_eq : l.length = k + 1 := by omega
            have hkn : k ≤ n := by have := len_le_sum hp; omega
            simp only [hkn, ↓reduceIte, Finset.mem_image]
            have hmin1 : 1 ≤ minPart l := minPart_pos hp (by intro h; simp [h] at hlen_eq)
            refine ⟨subMFromAll 1 l, ?_, addMToAll_subMFromAll hp hlen_eq hmin1⟩
            rw [ih ((n - k) + (k + 1)) (by omega) (n - k) (k + 1) _ rfl]
            refine ⟨subMFromAll_isPart hp, ?_, (subMFromAll_length_le l).trans hlen⟩
            rw [subMFromAll_sum hp hlen_eq hmin1, hsum]; omega

/-- Finset of all partitions of `n` into exactly `k` parts (`P(n, k) \ P(n, k - 1)`). -/
def partsEq (n k : ℕ) : Finset (List ℕ) :=
  (partsLe n k).filter (fun l => l.length = k)

/-- Finset of all partitions of `n` (`P(n)`). -/
def partsAll (n : ℕ) : Finset (List ℕ) :=
  partsLe n n

lemma mem_partsEq_iff (n k : ℕ) (l : List ℕ) :
    l ∈ partsEq n k ↔ isPart l ∧ l.sum = n ∧ l.length = k := by
  unfold partsEq
  rw [Finset.mem_filter, mem_partsLe_iff]
  constructor
  · rintro ⟨⟨hp, hs, _⟩, hl⟩; exact ⟨hp, hs, hl⟩
  · rintro ⟨hp, hs, hl⟩; exact ⟨⟨hp, hs, le_of_eq hl⟩, hl⟩

lemma mem_partsAll_iff (n : ℕ) (l : List ℕ) :
    l ∈ partsAll n ↔ isPart l ∧ l.sum = n := by
  unfold partsAll
  rw [mem_partsLe_iff]
  exact ⟨fun ⟨hp, hs, _⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hp, hs, by rw [← hs]; exact len_le_sum hp⟩⟩

/-- Exact shift bijection: partitions of `n` into `k` parts with smallest part `≥ m`
have cardinality `p_{≤ k}(n - k * m)` (and `0` if `k * m > n`). -/
theorem card_partsEq_minPart_ge (n k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((partsEq n k).filter (fun l => m ≤ minPart l)).card =
      if k * m ≤ n then (partsLe (n - k * m) k).card else 0 := by
  split_ifs with hkm
  · symm
    refine Finset.card_bij (fun l _ => addMToAll k m l) ?_ ?_ ?_
    · intro l hl
      rw [mem_partsLe_iff] at hl
      rw [Finset.mem_filter, mem_partsEq_iff]
      refine ⟨⟨addMToAll_isPart hm hl.1 hl.2.2, ?_, addMToAll_length k m hl.2.2⟩,
        addMToAll_minPart_ge hk hl.2.2⟩
      rw [addMToAll_sum k m hl.2.2, hl.2.1]; omega
    · intro l1 hl1 l2 hl2 heq
      rw [mem_partsLe_iff] at hl1 hl2
      have h1 := subMFromAll_addMToAll (m := m) hl1.1 hl1.2.2
      have h2 := subMFromAll_addMToAll (m := m) hl2.1 hl2.2.2
      rw [← h1, ← h2, heq]
    · intro l hl
      rw [Finset.mem_filter, mem_partsEq_iff] at hl
      refine ⟨subMFromAll m l, ?_, addMToAll_subMFromAll hl.1.1 hl.1.2.2 hl.2⟩
      rw [mem_partsLe_iff]
      refine ⟨subMFromAll_isPart hl.1.1, ?_, (subMFromAll_length_le l).trans_eq hl.1.2.2⟩
      rw [subMFromAll_sum hl.1.1 hl.1.2.2 hl.2, hl.1.2.1]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l hl hmin
    rw [mem_partsEq_iff] at hl
    have hsum := len_mul_minPart_le_sum hl.1
    rw [hl.2.1, hl.2.2] at hsum
    have : k * m ≤ n := le_trans (Nat.mul_le_mul_left k hmin) hsum
    omega

/-- In particular, `|P(n, k) \ P(n, k - 1)| = p_{≤ k}(n - k)` for `1 ≤ k ≤ n`. -/
lemma card_partsEq_eq_partsLe (n k : ℕ) (hk : 1 ≤ k) :
    (partsEq n k).card = if k ≤ n then (partsLe (n - k) k).card else 0 := by
  have h := card_partsEq_minPart_ge n k 1 hk (by omega)
  have hf : (partsEq n k).filter (fun l => 1 ≤ minPart l) = partsEq n k := by
    apply Finset.filter_true_of_mem
    intro l hl
    rw [mem_partsEq_iff] at hl
    exact minPart_pos hl.1 (by intro he; simp [he] at hl; omega)
  simpa [hf] using h

/-! ### 5. Exact P-Position Counts (Hida Section 4, Q1a & Q1b) -/

/-- For `n ≥ 1`, `k ≥ 1`, and `l ∈ partsEq n k`, `IsPPos l` holds iff `⌊c_k * n⌋ + 1 ≤ minPart l`. -/
lemma isPPos_iff_floor_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {l : List ℕ} (hl : l ∈ partsEq n k) :
    IsPPos l ↔ Nat.floor (cThresh k * (n : ℝ)) + 1 ≤ minPart l := by
  rw [mem_partsEq_iff] at hl
  have hne : l ≠ [] := by intro h; simp [h] at hl; omega
  rw [flatten_isPPos_iff hl.1 hne, hl.2.1, hl.2.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [lt_div_iff₀ hn_pos]
  have hnn : 0 ≤ cThresh k * (n : ℝ) := mul_nonneg (le_of_lt (cThresh_pos k hk)) (le_of_lt hn_pos)
  constructor
  · intro hlt
    have hfl : Nat.floor (cThresh k * (n : ℝ)) < minPart l :=
      (Nat.floor_lt hnn).mpr hlt
    omega
  · intro hle
    have hlt : Nat.floor (cThresh k * (n : ℝ)) < minPart l := by omega
    exact (Nat.floor_lt hnn).mp hlt

/-- Theorem (Exact count of P-positions in `P(n, k) \ P(n, k - 1)`):
For all `n ≥ 1` and `k ≥ 1`,
`#((partsEq n k).filter IsPPos) = p_{≤ k}(n - k * (⌊c_k * n⌋ + 1))` (or `0` if negative). -/
theorem card_ppos_partsEq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      if k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n
      then (partsLe (n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1)) k).card
      else 0 := by
  have heq : (partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _)) =
      (partsEq n k).filter (fun l => Nat.floor (cThresh k * (n : ℝ)) + 1 ≤ minPart l) := by
    apply Finset.filter_congr
    intro l hl
    simp only [decide_eq_true_eq]
    exact isPPos_iff_floor_le hn hk hl
  rw [heq]
  exact card_partsEq_minPart_ge n k (Nat.floor (cThresh k * (n : ℝ)) + 1) hk (by omega)

/-- Decomposition of `partsLe n k` into disjoint `partsEq n j` for `1 ≤ j ≤ k` (when `n ≥ 1`). -/
lemma partsLe_eq_biUnion_partsEq (n k : ℕ) (hn : 1 ≤ n) :
    partsLe n k = (Finset.Icc 1 k).biUnion (partsEq n) := by
  ext l
  simp only [mem_partsLe_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_partsEq_iff]
  constructor
  · rintro ⟨hp, hs, hl⟩
    have hpos : 1 ≤ l.length := by
      cases l with
      | nil => simp at hs; omega
      | cons _ _ => simp
    exact ⟨l.length, ⟨hpos, hl⟩, hp, hs, rfl⟩
  · rintro ⟨j, ⟨_, hjk⟩, hp, hs, rfl⟩
    exact ⟨hp, hs, hjk⟩

lemma pairwiseDisjoint_partsEq (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (partsEq n) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro l h1 h2
  rw [mem_partsEq_iff] at h1 h2
  exact hij (h1.2.2.symm.trans h2.2.2)

/-- Theorem (Exact count of P-positions in `P(n, k)`): -/
theorem card_ppos_partsLe (n k : ℕ) (hn : 1 ≤ n) :
    ((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 k,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 := by
  have hfilt : (partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _)) =
      (Finset.Icc 1 k).biUnion (fun j => (partsEq n j).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))) := by
    rw [partsLe_eq_biUnion_partsEq n k hn]
    ext l; simp only [Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [hfilt]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact card_ppos_partsEq n j hn hj.1
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_filter, mem_partsEq_iff] at h1 h2
    exact hij (h1.1.2.2.symm.trans h2.1.2.2)

/-- Theorem (Exact count of P-positions in `P(n)`, all partitions of `n`): -/
theorem card_ppos_partsAll (n : ℕ) (hn : 1 ≤ n) :
    ((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 n,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 :=
  card_ppos_partsLe n n hn

/-! ### 6. Elementary Two-Sided Binomial Sandwich and Asymptotic of `p_{≤ k}(m)` -/

/-- Weak compositions of `m` into `k` nonnegative parts: `Fin k → ℕ` summing to `m`. -/
def weakComps (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (m + 1))).filter (fun f => ∑ i, f i = m)

lemma mem_weakComps_iff (k m : ℕ) (f : Fin k → ℕ) :
    f ∈ weakComps k m ↔ ∑ i, f i = m := by
  unfold weakComps
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun i => ?_, h⟩
    rw [Finset.mem_range]
    have hle : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Stars-and-bars cardinality: `|weakComps k m| = choose (m + k - 1) (k - 1)` for `k ≥ 1`. -/
lemma card_weakComps (k m : ℕ) (hk : 1 ≤ k) :
    (weakComps k m).card = Nat.choose (m + k - 1) (k - 1) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k generalizing m with
    | zero =>
      -- `Fin 1 → ℕ` summing to `m` has cardinality `1`
      have h1 : weakComps 1 m = {fun _ => m} := by
        ext f
        rw [mem_weakComps_iff, Finset.mem_singleton]
        constructor
        · intro h; ext i; fin_cases i; simpa using h
        · rintro rfl; simp
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
    | succ k ih =>
      -- Partition `weakComps (k + 2) m` by the last coordinate `a = f (Fin.last (k + 1)) ∈ {0, ..., m}`
      have hpart : (weakComps (k + 2) m).card =
          ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card := by
        have hbi : weakComps (k + 2) m = (Finset.range (m + 1)).biUnion
            (fun a => (weakComps (k + 1) (m - a)).image (fun g => Fin.snoc g a)) := by
          ext f
          simp only [mem_weakComps_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
          constructor
          · intro hsum
            have ha_le : f (Fin.last (k + 1)) ≤ m := by
              have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (k + 1)))
              omega
            refine ⟨f (Fin.last (k + 1)), by omega, Fin.init f, ?_, Fin.snoc_init_self f⟩
            have hsn := Fin.sum_univ_castSucc f
            rw [hsum] at hsn
            unfold Fin.init; omega
          · rintro ⟨a, ha, g, hg, rfl⟩
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            omega
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_image_of_injective]
          intro g1 g2 heq
          ext i
          have := congrFun heq i.castSucc
          simpa using this
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro f h1 h2
          rw [Finset.mem_image] at h1 h2
          rcases h1 with ⟨g1, _, rfl⟩
          rcases h2 with ⟨g2, _, heq⟩
          have := congrFun heq (Fin.last (k + 1))
          simp at this
          exact hab this.symm
      rw [hpart]
      have hsum_eq : ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card =
          ∑ r ∈ Finset.range (m + 1), Nat.choose (r + k) k := by
        have h1 : ∑ a ∈ Finset.range (m + 1), (weakComps (k + 1) (m - a)).card =
            ∑ a ∈ Finset.range (m + 1), Nat.choose ((m - a) + k) k :=
          Finset.sum_congr rfl fun a _ => by simpa [Nat.add_sub_cancel] using ih (m - a)
        rw [h1, ← Finset.sum_range_reflect (fun r => Nat.choose (r + k) k) (m + 1)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rfl
      rw [hsum_eq]
      clear hpart hsum_eq ih
      have hgoal : ∑ r ∈ Finset.range (m + 1), Nat.choose (r + k) k = Nat.choose (m + k + 1) (k + 1) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          have h1 : m + 1 + k = m + k + 1 := by omega
          rw [h1, Nat.choose_succ_succ (m + k + 1) k]
          ring
      simpa [show m + (k + 1 + 1) - 1 = m + k + 1 by omega] using hgoal

/-- Pad a partition `l ∈ partsLe m k` with zeros to a `Fin k → ℕ` tuple (weakly decreasing). -/
def padToFin (k : ℕ) (l : List ℕ) : Fin k → ℕ :=
  fun i => l.getD i.1 0

/-- Sort a `Fin k → ℕ` tuple in descending order and drop zeros to get a partition in `partsLe m k`. -/
def sortToPart {k : ℕ} (f : Fin k → ℕ) : List ℕ :=
  ((List.ofFn f).mergeSort (· ≥ ·)).filter (· > 0)

lemma sortToPart_mem_partsLe {k m : ℕ} {f : Fin k → ℕ} (hf : f ∈ weakComps k m) :
    sortToPart f ∈ partsLe m k := by
  rw [mem_partsLe_iff]
  unfold sortToPart
  have hsort : ((List.ofFn f).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      (List.ofFn f)).imp (fun h => by simpa using h)
  refine ⟨⟨hsort.filter _, fun x hx => by rw [List.mem_filter] at hx; simpa using hx.2⟩, ?_, ?_⟩
  · have hperm : List.Perm ((List.ofFn f).mergeSort (· ≥ ·)) (List.ofFn f) := List.mergeSort_perm _ _
    have hsum_drop : ∀ (t : List ℕ), (t.filter (· > 0)).sum = t.sum := by
      intro t
      induction t with
      | nil => simp
      | cons a r ih =>
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have : a = 0 := by omega
          subst this; simp [ih]
    rw [hsum_drop, hperm.sum_eq, List.sum_ofFn]
    exact (mem_weakComps_iff k m f).mp hf
  · exact le_trans (List.length_filter_le _ _) (by simp)

lemma sortToPart_perm_exists {k m : ℕ} {f : Fin k → ℕ} (hf : f ∈ weakComps k m) :
    ∃ σ : Equiv.Perm (Fin k), f = padToFin k (sortToPart f) ∘ σ := by
  set l := sortToPart f
  have hl : l ∈ partsLe m k := sortToPart_mem_partsLe hf
  rw [mem_partsLe_iff] at hl
  have hperm1 : List.Perm (List.ofFn f) ((List.ofFn f).mergeSort (· ≥ ·)) := (List.mergeSort_perm _ _).symm
  -- The sorted list is `l ++ List.replicate (k - l.length) 0 = List.ofFn (padToFin k l)`!
  have hsorted_eq : (List.ofFn f).mergeSort (· ≥ ·) = List.ofFn (padToFin k l) := by
    have hsort : ((List.ofFn f).mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
      (List.pairwise_mergeSort (le := fun a b => decide (a ≥ b))
        (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
        (fun a b => by simp; omega)
        (List.ofFn f)).imp (fun h => by simpa using h)
    have hlen : ((List.ofFn f).mergeSort (· ≥ ·)).length = k := by simp
    have hsplit : ∀ (t : List ℕ), t.Pairwise (· ≥ ·) →
        t = t.filter (· > 0) ++ List.replicate (t.length - (t.filter (· > 0)).length) 0 := by
      intro t
      induction t with
      | nil => intros; simp
      | cons a r ih =>
        intro hs
        have hp := List.pairwise_cons.mp hs
        by_cases ha : 0 < a
        · have hf_cons : (a :: r).filter (· > 0) = a :: r.filter (· > 0) := by simp [ha]
          rw [hf_cons]
          simp only [List.length_cons, Nat.add_sub_add_right, List.cons_append]
          congr 1; exact ih hp.2
        · have ha0 : a = 0 := by omega
          subst ha0
          have hall0 : ∀ x ∈ (0 :: r), x = 0 := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · rfl
            · have := hp.1 x hx'; omega
          have hf0 : (0 :: r).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; simp [hall0 x hx]
          rw [hf0, List.length_nil, Nat.sub_zero, List.nil_append]
          exact List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
    have h1 := hsplit _ hsort
    rw [hlen] at h1
    change (List.ofFn f).mergeSort (· ≥ ·) = l ++ List.replicate (k - l.length) 0 at h1
    rw [h1]
    apply List.ext_getElem (by simp [Nat.add_sub_of_le hl.2.2])
    intro i hi1 hi2
    rw [List.getElem_ofFn]
    unfold padToFin
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [List.getD, hil]
  rw [hsorted_eq] at hperm1
  -- Build `σ : Equiv.Perm (Fin k)` via fiber cardinalities from `hperm1.count_eq`!
  set g : Fin k → ℕ := padToFin k l
  have hcount_eq : ∀ a : ℕ, Fintype.card {i : Fin k // f i = a} = Fintype.card {j : Fin k // g j = a} := by
    intro a
    have h1 : ∀ h : Fin k → ℕ, (List.ofFn h).count a = Fintype.card {i : Fin k // h i = a} := by
      intro h
      rw [List.count_eq_length_filter, Fintype.card_subtype]
      have hfin : ((List.ofFn h).filter (· == a)).length =
          (Finset.univ.filter (fun i : Fin k => h i = a)).card := by
        have hlen_f : ((List.ofFn h).filter (· == a)).length =
            ((List.finRange k).filter (fun i => h i == a)).length := by
          rw [List.ofFn_eq_map, List.filter_map, List.length_map]
          rfl
        rw [hlen_f]
        have hnodup : ((List.finRange k).filter (fun i => h i == a)).Nodup :=
          (List.nodup_finRange k).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1; ext i; simp
      exact hfin
    rw [← h1 f, ← h1 g]
    exact hperm1.count_eq a
  let e : ∀ a : ℕ, {i : Fin k // f i = a} ≃ {j : Fin k // g j = a} :=
    fun a => Fintype.equivOfCardEq (hcount_eq a)
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, ?_⟩
  ext i
  change f i = g (σ i)
  have hmem : g (σ i) = f i := (e (f i) ⟨i, rfl⟩).2
  exact hmem.symm

/-- Theorem (Elementary Erdős–Lehner Two-Sided Binomial Sandwich):
For every `k ≥ 1` and `m ≥ 0`,
`choose (m + k - 1) (k - 1) ≤ k! * p_{≤ k}(m) ≤ choose (m + k*(k+1)/2 - 1) (k - 1)`. -/
theorem partsLe_card_bounds (k m : ℕ) (hk : 1 ≤ k) :
    Nat.choose (m + k - 1) (k - 1) ≤ k.factorial * (partsLe m k).card ∧
    k.factorial * (partsLe m k).card ≤ Nat.choose (m + k * (k + 1) / 2 - 1) (k - 1) := by
  constructor
  · -- Lower bound: `weakComps k m` is covered by the image of `(partsLe m k) ×ˢ Perm (Fin k)`!
    rw [← card_weakComps k m hk]
    have hsub : weakComps k m ⊆
        ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).image
          (fun p => padToFin k p.1 ∘ p.2) := by
      intro f hf
      rw [Finset.mem_image]
      obtain ⟨σ, hσ⟩ := sortToPart_perm_exists hf
      exact ⟨(sortToPart f, σ), Finset.mem_product.mpr ⟨sortToPart_mem_partsLe hf, Finset.mem_univ _⟩, hσ.symm⟩
    calc (weakComps k m).card
        ≤ (((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).image
            (fun p => padToFin k p.1 ∘ p.2)).card := Finset.card_le_card hsub
      _ ≤ ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := Finset.card_image_le
      _ = (partsLe m k).card * Fintype.card (Equiv.Perm (Fin k)) := Finset.card_product _ _
      _ = k.factorial * (partsLe m k).card := by rw [Fintype.card_perm, Fintype.card_fin, mul_comm]
  · -- Upper bound: staircase shift `(l, σ) ↦ (fun i => padToFin k l (σ i) + (k - 1 - (σ i).1))`
    -- is INJECTIVE into `weakComps k (m + k*(k-1)/2)`!
    set shift : ℕ := k * (k - 1) / 2
    have hshift_eq : m + shift + k - 1 = m + k * (k + 1) / 2 - 1 := by
      have h1 : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have h2 : (r + 1) * (r + 2) = (r + 1) * r + 2 * (r + 1) := by ring
          simp only [Nat.add_sub_cancel]
          rw [h2, Nat.add_mul_div_left _ _ (by omega)]
      have hge1 : 1 ≤ k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [← hshift_eq, ← card_weakComps k (m + shift) hk]
    have hsum_stair : ∑ i : Fin k, (k - 1 - i.1) = shift := by
      have h1 : ∑ i : Fin k, (k - 1 - i.1) = ∑ i : Fin k, i.1 := by
        refine Fintype.sum_equiv (Equiv.ofBijective (fun i : Fin k => (⟨k - 1 - i.1, by omega⟩ : Fin k))
          ⟨fun a b h => Fin.ext (by simp at h; omega),
           fun b => ⟨⟨k - 1 - b.1, by omega⟩, Fin.ext (by simp; omega)⟩⟩) _ _ (fun i => rfl)
      rw [h1, Fin.sum_univ_eq_sum_range (fun x => x) k]
      have h2 : 2 * ∑ x ∈ Finset.range k, x = k * (k - 1) := by
        rw [mul_comm]; exact Finset.sum_range_id_mul_two k
      dsimp [shift]; omega
    let Φ : List ℕ × Equiv.Perm (Fin k) → (Fin k → ℕ) :=
      fun p i => padToFin k p.1 (p.2 i) + (k - 1 - (p.2 i).1)
    have hcard_prod : k.factorial * (partsLe m k).card =
        ((partsLe m k) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))).card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
    rw [hcard_prod]
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product] at hp
      have hl := (mem_partsLe_iff m k p.1).mp hp.1
      rw [Finset.mem_coe, mem_weakComps_iff]
      dsimp [Φ]
      rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin k, padToFin k p.1 (p.2 i) = ∑ i : Fin k, padToFin k p.1 i :=
        Equiv.sum_comp p.2 (padToFin k p.1)
      have h2 : ∑ i : Fin k, (k - 1 - (p.2 i).1) = ∑ i : Fin k, (k - 1 - i.1) :=
        Equiv.sum_comp p.2 (fun i : Fin k => k - 1 - i.1)
      rw [h1, h2, hsum_stair]
      have hpad_sum : ∑ i : Fin k, padToFin k p.1 i = p.1.sum := by
        rw [← List.sum_ofFn]
        have hof : List.ofFn (padToFin k p.1) = p.1 ++ List.replicate (k - p.1.length) 0 := by
          apply List.ext_getElem (by simp [Nat.add_sub_of_le hl.2.2])
          intro i hi1 _
          rw [List.getElem_ofFn]; unfold padToFin
          by_cases hil : i < p.1.length
          · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
          · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
        rw [hof, List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero, add_zero]
      rw [hpad_sum, hl.2.1]
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
      have hl1 := (mem_partsLe_iff m k p1.1).mp hp1.1
      have hl2 := (mem_partsLe_iff m k p2.1).mp hp2.1
      -- For any partition `l`, `g(j) = padToFin k l j + (k - 1 - j)` is STRICTLY DECREASING in `j`!
      have hstrict : ∀ (l : List ℕ), isPart l →
          StrictAnti (fun j : Fin k => padToFin k l j + (k - 1 - j.1)) := by
        intro l hpl a b hab
        have hanti : padToFin k l b ≤ padToFin k l a := by
          unfold padToFin
          by_cases hb : b.1 < l.length
          · have ha : a.1 < l.length := lt_trans hab hb
            rw [list_getD_eq_getElem ha, list_getD_eq_getElem hb]
            exact List.pairwise_iff_getElem.mp hpl.1 a.1 b.1 ha hb hab
          · simp [List.getD, hb]
        have hsub : k - 1 - b.1 < k - 1 - a.1 := by
          have hab' : a.1 < b.1 := hab
          have hb' : b.1 < k := b.2
          omega
        exact Nat.add_lt_add_of_le_of_lt hanti hsub
      have hs1 := hstrict p1.1 hl1.1
      have hs2 := hstrict p2.1 hl2.1
      -- First prove `p1.2 = p2.2`: both `p1.2` and `p2.2` sort the SAME tuple `Φ p1 = Φ p2` in strictly decreasing order!
      have hperm_eq : p1.2 = p2.2 := by
        -- For every `i`, `#{j | Φ p1 j > Φ p1 i} = (p1.2 i).1`!
        have hrank : ∀ (p : List ℕ × Equiv.Perm (Fin k)), isPart p.1 →
            ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => Φ p i < Φ p j)).card = (p.2 i).1 := by
          intro p hpl i
          have hst := hstrict p.1 hpl
          have hf : Finset.univ.filter (fun j : Fin k => Φ p i < Φ p j) =
              Finset.univ.filter (fun j : Fin k => p.2 j < p.2 i) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Φ]
            exact hst.lt_iff_gt
          rw [hf]
          have hcard : (Finset.univ.filter (fun j : Fin k => p.2 j < p.2 i)).card =
              (Finset.univ.filter (fun u : Fin k => u < p.2 i)).card := by
            refine Finset.card_bij (fun j _ => p.2 j) ?_ ?_ ?_
            · intro j hj; simpa using hj
            · intro j1 _ j2 _ h; exact p.2.injective h
            · intro u hu; exact ⟨p.2.symm u, by simpa using hu, by simp⟩
          rw [hcard]
          have hfin : (Finset.univ.filter (fun u : Fin k => u < p.2 i)).card =
              (Finset.range (p.2 i).1).card := by
            refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [Finset.mem_range]; exact hu
            · intro u1 _ u2 _ h; exact Fin.ext h
            · intro x hx; rw [Finset.mem_range] at hx
              exact ⟨⟨x, lt_trans hx (p.2 i).2⟩, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hx, rfl⟩
          rw [hfin, Finset.card_range]
        ext i
        rw [← hrank p1 hl1.1 i, ← hrank p2 hl2.1 i, heq]
      -- Now with `p1.2 = p2.2`, `Φ p1 = Φ p2` immediately gives `padToFin k p1.1 = padToFin k p2.1`, hence `p1.1 = p2.1`!
      have hpad_eq : padToFin k p1.1 = padToFin k p2.1 := by
        ext j
        have h := congrFun heq (p1.2.symm j)
        dsimp [Φ] at h
        rw [hperm_eq] at h
        simp only [Equiv.apply_symm_apply] at h
        omega
      have hl_eq : p1.1 = p2.1 := by
        have h1 : (List.ofFn (padToFin k p1.1)).filter (· > 0) = p1.1 := by
          have hof : List.ofFn (padToFin k p1.1) = p1.1 ++ List.replicate (k - p1.1.length) 0 := by
            apply List.ext_getElem (by simp [Nat.add_sub_of_le hl1.2.2])
            intro i hi1 _
            rw [List.getElem_ofFn]; unfold padToFin
            by_cases hil : i < p1.1.length
            · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
            · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
          rw [hof, List.filter_append]
          have ha : p1.1.filter (· > 0) = p1.1 := List.filter_eq_self.mpr (fun x hx => by simpa using hl1.1.2 x hx)
          have hb : (List.replicate (k - p1.1.length) 0).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
          rw [ha, hb, List.append_nil]
        have h2 : (List.ofFn (padToFin k p2.1)).filter (· > 0) = p2.1 := by
          have hof : List.ofFn (padToFin k p2.1) = p2.1 ++ List.replicate (k - p2.1.length) 0 := by
            apply List.ext_getElem (by simp [Nat.add_sub_of_le hl2.2.2])
            intro i hi1 _
            rw [List.getElem_ofFn]; unfold padToFin
            by_cases hil : i < p2.1.length
            · rw [List.getElem_append_left hil, list_getD_eq_getElem hil]
            · rw [List.getElem_append_right (by omega), List.getElem_replicate]; simp [List.getD, hil]
          rw [hof, List.filter_append]
          have ha : p2.1.filter (· > 0) = p2.1 := List.filter_eq_self.mpr (fun x hx => by simpa using hl2.1.2 x hx)
          have hb : (List.replicate (k - p2.1.length) 0).filter (· > 0) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
          rw [ha, hb, List.append_nil]
        rw [← h1, ← h2, hpad_eq]
      exact Prod.ext hl_eq hperm_eq

/-- Asymptotic of shifted binomial coefficients: `choose (m + C) r / (m^r / r!) → 1` as `m → ∞`. -/
lemma choose_shift_asymptotic (r C : ℕ) :
    Tendsto (fun m : ℕ => ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) / ((m : ℝ) ^ r))
      atTop (𝓝 1) := by
  have hdesc : ∀ m : ℕ, (Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ) =
      ∏ i ∈ Finset.range r, ((m + C : ℕ) - (i : ℝ)) := by
    intro m
    have hnat : Nat.choose (m + C) r * r.factorial = (m + C).descFactorial r := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (m + C) r).symm
    have hcast : ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) = ((m + C).descFactorial r : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    clear hnat hcast
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hr : r ≤ m + C
      · push_cast [Nat.cast_sub hr]; ring
      · have h0 : (m + C).descFactorial r = 0 := by
          -- Wait: if `r > m + C`, then `descFactorial (m + C) (r + 1) = 0`,
          -- while `∏ i ∈ range (r + 1), (m + C - i)` has factor `i = m + C` which is `0`!
          have hmem : m + C ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have hzero : ∏ i ∈ Finset.range (r + 1), ((m + C : ℕ) - (i : ℝ)) = 0 :=
            Finset.prod_eq_zero hmem (by simp)
          have hdesc0 : (m + C).descFactorial (r + 1) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          -- Just handle `m ≥ r` in the `EventuallyEq`!
          exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have hmem : m + C ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hzero : ∏ i ∈ Finset.range r, ((m + C : ℕ) - (i : ℝ)) = 0 :=
          Finset.prod_eq_zero hmem (by simp)
        rw [hzero]; simp
  have hev : (fun m : ℕ => ((Nat.choose (m + C) r : ℝ) * (r.factorial : ℝ)) / ((m : ℝ) ^ r)) =ᶠ[atTop]
      (fun m : ℕ => ∏ i ∈ Finset.range r, (1 + ((C : ℝ) - (i : ℝ)) / (m : ℝ))) := by
    filter_upwards [eventually_ge_atTop (max r 1)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [hdesc m]
    have hpow : ((m : ℝ) ^ r) = ∏ _i ∈ Finset.range r, (m : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    push_cast
    field_simp [ne_of_gt hm_pos]
    ring
  rw [tendsto_congr' hev]
  have hprod : Tendsto (fun m : ℕ => ∏ i ∈ Finset.range r, (1 + ((C : ℝ) - (i : ℝ)) / (m : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range r, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h0 : Tendsto (fun m : ℕ => ((C : ℝ) - (i : ℝ)) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  simpa using hprod

/-- Theorem (Exact Asymptotic of `p_{≤ k}(m)`):
For every `k ≥ 1`, `p_{≤ k}(m) / (m^{k-1} / (k! (k-1)!)) → 1` as `m → ∞`. -/
theorem partsLe_asymptotic (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun m : ℕ => ((partsLe m k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m : ℝ) ^ (k - 1)))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (choose_shift_asymptotic (k - 1) (k - 1))
    (choose_shift_asymptotic (k - 1) (k * (k + 1) / 2 - 1)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hbd := (partsLe_card_bounds k m hk).1
    have hbd_r : (Nat.choose (m + (k - 1)) (k - 1) : ℝ) ≤ (k.factorial : ℝ) * ((partsLe m k).card : ℝ) := by
      have : m + k - 1 = m + (k - 1) := by omega
      rw [← this]; exact_mod_cast hbd
    have hden : (0 : ℝ) < (m : ℝ) ^ (k - 1) := by positivity
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    have hf : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hbd := (partsLe_card_bounds k m hk).2
    have hbd_r : (k.factorial : ℝ) * ((partsLe m k).card : ℝ) ≤
        (Nat.choose (m + (k * (k + 1) / 2 - 1)) (k - 1) : ℝ) := by
      have htri : 1 ≤ k * (k + 1) / 2 := by
        cases k with
        | zero => omega
        | succ r =>
          have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      have : m + k * (k + 1) / 2 - 1 = m + (k * (k + 1) / 2 - 1) := by omega
      rw [← this]; exact_mod_cast hbd
    have hden : (0 : ℝ) < (m : ℝ) ^ (k - 1) := by positivity
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    have hf : (0 : ℝ) ≤ ((k - 1).factorial : ℝ) := by positivity
    nlinarith

/-! ### 7. Exact P-Position Probability Limits for Fixed `k` and as `k → ∞` (Hida Section 4, Q1d & Q1e) -/

/-- Helper: `m(n) = n - k * (⌊c_k * n⌋ + 1)` satisfies `m(n) / n → c_{k+1}` as `n → ∞`. -/
lemma shifted_arg_div_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (cThresh (k + 1))) := by
  have hck1_pos : 0 < cThresh (k + 1) := cThresh_pos (k + 1) (by omega)
  have hrec := cThresh_rec k hk
  -- For `n` large enough, `k * (⌊c_k * n⌋ + 1) ≤ n`, and `n - k * (c_k * n + 1) ≤ m(n) ≤ n - k * c_k * n`!
  have hev_le : ∀ᶠ n : ℕ in atTop, k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n := by
    -- Since `1 - k * c_k = c_{k+1} > 0`, for `n > k / c_{k+1}` we have `k * (c_k * n + 1) < n`!
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / cThresh (k + 1))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hlt_r : (k : ℝ) * (cThresh k * (n : ℝ) + 1) < (n : ℝ) := by
      have h1 : (k : ℝ) < cThresh (k + 1) * (n : ℝ) := by
        have := (div_lt_iff₀ hck1_pos).mp hN
        have hn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
        nlinarith
      nlinarith
    have hfl : (Nat.floor (cThresh k * (n : ℝ)) : ℝ) ≤ cThresh k * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt (cThresh_pos k hk)) (Nat.cast_nonneg n))
    have hmul : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; nlinarith
    exact le_of_lt (by exact_mod_cast hmul)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => cThresh (k + 1) - (k : ℝ) / (n : ℝ))
    (h := fun _ : ℕ => cThresh (k + 1))
    (by
      have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_le, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Nat.cast_sub hle]
    have hfl : (Nat.floor (cThresh k * (n : ℝ)) : ℝ) ≤ cThresh k * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt (cThresh_pos k hk)) (Nat.cast_nonneg n))
    rw [le_div_iff₀ hn_pos]
    have hcast : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hdiv_mul : (cThresh (k + 1) - (k : ℝ) / (n : ℝ)) * (n : ℝ) =
        cThresh (k + 1) * (n : ℝ) - (k : ℝ) := by field_simp [ne_of_gt hn_pos]
    rw [hdiv_mul]
    nlinarith
  · filter_upwards [hev_le, eventually_ge_atTop 1] with n hle hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [Nat.cast_sub hle, div_le_iff₀ hn_pos]
    have hfl : cThresh k * (n : ℝ) < (Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcast : ((k * (Nat.floor (cThresh k * (n : ℝ)) + 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.floor (cThresh k * (n : ℝ)) : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    nlinarith

/-- Theorem (Exact P-position probability limit for `P(n, k) \ P(n, k - 1)`, Hida Section 4 Q1d):
For every `k ≥ 1`, the probability that a random partition of `n` into exactly `k` parts
is a P-position converges to `(1 - k c_k)^{k-1} = c_{k+1}^{k-1}` as `n → ∞`. -/
theorem prob_partsEq_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsEq n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  let m : ℕ → ℕ := fun n => n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1)
  have hm_div : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 (cThresh (k + 1))) :=
    shifted_arg_div_tendsto k hk
  have hm_top : Tendsto m atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hpos : 0 < cThresh (k + 1) / 2 := half_pos (cThresh_pos (k + 1) (by omega))
    have hev : ∀ᶠ n : ℕ in atTop, cThresh (k + 1) / 2 < (m n : ℝ) / (n : ℝ) :=
      hm_div.eventually (Ioi_mem_nhds (by linarith [cThresh_pos (k + 1) (by omega)]))
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((b : ℝ) / (cThresh (k + 1) / 2))
    refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt1 := (lt_div_iff₀ hn_pos).mp (hN1 n hn1)
    have hlt2 := (div_lt_iff₀ hpos).mp hN2
    have hn2_r : (N2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hmb : (b : ℝ) < (m n : ℝ) := by nlinarith
    exact le_of_lt (by exact_mod_cast hmb)
  have hnk_top : Tendsto (fun n : ℕ => n - k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
  have hasymp := partsLe_asymptotic k hk
  have hnum_a := hasymp.comp hm_top
  have hden_a := hasymp.comp hnk_top
  have hnk_div : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max k 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Nat.cast_sub (le_trans (le_max_left _ _) hn), sub_div, div_self (ne_of_gt hn_pos)]
    rw [tendsto_congr' hev]
    have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have hratio_arg : Tendsto (fun n : ℕ => ((m n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (k - 1))
      atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
    have h1 : Tendsto (fun n : ℕ => ((m n : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (cThresh (k + 1) / 1)) := hnum_a |> fun _ => hm_div.div hnk_div one_ne_zero
    rw [div_one] at h1
    have h2 : (fun n : ℕ => ((m n : ℝ) / (n : ℝ)) / (((n - k : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (m n : ℝ) / ((n - k : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      exact div_div_div_cancel_right₀ hn_ne _ _
    exact (h1.congr' h2).pow (k - 1)
  have hprod : Tendsto (fun n : ℕ =>
      (((partsLe (m n) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / ((m n : ℝ) ^ (k - 1))) /
      (((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (k - 1))) *
      (((m n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (k - 1)))
      atTop (𝓝 (1 / 1 * (cThresh (k + 1)) ^ (k - 1))) :=
    (hnum_a.div hden_a one_ne_zero).mul hratio_arg
  simp only [div_one, one_mul] at hprod
  refine hprod.congr' ?_
  -- Show both expressions agree for all sufficiently large `n`!
  have hev_m : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
  filter_upwards [hev_m, eventually_ge_atTop (k + 1)] with n hm1 hnk1
  have hkm : k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n := by
    dsimp [m] at hm1; omega
  rw [card_ppos_partsEq n k (by omega) hk, if_pos hkm, card_partsEq_eq_partsLe n k hk, if_pos (by omega)]
  have hm_ne : (m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : m n ≠ 0)
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
  have hfac1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hfac2 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hden_ne : ((partsLe (n - k) k).card : ℝ) ≠ 0 := by
    have hbd := (partsLe_card_bounds k (n - k) hk).1
    have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
    have hpos : 0 < (partsLe (n - k) k).card := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
    exact_mod_cast hpos.ne'
  rw [div_pow]
  field_simp [hm_ne, hnk_ne, hfac1, hfac2, hden_ne]
  ring

/-- Theorem (Exact P-position probability limit for `P(n, k)`, Hida Section 4 Q1d):
For every `k ≥ 1`, the probability that a random partition of `n` into at most `k` parts
is a P-position ALSO converges to `(1 - k c_k)^{k-1} = c_{k+1}^{k-1}` as `n → ∞`. -/
theorem prob_partsLe_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsLe n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: `partsLe n 1 = partsEq n 1` for all `n ≥ 1`!
      have hev : (fun n : ℕ =>
          (((partsLe n 1).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
          ((partsLe n 1).card : ℝ)) =ᶠ[atTop]
        (fun n : ℕ =>
          (((partsEq n 1).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
          ((partsEq n 1).card : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have heq : partsLe n 1 = partsEq n 1 := by
          rw [partsLe_eq_biUnion_partsEq n 1 hn]; simp
        rw [heq]
      exact (prob_partsEq_tendsto 1 (by omega)).congr' hev.symm
    | succ r =>
      -- `k = r + 2 ≥ 2`: `partsLe n (r + 2) = partsLe n (r + 1) ∪ partsEq n (r + 2)` (disjoint),
      -- and `|partsLe n (r + 1)| / |partsEq n (r + 2)| → 0` (since degree `r` vs degree `r + 1`)!
      set k := r + 2
      have hk2 : 2 ≤ k := by omega
      have hdisj : ∀ n : ℕ, Disjoint (partsLe n (r + 1)) (partsEq n k) := by
        intro n; rw [Finset.disjoint_left]; intro l h1 h2
        rw [mem_partsLe_iff] at h1; rw [mem_partsEq_iff] at h2; omega
      have hunion : ∀ n : ℕ, partsLe n k = partsLe n (r + 1) ∪ partsEq n k := by
        intro n; ext l; rw [Finset.mem_union, mem_partsLe_iff, mem_partsLe_iff, mem_partsEq_iff]
        constructor
        · rintro ⟨hp, hs, hl⟩
          by_cases h : l.length ≤ r + 1
          · exact Or.inl ⟨hp, hs, h⟩
          · exact Or.inr ⟨hp, hs, by omega⟩
        · rintro (⟨hp, hs, hl⟩ | ⟨hp, hs, hl⟩)
          · exact ⟨hp, hs, by omega⟩
          · exact ⟨hp, hs, by omega⟩
      -- Show `|partsLe n (r + 1)| / |partsEq n k| → 0`!
      have hsmall : Tendsto (fun n : ℕ => ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
          atTop (𝓝 0) := by
        have h1 := partsLe_asymptotic (r + 1) (by omega)
        have hsub_top : Tendsto (fun n : ℕ => n - k) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + k, fun n hn => by omega⟩
        have h2 := (partsLe_asymptotic k (by omega)).comp hsub_top
        have hnk_div : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          have hev : (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
              (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) := by
            filter_upwards [eventually_ge_atTop (max k 1)] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [Nat.cast_sub (le_trans (le_max_left _ _) hn), sub_div, div_self (ne_of_gt hn_pos)]
          rw [tendsto_congr' hev]
          have h0 : Tendsto (fun n : ℕ => (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using tendsto_const_nhds.sub h0
        have hinv : Tendsto (fun n : ℕ => (k.factorial : ℝ) * ((k - 1).factorial : ℝ) /
            (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hprod : Tendsto (fun n : ℕ =>
            (((partsLe n (r + 1)).card : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) / ((n : ℝ) ^ r)) /
            (((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (r + 1))) *
            (((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (r + 1)) *
            ((k.factorial : ℝ) * ((k - 1).factorial : ℝ) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) / (n : ℝ)))
            atTop (𝓝 (1 / 1 * (1 / 1) ^ (r + 1) * 0)) := by
          have hinv_nk : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (r + 1))
              atTop (𝓝 ((1 / 1 : ℝ) ^ (r + 1))) := by
            have hinv1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n - k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 / 1)) :=
              tendsto_const_nhds.div hnk_div one_ne_zero
            exact (hinv1.congr' (by
              filter_upwards [eventually_ge_atTop (k + 1)] with n hn
              have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
              have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
              field_simp [hn_ne, hnk_ne])).pow (r + 1)
          have h2' : Tendsto (fun n : ℕ => ((partsLe (n - k) k).card : ℝ) * (k.factorial : ℝ) *
              ((k - 1).factorial : ℝ) / (((n - k : ℕ) : ℝ) ^ (r + 1))) atTop (𝓝 1) :=
            h2.congr (fun n => by simp [show k - 1 = r + 1 by omega])
          exact ((h1.div h2' one_ne_zero).mul hinv_nk).mul hinv
        simp only [div_one, one_pow, mul_one, mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
        have h1ne : ((r + 1).factorial : ℝ) ≠ 0 := by positivity
        have h2ne : (r.factorial : ℝ) ≠ 0 := by positivity
        have h3ne : (k.factorial : ℝ) ≠ 0 := by positivity
        have h4ne : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
        have hksub : k - 1 = r + 1 := by omega
        rw [hksub, div_pow, pow_succ (n : ℝ) r]
        field_simp [hn_ne, hnk_ne, h1ne, h2ne, h3ne, h4ne]
      -- Squeeze `prob_partsLe` between `prob_partsEq / (1 + ε)` and `(prob_partsEq + ε) / (1 + ε)`!
      let P : List ℕ → Bool := fun l => @decide (IsPPos l) (Classical.propDecidable _)
      have hEq_lim : Tendsto (fun n : ℕ =>
          (((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := prob_partsEq_tendsto k (by omega)
      have hdiv_lim1 : Tendsto (fun n : ℕ =>
          (((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ) /
          (1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
        have hd : Tendsto (fun n : ℕ => (1 : ℝ) + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hsmall
        have h := hEq_lim.div hd (by norm_num)
        simp only [add_zero, div_one] at h
        exact h.congr (fun _ => rfl)
      have hdiv_lim2 : Tendsto (fun n : ℕ =>
          ((((partsEq n k).filter (fun l => P l = true)).card : ℝ) / ((partsEq n k).card : ℝ) +
          ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)) /
          (1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ)))
          atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
        have hd : Tendsto (fun n : ℕ => (1 : ℝ) + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hsmall
        have h := (hEq_lim.add hsmall).div hd (by norm_num)
        simp only [add_zero, div_one] at h
        exact h.congr (fun _ => rfl)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv_lim1 hdiv_lim2 ?_ ?_
      · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hcard_u : ((partsLe n k).card : ℝ) = ((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ) := by
          rw [hunion n, Finset.card_union_of_disjoint (hdisj n)]; push_cast; rfl
        have hcard_f : (((partsLe n k).filter (fun l => P l)).card : ℝ) =
            (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) +
            (((partsEq n k).filter (fun l => P l)).card : ℝ) := by
          rw [hunion n, Finset.filter_union, Finset.card_union_of_disjoint
            ((hdisj n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          push_cast; rfl
        have hEq_pos : (0 : ℝ) < ((partsEq n k).card : ℝ) := by
          rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
          have hbd := (partsLe_card_bounds k (n - k) (by omega)).1
          have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
          have : 0 < (partsLe (n - k) k).card := by
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
          exact_mod_cast this
        rw [hcard_u, hcard_f]
        have hden_eq : 1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            (((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ)) / ((partsEq n k).card : ℝ) := by
          field_simp [ne_of_gt hEq_pos]; ring
        rw [hden_eq, div_div_div_cancel_right₀ (ne_of_gt hEq_pos)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) ((partsLe n (r + 1)).filter (fun l => P l)).card]
      · filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hcard_u : ((partsLe n k).card : ℝ) = ((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ) := by
          rw [hunion n, Finset.card_union_of_disjoint (hdisj n)]; push_cast; rfl
        have hcard_f : (((partsLe n k).filter (fun l => P l)).card : ℝ) =
            (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) +
            (((partsEq n k).filter (fun l => P l)).card : ℝ) := by
          rw [hunion n, Finset.filter_union, Finset.card_union_of_disjoint
            ((hdisj n).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          push_cast; rfl
        have hEq_pos : (0 : ℝ) < ((partsEq n k).card : ℝ) := by
          rw [card_partsEq_eq_partsLe n k (by omega), if_pos (by omega)]
          have hbd := (partsLe_card_bounds k (n - k) (by omega)).1
          have hch : 0 < Nat.choose (n - k + k - 1) (k - 1) := Nat.choose_pos (by omega)
          have : 0 < (partsLe (n - k) k).card := by
            by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, mul_zero] at hbd; omega
          exact_mod_cast this
        rw [hcard_u, hcard_f]
        have hden_eq : 1 + ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            (((partsLe n (r + 1)).card : ℝ) + ((partsEq n k).card : ℝ)) / ((partsEq n k).card : ℝ) := by
          field_simp [ne_of_gt hEq_pos]; ring
        have hnum_eq : (((partsEq n k).filter (fun l => P l)).card : ℝ) / ((partsEq n k).card : ℝ) +
            ((partsLe n (r + 1)).card : ℝ) / ((partsEq n k).card : ℝ) =
            ((((partsEq n k).filter (fun l => P l)).card : ℝ) + ((partsLe n (r + 1)).card : ℝ)) /
            ((partsEq n k).card : ℝ) := by ring
        rw [hden_eq, hnum_eq, div_div_div_cancel_right₀ (ne_of_gt hEq_pos)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hle : (((partsLe n (r + 1)).filter (fun l => P l)).card : ℝ) ≤ ((partsLe n (r + 1)).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        linarith

/-- Theorem (Sharp super-exponential bounds on `L_k = c_{k+1}^{k-1}`, Hida Section 4 Q1e): -/
theorem limit_k_bounds (k : ℕ) (hk : 2 ≤ k) :
    (1 / ((k : ℝ) + 2)) ^ (k - 1) < (cThresh (k + 1)) ^ (k - 1) ∧
    (cThresh (k + 1)) ^ (k - 1) < (1 / ((k : ℝ) + 1)) ^ (k - 1) := by
  have hbd := cThresh_bounds (k + 1) (by omega)
  have hcast1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2] at hbd
  have hpow_ne : k - 1 ≠ 0 := by omega
  exact ⟨pow_lt_pow_left₀ hbd.1 (by positivity) hpow_ne,
    pow_lt_pow_left₀ hbd.2 (le_of_lt (cThresh_pos (k + 1) (by omega))) hpow_ne⟩

/-- Theorem (`lim_{k → ∞} L_k = 0`, Hida Section 4 Q1e): -/
theorem limit_k_tendsto_zero :
    Tendsto (fun k : ℕ => (cThresh (k + 1)) ^ (k - 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (0 : ℝ))
    (h := fun k : ℕ => 1 / ((k : ℝ) + 1))
    tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact le_of_lt (pow_pos (cThresh_pos (k + 1) (by omega)) _)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hlt := (limit_k_bounds k hk).2
    have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hpow_le : (1 / ((k : ℝ) + 1)) ^ (k - 1) ≤ (1 / ((k : ℝ) + 1)) ^ 1 :=
      pow_le_pow_of_le_one (by positivity) hle1 (by omega)
    simpa using le_trans (le_of_lt hlt) hpow_le

/-! ### 8. Global P-Position Density Over All Partitions `P(n)` (Hida Section 4, Q1c) -/

/-- Monotonicity of `p(m) = (partsAll m).card`: `m1 ≤ m2 → p(m1) ≤ p(m2)`. -/
lemma partsAll_card_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    (partsAll m1).card ≤ (partsAll m2).card := by
  refine Finset.card_le_card_of_injOn (fun l => l ++ List.replicate (m2 - m1) 1) ?_ ?_
  · intro l hl
    rw [Finset.mem_coe, mem_partsAll_iff] at hl ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hl.1.1, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate] at hb
      rw [hb.2]; exact hl.1.2 a ha
    · intro x hx
      rw [List.mem_append, List.mem_replicate] at hx
      rcases hx with hx' | ⟨_, rfl⟩
      · exact hl.1.2 x hx'
      · omega
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, hl.2]; omega
  · intro l1 _ l2 _ heq
    exact List.append_cancel_right heq

/-- Elementary triple-injection lower bound: for all `n ≥ 30`,
`choose (n / 15) 2 * p(n / 5) ≤ p(n)`. -/
theorem partsAll_card_ge_triples (n : ℕ) (hn : 30 ≤ n) :
    Nat.choose (n / 15) 2 * (partsAll (n / 5)).card ≤ (partsAll n).card := by
  set M := n / 5
  set R := n / 15
  -- Pairs `(i, j)` with `1 ≤ i < j ≤ R`, cardinality `choose R 2`!
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = Nat.choose R 2 := by
    have hbij : pairs.card = ((Finset.Icc 1 R).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset ℕ)) ?_ ?_ ?_
      · intro p hp
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx => ?_, Finset.card_pair (ne_of_lt hp.2)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
      · intro p1 hp1 p2 hp2 heq
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp1 hp2
        have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h3 : p2.1 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self _ _
        have h4 : p2.2 ∈ ({p1.1, p1.2} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        have ha : a ∈ Finset.Icc 1 R := hs.1 (Finset.mem_insert_self _ _)
        have hb : b ∈ Finset.Icc 1 R := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [pairs, ha, hb, hlt], rfl⟩
        · exact ⟨(b, a), by simp [pairs, ha, hb, hgt], Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Nat.card_Icc]; simp
  rw [← hpairs_card, ← Finset.card_product]
  -- Map `((i, j), μ)` to `[n - 3*M - i - j, M + j, M + i] ++ μ`!
  let Ψ : (ℕ × ℕ) × List ℕ → List ℕ :=
    fun x => [n - 3 * M - x.1.1 - x.1.2, M + x.1.2, M + x.1.1] ++ x.2
  refine Finset.card_le_card_of_injOn Ψ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_product] at hx
    obtain ⟨hp, hμ⟩ := hx
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rw [mem_partsAll_iff] at hμ
    rw [Finset.mem_coe, mem_partsAll_iff]
    have hM3 : 3 * R ≤ M := by dsimp [M, R]; omega
    have h4M : 4 * M + M ≤ n := by dsimp [M]; omega
    set i := x.1.1; set j := x.1.2
    have hbc : M + j < n - 3 * M - i - j := by omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, hμ.1.1, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
        have hij : x.1.1 < x.1.2 := hp.2
        dsimp [i, j] at hbc
        exact ⟨⟨le_of_lt hbc, le_trans (Nat.add_le_add_left (le_of_lt hij) M) (le_of_lt hbc)⟩, Nat.add_le_add_left (le_of_lt hij) M, fun _ h => h.elim⟩
      · intro a ha b hb
        have hb_le : b ≤ M := by
          have := List.single_le_sum (fun z _ => Nat.zero_le z) b hb
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega
    · intro a ha
      rw [List.mem_append] at ha
      rcases ha with ha' | ha'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with rfl | rfl | rfl <;> omega
      · exact hμ.1.2 a ha'
    · simp only [Ψ, List.sum_append, List.sum_cons, List.sum_nil, add_zero, hμ.2]
      omega
  · intro x1 _ x2 _ heq
    dsimp [Ψ] at heq
    simp only [List.cons.injEq] at heq
    obtain ⟨_, h2, h1, hμ⟩ := heq
    have hi : x1.1.1 = x2.1.1 := by omega
    have hj : x1.1.2 = x2.1.2 := by omega
    exact Prod.ext (Prod.ext hi hj) hμ

/-- Theorem (Global P-position density in `P(n)` converges to `0`, Hida Section 4 Q1c):
The probability that a uniformly random partition of `n` is a P-position converges to `0` as `n → ∞`. -/
theorem prob_partsAll_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsAll n).card : ℝ)) atTop (𝓝 0) := by
  -- For `n ≥ 30`:
  -- (a) `j = 1, 2, 3` contribute at most `1 + (n + 1) + (n + 1)^2` P-positions, while `p(n) ≥ p_{≤ 4}(n) ≥ choose(n+3, 3)/24`.
  -- (b) Each `j ∈ [4, n]` has `n - j * (⌊c_j * n⌋ + 1) ≤ n / 5`, so contributes at most `p(n / 5)`,
  --     giving total `≤ n * p(n / 5)`, while `p(n) ≥ choose(n / 15, 2) * p(n / 5)`!
  have hbound : ∀ n ≥ 30,
      (((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsAll n).card : ℝ) ≤
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) +
      (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ) := by
    intro n hn
    rw [card_ppos_partsAll n (by omega)]
    -- Split sum over `Icc 1 n` into `Icc 1 3` and `Icc 4 n`
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, add_div]
    -- Bound part 1: `j = 1, 2, 3`
    have hpart1_num :
        (∑ j ∈ Finset.Icc 1 3,
          if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ 1 + (n + 1) + (n + 1) ^ 2 := by
      have h123 : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [h123]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have hle1 : ∀ m ≤ n, (partsLe m 1).card ≤ 1 := by
        intro m _
        have hbd := (partsLe_card_bounds 1 m (by omega)).2
        simpa using hbd
      have hle2 : ∀ m ≤ n, (partsLe m 2).card ≤ n + 1 := by
        intro m hm
        have hbd := (partsLe_card_bounds 2 m (by omega)).2
        have h2 : 2 * (partsLe m 2).card ≤ m + 2 := by simpa using hbd
        omega
      have hle3 : ∀ m ≤ n, (partsLe m 3).card ≤ (n + 1) ^ 2 := by
        intro m hm
        have hbd := (partsLe_card_bounds 3 m (by omega)).2
        have h3 : 6 * (partsLe m 3).card ≤ Nat.choose (m + 5) 2 := by
          have hf3 : Nat.factorial 3 = 6 := by decide
          simpa [hf3] using hbd
        have hc2 : Nat.choose (m + 5) 2 = (m + 5) * (m + 4) / 2 := Nat.choose_two_right (m + 5)
        rw [hc2] at h3
        have hdiv : (m + 5) * (m + 4) / 2 ≤ (m + 5) * (m + 4) := Nat.div_le_self _ _
        nlinarith
      have t1 : (if 1 * (Nat.floor (cThresh 1 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 1 * (Nat.floor (cThresh 1 * (n : ℝ)) + 1)) 1).card else 0) ≤ 1 := by
        split_ifs <;> [exact hle1 _ (by omega); omega]
      have t2 : (if 2 * (Nat.floor (cThresh 2 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 2 * (Nat.floor (cThresh 2 * (n : ℝ)) + 1)) 2).card else 0) ≤ n + 1 := by
        split_ifs <;> [exact hle2 _ (by omega); omega]
      have t3 : (if 3 * (Nat.floor (cThresh 3 * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - 3 * (Nat.floor (cThresh 3 * (n : ℝ)) + 1)) 3).card else 0) ≤ (n + 1) ^ 2 := by
        split_ifs <;> [exact hle3 _ (by omega); omega]
      omega
    -- Bound part 1 denominator: `p(n) ≥ p_{≤ 4}(n) ≥ choose (n + 3) 3 / 24`
    have hpart1_den : (Nat.choose (n + 3) 3 : ℝ) / 24 ≤ ((partsAll n).card : ℝ) := by
      have hsub : partsLe n 4 ⊆ partsAll n := by
        intro l hl; rw [mem_partsLe_iff] at hl; rw [mem_partsAll_iff]; exact ⟨hl.1, hl.2.1⟩
      have hle : (partsLe n 4).card ≤ (partsAll n).card := Finset.card_le_card hsub
      have hbd := (partsLe_card_bounds 4 n (by omega)).1
      have hbd_r : (Nat.choose (n + 3) 3 : ℝ) ≤ 24 * ((partsLe n 4).card : ℝ) := by
        have : Nat.factorial 4 = 24 := by decide
        rw [this] at hbd; exact_mod_cast hbd
      have hle_r : ((partsLe n 4).card : ℝ) ≤ ((partsAll n).card : ℝ) := by exact_mod_cast hle
      linarith
    -- Bound part 2: for `j ≥ 4`, `n - j * (⌊c_j * n⌋ + 1) ≤ n / 5`!
    have hpart2_num :
        (∑ j ∈ Finset.Icc 4 n,
          if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ n * (partsAll (n / 5)).card := by
      have hterm : ∀ j ∈ Finset.Icc 4 n,
          (if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
          then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
          else 0) ≤ (partsAll (n / 5)).card := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        split_ifs with hle
        · set m := n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)
          have hm_le : m ≤ n / 5 := by
            have hcj := (cThresh_bounds j (by omega)).1
            have hfl : cThresh j * (n : ℝ) < (Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1 :=
              Nat.lt_floor_add_one _
            have h1 : (n : ℝ) / ((j : ℝ) + 1) < (Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1 := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have := mul_lt_mul_of_pos_right hcj hn_pos
              rw [one_div_mul_eq_div] at this
              linarith
            have hmul : (j : ℝ) * ((n : ℝ) / ((j : ℝ) + 1)) < (j : ℝ) * ((Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1) :=
              mul_lt_mul_of_pos_left h1 (by exact_mod_cast (by omega : 0 < j))
            have hm_r : (m : ℝ) < (n : ℝ) / ((j : ℝ) + 1) := by
              have : (m : ℝ) = (n : ℝ) - (j : ℝ) * ((Nat.floor (cThresh j * (n : ℝ)) : ℝ) + 1) := by
                dsimp [m]; rw [Nat.cast_sub hle]; push_cast; ring
              have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
              have heq : (n : ℝ) - (j : ℝ) * ((n : ℝ) / ((j : ℝ) + 1)) = (n : ℝ) / ((j : ℝ) + 1) := by
                field_simp [ne_of_gt hj1]; ring
              linarith
            have h5 : (n : ℝ) / ((j : ℝ) + 1) ≤ (n : ℝ) / 5 := by
              apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
              have : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
              linarith
            have hm5 : (5 : ℝ) * (m : ℝ) < (n : ℝ) := by linarith
            have hm5_nat : 5 * m < n := by exact_mod_cast hm5
            omega
          have hsub : partsLe m j ⊆ partsAll m := by
            intro l hl; rw [mem_partsLe_iff] at hl; rw [mem_partsAll_iff]; exact ⟨hl.1, hl.2.1⟩
          exact le_trans (Finset.card_le_card hsub) (partsAll_card_mono hm_le)
        · exact Nat.zero_le _
      calc (∑ j ∈ Finset.Icc 4 n, _)
          ≤ ∑ _j ∈ Finset.Icc 4 n, (partsAll (n / 5)).card := Finset.sum_le_sum hterm
        _ = (Finset.Icc 4 n).card * (partsAll (n / 5)).card := by simp
        _ ≤ n * (partsAll (n / 5)).card := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Icc]; omega
    have hch4_pos : (0 : ℝ) < (Nat.choose (n + 3) 3 : ℝ) / 24 := by
      have : 0 < Nat.choose (n + 3) 3 := Nat.choose_pos (by omega)
      positivity
    have hch15_pos : (0 : ℝ) < (Nat.choose (n / 15) 2 : ℝ) := by
      have : 0 < Nat.choose (n / 15) 2 := Nat.choose_pos (by omega)
      positivity
    have hp5_pos : (0 : ℝ) < ((partsAll (n / 5)).card : ℝ) := by
      have : List.replicate (n / 5) 1 ∈ partsAll (n / 5) := by
        rw [mem_partsAll_iff]
        exact ⟨isPart_replicate (by omega), by simp⟩
      exact_mod_cast Finset.card_pos.mpr ⟨_, this⟩
    have htri := partsAll_card_ge_triples n hn
    have htri_r : (Nat.choose (n / 15) 2 : ℝ) * ((partsAll (n / 5)).card : ℝ) ≤ ((partsAll n).card : ℝ) := by
      exact_mod_cast htri
    have hp_pos : (0 : ℝ) < ((partsAll n).card : ℝ) := lt_of_lt_of_le hch4_pos hpart1_den
    apply add_le_add
    · calc _ ≤ ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((partsAll n).card : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hpart1_num) (le_of_lt hp_pos)
        _ ≤ ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) :=
              div_le_div_of_nonneg_left (by positivity) hch4_pos hpart1_den
    · calc _ ≤ ((n : ℝ) * ((partsAll (n / 5)).card : ℝ)) / ((partsAll n).card : ℝ) := by
              have hcast : ((n * (partsAll (n / 5)).card : ℕ) : ℝ) = (n : ℝ) * ((partsAll (n / 5)).card : ℝ) := by
                push_cast; ring
              rw [← hcast]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hpart2_num) (le_of_lt hp_pos)
        _ ≤ ((n : ℝ) * ((partsAll (n / 5)).card : ℝ)) / ((Nat.choose (n / 15) 2 : ℝ) * ((partsAll (n / 5)).card : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hch15_pos hp5_pos) htri_r
        _ = (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ) := mul_div_mul_right _ _ (ne_of_gt hp5_pos)
  -- Both upper-bound terms tend to `0` as `n → ∞`!
  have hterm1 : Tendsto (fun n : ℕ =>
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24)) atTop (𝓝 0) := by
    have hch := choose_shift_asymptotic 3 3
    have hpoly : Tendsto (fun n : ℕ => ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3))
        atTop (𝓝 0) := by
      have hev : (fun n : ℕ => ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3)) =ᶠ[atTop]
          (fun n : ℕ => 144 * (1 / (n : ℝ) + 3 / ((n : ℝ) ^ 2) + 3 / ((n : ℝ) ^ 3))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        push_cast; field_simp [hn_ne]; ring
      rw [tendsto_congr' hev]
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) ^ 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.mul ((h1.add h2).add h3)
    have hdiv := hpoly.div hch one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hch_ne : (Nat.choose (n + 3) 3 : ℝ) ≠ 0 := by
      have : 0 < Nat.choose (n + 3) 3 := Nat.choose_pos (by omega)
      exact_mod_cast this.ne'
    have hf3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    change (((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) * 144 / ((n : ℝ) ^ 3)) /
        ((Nat.choose (n + 3) 3 : ℝ) * ((3 : ℕ).factorial : ℝ) / ((n : ℝ) ^ 3)) = _
    rw [hf3]
    field_simp [hn_ne, hch_ne]; ring
  have hterm2 : Tendsto (fun n : ℕ => (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ)) atTop (𝓝 0) := by
    -- For `n ≥ 45`, `choose (n / 15) 2 ≥ (n / 15 - 1)^2 / 2 ≥ n^2 / 900`, so `n / choose (n / 15) 2 ≤ 900 / n → 0`!
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (0 : ℝ))
      (h := fun n : ℕ => (1800 : ℝ) / (n : ℝ))
      tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
    · filter_upwards [eventually_ge_atTop 30] with n _
      positivity
    · filter_upwards [eventually_ge_atTop 45] with n hn
      have hch_eq : Nat.choose (n / 15) 2 = (n / 15) * (n / 15 - 1) / 2 := Nat.choose_two_right _
      have hch_pos : (0 : ℝ) < (Nat.choose (n / 15) 2 : ℝ) := by
        have : 0 < Nat.choose (n / 15) 2 := Nat.choose_pos (by omega)
        positivity
      rw [div_le_div_iff₀ hch_pos (by positivity)]
      have hnat : n * n ≤ 1800 * Nat.choose (n / 15) 2 := by
        rw [hch_eq]
        set q := n / 15
        have hq : 3 ≤ q := by dsimp [q]; omega
        have hn_le : n ≤ 15 * q + 14 := by dsimp [q]; omega
        have hq2 : q * (q - 1) / 2 * 2 = q * (q - 1) := by
          have : Even (q * (q - 1)) := Nat.even_mul_pred_self q
          obtain ⟨t, ht⟩ := this
          omega
        have hq_succ : (q - 1) + 1 = q := by omega
        nlinarith
      exact_mod_cast hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => (0 : ℝ))
    (h := fun n : ℕ =>
      ((1 + (n + 1) + (n + 1) ^ 2 : ℕ) : ℝ) / ((Nat.choose (n + 3) 3 : ℝ) / 24) +
      (n : ℝ) / (Nat.choose (n / 15) 2 : ℝ))
    tendsto_const_nhds
    (by simpa using hterm1.add hterm2) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  · filter_upwards [eventually_ge_atTop 30] with n hn
    exact hbound n hn

end FlattenGame

/-! ### Axiom Verification -/
#print axioms FlattenGame.cThresh_rec
#print axioms FlattenGame.cThresh_bounds
#print axioms FlattenGame.cThresh_irrational
#print axioms FlattenGame.validMove_wf
#print axioms FlattenGame.flatten_isPPos_iff
#print axioms FlattenGame.card_partsEq_minPart_ge
#print axioms FlattenGame.card_ppos_partsEq
#print axioms FlattenGame.card_ppos_partsLe
#print axioms FlattenGame.card_ppos_partsAll
#print axioms FlattenGame.partsLe_card_bounds
#print axioms FlattenGame.partsLe_asymptotic
#print axioms FlattenGame.prob_partsEq_tendsto
#print axioms FlattenGame.prob_partsLe_tendsto
#print axioms FlattenGame.limit_k_bounds
#print axioms FlattenGame.limit_k_tendsto_zero
#print axioms FlattenGame.partsAll_card_ge_triples
#print axioms FlattenGame.prob_partsAll_tendsto_zero
