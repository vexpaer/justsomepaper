module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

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
  | ind s ih =>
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
  | ind s ih =>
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


end FlattenGame
