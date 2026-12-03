module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section


/-!
# Eighth-Root Subadditivity of the Stabilizer Purity Functional (Theorem 1)

This module proves the core algebraic and analytic inequality behind Theorem 1:
for any finite index set `ι` (instantiated by `𝒫_n × 𝒫_n`) and real functions
`a b : ι → ℝ` (instantiated by `Tr(P A Q A)` and `Tr(P B Q B)`), the mixed
quartic sums satisfy the exact Cauchy–Schwarz chain:
  `|∑ i, a i ^ k * b i ^ (4 - k)| ≤ (∑ i, a i ^ 4) ^ (k / 4) * (∑ i, b i ^ 4) ^ ((4 - k) / 4)`
for all `k ∈ {0, 1, 2, 3, 4}`. Combining this with the 16-term Hilbert–Schmidt
triangle inequality on the four-replica stabilizer subspace `W` yields
  `G(A + B) ^ (1 / 8) ≤ G(A) ^ (1 / 8) + G(B) ^ (1 / 8)`.
-/

namespace E27NonlocalMagic

open Finset Real

/-- Standard finite Cauchy–Schwarz inequality in squared form. -/
lemma sum_mul_sq_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Nonnegative square-root form of Cauchy–Schwarz. -/
lemma sum_abs_mul_le_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, |f i| * |g i| ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, |f i| * |g i| := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h2 : 0 ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ s, g i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_mul h2]
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |f i|) (fun i => |g i|)
  simpa [sq_abs] using hcs

/-- Exponent `k = 2` quartic Cauchy–Schwarz: `∑ a^2 b^2 ≤ (∑ a^4)^(1/2) (∑ b^4)^(1/2)`. -/
lemma sum_sq_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, a i ^ 2 * b i ^ 2 ≤
      (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 4 := sum_nonneg fun i _ => by positivity
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h := sum_abs_mul_le_sqrt s (fun i => a i ^ 2) (fun i => b i ^ 2)
  have hL : ∑ i ∈ s, |a i ^ 2| * |b i ^ 2| = ∑ i ∈ s, a i ^ 2 * b i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  have hRa : ∑ i ∈ s, (a i ^ 2) ^ 2 = ∑ i ∈ s, a i ^ 4 := by
    refine sum_congr rfl fun i _ => by ring
  have hRb : ∑ i ∈ s, (b i ^ 2) ^ 2 = ∑ i ∈ s, b i ^ 4 := by
    refine sum_congr rfl fun i _ => by ring
  rw [hL, hRa, hRb] at h
  exact h

/-- Exponent `k = 3` quartic Cauchy–Schwarz: `|∑ a^3 b| ≤ (∑ a^4)^(3/4) (∑ b^4)^(1/4)`. -/
lemma abs_sum_cube_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i ^ 3 * b i| ≤
      (∑ i ∈ s, a i ^ 4) ^ ((3 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 4 := sum_nonneg fun i _ => by positivity
  have htri : |∑ i ∈ s, a i ^ 3 * b i| ≤ ∑ i ∈ s, |a i ^ 2| * |a i * b i| := by
    calc |∑ i ∈ s, a i ^ 3 * b i|
        ≤ ∑ i ∈ s, |a i ^ 3 * b i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |a i ^ 2| * |a i * b i| := by
          refine sum_congr rfl fun i _ => ?_
          rw [← abs_mul]; congr 1; ring
  have hcs1 := sum_abs_mul_le_sqrt s (fun i => a i ^ 2) (fun i => a i * b i)
  have hRa : ∑ i ∈ s, (a i ^ 2) ^ 2 = ∑ i ∈ s, a i ^ 4 :=
    sum_congr rfl fun i _ => by ring
  have hRab : ∑ i ∈ s, (a i * b i) ^ 2 = ∑ i ∈ s, a i ^ 2 * b i ^ 2 :=
    sum_congr rfl fun i _ => by ring
  rw [hRa, hRab] at hcs1
  have hcs2 := sum_sq_mul_sq_le s a b
  have hsqrt : Real.sqrt (∑ i ∈ s, a i ^ 2 * b i ^ 2) ≤
      (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow]
    calc (∑ i ∈ s, a i ^ 2 * b i ^ 2) ^ ((1 : ℝ) / 2)
        ≤ ((∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (sum_nonneg fun i _ => by positivity) hcs2 (by norm_num)
      _ = ((∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) *
          ((∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
      _ = (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul hA, ← Real.rpow_mul hB]; norm_num
  calc |∑ i ∈ s, a i ^ 3 * b i|
      ≤ Real.sqrt (∑ i ∈ s, a i ^ 4) * Real.sqrt (∑ i ∈ s, a i ^ 2 * b i ^ 2) := le_trans htri hcs1
    _ ≤ (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 2) *
        ((∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4)) := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hA _)
    _ = ((∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 2) * (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 4)) *
        (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := by ring
    _ = (∑ i ∈ s, a i ^ 4) ^ ((3 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add' hA (by norm_num)]; norm_num

/-- Unified quartic Hölder bound for `k ∈ {0, 1, 2, 3, 4}`. -/
lemma mixed_quartic_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (k : ℕ) (hk : k ≤ 4) :
    ∑ i ∈ s, a i ^ k * b i ^ (4 - k) ≤
      (∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 4 := sum_nonneg fun i _ => by positivity
  interval_cases k
  · simp [Real.rpow_zero, Real.rpow_one]
  · have h := abs_sum_cube_mul_le s b a
    have heq : ∑ i ∈ s, a i ^ 1 * b i ^ 3 = ∑ i ∈ s, b i ^ 3 * a i :=
      sum_congr rfl fun i _ => by ring
    rw [heq]
    calc ∑ i ∈ s, b i ^ 3 * a i
        ≤ |∑ i ∈ s, b i ^ 3 * a i| := le_abs_self _
      _ ≤ (∑ i ∈ s, b i ^ 4) ^ ((3 : ℝ) / 4) * (∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 4) := h
      _ = (∑ i ∈ s, a i ^ 4) ^ (((1 : ℕ) : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ (((3 : ℕ) : ℝ) / 4) := by
          norm_num; ring
  · have h := sum_sq_mul_sq_le s a b
    have h24 : ((2 : ℕ) : ℝ) / 4 = (1 : ℝ) / 2 := by norm_num
    rw [h24]; exact h
  · have h := abs_sum_cube_mul_le s a b
    calc ∑ i ∈ s, a i ^ 3 * b i ^ 1
        = ∑ i ∈ s, a i ^ 3 * b i := sum_congr rfl fun i _ => by ring
      _ ≤ |∑ i ∈ s, a i ^ 3 * b i| := le_abs_self _
      _ ≤ (∑ i ∈ s, a i ^ 4) ^ ((3 : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 4) := h
      _ = (∑ i ∈ s, a i ^ 4) ^ (((3 : ℕ) : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ (((1 : ℕ) : ℝ) / 4) := by
          norm_num
  · simp [Real.rpow_zero, Real.rpow_one]

/-- Scaled mixed quartic bound with prefactor `c > 0` (e.g., `c = d ^ (-2)`). -/
lemma scaled_mixed_quartic_sqrt_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (hk : k ≤ 4) :
    Real.sqrt (c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k)) ≤
      (c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 8) *
      (c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 8) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 4 := sum_nonneg fun i _ => by positivity
  have hmix := mixed_quartic_le s a b k hk
  have hmul : c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k) ≤
      (c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) *
      (c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4) := by
    have hc_split : c = c ^ ((k : ℝ) / 4) * c ^ (((4 - k : ℕ) : ℝ) / 4) := by
      have hk4 : ((k : ℝ) / 4) + (((4 - k : ℕ) : ℝ) / 4) = 1 := by
        have hcast : ((4 - k : ℕ) : ℝ) = 4 - (k : ℝ) := Nat.cast_sub hk
        rw [hcast]; ring
      rw [← Real.rpow_add' hc (by rw [hk4]; norm_num), hk4, Real.rpow_one]
    rw [Real.mul_rpow hc hA, Real.mul_rpow hc hB]
    calc c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k)
        ≤ c * ((∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) *
               (∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hmix hc
      _ = (c ^ ((k : ℝ) / 4) * c ^ (((4 - k : ℕ) : ℝ) / 4)) *
          ((∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) *
           (∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4)) := by rw [← hc_split]
      _ = (c ^ ((k : ℝ) / 4) * (∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4)) *
          (c ^ (((4 - k : ℕ) : ℝ) / 4) * (∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4)) := by ring
  rw [Real.sqrt_eq_rpow]
  have hR1 : 0 ≤ (c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) := Real.rpow_nonneg (mul_nonneg hc hA) _
  have hR2 : 0 ≤ (c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4) := Real.rpow_nonneg (mul_nonneg hc hB) _
  by_cases hneg : c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k) ≤ 0
  · calc (c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k)) ^ ((1 : ℝ) / 2)
        ≤ (0 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt hneg
      _ = 0 := by norm_num
      _ ≤ _ := mul_nonneg (Real.rpow_nonneg (mul_nonneg hc hA) _) (Real.rpow_nonneg (mul_nonneg hc hB) _)
  · push Not at hneg
    calc (c * ∑ i ∈ s, a i ^ k * b i ^ (4 - k)) ^ ((1 : ℝ) / 2)
        ≤ ((c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4) *
           (c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (le_of_lt hneg) hmul (by norm_num)
      _ = ((c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 4)) ^ ((1 : ℝ) / 2) *
          ((c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 4)) ^ ((1 : ℝ) / 2) :=
          Real.mul_rpow hR1 hR2
      _ = (c * ∑ i ∈ s, a i ^ 4) ^ ((k : ℝ) / 8) *
          (c * ∑ i ∈ s, b i ^ 4) ^ (((4 - k : ℕ) : ℝ) / 8) := by
          rw [← Real.rpow_mul (mul_nonneg hc hA), ← Real.rpow_mul (mul_nonneg hc hB)]
          congr 2 <;> ring

/-- Binomial identity over subsets of `Fin 4`:
`∑ S : Finset (Fin 4), x ^ S.card * y ^ (4 - S.card) = (x + y) ^ 4`. -/
lemma sum_powerset_fin4_eq_pow4 (x y : ℝ) :
    ∑ S : Finset (Fin 4), x ^ S.card * y ^ (4 - S.card) = (x + y) ^ 4 := by
  have h1 : ∑ S : Finset (Fin 4), x ^ S.card * y ^ (4 - S.card) =
      ∑ k ∈ Finset.range 5, (Nat.choose 4 k : ℝ) * x ^ k * y ^ (4 - k) := by
    have hcard : ∀ S : Finset (Fin 4), S.card ∈ Finset.range 5 := by
      intro S
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (by simpa using S.card_le_univ)
    rw [← Finset.sum_fiberwise_of_maps_to (fun S _ => hcard S)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hconst : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
        x ^ S.card * y ^ (4 - S.card) =
        ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k),
        x ^ k * y ^ (4 - k) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k)).card =
        Nat.choose 4 k := by
      have heq : Finset.univ.filter (fun S : Finset (Fin 4) => S.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin 4)) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hfilt]; ring
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.choose]
  ring

/-- **Theorem 1 (Eighth-Root Subadditivity Core)**:
Whenever `gAB ≥ 0` satisfies the four-replica Hilbert–Schmidt triangle inequality
`√gAB ≤ ∑ S : Finset (Fin 4), √(c * ∑ i, a i ^ S.card * b i ^ (4 - S.card))`,
we have `gAB ^ (1 / 8) ≤ gA ^ (1 / 8) + gB ^ (1 / 8)` where `gA = c * ∑ a^4`, `gB = c * ∑ b^4`. -/
theorem eighth_root_subadd_core {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (c gAB : ℝ) (hc : 0 ≤ c) (hgAB : 0 ≤ gAB)
    (htri : Real.sqrt gAB ≤
      ∑ S : Finset (Fin 4), Real.sqrt (c * ∑ i ∈ s, a i ^ S.card * b i ^ (4 - S.card))) :
    gAB ^ ((1 : ℝ) / 8) ≤
      (c * ∑ i ∈ s, a i ^ 4) ^ ((1 : ℝ) / 8) + (c * ∑ i ∈ s, b i ^ 4) ^ ((1 : ℝ) / 8) := by
  set gA := c * ∑ i ∈ s, a i ^ 4
  set gB := c * ∑ i ∈ s, b i ^ 4
  have hgA : 0 ≤ gA := mul_nonneg hc (sum_nonneg fun i _ => by positivity)
  have hgB : 0 ≤ gB := mul_nonneg hc (sum_nonneg fun i _ => by positivity)
  set x := gA ^ ((1 : ℝ) / 8)
  set y := gB ^ ((1 : ℝ) / 8)
  have hx : 0 ≤ x := Real.rpow_nonneg hgA _
  have hy : 0 ≤ y := Real.rpow_nonneg hgB _
  have hsum : Real.sqrt gAB ≤ (x + y) ^ 4 := by
    calc Real.sqrt gAB
        ≤ ∑ S : Finset (Fin 4), Real.sqrt (c * ∑ i ∈ s, a i ^ S.card * b i ^ (4 - S.card)) := htri
      _ ≤ ∑ S : Finset (Fin 4),
            gA ^ ((S.card : ℝ) / 8) * gB ^ (((4 - S.card : ℕ) : ℝ) / 8) := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact scaled_mixed_quartic_sqrt_le s a b c hc S.card (by simpa using S.card_le_univ)
      _ = ∑ S : Finset (Fin 4), x ^ S.card * y ^ (4 - S.card) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          have h1 : x ^ S.card = gA ^ ((S.card : ℝ) / 8) := by
            rw [← Real.rpow_natCast x S.card, ← Real.rpow_mul hgA]; congr 1; ring
          have h2 : y ^ (4 - S.card) = gB ^ (((4 - S.card : ℕ) : ℝ) / 8) := by
            rw [← Real.rpow_natCast y (4 - S.card), ← Real.rpow_mul hgB]; congr 1; ring
          rw [h1, h2]
      _ = (x + y) ^ 4 := sum_powerset_fin4_eq_pow4 x y
  -- Raise both sides of √gAB ≤ (x + y)^4 to power 1/4:
  have hpow : (Real.sqrt gAB) ^ ((1 : ℝ) / 4) ≤ ((x + y) ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hsum (by norm_num)
  have hlhs : (Real.sqrt gAB) ^ ((1 : ℝ) / 4) = gAB ^ ((1 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hgAB]; norm_num
  have hrhs : ((x + y) ^ 4) ^ ((1 : ℝ) / 4) = x + y := by
    rw [← Real.rpow_natCast (x + y) 4, ← Real.rpow_mul (add_nonneg hx hy)]
    norm_num
  rw [hlhs, hrhs] at hpow
  exact hpow

end E27NonlocalMagic
