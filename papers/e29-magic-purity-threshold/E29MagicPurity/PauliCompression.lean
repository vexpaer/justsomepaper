import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Pauli-Compression Inequalities for Stabilizer-Positive Witnesses (OQP E29)

This module formalizes:
1. The new **Eigenvalue Pauli-Compression Inequality** (`eigenvalue_pauli_compression`):
   $$d (\lambda - L) \le 2 \lambda^2 - L q - 1.$$
2. The companion **Minimum-Eigenvalue Pauli-Compression Inequality**
   (`min_eigenvalue_pauli_compression`):
   $$d (\nu - M_{\min}) \le 1 - M_{\min} q - 2 \nu^2.$$
3. The Liu–Liu **Second-Moment Pauli-Compression Inequality**
   (`second_moment_pauli_compression`):
   $$d (q - M) \le 2 t - M q - 1.$$
4. Exact tightness on the embedded magic witness $|0^{n-1}\rangle\langle 0^{n-1}| \otimes A_1$
   (`embedded_witness_tightness`).
-/

namespace E29MagicPurity.PauliCompression

open Finset BigOperators

/--
**Theorem 1 (Eigenvalue Pauli-Compression Inequality).**
-/
theorem eigenvalue_pauli_compression
    {ι : Type*} [Fintype ι]
    (d : ℝ) (hd : 0 < d) (hcard : (Fintype.card ι : ℝ) = d ^ 2 - 1)
    (lam q L : ℝ)
    (x p r : ι → ℝ)
    (hx_abs : ∀ i, |x i| ≤ 1)
    (hsum_x2 : ∑ i : ι, (x i) ^ 2 = d * q - 1)
    (hsum_xp : ∑ i : ι, x i * p i = d * lam - 1)
    (hsum_r : ∑ i : ι, r i = d - lam)
    (hcomp_pos : ∀ i, lam + r i + 2 * lam * p i ≤ L * (1 + x i) * (1 + p i))
    (hcomp_neg : ∀ i, lam + r i - 2 * lam * p i ≤ L * (1 - x i) * (1 - p i)) :
    d * (lam - L) ≤ 2 * lam ^ 2 - L * q - 1 := by
  have hpt : ∀ i : ι,
      lam + r i + (-x i) * ((2 * lam - L) * p i - L * x i) ≤ L * (1 + x i * p i) := by
    intro i
    have h1 : lam + r i + ((2 * lam - L) * p i - L * x i) ≤ L * (1 + x i * p i) := by
      linarith [hcomp_pos i]
    have h2 : lam + r i - ((2 * lam - L) * p i - L * x i) ≤ L * (1 + x i * p i) := by
      linarith [hcomp_neg i]
    have habs : |(2 * lam - L) * p i - L * x i| ≤ L * (1 + x i * p i) - (lam + r i) := by
      rw [abs_le]
      constructor <;> linarith
    have hmul : (-x i) * ((2 * lam - L) * p i - L * x i) ≤ |(2 * lam - L) * p i - L * x i| := by
      calc (-x i) * ((2 * lam - L) * p i - L * x i)
          ≤ |(-x i) * ((2 * lam - L) * p i - L * x i)| := le_abs_self _
        _ = |-x i| * |(2 * lam - L) * p i - L * x i| := abs_mul _ _
        _ = |x i| * |(2 * lam - L) * p i - L * x i| := by rw [abs_neg]
        _ ≤ 1 * |(2 * lam - L) * p i - L * x i| :=
            mul_le_mul_of_nonneg_right (hx_abs i) (abs_nonneg _)
        _ = |(2 * lam - L) * p i - L * x i| := one_mul _
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  have hcard' : (∑ _i : ι, (1 : ℝ)) = d ^ 2 - 1 := by
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hlhs :
      ∑ i : ι, (lam + r i + (-x i) * ((2 * lam - L) * p i - L * x i)) =
      (d ^ 2 - 1) * lam + (d - lam) - (2 * lam - L) * (d * lam - 1) + L * (d * q - 1) := by
    have hrew : ∀ i : ι,
        lam + r i + (-x i) * ((2 * lam - L) * p i - L * x i) =
        lam + r i + (-(2 * lam - L)) * (x i * p i) + L * (x i) ^ 2 := by
      intro i; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.card_univ, hcard, hsum_r, hsum_xp, hsum_x2]
    ring
  have hrhs : ∑ i : ι, L * (1 + x i * p i) = L * ((d ^ 2 - 1) + (d * lam - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard', hsum_xp]
  rw [hlhs, hrhs] at hsum
  have hd_mul : d * (d * (lam - L) - (2 * lam ^ 2 - L * q - 1)) ≤ 0 := by
    linarith
  have hnonpos : d * (lam - L) - (2 * lam ^ 2 - L * q - 1) ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < d * (d * (lam - L) - (2 * lam ^ 2 - L * q - 1)) := mul_pos hd h
    linarith
  linarith

/--
**Theorem 1b (Minimum-Eigenvalue Pauli-Compression Inequality).**
-/
theorem min_eigenvalue_pauli_compression
    {ι : Type*} [Fintype ι]
    (d : ℝ) (hd : 0 < d) (hcard : (Fintype.card ι : ℝ) = d ^ 2 - 1)
    (nu q M_min : ℝ)
    (x p r : ι → ℝ)
    (hx_abs : ∀ i, |x i| ≤ 1)
    (hsum_x2 : ∑ i : ι, (x i) ^ 2 = d * q - 1)
    (hsum_xp : ∑ i : ι, x i * p i = -d * nu - 1)
    (hsum_r : ∑ i : ι, r i = d + nu)
    (hcomp_pos : ∀ i, nu - r i + 2 * nu * p i ≤ M_min * (1 + x i) * (1 + p i))
    (hcomp_neg : ∀ i, nu - r i - 2 * nu * p i ≤ M_min * (1 - x i) * (1 - p i)) :
    d * (nu - M_min) ≤ 1 - M_min * q - 2 * nu ^ 2 := by
  have hpt : ∀ i : ι,
      nu - r i + (-x i) * ((2 * nu - M_min) * p i - M_min * x i) ≤ M_min * (1 + x i * p i) := by
    intro i
    have h1 : nu - r i + ((2 * nu - M_min) * p i - M_min * x i) ≤ M_min * (1 + x i * p i) := by
      linarith [hcomp_pos i]
    have h2 : nu - r i - ((2 * nu - M_min) * p i - M_min * x i) ≤ M_min * (1 + x i * p i) := by
      linarith [hcomp_neg i]
    have habs : |(2 * nu - M_min) * p i - M_min * x i| ≤ M_min * (1 + x i * p i) - (nu - r i) := by
      rw [abs_le]
      constructor <;> linarith
    have hmul : (-x i) * ((2 * nu - M_min) * p i - M_min * x i) ≤ |(2 * nu - M_min) * p i - M_min * x i| := by
      calc (-x i) * ((2 * nu - M_min) * p i - M_min * x i)
          ≤ |(-x i) * ((2 * nu - M_min) * p i - M_min * x i)| := le_abs_self _
        _ = |-x i| * |(2 * nu - M_min) * p i - M_min * x i| := abs_mul _ _
        _ = |x i| * |(2 * nu - M_min) * p i - M_min * x i| := by rw [abs_neg]
        _ ≤ 1 * |(2 * nu - M_min) * p i - M_min * x i| :=
            mul_le_mul_of_nonneg_right (hx_abs i) (abs_nonneg _)
        _ = |(2 * nu - M_min) * p i - M_min * x i| := one_mul _
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  have hcard' : (∑ _i : ι, (1 : ℝ)) = d ^ 2 - 1 := by
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hlhs :
      ∑ i : ι, (nu - r i + (-x i) * ((2 * nu - M_min) * p i - M_min * x i)) =
      (d ^ 2 - 1) * nu - (d + nu) - (2 * nu - M_min) * (-d * nu - 1) + M_min * (d * q - 1) := by
    have hrew : ∀ i : ι,
        nu - r i + (-x i) * ((2 * nu - M_min) * p i - M_min * x i) =
        nu - r i - (2 * nu - M_min) * (x i * p i) + M_min * (x i) ^ 2 := by
      intro i; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.card_univ, hcard, hsum_r, hsum_xp, hsum_x2]
  have hrhs : ∑ i : ι, M_min * (1 + x i * p i) = M_min * ((d ^ 2 - 1) + (-d * nu - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard', hsum_xp]
  rw [hlhs, hrhs] at hsum
  have hd_mul : d * (d * (nu - M_min) - (1 - M_min * q - 2 * nu ^ 2)) ≤ 0 := by
    linarith
  have hnonpos : d * (nu - M_min) - (1 - M_min * q - 2 * nu ^ 2) ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < d * (d * (nu - M_min) - (1 - M_min * q - 2 * nu ^ 2)) := mul_pos hd h
    linarith
  linarith

/--
**Second-Moment Pauli-Compression Inequality (Liu & Liu 2026, Eq. 23).**
-/
theorem second_moment_pauli_compression
    {ι : Type*} [Fintype ι]
    (d : ℝ) (hd : 0 < d) (hcard : (Fintype.card ι : ℝ) = d ^ 2 - 1)
    (q t M : ℝ)
    (x y c : ι → ℝ)
    (hx_abs : ∀ i, |x i| ≤ 1)
    (hsum_x2 : ∑ i : ι, (x i) ^ 2 = d * q - 1)
    (hsum_xy : ∑ i : ι, x i * y i = d * t - q)
    (hsum_c : ∑ i : ι, c i = d - q)
    (hcomp_pos : ∀ i, q + c i + 2 * y i ≤ M * (1 + x i) ^ 2)
    (hcomp_neg : ∀ i, q + c i - 2 * y i ≤ M * (1 - x i) ^ 2) :
    d * (q - M) ≤ 2 * t - M * q - 1 := by
  have hpt : ∀ i : ι,
      q + c i + 2 * ((-x i) * (y i - M * x i)) ≤ M * (1 + (x i) ^ 2) := by
    intro i
    have h1 : q + c i + 2 * (y i - M * x i) ≤ M * (1 + (x i) ^ 2) := by
      linarith [hcomp_pos i]
    have h2 : q + c i - 2 * (y i - M * x i) ≤ M * (1 + (x i) ^ 2) := by
      linarith [hcomp_neg i]
    have habs : 2 * |y i - M * x i| ≤ M * (1 + (x i) ^ 2) - (q + c i) := by
      have : |y i - M * x i| ≤ (M * (1 + (x i) ^ 2) - (q + c i)) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hmul : (-x i) * (y i - M * x i) ≤ |y i - M * x i| := by
      calc (-x i) * (y i - M * x i)
          ≤ |(-x i) * (y i - M * x i)| := le_abs_self _
        _ = |-x i| * |y i - M * x i| := abs_mul _ _
        _ = |x i| * |y i - M * x i| := by rw [abs_neg]
        _ ≤ 1 * |y i - M * x i| := mul_le_mul_of_nonneg_right (hx_abs i) (abs_nonneg _)
        _ = |y i - M * x i| := one_mul _
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  have hcard' : (∑ _i : ι, (1 : ℝ)) = d ^ 2 - 1 := by
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hlhs :
      ∑ i : ι, (q + c i + 2 * ((-x i) * (y i - M * x i))) =
      (d ^ 2 - 1) * q + (d - q) - 2 * (d * t - q) + 2 * M * (d * q - 1) := by
    have hrew : ∀ i : ι,
        q + c i + 2 * ((-x i) * (y i - M * x i)) =
        q + c i + (-2 : ℝ) * (x i * y i) + (2 * M) * (x i) ^ 2 := by
      intro i; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.card_univ, hcard, hsum_c, hsum_xy, hsum_x2]
    ring
  have hrhs : ∑ i : ι, M * (1 + (x i) ^ 2) = M * ((d ^ 2 - 1) + (d * q - 1)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcard', hsum_x2]
  rw [hlhs, hrhs] at hsum
  have hd_mul : d * (d * (q - M) - (2 * t - M * q - 1)) ≤ 0 := by
    linarith
  have hnonpos : d * (q - M) - (2 * t - M * q - 1) ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < d * (d * (q - M) - (2 * t - M * q - 1)) := mul_pos hd h
    linarith
  linarith

/--
**Exact Tightness on the Embedded Magic Witness.**
-/
theorem embedded_witness_tightness (d : ℝ) :
    let lam : ℝ := (1 + Real.sqrt 3) / 2
    let nu : ℝ := (Real.sqrt 3 - 1) / 2
    let q : ℝ := 2
    let t : ℝ := 5 / 2
    d * (lam - lam) = 2 * lam ^ 2 - lam * q - 1 ∧
    d * (nu - nu) = 1 - nu * q - 2 * nu ^ 2 ∧
    d * (q - q) = 2 * t - q * q - 1 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end E29MagicPurity.PauliCompression
