import Mathlib

/-!
# Parity threshold binomial identities, radical-free equivalences, and equality seed

Unconditional Mathlib formalization of the parity-threshold core from
`papers/isotropic-zero-error-schmidt` (`verify_parity_threshold.py`):
- Binomial parity decomposition (`oddPart`, `evenPart`) and closed forms for all `n : ℕ`.
- Radical-free equivalences for `√(2o) + √e < 1`, `≤ 1`, and `= 1`.
- Exact Parseval norm and witness fidelity identity for the 4-term equality seed family.
-/

namespace IsotropicZeroErrorSchmidt.ParityThreshold

open Finset

noncomputable def oddPart (n : ℕ) (a c : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % 2 = 1),
    (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j

noncomputable def evenPart (n : ℕ) (a c : ℝ) : ℝ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % 2 = 0 ∧ 0 < j),
    (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j

lemma binom_split_parity (n : ℕ) (a c : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j
      = a ^ n + oddPart n a c + evenPart n a c := by
  have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.range (n + 1))
    (p := fun j => j % 2 = 1)
    (f := fun j => (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j)
  have h2 := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.range (n + 1)).filter (fun j => ¬ j % 2 = 1))
    (p := fun j => j = 0)
    (f := fun j => (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j)
  have h0 : ((Finset.range (n + 1)).filter (fun j => ¬ j % 2 = 1)).filter (fun j => j = 0)
      = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  have he : ((Finset.range (n + 1)).filter (fun j => ¬ j % 2 = 1)).filter (fun j => ¬ j = 0)
      = (Finset.range (n + 1)).filter (fun j => j % 2 = 0 ∧ 0 < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h0, he, Finset.sum_singleton] at h2
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul] at h2
  unfold oddPart evenPart
  linarith

theorem oddPart_add_evenPart_eq (n : ℕ) (a c : ℝ) :
    oddPart n a c + evenPart n a c = (a + c) ^ n - a ^ n := by
  have hpow : (a + c) ^ n
      = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * a ^ (n - j) * c ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith [binom_split_parity n a c]

theorem oddPart_sub_evenPart_eq (n : ℕ) (a c : ℝ) :
    a ^ n - oddPart n a c + evenPart n a c = (a - c) ^ n := by
  have hpow : (a - c) ^ n
      = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * a ^ (n - j) * (-c) ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit := binom_split_parity n a (-c)
  have hodd : oddPart n a (-c) = -oddPart n a c := by
    unfold oddPart
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hneg : (-c) ^ j = -(c ^ j) := by
      have h : Odd j := Nat.odd_iff.mpr hj1
      exact h.neg_pow c
    rw [hneg]
    ring
  have heven : evenPart n a (-c) = evenPart n a c := by
    unfold evenPart
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j % 2 = 0 := (Finset.mem_filter.mp hj).2.1
    have hneg : (-c) ^ j = c ^ j := by
      have h : Even j := Nat.even_iff.mpr hj0
      exact h.neg_pow c
    rw [hneg]
  linarith

theorem oddPart_closed_form (n : ℕ) (a c : ℝ) :
    2 * oddPart n a c = (a + c) ^ n - (a - c) ^ n := by
  linarith [oddPart_add_evenPart_eq n a c, oddPart_sub_evenPart_eq n a c]

theorem evenPart_closed_form (n : ℕ) (a c : ℝ) :
    2 * evenPart n a c = (a + c) ^ n + (a - c) ^ n - 2 * a ^ n := by
  linarith [oddPart_add_evenPart_eq n a c, oddPart_sub_evenPart_eq n a c]

theorem sqrt_parity_threshold_lt_iff {o e : ℝ} (ho : 0 ≤ o) (he : 0 ≤ e) :
    Real.sqrt (2 * o) + Real.sqrt e < 1 ↔
      0 < 1 - 2 * o - e ∧ 8 * o * e < (1 - 2 * o - e) ^ 2 := by
  have hsqo : (Real.sqrt (2 * o)) ^ 2 = 2 * o := Real.sq_sqrt (by linarith)
  have hsqe : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he
  have hno : 0 ≤ Real.sqrt (2 * o) := Real.sqrt_nonneg _
  have hne : 0 ≤ Real.sqrt e := Real.sqrt_nonneg _
  have hprod : 2 * Real.sqrt (2 * o) * Real.sqrt e = Real.sqrt (8 * o * e) := by
    rw [mul_assoc, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 2 * o),
      show (2 : ℝ) * Real.sqrt (2 * o * e) = Real.sqrt (2 ^ 2) * Real.sqrt (2 * o * e) by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    congr 1; ring
  constructor
  · intro hlt
    have hsum_sq : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 < 1 := by nlinarith
    have h1 : 2 * o + e + 2 * Real.sqrt (2 * o) * Real.sqrt e < 1 := by
      nlinarith [hsqo, hsqe]
    have h2 : Real.sqrt (8 * o * e) < 1 - 2 * o - e := by linarith [hprod]
    have hpos : 0 < 1 - 2 * o - e := by
      have : 0 ≤ Real.sqrt (8 * o * e) := Real.sqrt_nonneg _
      linarith
    exact ⟨hpos, (Real.sqrt_lt' hpos).mp h2⟩
  · rintro ⟨hpos, hdisc⟩
    have h2 : Real.sqrt (8 * o * e) < 1 - 2 * o - e := (Real.sqrt_lt' hpos).mpr hdisc
    have h1 : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 < 1 := by
      nlinarith [hsqo, hsqe, hprod]
    nlinarith

theorem sqrt_parity_threshold_le_iff {o e : ℝ} (ho : 0 ≤ o) (he : 0 ≤ e) :
    Real.sqrt (2 * o) + Real.sqrt e ≤ 1 ↔
      0 ≤ 1 - 2 * o - e ∧ 8 * o * e ≤ (1 - 2 * o - e) ^ 2 := by
  have hsqo : (Real.sqrt (2 * o)) ^ 2 = 2 * o := Real.sq_sqrt (by linarith)
  have hsqe : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he
  have hno : 0 ≤ Real.sqrt (2 * o) := Real.sqrt_nonneg _
  have hne : 0 ≤ Real.sqrt e := Real.sqrt_nonneg _
  have hprod : 2 * Real.sqrt (2 * o) * Real.sqrt e = Real.sqrt (8 * o * e) := by
    rw [mul_assoc, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 2 * o),
      show (2 : ℝ) * Real.sqrt (2 * o * e) = Real.sqrt (2 ^ 2) * Real.sqrt (2 * o * e) by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)],
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
    congr 1; ring
  constructor
  · intro hle
    have hsum_sq : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 ≤ 1 := by nlinarith
    have h2 : Real.sqrt (8 * o * e) ≤ 1 - 2 * o - e := by
      nlinarith [hsqo, hsqe, hprod]
    exact (Real.sqrt_le_iff.mp h2)
  · intro h
    have h2 : Real.sqrt (8 * o * e) ≤ 1 - 2 * o - e := Real.sqrt_le_iff.mpr h
    have h1 : (Real.sqrt (2 * o) + Real.sqrt e) ^ 2 ≤ 1 := by
      nlinarith [hsqo, hsqe, hprod]
    nlinarith

theorem equality_seed_parseval_and_fidelity {z : ℝ} (hz : 0 < z) :
    let c0 := (2 + z) / 2
    let cs := (-1 : ℝ) / 2
    let ct := (-1 : ℝ) / 2
    let cu := -z / 2
    let norm := c0 ^ 2 + cs ^ 2 + ct ^ 2 + cu ^ 2
    let lam := (2 + z) / (3 + z)
    let b := (1 - z) * lam / z
    norm = (1 / 4 : ℝ) * 0 ^ 2 + (1 / 4 : ℝ) * 2 ^ 2 + (1 / 2 : ℝ) * (1 + z) ^ 2 ∧
      (c0 ^ 2 - b * cu ^ 2) / norm = lam := by
  have hz0 : z ≠ 0 := ne_of_gt hz
  have h3z : (3 + z : ℝ) ≠ 0 := by linarith
  have hnorm_pos : 0 < ((2 + z) / 2) ^ 2 + ((-1 : ℝ) / 2) ^ 2 + ((-1 : ℝ) / 2) ^ 2 + (-z / 2) ^ 2 := by
    positivity
  have hnorm_ne : ((2 + z) / 2) ^ 2 + ((-1 : ℝ) / 2) ^ 2 + ((-1 : ℝ) / 2) ^ 2 + (-z / 2) ^ 2 ≠ 0 :=
    ne_of_gt hnorm_pos
  constructor
  · ring
  · field_simp [hz0, h3z, hnorm_ne]
    ring

end IsotropicZeroErrorSchmidt.ParityThreshold
