import Mathlib

/-!
# Constructive finite PPT certificates and isotropic sector bounds

Unconditional Mathlib formalization of the finite PPT certificate core from
`papers/isotropic-zero-error-schmidt` (`verify_finite_ppt.py`):
- Exact `beta(r, m)` formula, piecewise reductions, nonnegativity, and `beta r m ≤ 1 ↔ r ≤ m`.
- Exact Schur off-diagonal balance identities for all `m > 1` and positive Perron weights.
- Exact isotropic partial-transpose certificate sectors (`r = 1`, `1 ≤ r ≤ m`, `m ≤ r`) for all
  real `d ≥ 2`, `m ≥ 2`, and fidelity `f`.
-/

namespace IsotropicZeroErrorSchmidt.FinitePPT

noncomputable def beta (r m : ℝ) : ℝ :=
  (m * r - 1 + max 0 (r - m)) / (m ^ 2 - 1)

theorem beta_eq_of_le {r m : ℝ} (hrm : r ≤ m) :
    beta r m = (m * r - 1) / (m ^ 2 - 1) := by
  unfold beta
  rw [max_eq_left (by linarith)]
  ring

theorem beta_eq_of_ge {r m : ℝ} (hm : 1 < m) (hmr : m ≤ r) :
    beta r m = (r - 1) / (m - 1) := by
  unfold beta
  rw [max_eq_right (by linarith)]
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm2 : m + 1 ≠ 0 := by linarith
  have hsq : m ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hm1, hm2, hsq]
  ring

theorem beta_nonneg {r m : ℝ} (hm : 1 < m) (hr : 1 ≤ r) :
    0 ≤ beta r m := by
  unfold beta
  have hnum : 0 ≤ m * r - 1 + max 0 (r - m) := by
    have hmax : 0 ≤ max (0 : ℝ) (r - m) := le_max_left _ _
    nlinarith
  have hden : 0 < m ^ 2 - 1 := by nlinarith
  exact div_nonneg hnum (le_of_lt hden)

theorem beta_le_one_iff {r m : ℝ} (hm : 1 < m) :
    beta r m ≤ 1 ↔ r ≤ m := by
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m ^ 2 - 1 := by nlinarith
  by_cases h : r ≤ m
  · rw [beta_eq_of_le h, div_le_one hm2]
    constructor
    · intro _; exact h
    · intro h'; nlinarith
  · push Not at h
    rw [beta_eq_of_ge hm (le_of_lt h), div_le_one hm1]
    constructor
    · intro h'; linarith
    · intro h'; linarith

theorem schur_off_diag_balance {m c vi vj : ℝ} (hm : 1 < m) (hvi : 0 < vi) (hvj : 0 < vj) :
    let ds := m ^ 2 - 1
    let qij := m * |c| * vj / (vi * ds)
    let qji := m * |c| * vi / (vj * ds)
    (m - 1) ^ 2 * qij * qji = ((1 - (m - 1) / ds) * c) ^ 2 ∧
      (m + 1) ^ 2 * qij * qji = ((-1 - (m + 1) / ds) * c) ^ 2 := by
  have hvi0 : vi ≠ 0 := ne_of_gt hvi
  have hvj0 : vj ≠ 0 := ne_of_gt hvj
  have hds : m ^ 2 - 1 ≠ 0 := by nlinarith
  have habs : |c| ^ 2 = c ^ 2 := sq_abs c
  constructor
  · field_simp [hvi0, hvj0, hds]
    nlinarith [habs]
  · field_simp [hvi0, hvj0, hds]
    nlinarith [habs]

theorem isotropic_ppt_sector_sep {d f m : ℝ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hf0 : 0 ≤ d * f) (hf1 : d * f ≤ 1) :
    let plus := (1 + d * f) / (d * (d + 1))
    let minus := (1 - d * f) / (d * (d - 1))
    let s := plus / (m + 1)
    let a := minus / (m + 1)
    0 ≤ s ∧ 0 ≤ a ∧
      (-(m - 1) * s ≤ plus ∧ plus ≤ (m + 1) * s) ∧
      (-(m - 1) * a ≤ minus ∧ minus ≤ (m + 1) * a) ∧
      (d * (d + 1) / 2) * s + (d * (d - 1) / 2) * a = beta 1 m := by
  have hd0 : d ≠ 0 := by linarith
  have hdp : 0 < d + 1 := by linarith
  have hdm : 0 < d - 1 := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hms : 0 < m ^ 2 - 1 := by nlinarith
  have hplus : 0 ≤ (1 + d * f) / (d * (d + 1)) := by
    exact div_nonneg (by linarith) (by nlinarith)
  have hminus : 0 ≤ (1 - d * f) / (d * (d - 1)) := by
    exact div_nonneg (by linarith) (by nlinarith)
  have hs : 0 ≤ (1 + d * f) / (d * (d + 1)) / (m + 1) := div_nonneg hplus (le_of_lt hm1)
  have ha : 0 ≤ (1 - d * f) / (d * (d - 1)) / (m + 1) := div_nonneg hminus (le_of_lt hm1)
  refine ⟨hs, ha, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have : 0 ≤ (1 + d * f) / (d * (d + 1)) := hplus
    nlinarith
  · field_simp [ne_of_gt hm1]
    exact le_rfl
  · nlinarith
  · field_simp [ne_of_gt hm1]
    exact le_rfl
  · rw [beta_eq_of_le (by linarith : (1 : ℝ) ≤ m)]
    field_simp [hd0, ne_of_gt hdp, ne_of_gt hdm, ne_of_gt hm1, ne_of_gt hms]
    ring

theorem isotropic_ppt_sector_mid {d f m : ℝ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hf1 : 1 ≤ d * f) (hfm : d * f ≤ m) :
    let plus := (1 + d * f) / (d * (d + 1))
    let minus := (1 - d * f) / (d * (d - 1))
    let s := plus / (m + 1)
    let a := -minus / (m - 1)
    0 ≤ s ∧ 0 ≤ a ∧ (d - 1) * a ≤ (d + 1) * s ∧
      (-(m - 1) * s ≤ plus ∧ plus ≤ (m + 1) * s) ∧
      (-(m - 1) * a ≤ minus ∧ minus ≤ (m + 1) * a) ∧
      (d * (d + 1) / 2) * s + (d * (d - 1) / 2) * a = beta (d * f) m := by
  have hd0 : 0 < d := by linarith
  have hdp : 0 < d + 1 := by linarith
  have hdm : 0 < d - 1 := by linarith
  have hm_sub : 0 < m - 1 := by linarith
  have hm_add : 0 < m + 1 := by linarith
  have hms : 0 < m ^ 2 - 1 := by nlinarith
  have hplus : 0 ≤ (1 + d * f) / (d * (d + 1)) := div_nonneg (by linarith) (by nlinarith)
  have hminus_le : (1 - d * f) / (d * (d - 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  have hs : 0 ≤ (1 + d * f) / (d * (d + 1)) / (m + 1) := div_nonneg hplus (le_of_lt hm_add)
  have ha : 0 ≤ -((1 - d * f) / (d * (d - 1))) / (m - 1) :=
    div_nonneg (by linarith) (le_of_lt hm_sub)
  refine ⟨hs, ha, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have hdiff : (d + 1) * ((1 + d * f) / (d * (d + 1)) / (m + 1))
        - (d - 1) * (-((1 - d * f) / (d * (d - 1))) / (m - 1))
        = 2 * (m - d * f) / (d * (m ^ 2 - 1)) := by
      field_simp [ne_of_gt hd0, ne_of_gt hdp, ne_of_gt hdm,
        ne_of_gt hm_sub, ne_of_gt hm_add, ne_of_gt hms]
      ring
    have hnonneg : 0 ≤ 2 * (m - d * f) / (d * (m ^ 2 - 1)) :=
      div_nonneg (by linarith) (by nlinarith)
    linarith
  · nlinarith
  · field_simp [ne_of_gt hm_add]
    exact le_rfl
  · field_simp [ne_of_gt hm_sub]
    linarith
  · nlinarith
  · rw [beta_eq_of_le hfm]
    field_simp [ne_of_gt hd0, ne_of_gt hdp, ne_of_gt hdm,
      ne_of_gt hm_sub, ne_of_gt hm_add, ne_of_gt hms]
    ring

theorem isotropic_ppt_sector_high {d f m : ℝ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hmf : m ≤ d * f) :
    let plus := (1 + d * f) / (d * (d + 1))
    let minus := (1 - d * f) / (d * (d - 1))
    let a := -minus / (m - 1)
    let s := (d - 1) / (d + 1) * a
    0 ≤ s ∧ 0 ≤ a ∧ (d - 1) * a ≤ (d + 1) * s ∧
      (-(m - 1) * s ≤ plus ∧ plus ≤ (m + 1) * s) ∧
      (-(m - 1) * a ≤ minus ∧ minus ≤ (m + 1) * a) ∧
      (d * (d + 1) / 2) * s + (d * (d - 1) / 2) * a = beta (d * f) m := by
  have hd0 : 0 < d := by linarith
  have hdp : 0 < d + 1 := by linarith
  have hdm : 0 < d - 1 := by linarith
  have hm_sub : 0 < m - 1 := by linarith
  have hplus : 0 ≤ (1 + d * f) / (d * (d + 1)) := div_nonneg (by linarith) (by nlinarith)
  have hminus_le : (1 - d * f) / (d * (d - 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  have ha : 0 ≤ -((1 - d * f) / (d * (d - 1))) / (m - 1) :=
    div_nonneg (by linarith) (le_of_lt hm_sub)
  have hs : 0 ≤ (d - 1) / (d + 1) * (-((1 - d * f) / (d * (d - 1))) / (m - 1)) :=
    mul_nonneg (div_nonneg (le_of_lt hdm) (le_of_lt hdp)) ha
  refine ⟨hs, ha, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · field_simp [ne_of_gt hdp]
    exact le_rfl
  · nlinarith
  · have hgap : (m + 1) * ((d - 1) / (d + 1) * (-((1 - d * f) / (d * (d - 1))) / (m - 1)))
        - (1 + d * f) / (d * (d + 1))
        = 2 * (d * f - m) / (d * (d + 1) * (m - 1)) := by
      field_simp [ne_of_gt hd0, ne_of_gt hdp, ne_of_gt hdm, ne_of_gt hm_sub]
      ring
    have hnonneg : 0 ≤ 2 * (d * f - m) / (d * (d + 1) * (m - 1)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  · field_simp [ne_of_gt hm_sub]
    linarith
  · nlinarith
  · rw [beta_eq_of_ge (by linarith : 1 < m) hmf]
    field_simp [ne_of_gt hd0, ne_of_gt hdp, ne_of_gt hdm, ne_of_gt hm_sub]
    ring

end IsotropicZeroErrorSchmidt.FinitePPT
