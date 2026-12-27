import FlaggedPOVM.GaussianAspectVar

/-!
# Diffuse Gaussian Exact Visibility Curve: Matching Repair & Asymptotics (`gaussian-aspect.tex` §3–§4)

Pure Lean 4.33.1 formalization (zero Mathlib, zero `sorry`, standard axioms only) of:
- §3: Deficient-mode fraction bound `p ≤ (3/2)(1 - J²)γ < γ`, `J² = 64/(9π²) > 1/3`,
  finite-dimensional `1/D` balance, direct-sum flagged visibility, operator convex-mixture
  repair identity, and inverse depolarization.
- §4: Small-`γ` `π`-cancellation, Beta integral `16/105`, large-`γ` constant `315π/4096`,
  piecewise-affine optimality boundary `[1/7, 7]`, and finite-dimensional `(L/m + m/D)² = 4L/D`.
-/

namespace FlaggedPOVM

open OrderedField

section GaussianAspectRepair

variable {K : Type} [OrderedField K]

/-! ### Section 4: Matching Native Projective Simulation (`gaussian-aspect.tex` §3, Eqs. (9)–(10)) -/

/-- **Deficient-Mode Fraction Bound (`gaussian-aspect.tex` §3)**:
    If `1 - U ≥ (2/3) p`, `(1 + γ) U = 1 + γ B²`, `U - B² ≤ 1 - J²`, `γ > 0`, and `1/3 < J²`,
    then `p ≤ (3/2)(1 - J²) γ < γ` (truncation to at most `f` deficient modes is strictly inactive). -/
theorem deficient_mode_fraction_bound {p U B J γ : K}
    (hγ : (0 : K) < γ)
    (hcond : ofNat K 2 / ofNat K 3 * p ≤ 1 - U)
    (hroot : (1 + γ) * U = 1 + γ * (B * B))
    (hmono : U - B * B ≤ 1 - J * J)
    (hJ2 : 1 / ofNat K 3 < J * J) :
    p ≤ ofNat K 3 / ofNat K 2 * (1 - J * J) * γ ∧ p < γ := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h3_ne : ofNat K 3 ≠ 0 := ne_of_gt h3_pos
  have h1U : 1 - U = γ * (U - B * B) := by
    have h := congrArg (fun x => x - U - γ * (B * B)) hroot
    rw [right_distrib, one_mul'] at h
    rw [mul_sub]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg] at h
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have hL : U + γ * U + -U + -(γ * (B * B)) = γ * U + -(γ * (B * B)) := by
      calc U + γ * U + -U + -(γ * (B * B))
          = (U + -U) + (γ * U + -(γ * (B * B))) := by ac_rfl
        _ = γ * U + -(γ * (B * B)) := by rw [add_neg_cancel', zero_add']
    have hR : 1 + γ * (B * B) + -U + -(γ * (B * B)) = 1 + -U := by
      calc 1 + γ * (B * B) + -U + -(γ * (B * B))
          = (1 + -U) + (γ * (B * B) + -(γ * (B * B))) := by ac_rfl
        _ = 1 + -U := by rw [add_neg_cancel', add_zero]
    rw [hL, hR] at h
    exact h.symm
  have hp_le1 : p ≤ ofNat K 3 / ofNat K 2 * (1 - U) := by
    have hmul := mul_le_mul_of_nonneg_left hcond (div_nonneg (le_of_lt h3_pos) h2_pos)
    have hcancel : ofNat K 3 / ofNat K 2 * (ofNat K 2 / ofNat K 3 * p) = p := by
      rw [← mul_assoc, div_mul_div _ _ _ _ h2_ne h3_ne, mul_comm (ofNat K 3) (ofNat K 2),
          div_self (mul_ne_zero h2_ne h3_ne), one_mul']
    rwa [hcancel] at hmul
  have hp_le2 : p ≤ ofNat K 3 / ofNat K 2 * (1 - J * J) * γ := by
    rw [h1U] at hp_le1
    have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (le_of_lt hγ))
      (div_nonneg (le_of_lt h3_pos) h2_pos)
    have hcomm : ofNat K 3 / ofNat K 2 * (γ * (1 - J * J)) =
        ofNat K 3 / ofNat K 2 * (1 - J * J) * γ := by ac_rfl
    rw [hcomm] at hle
    exact le_trans hp_le1 hle
  have hcoeff_lt : ofNat K 3 / ofNat K 2 * (1 - J * J) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff h2_pos, one_mul', mul_sub, mul_one]
    have h3J : (1 : K) < ofNat K 3 * (J * J) := by
      have := mul_lt_mul_of_pos_left hJ2 h3_pos
      rwa [mul_div_cancel_left' h3_ne] at this
    have h3_eq : ofNat K 3 = ofNat K 2 + 1 := by
      rw [← ofNat_one, ← ofNat_add]
    rw [h3_eq, sub_eq_add_neg]
    have hsub := add_lt_add_left (ofNat K 2 + 1) (neg_lt_neg' h3J)
    have hcancel : ofNat K 2 + 1 + -1 = ofNat K 2 := by
      rw [add_assoc, add_neg_cancel', add_zero]
    rwa [hcancel] at hsub
  have hp_lt : p < γ := by
    have := mul_lt_mul_of_pos_right hcoeff_lt hγ
    rw [one_mul'] at this
    exact lt_of_le_of_lt hp_le2 this
  exact ⟨hp_le2, hp_lt⟩

/-- **Exact 5-Digit Rational Bracket for `V(0) = J² = 64 / (9π²)` (`gaussian-aspect.tex` Table)**:
    For any `π` with `314159/100000 < π < 314160/100000`, `J = 8 / (3π)` satisfies
    `72050/100000 < J² < 72052/100000` (matching `V(0) = 0.72051`) and `1/3 < J²`. -/
theorem pi_bound_gives_J_sq_bounds {pi : K}
    (hlo : ofNat K 314159 / ofNat K 100000 < pi)
    (hhi : pi < ofNat K 314160 / ofNat K 100000) :
    let J := ofNat K 8 / (ofNat K 3 * pi)
    ofNat K 72050 / ofNat K 100000 < J * J ∧
    J * J < ofNat K 72052 / ofNat K 100000 ∧
    1 / ofNat K 3 < J * J := by
  intro J
  have h100k_pos : (0 : K) < ofNat K 100000 := ofNat_pos (by omega)
  have h100k_ne : ofNat K 100000 ≠ 0 := ne_of_gt h100k_pos
  have h3_pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
  have h9_pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
  have hpi_pos : (0 : K) < pi := lt_trans (div_pos (ofNat_pos (by omega)) h100k_pos) hlo
  have h3pi_ne : ofNat K 3 * pi ≠ 0 := mul_ne_zero (ne_of_gt h3_pos) (ne_of_gt hpi_pos)
  have hJ2 : J * J = ofNat K 64 / (ofNat K 9 * (pi * pi)) := by
    dsimp only [J]
    rw [div_mul_div _ _ _ _ h3pi_ne h3pi_ne]
    have h64 : ofNat K 8 * ofNat K 8 = ofNat K 64 := by rw [← ofNat_mul]
    have h9 : ofNat K 3 * pi * (ofNat K 3 * pi) = ofNat K 9 * (pi * pi) := by
      have : ofNat K 3 * ofNat K 3 = ofNat K 9 := by rw [← ofNat_mul]
      rw [← this]; ac_rfl
    rw [h64, h9]
  have hlo_pos : (0 : K) < ofNat K 314159 / ofNat K 100000 := div_pos (ofNat_pos (by omega)) h100k_pos
  have hhi_pos : (0 : K) < ofNat K 314160 / ofNat K 100000 := div_pos (ofNat_pos (by omega)) h100k_pos
  have hpi2_lo : (ofNat K 314159 / ofNat K 100000) * (ofNat K 314159 / ofNat K 100000) < pi * pi :=
    lt_trans (mul_lt_mul_of_pos_left hlo hlo_pos) (mul_lt_mul_of_pos_right hlo hpi_pos)
  have hpi2_hi : pi * pi < (ofNat K 314160 / ofNat K 100000) * (ofNat K 314160 / ofNat K 100000) :=
    lt_trans (mul_lt_mul_of_pos_left hhi hpi_pos) (mul_lt_mul_of_pos_right hhi hhi_pos)
  have hden_pos : (0 : K) < ofNat K 9 * (pi * pi) := mul_pos h9_pos (mul_pos hpi_pos hpi_pos)
  have hlow_bound : ofNat K 72050 / ofNat K 100000 < J * J := by
    rw [hJ2, div_lt_iff h100k_pos, div_mul_eq_mul_div, lt_div_iff hden_pos]
    have h1 : ofNat K 72050 * (ofNat K 9 * (pi * pi)) <
        ofNat K 72050 * (ofNat K 9 * ((ofNat K 314160 / ofNat K 100000) * (ofNat K 314160 / ofNat K 100000))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpi2_hi h9_pos) (ofNat_pos (by omega))
    have h2 : ofNat K 72050 * (ofNat K 9 * ((ofNat K 314160 / ofNat K 100000) * (ofNat K 314160 / ofNat K 100000))) <
        ofNat K 64 * ofNat K 100000 := by
      rw [div_mul_div _ _ _ _ h100k_ne h100k_ne, mul_div_assoc, mul_div_assoc, div_lt_iff (mul_pos h100k_pos h100k_pos)]
      have hL : ofNat K 72050 * (ofNat K 9 * (ofNat K 314160 * ofNat K 314160)) =
          ofNat K (72050 * (9 * (314160 * 314160))) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      have hR : ofNat K 64 * ofNat K 100000 * (ofNat K 100000 * ofNat K 100000) =
          ofNat K (64 * 100000 * (100000 * 100000)) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      rw [hL, hR]
      exact ofNat_lt_ofNat (by decide)
    exact lt_trans h1 h2
  have hup_bound : J * J < ofNat K 72052 / ofNat K 100000 := by
    rw [hJ2, div_lt_iff hden_pos, div_mul_eq_mul_div, lt_div_iff h100k_pos]
    have h1 : ofNat K 72052 * (ofNat K 9 * ((ofNat K 314159 / ofNat K 100000) * (ofNat K 314159 / ofNat K 100000))) <
        ofNat K 72052 * (ofNat K 9 * (pi * pi)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpi2_lo h9_pos) (ofNat_pos (by omega))
    have h2 : ofNat K 64 * ofNat K 100000 <
        ofNat K 72052 * (ofNat K 9 * ((ofNat K 314159 / ofNat K 100000) * (ofNat K 314159 / ofNat K 100000))) := by
      rw [div_mul_div _ _ _ _ h100k_ne h100k_ne, mul_div_assoc, mul_div_assoc, lt_div_iff (mul_pos h100k_pos h100k_pos)]
      have hL : ofNat K 64 * ofNat K 100000 * (ofNat K 100000 * ofNat K 100000) =
          ofNat K (64 * 100000 * (100000 * 100000)) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      have hR : ofNat K 72052 * (ofNat K 9 * (ofNat K 314159 * ofNat K 314159)) =
          ofNat K (72052 * (9 * (314159 * 314159))) := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      rw [hL, hR]
      exact ofNat_lt_ofNat (by decide)
    exact lt_trans h2 h1
  have hgt_third : 1 / ofNat K 3 < J * J := by
    have hthird : 1 / ofNat K 3 < ofNat K 72050 / ofNat K 100000 := by
      rw [div_lt_iff h3_pos, div_mul_eq_mul_div, lt_div_iff h100k_pos, one_mul', ← ofNat_mul]
      exact ofNat_lt_ofNat (by decide)
    exact lt_trans hthird hlow_bound
  exact ⟨hlow_bound, hup_bound, hgt_third⟩

/-- **Eq. (9) Finite Balance & Flag-Axis Relabeling Margin (`gaussian-aspect.tex` §3)**:
    Given `D = m + f` (`m ≥ 2`, `f ≥ 1`), `(D - 1)(s_m - b_m) = (m - 1)(1 - b_m)`, and
    `v_m = (D b_m - 1) / (D - 1)`:
    1. `b_m = v_m + (1 - v_m) / D`
    2. `(s_m - b_m) / (m - 1) = (1 - v_m) / D`
    3. `1 - s_m = (f / D) * (1 - v_m)`
    4. `x_m := 1 - m (1 - s_m) / f = 1 - m (1 - v_m) / D`
    5. `x_m - v_m = (f / D) * (1 - v_m)` (so `v_m < x_m` whenever `v_m < 1`). -/
theorem finite_balance_core_and_flag {m f : Nat} (hm : 2 ≤ m) (hf : 0 < f)
    {s_m b_m : K}
    (hbal : ofNat K (m + f - 1) * (s_m - b_m) = ofNat K (m - 1) * (1 - b_m)) :
    let D := m + f
    let v_m := (ofNat K D * b_m - 1) / ofNat K (D - 1)
    let x_m := 1 - ofNat K m * (1 - s_m) / ofNat K f
    b_m = v_m + (1 - v_m) / ofNat K D ∧
    (s_m - b_m) / ofNat K (m - 1) = (1 - v_m) / ofNat K D ∧
    1 - s_m = (ofNat K f / ofNat K D) * (1 - v_m) ∧
    x_m = 1 - ofNat K m * (1 - v_m) / ofNat K D ∧
    x_m - v_m = (ofNat K f / ofNat K D) * (1 - v_m) := by
  intro D v_m x_m
  have hD_pos : (0 : K) < ofNat K D := ofNat_pos (by omega)
  have hD_ne : ofNat K D ≠ 0 := ne_of_gt hD_pos
  have hD1_pos : (0 : K) < ofNat K (D - 1) := ofNat_pos (by omega)
  have hD1_ne : ofNat K (D - 1) ≠ 0 := ne_of_gt hD1_pos
  have hm1_pos : (0 : K) < ofNat K (m - 1) := ofNat_pos (by omega)
  have hm1_ne : ofNat K (m - 1) ≠ 0 := ne_of_gt hm1_pos
  have hf_pos : (0 : K) < ofNat K f := ofNat_pos hf
  have hf_ne : ofNat K f ≠ 0 := ne_of_gt hf_pos
  have hD_split : ofNat K D = ofNat K (D - 1) + 1 := by
    have hnat : D = (D - 1) + 1 := by omega
    rw [← ofNat_one, ← ofNat_add, ← hnat]
  have h1_sub_vm : 1 - v_m = ofNat K D * (1 - b_m) / ofNat K (D - 1) := by
    dsimp only [v_m]
    rw [eq_div_iff' hD1_ne, sub_mul, one_mul', div_mul_cancel hD1_ne, mul_sub, mul_one, hD_split]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hbm : b_m = v_m + (1 - v_m) / ofNat K D := by
    rw [h1_sub_vm, div_div _ _ _ hD1_ne hD_ne, mul_comm (ofNat K (D - 1)) (ofNat K D),
        ← div_div _ _ _ hD_ne hD1_ne, mul_div_cancel_first hD_ne]
    dsimp only [v_m]
    rw [← add_div, eq_div_iff' hD1_ne]
    rw [sub_eq_add_neg, sub_eq_add_neg, hD_split, right_distrib, one_mul']
    calc b_m * ofNat K (D - 1)
        = (ofNat K (D - 1) * b_m) + (b_m + -b_m) + (1 + -1) := by
            rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero, mul_comm]
      _ = ofNat K (D - 1) * b_m + b_m + -1 + (1 + -b_m) := by ac_rfl
  have hsm_bm : (s_m - b_m) / ofNat K (m - 1) = (1 - v_m) / ofNat K D := by
    rw [h1_sub_vm, div_div _ _ _ hD1_ne hD_ne, mul_comm (ofNat K (D - 1)) (ofNat K D),
        ← div_div _ _ _ hD_ne hD1_ne, mul_div_cancel_first hD_ne]
    rw [div_eq_div_iff hm1_ne hD1_ne, mul_comm (s_m - b_m), mul_comm (1 - b_m)]
    exact hbal
  have h1_sub_sm : 1 - s_m = (ofNat K f / ofNat K D) * (1 - v_m) := by
    have hsm_eq : s_m = b_m + ofNat K (m - 1) * ((1 - v_m) / ofNat K D) := by
      have h1 := (div_eq_iff' hm1_ne).mp hsm_bm
      have h2 := congrArg (fun x => x + b_m) h1
      rw [sub_add_cancel] at h2
      rw [h2, add_comm, mul_comm]
    have hmf : ofNat K D = ofNat K m + ofNat K f := ofNat_add m f
    have hm_split : ofNat K m = ofNat K (m - 1) + 1 := by
      have hnat : m = (m - 1) + 1 := by omega
      rw [← ofNat_one, ← ofNat_add, ← hnat]
    rw [hsm_eq, hbm]
    have hsum : v_m + (1 - v_m) / ofNat K D + ofNat K (m - 1) * ((1 - v_m) / ofNat K D) =
        v_m + ofNat K m * ((1 - v_m) / ofNat K D) := by
      rw [hm_split, right_distrib, one_mul', add_assoc, add_comm ((1 - v_m) / ofNat K D)]
    rw [hsum]
    have hsub : 1 - (v_m + ofNat K m * ((1 - v_m) / ofNat K D)) =
        (1 - v_m) - ofNat K m * ((1 - v_m) / ofNat K D) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
    rw [hsub]
    have h1 : 1 - v_m = ofNat K D * ((1 - v_m) / ofNat K D) := (mul_div_cancel_left' hD_ne).symm
    have hdiff : ofNat K D * ((1 - v_m) / ofNat K D) - ofNat K m * ((1 - v_m) / ofNat K D) =
        ofNat K f / ofNat K D * (1 - v_m) := by
      rw [← sub_mul, hmf, add_comm (ofNat K m), add_sub_cancel, mul_div_assoc, div_mul_eq_mul_div]
    rwa [← h1] at hdiff
  have hxm : x_m = 1 - ofNat K m * (1 - v_m) / ofNat K D := by
    dsimp only [x_m]
    rw [h1_sub_sm]
    congr 1
    rw [div_mul_eq_mul_div, mul_div_assoc, div_div _ _ _ hD_ne hf_ne,
        mul_comm (ofNat K D) (ofNat K f), ← div_div _ _ _ hf_ne hD_ne]
    have hcomm : ofNat K m * (ofNat K f * (1 - v_m)) = (ofNat K m * (1 - v_m)) * ofNat K f := by ac_rfl
    rw [hcomm, mul_div_cancel hf_ne]
  have hxm_vm : x_m - v_m = (ofNat K f / ofNat K D) * (1 - v_m) := by
    rw [hxm]
    have hsub : 1 - ofNat K m * (1 - v_m) / ofNat K D - v_m =
        (1 - v_m) - ofNat K m * (1 - v_m) / ofNat K D := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]; ac_rfl
    rw [hsub]
    have h1 : 1 - v_m = ofNat K D * (1 - v_m) / ofNat K D := (mul_div_cancel_first hD_ne).symm
    have hdiff : ofNat K D * (1 - v_m) / ofNat K D - ofNat K m * (1 - v_m) / ofNat K D =
        ofNat K f / ofNat K D * (1 - v_m) := by
      rw [← sub_div, ← sub_mul, ofNat_add m f, add_comm (ofNat K m), add_sub_cancel, div_mul_eq_mul_div]
    rwa [← h1] at hdiff
  exact ⟨hbm, hsm_bm, h1_sub_sm, hxm, hxm_vm⟩

/-- **Small-Flag Direct-Sum Visibility (`gaussian-aspect.tex` §3, `f/m → 0`)**:
    From `w = v / v_C` and `w (1 - v_C) / m = (1 - v) / (m + f)` with `0 < v_C ≤ 1`,
    `m > 0`, `f ≥ 0`, proves `v = v_C / (1 + (f/m)(1 - v_C))` and `0 < w ≤ 1`. -/
theorem small_flag_direct_sum_visibility {m f : Nat} (hm : 0 < m)
    {v_C v : K} (hvC0 : (0 : K) < v_C) (hvC1 : v_C ≤ 1)
    (hmatch : (v / v_C) * (1 - v_C) / ofNat K m = (1 - v) / ofNat K (m + f)) :
    v = v_C / (1 + (ofNat K f / ofNat K m) * (1 - v_C)) ∧
    (0 : K) < v / v_C ∧ v / v_C ≤ 1 := by
  have hm_pos : (0 : K) < ofNat K m := ofNat_pos hm
  have hm_ne : ofNat K m ≠ 0 := ne_of_gt hm_pos
  have hD_pos : (0 : K) < ofNat K (m + f) := ofNat_pos (by omega)
  have hD_ne : ofNat K (m + f) ≠ 0 := ne_of_gt hD_pos
  have hvC_ne : v_C ≠ 0 := ne_of_gt hvC0
  have hden_pos : (0 : K) < 1 + (ofNat K f / ofNat K m) * (1 - v_C) :=
    lt_of_lt_of_le zero_lt_one (by
      have hnn : (0 : K) ≤ (ofNat K f / ofNat K m) * (1 - v_C) :=
        mul_nonneg (div_nonneg (ofNat_nonneg f) hm_pos) (sub_nonneg.mpr hvC1)
      have := add_le_add_left (1 : K) hnn; rwa [add_zero] at this)
  have hden_ne : 1 + (ofNat K f / ofNat K m) * (1 - v_C) ≠ 0 := ne_of_gt hden_pos
  have hv_eq : v = v_C / (1 + (ofNat K f / ofNat K m) * (1 - v_C)) := by
    have h1 := (div_eq_div_iff hm_ne hD_ne).mp hmatch
    have h2 : v * (1 - v_C) * ofNat K (m + f) = (1 - v) * ofNat K m * v_C := by
      have := congrArg (fun x => x * v_C) h1
      have hL : v / v_C * (1 - v_C) * ofNat K (m + f) * v_C = v * (1 - v_C) * ofNat K (m + f) := by
        have hcomm : v / v_C * (1 - v_C) * ofNat K (m + f) * v_C =
            (v / v_C * v_C) * ((1 - v_C) * ofNat K (m + f)) := by ac_rfl
        rw [hcomm, div_mul_cancel hvC_ne, mul_assoc]
      rwa [hL] at this
    rw [eq_div_iff' hden_ne]
    have h3 : v * (ofNat K m + ofNat K f * (1 - v_C)) = v_C * ofNat K m := by
      rw [ofNat_add m f] at h2
      have hR : (1 - v) * ofNat K m * v_C = v_C * ofNat K m - v * v_C * ofNat K m := by
        rw [sub_mul, one_mul', sub_mul]; ac_rfl
      have hL : v * (1 - v_C) * (ofNat K m + ofNat K f) =
          v * ofNat K m - v * v_C * ofNat K m + v * (ofNat K f * (1 - v_C)) := by
        rw [left_distrib]
        have h1' : v * (1 - v_C) * ofNat K m = v * ofNat K m - v * v_C * ofNat K m := by
          rw [mul_sub, mul_one, sub_mul]
        have h2' : v * (1 - v_C) * ofNat K f = v * (ofNat K f * (1 - v_C)) := by ac_rfl
        rw [h1', h2']
      rw [hL, hR] at h2
      have hadd := congrArg (fun x => x + v * v_C * ofNat K m) h2
      rw [sub_add_cancel] at hadd
      rw [left_distrib]
      have hL2 : v * ofNat K m - v * v_C * ofNat K m + v * (ofNat K f * (1 - v_C)) + v * v_C * ofNat K m =
          v * ofNat K m + v * (ofNat K f * (1 - v_C)) := by
        rw [sub_eq_add_neg]
        calc v * ofNat K m + -(v * v_C * ofNat K m) + v * (ofNat K f * (1 - v_C)) + v * v_C * ofNat K m
            = (v * ofNat K m + v * (ofNat K f * (1 - v_C))) + (v * v_C * ofNat K m + -(v * v_C * ofNat K m)) := by ac_rfl
          _ = v * ofNat K m + v * (ofNat K f * (1 - v_C)) := by rw [add_neg_cancel', add_zero]
      rwa [hL2] at hadd
    have h4 : v * (1 + ofNat K f / ofNat K m * (1 - v_C)) * ofNat K m = v_C * ofNat K m := by
      have hmul : (1 + ofNat K f / ofNat K m * (1 - v_C)) * ofNat K m =
          ofNat K m + ofNat K f * (1 - v_C) := by
        rw [right_distrib, one_mul']
        have : ofNat K f / ofNat K m * (1 - v_C) * ofNat K m =
            (ofNat K f / ofNat K m * ofNat K m) * (1 - v_C) := by ac_rfl
        rw [this, div_mul_cancel hm_ne]
      rw [mul_assoc, hmul, h3]
    exact mul_right_cancel₀' hm_ne h4
  have hw_eq : v / v_C = 1 / (1 + (ofNat K f / ofNat K m) * (1 - v_C)) := by
    rw [hv_eq, div_div _ _ _ hden_ne hvC_ne, mul_comm _ v_C,
        ← div_div _ _ _ hvC_ne hden_ne, div_self hvC_ne]
  refine ⟨hv_eq, ?_, ?_⟩
  · rw [hw_eq]; exact div_pos zero_lt_one hden_pos
  · rw [hw_eq, div_le_iff hden_pos, one_mul']
    have hnn : (0 : K) ≤ (ofNat K f / ofNat K m) * (1 - v_C) :=
      mul_nonneg (div_nonneg (ofNat_nonneg f) hm_pos) (sub_nonneg.mpr hvC1)
    have := add_le_add_left (1 : K) hnn; rwa [add_zero] at this

/-! ### Operator-Space Exact Repair & Inverse Depolarization (`gaussian-aspect.tex` §3, Eq. (10)) -/

section OperatorRepair

variable {Op : Type} [OperatorSpace K Op]

open OperatorSpace

/-- **Eq. (10) Exact Repair Convex-Mixture Identity (`gaussian-aspect.tex` §3)**:
    For any `ε ≠ 0`, `v_m`, target POVM `M`, and constructed effects `Y`, defining
    `R_j := M_j(0) + ((1 - ε) / ε) • (M_j(v_m) - Y_j)` yields the exact identity
    `M_j((1 - ε) v_m) = (1 - ε) • Y_j + ε • R_j`. -/
theorem repair_convex_mixture_identity {n : Nat} (M Y : Fin n → Op) (v_m ε : K)
    (hε : ε ≠ 0) (j : Fin n) :
    let Rj : Op := opAdd (depolarize (0 : K) M j)
      (opSmul ((1 - ε) / ε) (opAdd (depolarize v_m M j) (opSmul (-1 : K) (Y j))))
    depolarize ((1 - ε) * v_m) M j =
      opAdd (opSmul (1 - ε) (Y j)) (opSmul ε Rj) := by
  intro Rj
  dsimp only [Rj]
  rw [opSmul_add, ← opSmul_smul, mul_div_cancel_left' hε, opSmul_add, ← opSmul_smul]
  have h1m : (1 - ε) * (-1 : K) = -(1 - ε) := by rw [mul_neg, mul_one]
  rw [h1m]
  have hcancelY : opAdd (opSmul (1 - ε) (Y j))
      (opAdd (opSmul ε (depolarize (0 : K) M j))
        (opAdd (opSmul (1 - ε) (depolarize v_m M j)) (opSmul (-(1 - ε)) (Y j)))) =
      opAdd (opSmul ε (depolarize (0 : K) M j)) (opSmul (1 - ε) (depolarize v_m M j)) := by
    have hrearr : opAdd (opSmul (1 - ε) (Y j))
        (opAdd (opSmul ε (depolarize (0 : K) M j))
          (opAdd (opSmul (1 - ε) (depolarize v_m M j)) (opSmul (-(1 - ε)) (Y j)))) =
        opAdd (opAdd (opSmul (1 - ε) (Y j)) (opSmul (-(1 - ε)) (Y j)))
          (opAdd (opSmul ε (depolarize (0 : K) M j)) (opSmul (1 - ε) (depolarize v_m M j))) := by
      rw [opAdd_comm (opSmul (1 - ε) (depolarize v_m M j)) (opSmul (-(1 - ε)) (Y j)),
          ← opAdd_assoc (opSmul ε (depolarize (0 : K) M j)),
          opAdd_comm (opSmul ε (depolarize (0 : K) M j)) (opSmul (-(1 - ε)) (Y j)),
          opAdd_assoc (opSmul (-(1 - ε)) (Y j)), ← opAdd_assoc (opSmul (1 - ε) (Y j))]
    rw [hrearr, ← opAdd_smul, add_neg_cancel', opZero_smul, opZero_add]
  rw [hcancelY]
  unfold depolarize
  rw [opSmul_add, opSmul_add, ← opSmul_smul, ← opSmul_smul, ← opSmul_smul, ← opSmul_smul,
      mul_zero, opZero_smul, opZero_add, sub_zero, one_mul']
  have hrearr2 :
      opAdd (opSmul (ε * (tr (M j) / ofNat K (dim (Op := Op)))) opId)
        (opAdd (opSmul ((1 - ε) * v_m) (M j))
          (opSmul ((1 - ε) * ((1 - v_m) * tr (M j) / ofNat K (dim (Op := Op)))) opId)) =
      opAdd (opSmul ((1 - ε) * v_m) (M j))
        (opSmul ((1 - ε) * ((1 - v_m) * tr (M j) / ofNat K (dim (Op := Op))) +
          ε * (tr (M j) / ofNat K (dim (Op := Op)))) opId) := by
    rw [opAdd_comm, opAdd_assoc, ← opAdd_smul]
  rw [hrearr2]
  congr 1
  congr 1
  have htr_id : (1 - ε) * ((1 - v_m) * tr (M j) / ofNat K (dim (Op := Op))) +
      ε * (tr (M j) / ofNat K (dim (Op := Op))) =
      (1 - (1 - ε) * v_m) * tr (M j) / ofNat K (dim (Op := Op)) := by
    rw [mul_div_assoc, mul_div_assoc, ← add_div]
    congr 1
    rw [← mul_assoc, ← right_distrib]
    congr 1
    rw [mul_sub, mul_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc 1 + -ε + -((1 + -ε) * v_m) + ε
        = (1 + -((1 + -ε) * v_m)) + (ε + -ε) := by ac_rfl
      _ = 1 + -((1 + -ε) * v_m) := by rw [add_neg_cancel', add_zero]
  exact htr_id.symm

/-- **Exact Inverse of Depolarization at Visibility `1/D` (`gaussian-aspect.tex` §3)**:
    For `D = dim ≥ 1` and any effect `R`, defining `R_inv := D • R + (-(D - 1)) • (tr(R)/D • I)`
    satisfies `tr(R_inv) = tr(R)` and `Φ_{1/D}(R_inv) = R`, and fixes `M_j(0) = tr(M_j)/D • I`. -/
theorem inverse_depolarize_inv_d {n : Nat} (R : Fin n → Op) (j : Fin n) :
    let D : K := ofNat K (dim (Op := Op))
    let Rinv : Fin n → Op := fun i =>
      opAdd (opSmul D (R i)) (opSmul (-(D - 1)) (opSmul (tr (R i) / D) opId))
    tr (Rinv j) = tr (R j) ∧ depolarize (1 / D) Rinv j = R j := by
  intro D Rinv
  have hD_pos : (0 : K) < D := ofNat_pos (dim_pos (Op := Op))
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have htr : tr (Rinv j) = tr (R j) := by
    dsimp only [Rinv]
    rw [tr_add, tr_smul, tr_smul, tr_smul, tr_id, div_mul_cancel hD_ne]
    rw [← right_distrib, sub_eq_add_neg, neg_add, neg_neg]
    calc (D + (-D + 1)) * tr (R j)
        = (1 + (D + -D)) * tr (R j) := by congr 1; ac_rfl
      _ = tr (R j) := by rw [add_neg_cancel', add_zero, one_mul']
  refine ⟨htr, ?_⟩
  unfold depolarize
  rw [htr]
  dsimp only [Rinv]
  rw [opSmul_add, ← opSmul_smul, ← opSmul_smul, ← opSmul_smul,
      div_mul_cancel hD_ne, opOne_smul, opAdd_assoc, ← opAdd_smul]
  have hcoeff : 1 / D * -(D - 1) * (tr (R j) / D) + (1 - 1 / D) * tr (R j) / D = 0 := by
    have h1 : (1 - 1 / D) = (D - 1) / D := by
      rw [sub_div, div_self hD_ne]
    have hneg_div : -((D - 1) / D) = (-(D - 1)) / D := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [h1, mul_neg, div_mul_eq_mul_div, one_mul', hneg_div, div_mul_div _ _ _ _ hD_ne hD_ne,
        div_mul_eq_mul_div, div_div _ _ _ hD_ne hD_ne, ← add_div]
    have hnum : -(D - 1) * tr (R j) + (D - 1) * tr (R j) = 0 := by
      rw [neg_mul, add_comm, add_neg_cancel']
    rw [hnum, zero_div]
  rw [hcoeff, opZero_smul, opAdd_zero]

end OperatorRepair

/-! ### Section 5: Endpoint Expansions, Asymptotic Constant & Finite-Dimension Bound (`gaussian-aspect.tex` §4, Eq. (2)) -/

/-- **Small-Aspect `π²` Cancellation (`gaussian-aspect.tex` §4, `γ ↓ 0`)**:
    With `J = 8 / (3π)` and `inv_a = (3π / 4)(1 - J²) γ`, the leading-order shift
    `2 J inv_a² / (3π)` simplifies identically to `(1 - J²)² γ²`, matching
    `V(γ) = J² - (1 - J²)² γ² + O(γ³)`. -/
theorem small_aspect_pi_cancellation {pi γ : K} (hpi : pi ≠ 0) :
    let J := ofNat K 8 / (ofNat K 3 * pi)
    let inv_a := (ofNat K 3 * pi / ofNat K 4) * (1 - J * J) * γ
    (ofNat K 2 * J * (inv_a * inv_a)) / (ofNat K 3 * pi) =
      (1 - J * J) * (1 - J * J) * (γ * γ) := by
  intro J inv_a
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h16_ne : ofNat K 16 ≠ 0 := ofNat_ne_zero (by omega)
  have h3pi_ne : ofNat K 3 * pi ≠ 0 := mul_ne_zero h3_ne hpi
  let s := 1 - J * J
  have hinv_sq : inv_a * inv_a =
      ((ofNat K 3 * pi) * (ofNat K 3 * pi) / ofNat K 16) * (s * s * (γ * γ)) := by
    dsimp only [inv_a, s]
    have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := by rw [← ofNat_mul]
    calc (ofNat K 3 * pi / ofNat K 4 * (1 - J * J) * γ) *
          (ofNat K 3 * pi / ofNat K 4 * (1 - J * J) * γ)
        = (ofNat K 3 * pi / ofNat K 4 * (ofNat K 3 * pi / ofNat K 4)) *
          ((1 - J * J) * (1 - J * J) * (γ * γ)) := by ac_rfl
      _ = (ofNat K 3 * pi * (ofNat K 3 * pi) / ofNat K 16) *
          ((1 - J * J) * (1 - J * J) * (γ * γ)) := by
            rw [div_mul_div _ _ _ _ h4_ne h4_ne, h16]
  rw [hinv_sq]
  have h2_8 : ofNat K 2 * ofNat K 8 = ofNat K 16 := by rw [← ofNat_mul]
  have hnum : ofNat K 2 * J *
      ((ofNat K 3 * pi * (ofNat K 3 * pi) / ofNat K 16) * (s * s * (γ * γ))) =
      (ofNat K 3 * pi) * (s * s * (γ * γ)) := by
    dsimp only [J]
    rw [mul_div_assoc, h2_8]
    have hprod : ofNat K 16 / (ofNat K 3 * pi) * (ofNat K 3 * pi * (ofNat K 3 * pi) / ofNat K 16) =
        ofNat K 3 * pi := by
      rw [div_mul_div _ _ _ _ h3pi_ne h16_ne]
      have hcomm : ofNat K 16 * (ofNat K 3 * pi * (ofNat K 3 * pi)) =
          (ofNat K 3 * pi) * (ofNat K 3 * pi * ofNat K 16) := by ac_rfl
      rw [hcomm, mul_div_cancel (mul_ne_zero h3pi_ne h16_ne)]
    rw [← mul_assoc, hprod]
  rw [hnum, mul_div_cancel_first h3pi_ne]

/-- **Exact Beta Integral (`gaussian-aspect.tex` §4)**:
    `∫_0^1 z^{1/2}(1 - z)² dz = 2/3 - 4/5 + 2/7 = 16/105`. -/
theorem beta_integral_half_two :
    ofNat K 2 / ofNat K 3 - ofNat K 4 / ofNat K 5 + ofNat K 2 / ofNat K 7 =
    ofNat K 16 / ofNat K 105 := by
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h7 : ofNat K 7 ≠ 0 := ofNat_ne_zero (by omega)
  have h105 : ofNat K 105 ≠ 0 := ofNat_ne_zero (by omega)
  have c1 : ofNat K 2 / ofNat K 3 = ofNat K 70 / ofNat K 105 := by
    rw [div_eq_div_iff h3 h105, ← ofNat_mul, ← ofNat_mul]
  have c2 : ofNat K 4 / ofNat K 5 = ofNat K 84 / ofNat K 105 := by
    rw [div_eq_div_iff h5 h105, ← ofNat_mul, ← ofNat_mul]
  have c3 : ofNat K 2 / ofNat K 7 = ofNat K 30 / ofNat K 105 := by
    rw [div_eq_div_iff h7 h105, ← ofNat_mul, ← ofNat_mul]
  rw [c1, c2, c3, ← sub_div, ← add_div]
  congr 1
  have h70 : ofNat K 70 + ofNat K 30 = ofNat K 100 := by rw [← ofNat_add]
  have h100 : ofNat K 100 = ofNat K 84 + ofNat K 16 := by rw [← ofNat_add]
  rw [sub_eq_add_neg, add_assoc, add_comm (-(ofNat K 84)), ← add_assoc, h70, h100,
      add_assoc, add_comm (ofNat K 16), ← add_assoc, add_neg_cancel', zero_add']

/-- **Eq. (2) Exact Large-Aspect Asymptotic Constant (`gaussian-aspect.tex` Theorem 1 & §4)**:
    Solving `(1024 / (105π)) u^{7/2} = 3 / (4γ)` gives `u^{7/2} = (315π / 4096) / γ`,
    matching `V(γ) = 1/4 + (315π / 4096)^{2/7} γ^{-2/7} + o(γ^{-2/7})`. -/
theorem large_aspect_asym_constant {pi γ u72 : K}
    (hpi : pi ≠ 0) (hγ : γ ≠ 0)
    (heq : (ofNat K 1024 / (ofNat K 105 * pi)) * u72 = ofNat K 3 / (ofNat K 4 * γ)) :
    u72 = (ofNat K 315 * pi / ofNat K 4096) / γ := by
  have h1024 : ofNat K 1024 ≠ 0 := ofNat_ne_zero (by omega)
  have h105 : ofNat K 105 ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h4096 : ofNat K 4096 ≠ 0 := ofNat_ne_zero (by omega)
  have h105pi : ofNat K 105 * pi ≠ 0 := mul_ne_zero h105 hpi
  have h4g : ofNat K 4 * γ ≠ 0 := mul_ne_zero h4 hγ
  have hmul := congrArg (fun x => (ofNat K 105 * pi / ofNat K 1024) * x) heq
  have hL : ofNat K 105 * pi / ofNat K 1024 * (ofNat K 1024 / (ofNat K 105 * pi) * u72) = u72 := by
    rw [← mul_assoc, div_mul_div _ _ _ _ h1024 h105pi, mul_comm (ofNat K 105 * pi) (ofNat K 1024),
        div_self (mul_ne_zero h1024 h105pi), one_mul']
  rw [hL] at hmul
  rw [hmul, div_mul_div _ _ _ _ h1024 h4g, div_div _ _ _ h4096 hγ]
  have hnum : ofNat K 105 * pi * ofNat K 3 = ofNat K 315 * pi := by
    have : ofNat K 105 * ofNat K 3 = ofNat K 315 := by rw [← ofNat_mul]
    rw [← this]; ac_rfl
  have hden : ofNat K 1024 * (ofNat K 4 * γ) = ofNat K 4096 * γ := by
    have : ofNat K 1024 * ofNat K 4 = ofNat K 4096 := by rw [← ofNat_mul]
    rw [← this]; ac_rfl
  rw [hnum, hden]

/-- **Exact Compact-Range Characterization (`gaussian-aspect.tex` §4, `c ∈ [1/7, 7]`)**:
    For `c`, `min(c, 1) ≤ (1 + c) / 8 ↔ c ≤ 1/7 ∨ 7 ≤ c`.
    This explains why the quantitative upper-edge argument restricts to the compact range `[1/7, 7]`. -/
theorem min_le_affine_iff_outside_one_seventh_seven {c : K} :
    clipOne c ≤ (1 + c) / ofNat K 8 ↔ c ≤ 1 / ofNat K 7 ∨ ofNat K 7 ≤ c := by
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  have h7_pos : (0 : K) < ofNat K 7 := ofNat_pos (by omega)
  have h8_eq : ofNat K 8 = ofNat K 7 + 1 := by rw [← ofNat_one, ← ofNat_add]
  unfold clipOne
  by_cases hc : c ≤ 1
  · rw [if_pos hc]
    constructor
    · intro hle
      left
      rw [le_div_iff h8_pos, h8_eq, left_distrib, mul_one] at hle
      have h7c : c * ofNat K 7 ≤ 1 := by
        have := add_le_add_right (-c) hle
        rw [add_assoc, add_neg_cancel', add_zero, add_assoc, add_neg_cancel', add_zero] at this
        exact this
      rwa [le_div_iff h7_pos]
    · intro hor
      cases hor with
      | inl hle =>
        rw [le_div_iff h7_pos] at hle
        rw [le_div_iff h8_pos, h8_eq, left_distrib, mul_one]
        exact add_le_add_right c hle
      | inr hge =>
        have h17 : ofNat K 7 ≤ (1 : K) := le_trans hge hc
        have hlt : (1 : K) < ofNat K 7 := by rw [← ofNat_one]; exact ofNat_lt_ofNat (by decide)
        exact absurd h17 (not_le_of_lt hlt)
  · rw [if_neg hc]
    have hgt1 : (1 : K) < c := lt_of_not_le hc
    constructor
    · intro hle
      right
      rw [le_div_iff h8_pos, one_mul', h8_eq] at hle
      have := add_le_add_right (-1 : K) hle
      rw [add_assoc, add_neg_cancel', add_zero, add_comm (1 : K) c, add_assoc, add_neg_cancel', add_zero] at this
      exact this
    · intro hor
      cases hor with
      | inl hle =>
        have h17 : (1 : K) < 1 / ofNat K 7 := lt_of_lt_of_le hgt1 hle
        rw [lt_div_iff h7_pos, one_mul'] at h17
        have h7ge1 : (1 : K) ≤ ofNat K 7 := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
        exact absurd h7ge1 (not_le_of_lt h17)
      | inr hge =>
        rw [le_div_iff h8_pos, one_mul', h8_eq, add_comm (1 : K) c]
        exact add_le_add_right (1 : K) hge

/-- **Finite-Dimension Balancing Identity (`gaussian-aspect.tex` §4, `m ≍ √(D log D)`)**:
    For `L, D, m` with `D ≠ 0`, `m ≠ 0`, and `m² = D * L`, `L / m + m / D = 2 (L / m)` and
    `(L / m + m / D)² = 4 L / D` (yielding `(log D / D)^{1/7}` after taking the `2/7` power). -/
theorem finite_dim_balance_identity {L D m : K}
    (hD : D ≠ 0) (hm : m ≠ 0) (hbal : m * m = D * L) :
    L / m + m / D = ofNat K 2 * (L / m) ∧
    (L / m + m / D) * (L / m + m / D) = ofNat K 4 * L / D := by
  have heq : m / D = L / m := by
    rw [div_eq_div_iff hD hm, hbal, mul_comm]
  have hsum : L / m + m / D = ofNat K 2 * (L / m) := by
    rw [heq, two_mul_eq]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have h4 : ofNat K 2 * ofNat K 2 = ofNat K 4 := by rw [← ofNat_mul]
  calc (ofNat K 2 * (L / m)) * (ofNat K 2 * (L / m))
      = (ofNat K 2 * ofNat K 2) * ((L / m) * (L / m)) := by ac_rfl
    _ = ofNat K 4 * (L * L / (m * m)) := by rw [h4, div_mul_div _ _ _ _ hm hm]
    _ = ofNat K 4 * (L * L / (D * L)) := by rw [hbal]
    _ = ofNat K 4 * L / D := by
        by_cases hL : L = 0
        · rw [hL, mul_zero, zero_div, mul_zero, zero_div]
        · rw [mul_div_assoc, mul_comm D L, ← div_div _ _ _ hL hD, ← mul_div_assoc, mul_div_cancel hL]

end GaussianAspectRepair

end FlaggedPOVM
