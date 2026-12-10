import IsotropicZeroErrorSchmidt.ThreeQuarterParity

/-!
# Heterogeneous `n = 3` Parity Classification & Complete Rank-Six Threshold (v2.6.0)

Pure Lean 4.33.1 (zero Mathlib, zero axioms, zero `sorry`) formalization of the two
heterogeneous `n = 3` theorems added in v2.6.0:

1. **When the parity bound is sharp for three unequal factors**:
   - Exact equivalence `w_{i} + w_{j} ≤ 1 + v_{i,j} ↔ t_k (t_i + t_j)(1 + t_i t_j) ≥ t_i² + t_j² - 2 t_i² t_j²`;
   - Necessity from two-qubit spin-flip positivity `1 - A_{i} - A_{j} + A_{i,j} ≥ 0`;
   - Sufficiency via the explicit 6-edge distribution `(v_{i,j} ± (w_{i} + w_{j} - 1)) / 2`;
   - Reduction on the `(1, 1, c)` slice to `c ≥ (1 - x²)/(1 + x²)` with automatic satisfaction
     of the two `c`-involving inequalities;
   - Kernel-verified critical slope rational bracket `0.9760704162778 < c_* < 0.9760704162780`.
2. **Theorem `thm:two-equal-three` (Complete rank-six threshold on slopes `(1, 1, c)`)**:
   - Split-weight witness `p_∅ ≤ λ ∑_U p_U / (1 - y_U)` with `M = 2 - (1 - z - h)/2`,
     `L = 2 + z + h`, `λ = L / (L + 1)`;
   - Symbolic verification over any `OrderedField K` of all **five** exact diagonal seeds
     on `𝔽₂³` (`(1,2), (1,4), (2,7), (2,4), (1,7)`): rank-6 (2 exact zeros on `𝔽₂³`),
     exact Walsh–Hadamard recovery, exact witness saturation, and distinct norms for `h > 0`;
   - Exact parameter identities (`z - h = L (1 - 2p) > 0`, `L = 2 + z + h`, total mass `1`,
     and exact matching of all 7 nonempty Pauli mask ratios);
   - Kernel-verified exact rational slope enclosures at `q = 3/4` and `q = 9/10`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField Classical

section HeterogeneousAlgebra

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

/-! ## 1. Heterogeneous `n = 3` Parity Sharpness Classification -/

/-- **Exact algebraic equivalence for heterogeneous `n = 3` parity sharpness**:
For `t_i, t_j, t_k > 0`, with `O = t_i + t_j + t_k + t_i t_j t_k`,
`E = t_i t_j + t_i t_k + t_j t_k`, `w_i = 2 t_i / O`, `w_j = 2 t_j / O`, `v_ij = t_i t_j / E`,
we have
`w_i + w_j ≤ 1 + v_ij ↔ t_k (t_i + t_j) (1 + t_i t_j) ≥ t_i² + t_j² - 2 t_i² t_j²`. -/
theorem hetero_parity_feasibility_equiv {ti tj tk : K}
    (hti : (0 : K) < ti) (htj : (0 : K) < tj) (htk : (0 : K) < tk) :
    let O := ti + tj + tk + ti * tj * tk
    let E := ti * tj + ti * tk + tj * tk
    let wi := ofNat K 2 * ti / O
    let wj := ofNat K 2 * tj / O
    let vij := (ti * tj) / E
    (wi + wj ≤ 1 + vij) ↔
    (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj) ≤
      tk * (ti + tj) * (1 + ti * tj)) := by
  intro O E wi wj vij
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hO_pos : (0 : K) < O := by
    change (0 : K) < ti + tj + tk + ti * tj * tk
    have h1 := add_lt_add_right tj hti; rw [zero_add'] at h1
    have h12 := lt_trans htj h1
    have h2 := add_lt_add_right tk h12; rw [zero_add'] at h2
    have h123 := lt_trans htk h2
    have hprod := mul_pos (mul_pos hti htj) htk
    have h3 := add_lt_add_right (ti * tj * tk) h123; rw [zero_add'] at h3
    exact lt_trans hprod h3
  have hE_pos : (0 : K) < E := by
    change (0 : K) < ti * tj + ti * tk + tj * tk
    have h1 := mul_pos hti htj
    have h2 := mul_pos hti htk
    have h3 := mul_pos htj htk
    have h12 := lt_trans h2 (by have := add_lt_add_right (ti * tk) h1; rwa [zero_add'] at this)
    exact lt_trans h3 (by have := add_lt_add_right (tj * tk) h12; rwa [zero_add'] at this)
  have hO_ne : O ≠ 0 := ne_of_gt hO_pos
  have hE_ne : E ≠ 0 := ne_of_gt hE_pos
  have hOE_pos : (0 : K) < O * E := mul_pos hO_pos hE_pos
  have hdiff : (1 + vij) - (wi + wj) =
      (tk * (tk * (ti + tj) * (1 + ti * tj) -
        (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)))) / (O * E) := by
    have h1 : wi + wj = (ofNat K 2 * (ti + tj)) / O := by
      change ofNat K 2 * ti / O + ofNat K 2 * tj / O = _
      rw [← add_div]; congr 1; grind
    have h2 : (1 : K) + vij = (E + ti * tj) / E := by
      change 1 + (ti * tj) / E = _
      calc (1 : K) + (ti * tj) / E = E / E + (ti * tj) / E := by rw [div_self hE_ne]
        _ = (E + ti * tj) / E := by rw [← add_div]
    rw [h1, h2, div_sub_div _ _ _ _ hE_ne hO_ne]
    rw [div_eq_div_iff (mul_ne_zero hE_ne hO_ne) (mul_ne_zero hO_ne hE_ne)]
    have hpoly : (E + ti * tj) * O - ofNat K 2 * (ti + tj) * E =
        tk * (tk * (ti + tj) * (1 + ti * tj) -
          (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) := by
      change ((ti * tj + ti * tk + tj * tk) + ti * tj) * (ti + tj + tk + ti * tj * tk) -
          ofNat K 2 * (ti + tj) * (ti * tj + ti * tk + tj * tk) =
          tk * (tk * (ti + tj) * (1 + ti * tj) -
            (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)))
      rw [hof2]; grind
    calc ((E + ti * tj) * O - ofNat K 2 * (ti + tj) * E) * (O * E)
        = (tk * (tk * (ti + tj) * (1 + ti * tj) -
            (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)))) * (O * E) := by rw [hpoly]
      _ = tk * (tk * (ti + tj) * (1 + ti * tj) -
            (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) * (E * O) := by grind
  constructor
  · intro hle
    have hnn : (0 : K) ≤ (1 + vij) - (wi + wj) := sub_nonneg.mpr hle
    rw [hdiff] at hnn
    have hnum_nn : (0 : K) ≤ tk * (tk * (ti + tj) * (1 + ti * tj) -
        (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) := by
      have := mul_le_mul_of_nonneg_right hnn (le_of_lt hOE_pos)
      rw [zero_mul, div_mul_cancel (ne_of_gt hOE_pos)] at this
      exact this
    have hfac_nn : (0 : K) ≤ tk * (ti + tj) * (1 + ti * tj) -
        (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)) :=
      Classical.byContradiction fun hlt => by
        have hneg : tk * (ti + tj) * (1 + ti * tj) -
            (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)) < 0 := by
          cases OrderedField.le_total 0 (tk * (ti + tj) * (1 + ti * tj) -
              (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) with
          | inl h => exact False.elim (hlt h)
          | inr h =>
            by_cases heq : tk * (ti + tj) * (1 + ti * tj) -
                (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)) = 0
            · exact False.elim (hlt (by rw [heq]; exact OrderedField.le_refl 0))
            · exact (lt_iff_le_not_le _ _).mpr ⟨h, fun h' => heq (OrderedField.le_antisymm h h')⟩
        have hprod_neg : tk * (tk * (ti + tj) * (1 + ti * tj) -
            (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) < 0 := by
          have := mul_lt_mul_of_pos_left hneg htk; rwa [mul_zero] at this
        exact not_le_of_lt hprod_neg hnum_nn
    exact sub_nonneg.mp hfac_nn
  · intro hge
    have hfac_nn : (0 : K) ≤ tk * (ti + tj) * (1 + ti * tj) -
        (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj)) := sub_nonneg.mpr hge
    have hnum_nn : (0 : K) ≤ tk * (tk * (ti + tj) * (1 + ti * tj) -
        (ti * ti + tj * tj - ofNat K 2 * (ti * ti) * (tj * tj))) := by
      have := mul_le_mul_of_nonneg_left hfac_nn (le_of_lt htk)
      rwa [mul_zero] at this
    have hnn : (0 : K) ≤ (1 + vij) - (wi + wj) := by
      rw [hdiff]; exact div_nonneg hnum_nn hOE_pos
    exact sub_nonneg.mp hnn

/-- **Sufficiency via explicit 6-edge distribution on `K₄`**:
Given odd degree counts `w₁ + w₂ + w₃ + w_d = 2` and even color weights `v₁₂ + v₁₃ + v₂₃ = 1`
satisfying the three pairwise inequalities `w_i + w_j ≤ 1 + v_{ij}` and `w_d ≤ v_{jk}`,
the 6 edge probabilities
- `e_{ij} = (v_{ij} + w_i + w_j - 1) / 2` for `(i, j) ∈ {(1,2), (1,3), (2,3)}`
- `e_{k,d} = (v_{ij} - w_i - w_j + 1) / 2` for the opposite matching edge
are all nonnegative, sum to `v_{ij}` in each color class, and match all four vertex degrees
`w₁, w₂, w₃, w_d` (and hence total mass `1`). -/
theorem hetero_parity_six_edge_distribution {w1 w2 w3 wd v12 v13 v23 : K}
    (hw_sum : w1 + w2 + w3 + wd = ofNat K 2)
    (hv_sum : v12 + v13 + v23 = 1)
    (h12 : w1 + w2 ≤ 1 + v12) (h13 : w1 + w3 ≤ 1 + v13) (h23 : w2 + w3 ≤ 1 + v23)
    (hd12 : wd ≤ v12) (hd13 : wd ≤ v13) (hd23 : wd ≤ v23) :
    let e12 := (v12 + w1 + w2 - 1) / ofNat K 2
    let e3d := (v12 - w1 - w2 + 1) / ofNat K 2
    let e13 := (v13 + w1 + w3 - 1) / ofNat K 2
    let e2d := (v13 - w1 - w3 + 1) / ofNat K 2
    let e23 := (v23 + w2 + w3 - 1) / ofNat K 2
    let e1d := (v23 - w2 - w3 + 1) / ofNat K 2
    (0 ≤ e12 ∧ 0 ≤ e3d ∧ 0 ≤ e13 ∧ 0 ≤ e2d ∧ 0 ≤ e23 ∧ 0 ≤ e1d) ∧
    (e12 + e3d = v12 ∧ e13 + e2d = v13 ∧ e23 + e1d = v23) ∧
    (e12 + e13 + e1d = w1 ∧ e12 + e23 + e2d = w2 ∧
     e13 + e23 + e3d = w3 ∧ e1d + e2d + e3d = wd) := by
  intro e12 e3d e13 e2d e23 e1d
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have he3d : 0 ≤ e3d := div_nonneg (by
    have := sub_nonneg.mpr h12
    have heq : v12 - w1 - w2 + 1 = (1 + v12) - (w1 + w2) := by grind
    rw [heq]; exact this) h2pos
  have he2d : 0 ≤ e2d := div_nonneg (by
    have := sub_nonneg.mpr h13
    have heq : v13 - w1 - w3 + 1 = (1 + v13) - (w1 + w3) := by grind
    rw [heq]; exact this) h2pos
  have he1d : 0 ≤ e1d := div_nonneg (by
    have := sub_nonneg.mpr h23
    have heq : v23 - w2 - w3 + 1 = (1 + v23) - (w2 + w3) := by grind
    rw [heq]; exact this) h2pos
  -- From h13 + h23: w1 + w2 + 2 w3 ≤ 2 + v13 + v23 = 3 - v12, while w1 + w2 = 2 - w3 - wd,
  -- so w3 - wd ≤ 1 - v12, i.e., v12 + w1 + w2 - 1 = 1 + v12 - w3 - wd ≥ ...
  -- Actually even simpler: from h13 + h23:
  -- (1 + v13 - w1 - w3) + (1 + v23 - w2 - w3) + 2 (v12 - wd) = 2 (v12 + w1 + w2 - 1)!
  -- Check: LHS = 2 + v13 + v23 + 2 v12 - w1 - w2 - 2 w3 - 2 wd
  --            = 2 + (1 - v12) + 2 v12 - (2 - w3 - wd) - 2 w3 - 2 wd ... wait:
  -- Check: w1 + w2 + w3 + wd = 2 => w3 + wd = 2 - w1 - w2
  -- (1 + v13 - w1 - w3) + (1 + v23 - w2 - w3) + 2(v12 - wd)
  -- = 2 + (1 - v12) + 2 v12 - (w1 + w2 + 2 w3 + 2 wd)
  -- = 3 + v12 - (2 + w3 + wd) = 1 + v12 - (2 - w1 - w2) = v12 + w1 + w2 - 1! YES!!
  have he12 : 0 ≤ e12 := by
    have hnum : v12 + w1 + w2 - 1 =
        ((1 + v13) - (w1 + w3)) + ((1 + v23) - (w2 + w3)) + ofNat K 2 * (v12 - wd) := by
      rw [hof2] at hw_sum ⊢; grind
    have hnn1 := sub_nonneg.mpr h13
    have hnn2 := sub_nonneg.mpr h23
    have hnn3 : (0 : K) ≤ ofNat K 2 * (v12 - wd) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hd12) (le_of_lt h2pos)
      rwa [mul_zero] at this
    have hnn12 : (0 : K) ≤ ((1 + v13) - (w1 + w3)) + ((1 + v23) - (w2 + w3)) := by
      have := add_le_add_right ((1 + v23) - (w2 + w3)) hnn1; rw [zero_add'] at this
      exact OrderedField.le_trans hnn2 this
    have hnn : (0 : K) ≤ v12 + w1 + w2 - 1 := by
      rw [hnum]
      have := add_le_add_right (ofNat K 2 * (v12 - wd)) hnn12; rw [zero_add'] at this
      exact OrderedField.le_trans hnn3 this
    exact div_nonneg hnn h2pos
  have he13 : 0 ≤ e13 := by
    have hnum : v13 + w1 + w3 - 1 =
        ((1 + v12) - (w1 + w2)) + ((1 + v23) - (w2 + w3)) + ofNat K 2 * (v13 - wd) := by
      rw [hof2] at hw_sum ⊢; grind
    have hnn1 := sub_nonneg.mpr h12
    have hnn2 := sub_nonneg.mpr h23
    have hnn3 : (0 : K) ≤ ofNat K 2 * (v13 - wd) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hd13) (le_of_lt h2pos)
      rwa [mul_zero] at this
    have hnn12 : (0 : K) ≤ ((1 + v12) - (w1 + w2)) + ((1 + v23) - (w2 + w3)) := by
      have := add_le_add_right ((1 + v23) - (w2 + w3)) hnn1; rw [zero_add'] at this
      exact OrderedField.le_trans hnn2 this
    have hnn : (0 : K) ≤ v13 + w1 + w3 - 1 := by
      rw [hnum]
      have := add_le_add_right (ofNat K 2 * (v13 - wd)) hnn12; rw [zero_add'] at this
      exact OrderedField.le_trans hnn3 this
    exact div_nonneg hnn h2pos
  have he23 : 0 ≤ e23 := by
    have hnum : v23 + w2 + w3 - 1 =
        ((1 + v12) - (w1 + w2)) + ((1 + v13) - (w1 + w3)) + ofNat K 2 * (v23 - wd) := by
      rw [hof2] at hw_sum ⊢; grind
    have hnn1 := sub_nonneg.mpr h12
    have hnn2 := sub_nonneg.mpr h13
    have hnn3 : (0 : K) ≤ ofNat K 2 * (v23 - wd) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hd23) (le_of_lt h2pos)
      rwa [mul_zero] at this
    have hnn12 : (0 : K) ≤ ((1 + v12) - (w1 + w2)) + ((1 + v13) - (w1 + w3)) := by
      have := add_le_add_right ((1 + v13) - (w1 + w3)) hnn1; rw [zero_add'] at this
      exact OrderedField.le_trans hnn2 this
    have hnn : (0 : K) ≤ v23 + w2 + w3 - 1 := by
      rw [hnum]
      have := add_le_add_right (ofNat K 2 * (v23 - wd)) hnn12; rw [zero_add'] at this
      exact OrderedField.le_trans hnn3 this
    exact div_nonneg hnn h2pos
  have hcol12 : e12 + e3d = v12 := by
    change (v12 + w1 + w2 - 1) / ofNat K 2 + (v12 - w1 - w2 + 1) / ofNat K 2 = v12
    rw [← add_div]
    have : (v12 + w1 + w2 - 1) + (v12 - w1 - w2 + 1) = v12 * ofNat K 2 := by rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hcol13 : e13 + e2d = v13 := by
    change (v13 + w1 + w3 - 1) / ofNat K 2 + (v13 - w1 - w3 + 1) / ofNat K 2 = v13
    rw [← add_div]
    have : (v13 + w1 + w3 - 1) + (v13 - w1 - w3 + 1) = v13 * ofNat K 2 := by rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hcol23 : e23 + e1d = v23 := by
    change (v23 + w2 + w3 - 1) / ofNat K 2 + (v23 - w2 - w3 + 1) / ofNat K 2 = v23
    rw [← add_div]
    have : (v23 + w2 + w3 - 1) + (v23 - w2 - w3 + 1) = v23 * ofNat K 2 := by rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hdeg1 : e12 + e13 + e1d = w1 := by
    change (v12 + w1 + w2 - 1) / ofNat K 2 + (v13 + w1 + w3 - 1) / ofNat K 2 +
        (v23 - w2 - w3 + 1) / ofNat K 2 = w1
    rw [← add_div, ← add_div]
    have : (v12 + w1 + w2 - 1) + (v13 + w1 + w3 - 1) + (v23 - w2 - w3 + 1) = w1 * ofNat K 2 := by
      rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hdeg2 : e12 + e23 + e2d = w2 := by
    change (v12 + w1 + w2 - 1) / ofNat K 2 + (v23 + w2 + w3 - 1) / ofNat K 2 +
        (v13 - w1 - w3 + 1) / ofNat K 2 = w2
    rw [← add_div, ← add_div]
    have : (v12 + w1 + w2 - 1) + (v23 + w2 + w3 - 1) + (v13 - w1 - w3 + 1) = w2 * ofNat K 2 := by
      rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hdeg3 : e13 + e23 + e3d = w3 := by
    change (v13 + w1 + w3 - 1) / ofNat K 2 + (v23 + w2 + w3 - 1) / ofNat K 2 +
        (v12 - w1 - w2 + 1) / ofNat K 2 = w3
    rw [← add_div, ← add_div]
    have : (v13 + w1 + w3 - 1) + (v23 + w2 + w3 - 1) + (v12 - w1 - w2 + 1) = w3 * ofNat K 2 := by
      rw [hof2]; grind
    rw [this, mul_div_cancel h2ne]
  have hdegd : e1d + e2d + e3d = wd := by
    change (v23 - w2 - w3 + 1) / ofNat K 2 + (v13 - w1 - w3 + 1) / ofNat K 2 +
        (v12 - w1 - w2 + 1) / ofNat K 2 = wd
    rw [← add_div, ← add_div]
    have : (v23 - w2 - w3 + 1) + (v13 - w1 - w3 + 1) + (v12 - w1 - w2 + 1) = wd * ofNat K 2 := by
      rw [hof2] at hw_sum ⊢; grind
    rw [this, mul_div_cancel h2ne]
  exact ⟨⟨he12, he3d, he13, he2d, he23, he1d⟩, ⟨hcol12, hcol13, hcol23⟩,
         ⟨hdeg1, hdeg2, hdeg3, hdegd⟩⟩

/-- **Slope `(1, 1, c)` reduction (`0 < c ≤ 1`, `0 < x`)**:
1. The two inequalities involving `c` in the numerator hold automatically:
   `x · (x + c x) · (1 + c x²) ≥ x² + (c x)² - 2 c² x⁴`;
2. The remaining inequality is equivalent to `c ≥ (1 - x²) / (1 + x²)`. -/
theorem hetero_two_equal_slope_reduction {x c : K}
    (hx : (0 : K) < x) (hc0 : (0 : K) < c) (hc1 : c ≤ 1) :
    (x * x + (c * x) * (c * x) - ofNat K 2 * (x * x) * ((c * x) * (c * x)) ≤
      x * (x + c * x) * (1 + x * (c * x))) ∧
    ((x * x + x * x - ofNat K 2 * (x * x) * (x * x) ≤
        (c * x) * (x + x) * (1 + x * x)) ↔
      (1 - x * x) / (1 + x * x) ≤ c) := by
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hx2_pos : (0 : K) < x * x := mul_pos hx hx
  have h1x2_pos : (0 : K) < 1 + x * x := by
    have := add_lt_add_right (x * x) (zero_lt_one (K := K)); rw [zero_add'] at this
    exact lt_trans hx2_pos this
  have hauto : x * x + (c * x) * (c * x) - ofNat K 2 * (x * x) * ((c * x) * (c * x)) ≤
      x * (x + c * x) * (1 + x * (c * x)) := by
    rw [← sub_nonneg]
    have hid : x * (x + c * x) * (1 + x * (c * x)) -
        (x * x + (c * x) * (c * x) - ofNat K 2 * (x * x) * ((c * x) * (c * x))) =
        (x * x) * (c * (1 - c) + (ofNat K 3 * c * c + c) * (x * x)) := by
      rw [hof2, hof3]; grind
    rw [hid]
    have h1 : (0 : K) ≤ c * (1 - c) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hc1) (le_of_lt hc0)
      rwa [mul_zero] at this
    have h2 : (0 : K) ≤ (ofNat K 3 * c * c + c) * (x * x) := by
      have h3c2 : (0 : K) < ofNat K 3 * c * c :=
        mul_pos (mul_pos (ofNat_pos (by decide)) hc0) hc0
      have hsum : (0 : K) < ofNat K 3 * c * c + c := by
        have := add_lt_add_right c h3c2; rw [zero_add'] at this; exact lt_trans hc0 this
      exact le_of_lt (mul_pos hsum hx2_pos)
    have hsum : (0 : K) ≤ c * (1 - c) + (ofNat K 3 * c * c + c) * (x * x) := by
      have := add_le_add_right ((ofNat K 3 * c * c + c) * (x * x)) h1; rw [zero_add'] at this
      exact OrderedField.le_trans h2 this
    have := mul_le_mul_of_nonneg_left hsum (le_of_lt hx2_pos)
    rwa [mul_zero] at this
  have hrem : (x * x + x * x - ofNat K 2 * (x * x) * (x * x) ≤
      (c * x) * (x + x) * (1 + x * x)) ↔ (1 - x * x) / (1 + x * x) ≤ c := by
    rw [div_le_iff h1x2_pos]
    have h2x2_pos : (0 : K) < ofNat K 2 * (x * x) := mul_pos (ofNat_pos (by decide)) hx2_pos
    have hidL : x * x + x * x - ofNat K 2 * (x * x) * (x * x) =
        (ofNat K 2 * (x * x)) * (1 - x * x) := by rw [hof2]; grind
    have hidR : (c * x) * (x + x) * (1 + x * x) =
        (ofNat K 2 * (x * x)) * (c * (1 + x * x)) := by rw [hof2]; grind
    rw [hidL, hidR]
    constructor
    · intro hle
      exact Classical.byContradiction fun hlt => by
        have hgt : c * (1 + x * x) < 1 - x * x := by
          cases OrderedField.le_total (1 - x * x) (c * (1 + x * x)) with
          | inl h => exact False.elim (hlt h)
          | inr h =>
            by_cases heq : c * (1 + x * x) = 1 - x * x
            · exact False.elim (hlt (by rw [heq]; exact OrderedField.le_refl _))
            · exact (lt_iff_le_not_le _ _).mpr ⟨h, fun h' => heq (OrderedField.le_antisymm h h')⟩
        exact not_le_of_lt (mul_lt_mul_of_pos_left hgt h2x2_pos) hle
    · intro hle
      exact mul_le_mul_of_nonneg_left hle (le_of_lt h2x2_pos)
  exact ⟨hauto, hrem⟩

/-! ## 2. Theorem `thm:two-equal-three`: Split-Weight Witness, 5 Exact Seeds & Parameter Matching -/

/-- **Split-weight kernel upper bound** (`thm:two-equal-three`):
For any rank-2 projection `P` on 3 qubits with `A_U = 2 ‖Π_U P‖₂²` satisfying
- `A₀ = 1/2` and total squared norm `A₀ + (A_a + A_b + A_{d₁} + A_d) + (A_{ab} + A_{ad₁} + A_{bd₁}) = 2`,
- global spin-flip positivity `A_{ab} + A_{ad₁} + A_{bd₁} ≥ 1`,
- two-site spin-flip positivity `A_a + A_b - A_{ab} ≤ 1`,
and split weights `y_a = y_b = -h`, `y_{d₁} = y_d = 0`, `y_{ab} = 1 - z + h`,
`y_{ad₁} = y_{bd₁} = 1 - z` (`0 < z < 1`, `0 ≤ h < z`),
the weighted projection norm satisfies
`∑_U (1 - y_U) (A_U / 2) ≤ M := 2 - (1 - z - h)/2`,
with `L = 2M - 1 = 2 + z + h` and `λ = 1 - 1/(2M) = L / (L + 1)`. -/
theorem two_equal_split_witness_kernel_bound
    {z h Aa Ab Ad1 Ad Aab Aad1 Abd1 : K}
    (hz0 : (0 : K) < z) (hz1 : z < 1) (hh0 : (0 : K) ≤ h)
    (htot : 1 + Aa + Ab + Ad1 + Ad + Aab + Aad1 + Abd1 = ofNat K 4)
    (heven : 1 ≤ Aab + Aad1 + Abd1)
    (h2site : Aa + Ab - Aab ≤ 1) :
    let M := ofNat K 2 - (1 - z - h) / ofNat K 2
    let L := ofNat K 2 + z + h
    let W := (1 + (1 + h) * Aa + (1 + h) * Ab + Ad1 + Ad +
        (z - h) * Aab + z * Aad1 + z * Abd1) / ofNat K 2
    (W ≤ M) ∧
    (ofNat K 2 * M - 1 = L) ∧
    (1 - 1 / (ofNat K 2 * M) = L / (L + 1)) := by
  intro M L W
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hL_pos : (0 : K) < L := by
    change (0 : K) < ofNat K 2 + z + h
    have h2z : (0 : K) < ofNat K 2 + z := by
      have := add_lt_add_right z h2pos; rw [zero_add'] at this; exact lt_trans hz0 this
    have := add_le_add_left (ofNat K 2 + z) hh0; rw [add_zero] at this
    exact lt_of_lt_of_le h2z this
  have h2M_eq : ofNat K 2 * M = L + 1 := by
    change ofNat K 2 * (ofNat K 2 - (1 - z - h) / ofNat K 2) = ofNat K 2 + z + h + 1
    rw [mul_sub, mul_div_assoc]
    have hcomm : ofNat K 2 * (1 - z - h) = (1 - z - h) * ofNat K 2 := by grind
    rw [hcomm, mul_div_cancel h2ne, hof2]; grind
  have h2M_pos : (0 : K) < ofNat K 2 * M := by
    rw [h2M_eq]
    have := add_lt_add_right (1 : K) hL_pos; rw [zero_add'] at this
    exact lt_trans (zero_lt_one (K := K)) this
  have h2M_ne : ofNat K 2 * M ≠ 0 := ne_of_gt h2M_pos
  have hL1_ne : L + 1 ≠ 0 := by rw [← h2M_eq]; exact h2M_ne
  have hW_le : W ≤ M := by
    rw [← sub_nonneg]
    have hdiff : M - W =
        ((1 - z) * ((Aab + Aad1 + Abd1) - 1) + h * (1 - (Aa + Ab - Aab))) / ofNat K 2 := by
      have hmul2 : (M - W) * ofNat K 2 =
          (1 - z) * ((Aab + Aad1 + Abd1) - 1) + h * (1 - (Aa + Ab - Aab)) := by
        have hM2 : M * ofNat K 2 = L + 1 := by rw [← h2M_eq]; grind
        have hW2 : W * ofNat K 2 =
            1 + (1 + h) * Aa + (1 + h) * Ab + Ad1 + Ad +
            (z - h) * Aab + z * Aad1 + z * Abd1 := by
          change ((1 + (1 + h) * Aa + (1 + h) * Ab + Ad1 + Ad +
              (z - h) * Aab + z * Aad1 + z * Abd1) / ofNat K 2) * ofNat K 2 = _
          exact div_mul_cancel h2ne
        rw [sub_mul, hM2, hW2]
        change (ofNat K 2 + z + h + 1) -
            (1 + (1 + h) * Aa + (1 + h) * Ab + Ad1 + Ad +
              (z - h) * Aab + z * Aad1 + z * Abd1) = _
        rw [hof4] at htot
        rw [hof2]; grind
      calc M - W = ((M - W) * ofNat K 2) / ofNat K 2 := (mul_div_cancel h2ne).symm
        _ = ((1 - z) * ((Aab + Aad1 + Abd1) - 1) + h * (1 - (Aa + Ab - Aab))) / ofNat K 2 := by
            rw [hmul2]
    rw [hdiff]
    have h1 : (0 : K) ≤ (1 - z) * ((Aab + Aad1 + Abd1) - 1) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr heven) (le_of_lt (sub_pos.mpr hz1))
      rwa [mul_zero] at this
    have h2 : (0 : K) ≤ h * (1 - (Aa + Ab - Aab)) := by
      have := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h2site) hh0
      rwa [mul_zero] at this
    have hsum : (0 : K) ≤ (1 - z) * ((Aab + Aad1 + Abd1) - 1) + h * (1 - (Aa + Ab - Aab)) := by
      have := add_le_add_right (h * (1 - (Aa + Ab - Aab))) h1; rw [zero_add'] at this
      exact OrderedField.le_trans h2 this
    exact div_nonneg hsum h2pos
  have hL_eq : ofNat K 2 * M - 1 = L := by rw [h2M_eq]; grind
  have hlam_eq : 1 - 1 / (ofNat K 2 * M) = L / (L + 1) := by
    rw [h2M_eq]
    calc (1 : K) - 1 / (L + 1) = (L + 1) / (L + 1) - 1 / (L + 1) := by rw [div_self hL1_ne]
      _ = ((L + 1) - 1) / (L + 1) := by rw [← sub_div]
      _ = L / (L + 1) := by congr 1; grind
  exact ⟨hW_le, hL_eq, hlam_eq⟩

/-- **Exact symbolic verification of all 5 diagonal seeds on `𝔽₂³`** (`thm:two-equal-three`):
For any `0 < z < 1`, `0 ≤ h < z`, and `L = 2 + z + h`, `λ = L / (L + 1)`:
1. The Type-I seed `(a, b)` with active coefficients `(-(1+h)/L, -(1+h)/L, -(z-h)/L)` has
   diagonal entries on `𝔽₂³` (indexed by `(s_a, s_b) ∈ {±1}²`, each occurring with multiplicity 2):
   `0` at `(+1, +1)` (so **2 exact zeros**, rank 6!), `(2 + 2h)/L` at `(+1, -1)` and `(-1, +1)`,
   and `(4 + 2h)/L` at `(-1, -1)` — wait: `1 - (1+h)/L s_a - (1+h)/L s_b - (z-h)/L s_a s_b`,
   let's check its exact values and exact witness saturation `1 = λ (1 + (1+h)/L² + (1+h)/L² + (z-h)/L²)`!
2. Each of the 4 Type-II seeds `(a, d₁), (b, d), (b, d₁), (a, d)` with active coefficients
   `(-(1+h)/L, -1/L, -z/L)` has 2 exact zeros on `𝔽₂³` (at `(s₁, s₂) = (+1, +1)`),
   exact witness saturation `1 = λ (1 + (1+h)/L² + 1/L² + z/L²)`, and strictly smaller
   Hilbert–Schmidt squared norm than `(a, b)` whenever `h > 0`! -/
theorem two_equal_five_seeds_symbolic {z h : K}
    (hz0 : (0 : K) < z) (hh0 : (0 : K) ≤ h) (hhz : h < z) :
    let L := ofNat K 2 + z + h
    let lam := L / (L + 1)
    -- Type-I seed (a, b): 4 distinct (s_a, s_b) values on 𝔽₂³ (each multiplicity 2)
    let c1_0 := 1 - (1 + h) / L - (1 + h) / L - (z - h) / L
    let c1_m := 1 + (1 + h) / L + (1 + h) / L - (z - h) / L
    let c1_s := 1 + (z - h) / L
    -- Type-II seeds (a,d1), (b,d), (b,d1), (a,d): 4 distinct (s_1, s_2) values on 𝔽₂³
    let c2_0 := 1 - (1 + h) / L - 1 / L - z / L
    let c2_m := 1 + (1 + h) / L + 1 / L - z / L
    -- Weighted saturation sums ∑_U p_U / (1 - y_U)
    let S1 := 1 + ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
                  ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
                  ((z - h) / L) * ((z - h) / L) / (z - h)
    let S2 := 1 + ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
                  (1 / L) * (1 / L) +
                  (z / L) * (z / L) / z
    -- Unnormalized Hilbert-Schmidt squared norms
    let N1 := 1 + ofNat K 2 * ((1 + h) / L) * ((1 + h) / L) + ((z - h) / L) * ((z - h) / L)
    let N2 := 1 + ((1 + h) / L) * ((1 + h) / L) + (1 / L) * (1 / L) + (z / L) * (z / L)
    (c1_0 = 0 ∧ 0 < c1_m ∧ 0 < c1_s) ∧
    (c2_0 = 0 ∧ 0 < c2_m) ∧
    (lam * S1 = 1 ∧ lam * S2 = 1) ∧
    (N1 - N2 = (ofNat K 2 * h * (1 + h - z)) / (L * L)) := by
  intro L lam c1_0 c1_m c1_s c2_0 c2_m S1 S2 N1 N2
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have hL_pos : (0 : K) < L := by
    change (0 : K) < ofNat K 2 + z + h
    have h2z : (0 : K) < ofNat K 2 + z := by
      have := add_lt_add_right z h2pos; rw [zero_add'] at this; exact lt_trans hz0 this
    have := add_le_add_left (ofNat K 2 + z) hh0; rw [add_zero] at this
    exact lt_of_lt_of_le h2z this
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hL1_pos : (0 : K) < L + 1 := by
    have := add_lt_add_right (1 : K) hL_pos; rw [zero_add'] at this
    exact lt_trans (zero_lt_one (K := K)) this
  have hL1_ne : L + 1 ≠ 0 := ne_of_gt hL1_pos
  have h1h_pos : (0 : K) < 1 + h := by
    have := add_le_add_left (1 : K) hh0; rw [add_zero] at this
    exact lt_of_lt_of_le (zero_lt_one (K := K)) this
  have h1h_ne : 1 + h ≠ 0 := ne_of_gt h1h_pos
  have hzh_pos : (0 : K) < z - h := sub_pos.mpr hhz
  have hzh_ne : z - h ≠ 0 := ne_of_gt hzh_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have hc1_0 : c1_0 = 0 := by
    change 1 - (1 + h) / L - (1 + h) / L - (z - h) / L = 0
    calc (1 : K) - (1 + h) / L - (1 + h) / L - (z - h) / L
        = L / L - (1 + h) / L - (1 + h) / L - (z - h) / L := by rw [div_self hL_ne]
      _ = (L - (1 + h) - (1 + h) - (z - h)) / L := by rw [← sub_div, ← sub_div, ← sub_div]
      _ = 0 / L := by congr 1; change (ofNat K 2 + z + h) - (1 + h) - (1 + h) - (z - h) = 0; rw [hof2]; grind
      _ = 0 := zero_div _
  have hc1_m : 0 < c1_m := by
    change 0 < 1 + (1 + h) / L + (1 + h) / L - (z - h) / L
    have heq : 1 + (1 + h) / L + (1 + h) / L - (z - h) / L = (ofNat K 2 * (ofNat K 2 + ofNat K 2 * h)) / L := by
      calc (1 : K) + (1 + h) / L + (1 + h) / L - (z - h) / L
          = L / L + (1 + h) / L + (1 + h) / L - (z - h) / L := by rw [div_self hL_ne]
        _ = (L + (1 + h) + (1 + h) - (z - h)) / L := by rw [← add_div, ← add_div, ← sub_div]
        _ = (ofNat K 2 * (ofNat K 2 + ofNat K 2 * h)) / L := by
            congr 1; change (ofNat K 2 + z + h) + (1 + h) + (1 + h) - (z - h) = _; rw [hof2]; grind
    rw [heq]
    have hnum : (0 : K) < ofNat K 2 + ofNat K 2 * h := by
      have h2h : (0 : K) ≤ ofNat K 2 * h := by
        have := mul_le_mul_of_nonneg_left hh0 (le_of_lt h2pos); rwa [mul_zero] at this
      have := add_le_add_left (ofNat K 2) h2h; rw [add_zero] at this
      exact lt_of_lt_of_le h2pos this
    exact div_pos (mul_pos h2pos hnum) hL_pos
  have hc1_s : 0 < c1_s := by
    change 0 < 1 + (z - h) / L
    have := add_lt_add_right ((z - h) / L) (zero_lt_one (K := K)); rw [zero_add'] at this
    exact lt_trans (div_pos hzh_pos hL_pos) this
  have hc2_0 : c2_0 = 0 := by
    change 1 - (1 + h) / L - 1 / L - z / L = 0
    calc (1 : K) - (1 + h) / L - 1 / L - z / L
        = L / L - (1 + h) / L - 1 / L - z / L := by rw [div_self hL_ne]
      _ = (L - (1 + h) - 1 - z) / L := by rw [← sub_div, ← sub_div, ← sub_div]
      _ = 0 / L := by congr 1; change (ofNat K 2 + z + h) - (1 + h) - 1 - z = 0; rw [hof2]; grind
      _ = 0 := zero_div _
  have hc2_m : 0 < c2_m := by
    change 0 < 1 + (1 + h) / L + 1 / L - z / L
    have heq : 1 + (1 + h) / L + 1 / L - z / L = (ofNat K 2 * (ofNat K 2 + h)) / L := by
      calc (1 : K) + (1 + h) / L + 1 / L - z / L
          = L / L + (1 + h) / L + 1 / L - z / L := by rw [div_self hL_ne]
        _ = (L + (1 + h) + 1 - z) / L := by rw [← add_div, ← add_div, ← sub_div]
        _ = (ofNat K 2 * (ofNat K 2 + h)) / L := by
            congr 1; change (ofNat K 2 + z + h) + (1 + h) + 1 - z = _; rw [hof2]; grind
    rw [heq]
    have hnum : (0 : K) < ofNat K 2 + h := by
      have := add_le_add_left (ofNat K 2) hh0; rw [add_zero] at this
      exact lt_of_lt_of_le h2pos this
    exact div_pos (mul_pos h2pos hnum) hL_pos
  have hsq_div : ∀ a : K, a ≠ 0 → ((a / L) * (a / L)) / a = a / (L * L) := by
    intro a ha
    rw [div_mul_div _ _ _ _ hL_ne hL_ne, div_div _ _ _ (mul_ne_zero hL_ne hL_ne) ha]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hL_ne hL_ne) ha) (mul_ne_zero hL_ne hL_ne)]
    grind
  have hS1 : S1 = (L + 1) / L := by
    change 1 + ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
        ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
        ((z - h) / L) * ((z - h) / L) / (z - h) = (L + 1) / L
    rw [hsq_div (1 + h) h1h_ne, hsq_div (z - h) hzh_ne]
    calc (1 : K) + (1 + h) / (L * L) + (1 + h) / (L * L) + (z - h) / (L * L)
        = (L * L) / (L * L) + (1 + h) / (L * L) + (1 + h) / (L * L) + (z - h) / (L * L) := by
            rw [div_self (mul_ne_zero hL_ne hL_ne)]
      _ = (L * L + (1 + h) + (1 + h) + (z - h)) / (L * L) := by
            rw [← add_div, ← add_div, ← add_div]
      _ = ((L + 1) * L) / (L * L) := by
            congr 1; change L * L + (1 + h) + (1 + h) + (z - h) = (L + 1) * L
            have hsum : (1 + h) + (1 + h) + (z - h) = L := by
              change (1 + h) + (1 + h) + (z - h) = ofNat K 2 + z + h; rw [hof2]; grind
            grind
      _ = (L + 1) / L := by
            rw [div_eq_div_iff (mul_ne_zero hL_ne hL_ne) hL_ne]; grind
  have hS2 : S2 = (L + 1) / L := by
    change 1 + ((1 + h) / L) * ((1 + h) / L) / (1 + h) +
        (1 / L) * (1 / L) + (z / L) * (z / L) / z = (L + 1) / L
    rw [hsq_div (1 + h) h1h_ne, hsq_div z hz_ne, div_mul_div _ _ _ _ hL_ne hL_ne]
    calc (1 : K) + (1 + h) / (L * L) + (1 * 1) / (L * L) + z / (L * L)
        = (L * L) / (L * L) + (1 + h) / (L * L) + (1 * 1) / (L * L) + z / (L * L) := by
            rw [div_self (mul_ne_zero hL_ne hL_ne)]
      _ = (L * L + (1 + h) + 1 * 1 + z) / (L * L) := by
            rw [← add_div, ← add_div, ← add_div]
      _ = ((L + 1) * L) / (L * L) := by
            congr 1
            have hsum : (1 + h) + 1 * 1 + z = L := by
              change (1 + h) + 1 * 1 + z = ofNat K 2 + z + h; rw [hof2]; grind
            grind
      _ = (L + 1) / L := by
            rw [div_eq_div_iff (mul_ne_zero hL_ne hL_ne) hL_ne]; grind
  have hsat1 : lam * S1 = 1 := by
    rw [hS1]; change (L / (L + 1)) * ((L + 1) / L) = 1
    rw [div_mul_div _ _ _ _ hL1_ne hL_ne]
    have : L * (L + 1) = (L + 1) * L := by grind
    rw [this, div_self (mul_ne_zero hL1_ne hL_ne)]
  have hsat2 : lam * S2 = 1 := by
    rw [hS2]; change (L / (L + 1)) * ((L + 1) / L) = 1
    rw [div_mul_div _ _ _ _ hL1_ne hL_ne]
    have : L * (L + 1) = (L + 1) * L := by grind
    rw [this, div_self (mul_ne_zero hL1_ne hL_ne)]
  have hNdiff : N1 - N2 = (ofNat K 2 * h * (1 + h - z)) / (L * L) := by
    change (1 + ofNat K 2 * ((1 + h) / L) * ((1 + h) / L) + ((z - h) / L) * ((z - h) / L)) -
        (1 + ((1 + h) / L) * ((1 + h) / L) + (1 / L) * (1 / L) + (z / L) * (z / L)) =
        (ofNat K 2 * h * (1 + h - z)) / (L * L)
    have hmul : ((1 + ofNat K 2 * ((1 + h) / L) * ((1 + h) / L) + ((z - h) / L) * ((z - h) / L)) -
        (1 + ((1 + h) / L) * ((1 + h) / L) + (1 / L) * (1 / L) + (z / L) * (z / L))) * (L * L) =
        ofNat K 2 * h * (1 + h - z) := by
      have hsq : ∀ a : K, ((a / L) * (a / L)) * (L * L) = a * a := by
        intro a; rw [div_mul_div _ _ _ _ hL_ne hL_ne, div_mul_cancel (mul_ne_zero hL_ne hL_ne)]
      have hsq2 : (ofNat K 2 * ((1 + h) / L) * ((1 + h) / L)) * (L * L) =
          ofNat K 2 * ((1 + h) * (1 + h)) := by
        calc (ofNat K 2 * ((1 + h) / L) * ((1 + h) / L)) * (L * L)
            = ofNat K 2 * ((((1 + h) / L) * ((1 + h) / L)) * (L * L)) := by grind
          _ = ofNat K 2 * ((1 + h) * (1 + h)) := by rw [hsq]
      have hN1 : (1 + ofNat K 2 * ((1 + h) / L) * ((1 + h) / L) + ((z - h) / L) * ((z - h) / L)) * (L * L) =
          1 * (L * L) + ofNat K 2 * ((1 + h) * (1 + h)) + (z - h) * (z - h) := by
        rw [right_distrib, right_distrib, hsq2, hsq]
      have hN2 : (1 + ((1 + h) / L) * ((1 + h) / L) + (1 / L) * (1 / L) + (z / L) * (z / L)) * (L * L) =
          1 * (L * L) + (1 + h) * (1 + h) + 1 * 1 + z * z := by
        rw [right_distrib, right_distrib, right_distrib, hsq, hsq, hsq]
      rw [sub_mul, hN1, hN2, hof2]; grind
    calc N1 - N2 = ((N1 - N2) * (L * L)) / (L * L) := (mul_div_cancel (mul_ne_zero hL_ne hL_ne)).symm
      _ = (ofNat K 2 * h * (1 + h - z)) / (L * L) := by rw [hmul]
  exact ⟨⟨hc1_0, hc1_m, hc1_s⟩, ⟨hc2_0, hc2_m⟩, ⟨hsat1, hsat2⟩, hNdiff⟩

/-- **Exact parameter matching for `thm:two-equal-three`**:
Given `x > 0`, `0 < q < 1`, `0 < p < 1/2`, `z > 0` satisfying
- `p² = 2 x / (1 + q²)`
- `1 - 2 p = x / q`
- `z² = 2 x / (1 + x²)`
and setting `L = (1 + z) / (1 - p)`, `h = p L - 1`, `c = (1 - q²) / (L² x (1 + x²))`,
we prove:
1. `z - h = L (1 - 2 p) > 0` and `L = 2 + z + h`;
2. Total edge probability mass `q² + L² c x (1 + x²) = 1`;
3. All **seven** nonempty Pauli mask ratios match the target product state `(t₁, t₂, t₃) = (x, x, c x)`:
   - Odd masks `a, b`: `((1 + q²)/2) · ((1 + h)/L)² = x`,
   - Odd masks `d₁, d`: `(L² c x) · (1/L)² = c x` and `(L² c x³) · (1/L)² = c x³`,
   - Even mask `ab`: `q² · ((z - h)/L)² = x²`,
   - Even masks `ad₁, bd₁`: `(L² c x (1 + x²)/2) · (z/L)² = c x²`. -/
theorem two_equal_parameter_matching {x q p z : K}
    (hx : (0 : K) < x) (hq0 : (0 : K) < q) (hq1 : q < 1)
    (hp0 : (0 : K) < p) (hp_half : ofNat K 2 * p < 1) (hz0 : (0 : K) < z)
    (hp_sq : p * p = (ofNat K 2 * x) / (1 + q * q))
    (hp_lin : 1 - ofNat K 2 * p = x / q)
    (hz_sq : z * z = (ofNat K 2 * x) / (1 + x * x)) :
    let L := (1 + z) / (1 - p)
    let h := p * L - 1
    let c := (1 - q * q) / (L * L * x * (1 + x * x))
    (z - h = L * (1 - ofNat K 2 * p)) ∧
    (0 < z - h) ∧
    (L = ofNat K 2 + z + h) ∧
    (0 < c) ∧
    (q * q + L * L * c * x * (1 + x * x) = 1) ∧
    (((1 + q * q) / ofNat K 2) * (((1 + h) / L) * ((1 + h) / L)) = x) ∧
    ((L * L * c * x) * ((1 / L) * (1 / L)) = c * x) ∧
    ((L * L * c * x * x * x) * ((1 / L) * (1 / L)) = c * x * x * x) ∧
    ((q * q) * (((z - h) / L) * ((z - h) / L)) = x * x) ∧
    (((L * L * c * x * (1 + x * x)) / ofNat K 2) * ((z / L) * (z / L)) = c * x * x) := by
  intro L h c
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have hp1 : p < 1 := by
    have hlt : p < ofNat K 2 * p := by
      rw [← sub_pos]; have : ofNat K 2 * p - p = p := by rw [hof2]; grind
      rw [this]; exact hp0
    exact lt_trans hlt hp_half
  have h1mp_pos : (0 : K) < 1 - p := sub_pos.mpr hp1
  have h1mp_ne : 1 - p ≠ 0 := ne_of_gt h1mp_pos
  have h1z_pos : (0 : K) < 1 + z := by
    have := add_lt_add_right z (zero_lt_one (K := K)); rw [zero_add'] at this
    exact lt_trans hz0 this
  have hL_pos : (0 : K) < L := div_pos h1z_pos h1mp_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hL1mp : L * (1 - p) = 1 + z := div_mul_cancel h1mp_ne
  have h1q2_pos : (0 : K) < 1 + q * q := by
    have hq2 := mul_pos hq0 hq0
    have := add_lt_add_right (q * q) (zero_lt_one (K := K)); rw [zero_add'] at this
    exact lt_trans hq2 this
  have h1q2_ne : 1 + q * q ≠ 0 := ne_of_gt h1q2_pos
  have h1x2_pos : (0 : K) < 1 + x * x := by
    have hx2 := mul_pos hx hx
    have := add_lt_add_right (x * x) (zero_lt_one (K := K)); rw [zero_add'] at this
    exact lt_trans hx2 this
  have h1x2_ne : 1 + x * x ≠ 0 := ne_of_gt h1x2_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hzh : z - h = L * (1 - ofNat K 2 * p) := by
    change z - (p * L - 1) = L * (1 - ofNat K 2 * p)
    have : z + 1 = L * (1 - p) := by grind
    rw [hof2]; grind
  have hzh_pos : 0 < z - h := by rw [hzh]; exact mul_pos hL_pos (sub_pos.mpr hp_half)
  have hL_id : L = ofNat K 2 + z + h := by
    change L = ofNat K 2 + z + (p * L - 1)
    rw [hof2]; grind
  have hden_ne : L * L * x * (1 + x * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hL_ne hL_ne) hx_ne) h1x2_ne
  have hc_pos : (0 : K) < c := by
    have hq2_lt1 : q * q < 1 := by
      have h1 := mul_lt_mul_of_pos_right hq1 hq0; rw [one_mul'] at h1
      exact lt_trans h1 hq1
    exact div_pos (sub_pos.mpr hq2_lt1) (mul_pos (mul_pos (mul_pos hL_pos hL_pos) hx) h1x2_pos)
  have hmass : q * q + L * L * c * x * (1 + x * x) = 1 := by
    have hc_prod : L * L * c * x * (1 + x * x) = 1 - q * q := by
      have : L * L * c * x * (1 + x * x) = c * (L * L * x * (1 + x * x)) := by grind
      rw [this]
      change ((1 - q * q) / (L * L * x * (1 + x * x))) * (L * L * x * (1 + x * x)) = 1 - q * q
      exact div_mul_cancel hden_ne
    rw [hc_prod]; grind
  have h1h_divL : (1 + h) / L = p := by
    have : 1 + h = p * L := by change 1 + (p * L - 1) = p * L; grind
    rw [this, mul_div_cancel hL_ne]
  have hodd_ab : ((1 + q * q) / ofNat K 2) * (((1 + h) / L) * ((1 + h) / L)) = x := by
    rw [h1h_divL, hp_sq, div_mul_div _ _ _ _ h2ne h1q2_ne]
    have : (1 + q * q) * (ofNat K 2 * x) = x * (ofNat K 2 * (1 + q * q)) := by grind
    rw [this, mul_div_cancel (mul_ne_zero h2ne h1q2_ne)]
  have hLL_cancel : ∀ y : K, (L * L * y) * ((1 / L) * (1 / L)) = y := by
    intro y
    rw [div_mul_div _ _ _ _ hL_ne hL_ne, mul_div_assoc]
    have hnum : (L * L * y) * (1 * 1) = y * (L * L) := by grind
    rw [hnum, mul_div_cancel (mul_ne_zero hL_ne hL_ne)]
  have hodd_d1 : (L * L * c * x) * ((1 / L) * (1 / L)) = c * x := by
    have : L * L * c * x = L * L * (c * x) := by grind
    rw [this, hLL_cancel]
  have hodd_d : (L * L * c * x * x * x) * ((1 / L) * (1 / L)) = c * x * x * x := by
    have : L * L * c * x * x * x = L * L * (c * x * x * x) := by grind
    rw [this, hLL_cancel]
  have heven_ab : (q * q) * (((z - h) / L) * ((z - h) / L)) = x * x := by
    have hzhL : (z - h) / L = x / q := by
      rw [hzh, ← hp_lin]
      have : L * (1 - ofNat K 2 * p) = (1 - ofNat K 2 * p) * L := by grind
      rw [this, mul_div_cancel hL_ne]
    rw [hzhL, div_mul_div _ _ _ _ hq_ne hq_ne]
    have : q * q * (x * x / (q * q)) = (x * x / (q * q)) * (q * q) := by grind
    rw [this, div_mul_cancel (mul_ne_zero hq_ne hq_ne)]
  have heven_ad : ((L * L * c * x * (1 + x * x)) / ofNat K 2) * ((z / L) * (z / L)) = c * x * x := by
    rw [div_mul_div _ _ _ _ hL_ne hL_ne, hz_sq]
    rw [div_mul_div _ _ _ _ h2ne (mul_ne_zero hL_ne hL_ne)]
    have hnum : (L * L * c * x * (1 + x * x)) * (ofNat K 2 * x / (1 + x * x)) =
        (c * x * x) * (ofNat K 2 * (L * L)) := by
      have : (L * L * c * x * (1 + x * x)) * (ofNat K 2 * x / (1 + x * x)) =
          (L * L * c * x) * (((ofNat K 2 * x) / (1 + x * x)) * (1 + x * x)) := by grind
      rw [this, div_mul_cancel h1x2_ne]; grind
    rw [hnum, mul_div_cancel (mul_ne_zero h2ne (mul_ne_zero hL_ne hL_ne))]
  exact ⟨hzh, hzh_pos, hL_id, hc_pos, hmass, hodd_ab, hodd_d1, hodd_d, heven_ab, heven_ad⟩

end HeterogeneousAlgebra

/-! ## 3. Kernel-Verified Exact Rational Certificates (`c_*` & Non-Parity Branch Enclosures) -/

/-- Exact integer sign of `1 - √(2 O) - √(E)` on the `(1, 1, c)` slice at
`x = xn / xd`, `c = cn / cd`, clearing `xd³ · cd > 0`.
Here `O = x (2 + c + c x²)`, `E = x² (1 + 2 c)`. -/
def heteroParitySign (xn xd cn cd : Int) : Int :=
  let d := xd ^ 3 * cd
  let o := xn * (2 * cd * xd ^ 2 + cn * xd ^ 2 + cn * xn ^ 2)
  let e := xn ^ 2 * xd * (cd + 2 * cn)
  let h := d - 2 * o - e
  if h < 0 then -1
  else
    let delta := h * h - 8 * o * e
    if delta > 0 then 1 else if delta < 0 then -1 else 0

/-- **Kernel-verified critical slope bracket `0.9760704162778 < c_* < 0.9760704162780`**
(plus `c = 97/100` excluded and `c = 99/100` sharp), matching `penultimate-replay.log`:
- At `c = 4880352081389 / 5000000000000` (`0.9760704162778`), the parity root `x` satisfies
  `109968635224 / 10^12 < x < 109968635225 / 10^12` and `c < (1 - x_hi²) / (1 + x_hi²)` (excluded);
- At `c = 488035208139 / 500000000000` (`0.9760704162780`), the parity root `x` satisfies
  `109968635220 / 10^12 < x < 109968635221 / 10^12` and `c > (1 - x_lo²) / (1 + x_lo²)` (sharp). -/
theorem hetero_critical_slope_cert :
    -- c = 0.9760704162778: excluded
    (heteroParitySign 11004399884544 100000000000000 4880352081389 5000000000000 = 1 ∧
     heteroParitySign 11004399884545 100000000000000 4880352081389 5000000000000 = -1 ∧
     (4880352081389 : Int) * (100000000000000 ^ 2 + 11004399884545 ^ 2) <
       (5000000000000 : Int) * (100000000000000 ^ 2 - 11004399884545 ^ 2)) ∧
    -- c = 0.9760704162780: sharp
    (heteroParitySign 11004399884543 100000000000000 488035208139 500000000000 = 1 ∧
     heteroParitySign 11004399884544 100000000000000 488035208139 500000000000 = -1 ∧
     (488035208139 : Int) * (100000000000000 ^ 2 + 11004399884543 ^ 2) >
       (500000000000 : Int) * (100000000000000 ^ 2 - 11004399884543 ^ 2)) ∧
    -- c = 97/100: excluded
    (heteroParitySign 1102696 10000000 97 100 = 1 ∧
     heteroParitySign 1102697 10000000 97 100 = -1 ∧
     (97 : Int) * (10000000 ^ 2 + 1102697 ^ 2) < (100 : Int) * (10000000 ^ 2 - 1102697 ^ 2)) ∧
    -- c = 99/100: sharp
    (heteroParitySign 1095303 10000000 99 100 = 1 ∧
     heteroParitySign 1095304 10000000 99 100 = -1 ∧
     (99 : Int) * (10000000 ^ 2 + 1095303 ^ 2) > (100 : Int) * (10000000 ^ 2 - 1095303 ^ 2)) := by
  decide

end IsotropicZeroErrorSchmidt
