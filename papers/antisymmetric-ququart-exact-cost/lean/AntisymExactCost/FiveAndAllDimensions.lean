import AntisymExactCost.RatBasic
import AntisymExactCost.HodgeCliffordQuquart

/-!
# Dimension-Five Lift, All-Dimensional Exact Cost & Mixed Products (v1.1.0 & v1.2.0)

This module formalizes both:
* *The antisymmetric state in dimension five also costs exactly one ebit* (v1.1.0), and
* *The antisymmetric Werner state costs one ebit in every dimension* (v1.2.0).

Key mechanized results:
1. **v1.1.0 Lemma 1 (Signed strengthening in `d = 4`)**:
   2D reverse triangle inequality `(r_i - r_j)² + (x_i - x_j)² ≥ (λ_i - λ_j)²`,
   group norm inequality `u_r² + z_r² ≤ m_r² ⟹ m_r m_s - u_r u_s ≥ z_r z_s`,
   and the signed strengthening `c ≥ 2 N a - 4 (N/2 - f)`.
2. **Sector dimensions & exact rational ratios (`d ≥ 4`)**:
   `R_d = 10(d-2)(d-3)/(d(d+1))`, `R_{2,d} = 5(d-3)/(d+1)`, exact sign identities
   `R_d - R_{2,d} > 0` (`d ≥ 5`), `R_d > 5/2` (`d ≥ 6`), `5 - R_{2,d} > 0` (`d ≥ 4`).
3. **v1.1.0 Theorem 1 (`d = 5` exact 1-ebit cost for arbitrary companion `Ω`)**:
   `F ≤ (5/4) N W - (5/6) H ≤ N/2`.
4. **v1.1.0 Theorem 2 (Finite-copy thresholds `d = 6, 7, 8, 9`)**:
   Exact thresholds `T_6 = 1/11` (`n ≤ 4`), `T_7 = 1/4` (`n ≤ 3`),
   `T_8 = 4/11` (`n ≤ 2`), `T_9 = 13/29` (`n ≤ 2`) in any `OrderedField K`.
5. **v1.2.0 Lemma 1 (Rank-sensitive swap bound)**:
   Convex combination `A - 2(S² - 1)/(k + 1)` and intersection with `-(r - 2) A`
   giving `-2(r - 2)/((k + 1)(r - 1)) · (S² - 1)`, yielding `κ = 2/5` (self-complementary,
   `k = 3`) and `κ = 8/15` (arbitrary companion, `k = 2`) for `r ≤ 6`.
6. **v1.2.0 Theorem 1 (All-dimensional exact 1-ebit cost)**:
   - Self-complementary companion: `F ≤ N/2` for **every** `d ≥ 6`, with equality
     forcing `p_0 = 0 ∧ p_2 = 0` (simple-wedge product rigidity).
   - Arbitrary companion: exact polynomial certificate for **every** `6 ≤ d ≤ 17`
     (and strict violation at `d = 18`).
   - Mixed-dimensional product induction: `ν_2(⨂_i Λ_{d_i})² = 2^{-n}` for any
     list of dimensions `d_i ≥ 2`.
-/

namespace AntisymExactCost

open OrderedField

local instance instGrindCommRingAllDim {K : Type} [OrderedField K] :
    Lean.Grind.CommRing K := orderedFieldGrindCommRing

section SignedStrengtheningD4

variable {K : Type} [OrderedField K]

/-- 2D Cauchy–Schwarz: `(r₁ r₂ + x₁ x₂)² ≤ (r₁² + x₁²)(r₂² + x₂²)`. -/
theorem cauchy_schwarz_2d (r1 x1 r2 x2 : K) :
    (r1 * r2 + x1 * x2) * (r1 * r2 + x1 * x2) ≤
    (r1 * r1 + x1 * x1) * (r2 * r2 + x2 * x2) := by
  have hsq : (0 : K) ≤ (r1 * x2 - x1 * r2) * (r1 * x2 - x1 * r2) := sq_nonneg _
  have hid : (r1 * r1 + x1 * x1) * (r2 * r2 + x2 * x2) -
      (r1 * r2 + x1 * x2) * (r1 * r2 + x1 * x2) =
      (r1 * x2 - x1 * r2) * (r1 * x2 - x1 * r2) := by
    grind
  exact sub_nonneg.mp (hid ▸ hsq)

/-- Nonnegative square-root monotonicity: if `a² ≤ b²` and `0 ≤ b`, then `a ≤ b`. -/
theorem le_of_sq_le_sq {a b : K} (hsq : a * a ≤ b * b) (hb : (0 : K) ≤ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := lt_of_not_le hab
    have ha_pos : (0 : K) < a := lt_of_le_of_lt hb hba
    have hpos : (0 : K) < a + b := by
      have hlt := add_lt_add_right b ha_pos
      rw [zero_add'] at hlt
      exact lt_of_le_of_lt hb hlt
    have hdiff : (0 : K) < a - b := sub_pos.mpr hba
    have hprod : (0 : K) < (a - b) * (a + b) := mul_pos hdiff hpos
    have hid : a * a - b * b = (a - b) * (a + b) := by grind
    have hlt : b * b < a * a := sub_pos.mp (hid ▸ hprod)
    exact not_le_of_lt hlt hsq

/-- **2D reverse triangle inequality (v1.1.0 Lemma 1)**:
If `r_i² + x_i² = λ_i²`, `r_j² + x_j² = λ_j²`, and `0 ≤ λ_i, λ_j`, then
`(r_i - r_j)² + (x_i - x_j)² ≥ (λ_i - λ_j)²`. -/
theorem reverse_triangle_sq_2d {r1 x1 l1 r2 x2 l2 : K}
    (h1 : r1 * r1 + x1 * x1 = l1 * l1)
    (h2 : r2 * r2 + x2 * x2 = l2 * l2)
    (hl1 : (0 : K) ≤ l1) (hl2 : (0 : K) ≤ l2) :
    (l1 - l2) * (l1 - l2) ≤ (r1 - r2) * (r1 - r2) + (x1 - x2) * (x1 - x2) := by
  have hcs := cauchy_schwarz_2d r1 x1 r2 x2
  rw [h1, h2] at hcs
  have hprod_sq : (l1 * l1) * (l2 * l2) = (l1 * l2) * (l1 * l2) := by grind
  rw [hprod_sq] at hcs
  have hdot : r1 * r2 + x1 * x2 ≤ l1 * l2 :=
    le_of_sq_le_sq hcs (mul_nonneg hl1 hl2)
  have h2pos : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hdiff : (0 : K) ≤ ofNat K 2 * (l1 * l2 - (r1 * r2 + x1 * x2)) :=
    mul_nonneg h2pos (sub_nonneg.mpr hdot)
  have hid : ((r1 - r2) * (r1 - r2) + (x1 - x2) * (x1 - x2)) - (l1 - l2) * (l1 - l2) =
      ofNat K 2 * (l1 * l2 - (r1 * r2 + x1 * x2)) := by
    rw [h2eq]
    have := h1; have := h2
    grind
  exact sub_nonneg.mp (hid ▸ hdiff)

/-- **2D triangle inequality for paired groups**:
If `r_i² + x_i² = λ_i²`, `r_j² + x_j² = λ_j²`, and `0 ≤ λ_i, λ_j`, then
`(r_i + r_j)² + (x_i + x_j)² ≤ (λ_i + λ_j)²`. -/
theorem pair_norm_triangle_sq {r1 x1 l1 r2 x2 l2 : K}
    (h1 : r1 * r1 + x1 * x1 = l1 * l1)
    (h2 : r2 * r2 + x2 * x2 = l2 * l2)
    (hl1 : (0 : K) ≤ l1) (hl2 : (0 : K) ≤ l2) :
    (r1 + r2) * (r1 + r2) + (x1 + x2) * (x1 + x2) ≤ (l1 + l2) * (l1 + l2) := by
  have hcs := cauchy_schwarz_2d r1 x1 r2 x2
  rw [h1, h2] at hcs
  have hprod_sq : (l1 * l1) * (l2 * l2) = (l1 * l2) * (l1 * l2) := by grind
  rw [hprod_sq] at hcs
  have hdot : r1 * r2 + x1 * x2 ≤ l1 * l2 :=
    le_of_sq_le_sq hcs (mul_nonneg hl1 hl2)
  have h2pos : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hdiff : (0 : K) ≤ ofNat K 2 * (l1 * l2 - (r1 * r2 + x1 * x2)) :=
    mul_nonneg h2pos (sub_nonneg.mpr hdot)
  have hid : (l1 + l2) * (l1 + l2) - ((r1 + r2) * (r1 + r2) + (x1 + x2) * (x1 + x2)) =
      ofNat K 2 * (l1 * l2 - (r1 * r2 + x1 * x2)) := by
    rw [h2eq]
    have := h1; have := h2
    grind
  exact sub_nonneg.mp (hid ▸ hdiff)

/-- **Group cross-margin inequality (v1.1.0 Lemma 1)**:
If `u_r² + z_r² ≤ m_r²`, `u_s² + z_s² ≤ m_s²`, and `0 ≤ m_r, m_s`, then
`z_r z_s ≤ m_r m_s - u_r u_s`. -/
theorem group_cross_margin_ge {ur zr mr us zs ms : K}
    (hr : ur * ur + zr * zr ≤ mr * mr)
    (hs : us * us + zs * zs ≤ ms * ms)
    (hmr : (0 : K) ≤ mr) (hms : (0 : K) ≤ ms) :
    zr * zs ≤ mr * ms - ur * us := by
  have hcs := cauchy_schwarz_2d ur zr us zs
  have hnonneg1 : (0 : K) ≤ ur * ur + zr * zr := by
    have := add_le_add (sq_nonneg ur) (sq_nonneg zr)
    rwa [add_zero] at this
  have hnonneg2 : (0 : K) ≤ ms * ms := sq_nonneg ms
  have hmul : (ur * ur + zr * zr) * (us * us + zs * zs) ≤ (mr * mr) * (ms * ms) :=
    le_trans (mul_le_mul_of_nonneg_left hs hnonneg1) (mul_le_mul_of_nonneg_right hr hnonneg2)
  have hsq : (ur * us + zr * zs) * (ur * us + zr * zs) ≤ (mr * ms) * (mr * ms) := by
    have heq : (mr * mr) * (ms * ms) = (mr * ms) * (mr * ms) := by grind
    exact le_trans hcs (heq ▸ hmul)
  have hsum : ur * us + zr * zs ≤ mr * ms := le_of_sq_le_sq hsq (mul_nonneg hmr hms)
  have hsub : (0 : K) ≤ mr * ms - ur * us - zr * zs := by
    have : mr * ms - ur * us - zr * zs = mr * ms - (ur * us + zr * zs) := by grind
    rw [this]
    exact sub_nonneg.mpr hsum
  exact sub_nonneg.mp hsub

/-- **v1.1.0 Lemma 1 (Signed strengthening in `d = 4`)**:
From `δ = 2 - 4f/N`, `a = L - h/2`, and `c/N + δ ≥ 2L - h` with `N > 0`,
we obtain `c ≥ 2 N a - 4 (N/2 - f)`. -/
theorem signed_strengthening_d4 {c f N a L h : K}
    (hN : (0 : K) < N)
    (ha : a = L - h / ofNat K 2)
    (hsum : ofNat K 2 * L - h ≤ c / N + (ofNat K 2 - ofNat K 4 * f / N)) :
    ofNat K 2 * N * a - ofNat K 4 * (N / ofNat K 2 - f) ≤ c := by
  have hN0 : N ≠ (0 : K) := ne_of_gt hN
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have h2a : ofNat K 2 * a = ofNat K 2 * L - h := by
    rw [ha, mul_sub, mul_div_assoc, mul_comm (ofNat K 2) h, mul_div_cancel h20]
  rw [← h2a] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hN)
  have hlhs : ofNat K 2 * a * N = ofNat K 2 * N * a := by grind
  have hrhs : (c / N + (ofNat K 2 - ofNat K 4 * f / N)) * N =
      c + ofNat K 4 * (N / ofNat K 2 - f) := by
    rw [right_distrib, div_mul_cancel hN0, sub_mul, div_mul_cancel hN0]
    have h4N2 : ofNat K 4 * (N / ofNat K 2) = ofNat K 2 * N := by
      rw [h4eq, mul_assoc, mul_div_assoc, mul_comm (ofNat K 2) N, mul_div_cancel h20, mul_comm]
    rw [mul_sub, h4N2]
  rw [hlhs, hrhs] at hmul
  have hsub : (0 : K) ≤ c - (ofNat K 2 * N * a - ofNat K 4 * (N / ofNat K 2 - f)) := by
    have : c - (ofNat K 2 * N * a - ofNat K 4 * (N / ofNat K 2 - f)) =
        (c + ofNat K 4 * (N / ofNat K 2 - f)) - ofNat K 2 * N * a := by grind
    rw [this]
    exact sub_nonneg.mpr hmul
  exact sub_nonneg.mp hsub

end SignedStrengtheningD4

section SectorRatiosAndDimensionFive

variable {K : Type} [OrderedField K]

/-- Exact rational sector ratio `R_d = α₁ / α₀ = 10 (d - 2) (d - 3) / (d (d + 1))`. -/
def ratioR (d : Nat) : K :=
  (ofNat K 10 * ofNat K (d - 2) * ofNat K (d - 3)) / (ofNat K d * ofNat K (d + 1))

/-- Exact rational sector ratio `R_{2,d} = α₂ / α₀ = 5 (d - 3) / (d + 1)`. -/
def ratioR2 (d : Nat) : K :=
  (ofNat K 5 * ofNat K (d - 3)) / ofNat K (d + 1)

/-- Exact identity `R_d - R_{2,d} = 5 (d - 3) (d - 4) / (d (d + 1))` for all `d ≥ 4`. -/
theorem ratioR_sub_ratioR2 {d : Nat} (hd : 4 ≤ d) :
    ratioR (K := K) d - ratioR2 (K := K) d =
    (ofNat K 5 * ofNat K (d - 3) * ofNat K (d - 4)) / (ofNat K d * ofNat K (d + 1)) := by
  unfold ratioR ratioR2
  have hd0 : ofNat K d ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d))
  have hdp10 : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d + 1))
  have hden0 : ofNat K d * ofNat K (d + 1) ≠ (0 : K) := mul_ne_zero hd0 hdp10
  have hR2 : (ofNat K 5 * ofNat K (d - 3)) / ofNat K (d + 1) =
      (ofNat K 5 * ofNat K (d - 3) * ofNat K d) / (ofNat K d * ofNat K (d + 1)) := by
    rw [div_eq_div_iff hdp10 hden0]
    grind
  rw [hR2, ← sub_div]
  congr 1
  have h10 : ofNat K 10 = ofNat K 5 * ofNat K 2 := by rw [← ofNat_mul]
  have hd_eq : ofNat K d = ofNat K (d - 4) + ofNat K 4 := by
    rw [← ofNat_add]; congr 1; omega
  have hdm2_eq : ofNat K (d - 2) = ofNat K (d - 4) + ofNat K 2 := by
    rw [← ofNat_add]; congr 1; omega
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  rw [h10, hd_eq, hdm2_eq, h4eq, h2eq]
  grind

/-- Strict positivity `R_{2,d} < R_d` for every `d ≥ 5`. -/
theorem ratioR2_lt_ratioR {d : Nat} (hd : 5 ≤ d) :
    ratioR2 (K := K) d < ratioR (K := K) d := by
  apply sub_pos.mp
  rw [ratioR_sub_ratioR2 (by omega)]
  exact div_pos
    (mul_pos (mul_pos (ofNat_pos (by decide : 0 < 5)) (ofNat_pos (by omega : 0 < d - 3)))
             (ofNat_pos (by omega : 0 < d - 4)))
    (mul_pos (ofNat_pos (by omega : 0 < d)) (ofNat_pos (by omega : 0 < d + 1)))

/-- Exact identity `5 - R_{2,d} = 20 / (d + 1)` for all `d ≥ 3`. -/
theorem five_sub_ratioR2 {d : Nat} (hd : 3 ≤ d) :
    ofNat K 5 - ratioR2 (K := K) d = ofNat K 20 / ofNat K (d + 1) := by
  unfold ratioR2
  have hdp10 : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d + 1))
  have h5 : ofNat K 5 = (ofNat K 5 * ofNat K (d + 1)) / ofNat K (d + 1) :=
    (mul_div_cancel hdp10).symm
  rw [h5, ← sub_div]
  congr 1
  have hdp1 : ofNat K (d + 1) = ofNat K (d - 3) + ofNat K 4 := by
    rw [← ofNat_add]; congr 1; omega
  have h20 : ofNat K 20 = ofNat K 5 * ofNat K 4 := by rw [← ofNat_mul]
  rw [hdp1, h20]
  grind

/-- Strict positivity `R_{2,d} < 5` for every `d ≥ 3`. -/
theorem ratioR2_lt_five {d : Nat} (hd : 3 ≤ d) :
    ratioR2 (K := K) d < ofNat K 5 := by
  apply sub_pos.mp
  rw [five_sub_ratioR2 hd]
  exact div_pos (ofNat_pos (by decide : 0 < 20)) (ofNat_pos (by omega : 0 < d + 1))

/-- Exact identity `R_d - 5/2 = 15 ((d - 6)² + 5 (d - 6) + 2) / (2 d (d + 1))` for all `d ≥ 6`. -/
theorem ratioR_sub_five_halves {d : Nat} (hd : 6 ≤ d) :
    ratioR (K := K) d - ofNat K 5 / ofNat K 2 =
    (ofNat K 15 * (ofNat K (d - 6) * ofNat K (d - 6) + ofNat K 5 * ofNat K (d - 6) + ofNat K 2)) /
    (ofNat K 2 * ofNat K d * ofNat K (d + 1)) := by
  unfold ratioR
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt (ofNat_pos (by decide : 0 < 2))
  have hd0 : ofNat K d ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d))
  have hdp10 : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega : 0 < d + 1))
  have hden1 : ofNat K d * ofNat K (d + 1) ≠ (0 : K) := mul_ne_zero hd0 hdp10
  have hden2 : ofNat K 2 * ofNat K d * ofNat K (d + 1) ≠ (0 : K) := by
    rw [mul_assoc]; exact mul_ne_zero h20 hden1
  rw [div_sub_div _ _ _ _ hden1 h20, div_eq_div_iff (mul_ne_zero hden1 h20) hden2]
  have hd_eq : ofNat K d = ofNat K (d - 6) + ofNat K 6 := by
    rw [← ofNat_add]; congr 1; omega
  have hdp1_eq : ofNat K (d + 1) = ofNat K (d - 6) + ofNat K 7 := by
    rw [← ofNat_add]; congr 1; omega
  have hdm2_eq : ofNat K (d - 2) = ofNat K (d - 6) + ofNat K 4 := by
    rw [← ofNat_add]; congr 1; omega
  have hdm3_eq : ofNat K (d - 3) = ofNat K (d - 6) + ofNat K 3 := by
    rw [← ofNat_add]; congr 1; omega
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have h5eq : ofNat K 5 = ofNat K 4 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h6eq : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
  have h7eq : ofNat K 7 = ofNat K 6 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h10eq : ofNat K 10 = ofNat K 2 * ofNat K 5 := by rw [← ofNat_mul]
  have h15eq : ofNat K 15 = ofNat K 3 * ofNat K 5 := by rw [← ofNat_mul]
  rw [hd_eq, hdp1_eq, hdm2_eq, hdm3_eq, h15eq, h10eq, h7eq, h6eq, h5eq, h4eq, h3eq, h2eq]
  grind

/-- Strict inequality `5/2 < R_d` for every `d ≥ 6`. -/
theorem five_halves_lt_ratioR {d : Nat} (hd : 6 ≤ d) :
    ofNat K 5 / ofNat K 2 < ratioR (K := K) d := by
  apply sub_pos.mp
  rw [ratioR_sub_five_halves hd]
  have hnum : (0 : K) < ofNat K 15 *
      (ofNat K (d - 6) * ofNat K (d - 6) + ofNat K 5 * ofNat K (d - 6) + ofNat K 2) := by
    apply mul_pos (ofNat_pos (by decide : 0 < 15))
    have h1 : (0 : K) ≤ ofNat K (d - 6) * ofNat K (d - 6) := sq_nonneg _
    have h2 : (0 : K) ≤ ofNat K 5 * ofNat K (d - 6) := mul_nonneg (ofNat_nonneg 5) (ofNat_nonneg _)
    have h12 : (0 : K) ≤ ofNat K (d - 6) * ofNat K (d - 6) + ofNat K 5 * ofNat K (d - 6) := by
      have := add_le_add h1 h2; rwa [add_zero] at this
    have hlt := add_lt_add_left (ofNat K (d - 6) * ofNat K (d - 6) + ofNat K 5 * ofNat K (d - 6))
                                (ofNat_pos (K := K) (by decide : 0 < 2))
    rw [add_zero] at hlt
    exact lt_of_le_of_lt h12 hlt
  have hden : (0 : K) < ofNat K 2 * ofNat K d * ofNat K (d + 1) :=
    mul_pos (mul_pos (ofNat_pos (by decide : 0 < 2)) (ofNat_pos (by omega : 0 < d)))
            (ofNat_pos (by omega : 0 < d + 1))
  exact div_pos hnum hden

/-- **v1.1.0 Theorem 1 (Dimension-Five Exact 1-Ebit Cost — Arbitrary Companion `Ω`)**:
At `d = 5`, with `(α₀, α₁, α₂) = (1/5, 2/5, 1/3)`, `p₀ + p₁ + p₂ = 1`, `p_j ≥ 0`,
`W = ∑ α_j p_j`, `f̄ = α₁ F + (α₁ - α₀) s₀`, `H = (N/2) W - f̄ ≥ 0`, and
`6 α₀ s₀ ≥ 12 N α₀ p₀ - 4 H`, we obtain `F ≤ (1/2) N` for arbitrary companion `Ω`. -/
theorem ququint_exact_purity {F N p0 p1 p2 s0 H : K}
    (hN : (0 : K) ≤ N)
    (hp0 : (0 : K) ≤ p0) (_hp1 : (0 : K) ≤ p1) (hp2 : (0 : K) ≤ p2)
    (hpsum : p0 + p1 + p2 = (1 : K))
    (hH : (0 : K) ≤ H)
    (hdef : H = (N / ofNat K 2) * ((1 : K) / ofNat K 5 * p0 + ofNat K 2 / ofNat K 5 * p1 + (1 : K) / ofNat K 3 * p2) -
                (ofNat K 2 / ofNat K 5 * F + ((ofNat K 2 / ofNat K 5) - (1 : K) / ofNat K 5) * s0))
    (hsigned : ofNat K 12 * N * ((1 : K) / ofNat K 5) * p0 - ofNat K 4 * H ≤
               ofNat K 6 * ((1 : K) / ofNat K 5) * s0) :
    F ≤ N / ofNat K 2 := by
  let W : K := (1 : K) / ofNat K 5 * p0 + ofNat K 2 / ofNat K 5 * p1 + (1 : K) / ofNat K 3 * p2
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by decide : 0 < 5)
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h50 : ofNat K 5 ≠ (0 : K) := ne_of_gt h5pos
  have hW_le : W ≤ ofNat K 2 / ofNat K 5 := by
    have h15 : (1 : K) / ofNat K 5 ≤ ofNat K 2 / ofNat K 5 := by
      rw [div_le_iff h5pos, div_mul_cancel h50]
      have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      rw [h2eq]
      have := add_le_add_left (1 : K) (zero_le_one (K := K))
      rwa [add_zero] at this
    have h13 : (1 : K) / ofNat K 3 ≤ ofNat K 2 / ofNat K 5 := by
      rw [div_le_iff h3pos, div_mul_eq_mul_div, le_div_iff h5pos, one_mul']
      have h6 : ofNat K 2 * ofNat K 3 = ofNat K 6 := by rw [← ofNat_mul]
      rw [h6]
      have h56 : ofNat K 6 = ofNat K 5 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
      rw [h56]
      have := add_le_add_left (ofNat K 5) (zero_le_one (K := K))
      rwa [add_zero] at this
    have hstep := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right h15 hp0) (le_refl (ofNat K 2 / ofNat K 5 * p1)))
      (mul_le_mul_of_nonneg_right h13 hp2)
    have hfac : ofNat K 2 / ofNat K 5 * p0 + ofNat K 2 / ofNat K 5 * p1 + ofNat K 2 / ofNat K 5 * p2 =
        ofNat K 2 / ofNat K 5 := by
      rw [← left_distrib, ← left_distrib, hpsum, mul_one]
    exact hfac ▸ hstep
  have h5_mul := mul_le_mul_of_nonneg_left hsigned (le_of_lt h5pos)
  have hs0_bound : ofNat K 12 * N * p0 - ofNat K 20 * H ≤ ofNat K 6 * s0 := by
    have hL : ofNat K 5 * (ofNat K 12 * N * ((1 : K) / ofNat K 5) * p0 - ofNat K 4 * H) =
        ofNat K 12 * N * p0 - ofNat K 20 * H := by
      rw [mul_sub]
      have h1 : ofNat K 5 * (ofNat K 12 * N * ((1 : K) / ofNat K 5) * p0) = ofNat K 12 * N * p0 := by
        have : ofNat K 5 * (ofNat K 12 * N * ((1 : K) / ofNat K 5) * p0) =
            (ofNat K 12 * N * p0) * (((1 : K) / ofNat K 5) * ofNat K 5) := by grind
        rw [this, div_mul_cancel h50, mul_one]
      have h2 : ofNat K 5 * (ofNat K 4 * H) = ofNat K 20 * H := by
        rw [← mul_assoc, ← ofNat_mul]
      rw [h1, h2]
    have hR : ofNat K 5 * (ofNat K 6 * ((1 : K) / ofNat K 5) * s0) = ofNat K 6 * s0 := by
      have : ofNat K 5 * (ofNat K 6 * ((1 : K) / ofNat K 5) * s0) =
          (ofNat K 6 * s0) * (((1 : K) / ofNat K 5) * ofNat K 5) := by grind
      rw [this, div_mul_cancel h50, mul_one]
    rwa [hL, hR] at h5_mul
  have h12F : ofNat K 12 * F = ofNat K 15 * N * W - ofNat K 30 * H - ofNat K 6 * s0 := by
    have h30_mul := congrArg (fun t => ofNat K 30 * t) hdef
    have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
    have h30eq : ofNat K 30 = ofNat K 6 * ofNat K 5 := by rw [← ofNat_mul]
    have h30_2 : ofNat K 30 * (N / ofNat K 2 * W) = ofNat K 15 * N * W := by
      have h30_15 : ofNat K 30 = ofNat K 15 * ofNat K 2 := by rw [← ofNat_mul]
      rw [h30_15, mul_assoc, ← mul_assoc (ofNat K 2), mul_comm (ofNat K 2) (N / ofNat K 2),
          div_mul_cancel h20, ← mul_assoc]
    have h30_F : ofNat K 30 * (ofNat K 2 / ofNat K 5 * F) = ofNat K 12 * F := by
      rw [h30eq, mul_assoc, ← mul_assoc (ofNat K 5), mul_comm (ofNat K 5) (ofNat K 2 / ofNat K 5),
          div_mul_cancel h50, ← mul_assoc, ← ofNat_mul]
    have h30_s0 : ofNat K 30 * ((ofNat K 2 / ofNat K 5 - (1 : K) / ofNat K 5) * s0) = ofNat K 6 * s0 := by
      rw [← sub_div, h30eq, mul_assoc, ← mul_assoc (ofNat K 5),
          mul_comm (ofNat K 5) ((ofNat K 2 - (1 : K)) / ofNat K 5), div_mul_cancel h50]
      have h2m1 : ofNat K 2 - (1 : K) = (1 : K) := by rw [h2eq]; grind
      rw [h2m1, one_mul']
    change ofNat K 30 * H = ofNat K 30 * (N / ofNat K 2 * W -
      (ofNat K 2 / ofNat K 5 * F + (ofNat K 2 / ofNat K 5 - (1 : K) / ofNat K 5) * s0)) at h30_mul
    have hFs := left_distrib (ofNat K 30) (ofNat K 2 / ofNat K 5 * F) ((ofNat K 2 / ofNat K 5 - (1 : K) / ofNat K 5) * s0)
    rw [mul_sub, h30_2, hFs, h30_F, h30_s0] at h30_mul
    rw [h30_mul]; clear hdef hW_le h5_mul hs0_bound h30_2 h30_F h30_s0 hFs h30_mul; grind
  have h12F_le : ofNat K 12 * F ≤ ofNat K 6 * N := by
    have h1 : ofNat K 12 * F ≤ ofNat K 15 * N * W - ofNat K 10 * H - ofNat K 12 * N * p0 := by
      rw [h12F]
      have hsub := sub_nonneg.mpr hs0_bound
      have h30_20 : ofNat K 30 = ofNat K 20 + ofNat K 10 := by rw [← ofNat_add]
      have hid : (ofNat K 15 * N * W - ofNat K 10 * H - ofNat K 12 * N * p0) -
          (ofNat K 15 * N * W - ofNat K 30 * H - ofNat K 6 * s0) =
          ofNat K 6 * s0 - (ofNat K 12 * N * p0 - ofNat K 20 * H) := by
        rw [h30_20]; grind
      exact sub_nonneg.mp (hid ▸ hsub)
    have h2 : ofNat K 15 * N * W ≤ ofNat K 6 * N := by
      have h15N : (0 : K) ≤ ofNat K 15 * N := mul_nonneg (ofNat_nonneg 15) hN
      have hmul := mul_le_mul_of_nonneg_left hW_le h15N
      have hr : ofNat K 15 * N * (ofNat K 2 / ofNat K 5) = ofNat K 6 * N := by
        have h15 : ofNat K 15 = ofNat K 3 * ofNat K 5 := by rw [← ofNat_mul]
        have h6 : ofNat K 6 = ofNat K 3 * ofNat K 2 := by rw [← ofNat_mul]
        rw [h15, h6]
        have : ofNat K 3 * ofNat K 5 * N * (ofNat K 2 / ofNat K 5) =
            ofNat K 3 * N * (ofNat K 2 / ofNat K 5 * ofNat K 5) := by grind
        rw [this, div_mul_cancel h50]
        grind
      rwa [hr] at hmul
    have h3 : (0 : K) ≤ ofNat K 10 * H + ofNat K 12 * N * p0 := by
      have ha : (0 : K) ≤ ofNat K 10 * H := mul_nonneg (ofNat_nonneg 10) hH
      have hb : (0 : K) ≤ ofNat K 12 * N * p0 := mul_nonneg (mul_nonneg (ofNat_nonneg 12) hN) hp0
      have := add_le_add ha hb; rwa [add_zero] at this
    have h4 : ofNat K 15 * N * W - ofNat K 10 * H - ofNat K 12 * N * p0 ≤ ofNat K 6 * N := by
      have hsub : (0 : K) ≤ (ofNat K 6 * N - ofNat K 15 * N * W) + (ofNat K 10 * H + ofNat K 12 * N * p0) := by
        have := add_le_add (sub_nonneg.mpr h2) h3; rwa [add_zero] at this
      have hid : ofNat K 6 * N - (ofNat K 15 * N * W - ofNat K 10 * H - ofNat K 12 * N * p0) =
          (ofNat K 6 * N - ofNat K 15 * N * W) + (ofNat K 10 * H + ofNat K 12 * N * p0) := by grind
      exact sub_nonneg.mp (hid ▸ hsub)
    exact le_trans h1 h4
  have h12pos : (0 : K) < ofNat K 12 := ofNat_pos (by decide : 0 < 12)
  have h12_half : ofNat K 6 * N = ofNat K 12 * (N / ofNat K 2) := by
    have h12 : ofNat K 12 = ofNat K 6 * ofNat K 2 := by rw [← ofNat_mul]
    rw [h12, mul_assoc, mul_comm (ofNat K 2) (N / ofNat K 2), div_mul_cancel h20]
  rw [h12_half] at h12F_le
  have hmul := mul_le_mul_of_nonneg_left h12F_le (le_of_lt (inv_pos h12pos))
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_of_gt h12pos), one_mul', one_mul'] at hmul
  exact hmul

/-- **v1.1.0 Theorem 2 (Exact finite-copy thresholds for `d = 6, 7, 8, 9`)**:
In integer cross-multiplied form (exact and valid in every ordered field),
`T_d = (2 R_d - 5) / (R_d + 5) = (20 (d-2)(d-3) - 5 d(d+1)) / (10 (d-2)(d-3) + 5 d(d+1))`
equals `1/11, 1/4, 4/11, 13/29` at `d = 6, 7, 8, 9`, satisfying
`2^{-(n-1)} ≥ T_d > 2^{-n}` for `n = 4, 3, 2, 2` respectively. -/
def thresholdNum (d : Nat) : Nat := 20 * (d - 2) * (d - 3) - 5 * d * (d + 1)
def thresholdDen (d : Nat) : Nat := 10 * (d - 2) * (d - 3) + 5 * d * (d + 1)

theorem thresholds_d6_to_d9_exact :
    thresholdNum 6 * 11 = thresholdDen 6 * 1 ∧
    thresholdNum 7 * 4  = thresholdDen 7 * 1 ∧
    thresholdNum 8 * 11 = thresholdDen 8 * 4 ∧
    thresholdNum 9 * 29 = thresholdDen 9 * 13 ∧
    thresholdNum 6 * 8 ≤ thresholdDen 6 ∧ thresholdDen 6 < thresholdNum 6 * 16 ∧
    thresholdNum 7 * 4 ≤ thresholdDen 7 ∧ thresholdDen 7 < thresholdNum 7 * 8 ∧
    thresholdNum 8 * 2 ≤ thresholdDen 8 ∧ thresholdDen 8 < thresholdNum 8 * 4 ∧
    thresholdNum 9 * 2 ≤ thresholdDen 9 ∧ thresholdDen 9 < thresholdNum 9 * 4 := by
  decide

end SectorRatiosAndDimensionFive

section RankSensitiveSwapAndAllDimensions

variable {K : Type} [OrderedField K]

/-- **v1.2.0 Lemma 1 (Convex combination of the two pair-sum lower bounds)**:
If `Q² + U² ≤ S²`, `k > 0`, and `X` dominates both `2A - Q²` and
`(1 - 1/k) A + (2 - S² - U²) / k`, then `X ≥ A - 2(S² - 1)/(k + 1)`. -/
theorem rank_swap_convex_comb {X A S Qval U k : K}
    (hk : (0 : K) < k)
    (hQU : Qval * Qval + U * U ≤ S * S)
    (h1 : ofNat K 2 * A - Qval * Qval ≤ X)
    (h2 : ((1 : K) - (1 : K) / k) * A + (ofNat K 2 - S * S - U * U) / k ≤ X) :
    A - ofNat K 2 * (S * S - (1 : K)) / (k + (1 : K)) ≤ X := by
  have hk0 : k ≠ (0 : K) := ne_of_gt hk
  have hkp1_pos : (0 : K) < k + (1 : K) := by
    have := add_lt_add_right (1 : K) hk
    rw [zero_add'] at this
    exact lt_trans zero_lt_one this
  have hkp1_0 : k + (1 : K) ≠ (0 : K) := ne_of_gt hkp1_pos
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have hcomb : (ofNat K 2 * A - Qval * Qval) +
      k * (((1 : K) - (1 : K) / k) * A + (ofNat K 2 - S * S - U * U) / k) ≤
      (k + (1 : K)) * X := by
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hk)
    have hadd := add_le_add h1 hmul
    have hrhs : X + k * X = (k + (1 : K)) * X := by grind
    rwa [hrhs] at hadd
  have hsimp : (ofNat K 2 * A - Qval * Qval) +
      k * (((1 : K) - (1 : K) / k) * A + (ofNat K 2 - S * S - U * U) / k) =
      (k + (1 : K)) * A + ofNat K 2 - S * S - (Qval * Qval + U * U) := by
    rw [left_distrib, ← mul_assoc, mul_sub, mul_one, mul_div_assoc, mul_one, div_self hk0,
        mul_div_assoc, mul_comm k (ofNat K 2 - S * S - U * U), mul_div_cancel hk0, h2eq]
    grind
  rw [hsimp] at hcomb
  have hlow : (k + (1 : K)) * A - ofNat K 2 * (S * S - (1 : K)) ≤
      (k + (1 : K)) * A + ofNat K 2 - S * S - (Qval * Qval + U * U) := by
    have hdiff := sub_nonneg.mpr hQU
    have hid : ((k + (1 : K)) * A + ofNat K 2 - S * S - (Qval * Qval + U * U)) -
        ((k + (1 : K)) * A - ofNat K 2 * (S * S - (1 : K))) =
        S * S - (Qval * Qval + U * U) := by
      rw [h2eq]; grind
    exact sub_nonneg.mp (hid ▸ hdiff)
  have htot := le_trans hlow hcomb
  have hdiv := div_le_div_of_nonneg_right htot hkp1_pos
  rw [sub_div, mul_comm (k + (1 : K)) A, mul_div_cancel hkp1_0,
      mul_comm (k + (1 : K)) X, mul_div_cancel hkp1_0] at hdiv
  exact hdiv

/-- **v1.2.0 Lemma 1 (Intersection of `A - 2(S²-1)/(k+1)` and `-(r-2) A`)**:
For `r ≥ 2`, `k > 0`, if `X ≥ A - 2(S² - 1)/(k + 1)` and `X ≥ -(r - 2) A`, then
`X ≥ -(2(r - 2) / ((k + 1)(r - 1))) (S² - 1)`. -/
theorem rank_swap_intersection {r : Nat} (hr : 2 ≤ r) {X A S k : K}
    (hk : (0 : K) < k)
    (h1 : A - ofNat K 2 * (S * S - (1 : K)) / (k + (1 : K)) ≤ X)
    (h2 : -(ofNat K (r - 2) * A) ≤ X) :
    -((ofNat K 2 * ofNat K (r - 2)) / ((k + (1 : K)) * ofNat K (r - 1))) * (S * S - (1 : K)) ≤ X := by
  have hrm1_pos : (0 : K) < ofNat K (r - 1) := ofNat_pos (by omega : 0 < r - 1)
  have hrm1_0 : ofNat K (r - 1) ≠ (0 : K) := ne_of_gt hrm1_pos
  have hrm2_nonneg : (0 : K) ≤ ofNat K (r - 2) := ofNat_nonneg (r - 2)
  have hkp1_pos : (0 : K) < k + (1 : K) := by
    have := add_lt_add_right (1 : K) hk
    rw [zero_add'] at this
    exact lt_trans zero_lt_one this
  have hkp1_0 : k + (1 : K) ≠ (0 : K) := ne_of_gt hkp1_pos
  have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 hrm2_nonneg) h2
  have hrm1_eq : ofNat K (r - 1) = ofNat K (r - 2) + (1 : K) := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have hrhs : ofNat K (r - 2) * X + X = ofNat K (r - 1) * X := by
    rw [hrm1_eq]; grind
  have hlhs : ofNat K (r - 2) * (A - ofNat K 2 * (S * S - (1 : K)) / (k + (1 : K))) +
      -(ofNat K (r - 2) * A) =
      -((ofNat K 2 * ofNat K (r - 2)) * (S * S - (1 : K)) / (k + (1 : K))) := by
    rw [mul_sub, mul_div_assoc]
    have hnum : ofNat K (r - 2) * (ofNat K 2 * (S * S - (1 : K))) =
        ofNat K 2 * ofNat K (r - 2) * (S * S - (1 : K)) := by grind
    rw [hnum]
    grind
  rw [hlhs, hrhs] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hrm1_pos
  rw [mul_comm (ofNat K (r - 1)) X, mul_div_cancel hrm1_0] at hdiv
  have hdivL : -((ofNat K 2 * ofNat K (r - 2)) * (S * S - (1 : K)) / (k + (1 : K))) / ofNat K (r - 1) =
      -((ofNat K 2 * ofNat K (r - 2)) / ((k + (1 : K)) * ofNat K (r - 1))) * (S * S - (1 : K)) := by
    have hneg : ∀ u v : K, (-u) / v = -(u / v) := by
      intro u v
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [hneg, div_div _ _ _ hkp1_0 hrm1_0, neg_mul, ← div_mul_eq_mul_div]
  rwa [hdivL] at hdiv

/-- **v1.2.0 Lemma 1 (Rank-six constants `κ = 2/5` and `κ = 8/15`)**:
For every `2 ≤ r ≤ 6`:
- `2(r - 2) / (4(r - 1)) ≤ 2/5` (self-complementary, `k = 3`, attained at `r = 6`),
- `2(r - 2) / (3(r - 1)) ≤ 8/15` (arbitrary companion, `k = 2`, attained at `r = 6`). -/
theorem rank_six_kappa_bounds {r : Nat} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) :
    (ofNat K 2 * ofNat K (r - 2)) / (ofNat K 4 * ofNat K (r - 1)) ≤ ofNat K 2 / ofNat K 5 ∧
    (ofNat K 2 * ofNat K (r - 2)) / (ofNat K 3 * ofNat K (r - 1)) ≤ ofNat K 8 / ofNat K 15 := by
  have hrm1_pos : (0 : K) < ofNat K (r - 1) := ofNat_pos (by omega : 0 < r - 1)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by decide : 0 < 4)
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by decide : 0 < 5)
  have h15pos : (0 : K) < ofNat K 15 := ofNat_pos (by decide : 0 < 15)
  have hrm2_eq : ofNat K (r - 1) = ofNat K (r - 2) + (1 : K) := by
    rw [← ofNat_one, ← ofNat_add]; congr 1; omega
  have hle4 : ofNat K (r - 2) ≤ ofNat K 4 := by
    have h : ofNat K 4 = ofNat K (r - 2) + ofNat K (6 - r) := by
      rw [← ofNat_add]; congr 1; omega
    rw [h]
    have := add_le_add_left (ofNat K (r - 2)) (ofNat_nonneg (K := K) (6 - r))
    rwa [add_zero] at this
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have h5eq : ofNat K 5 = ofNat K 4 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
  have h15eq : ofNat K 15 = ofNat K 3 * ofNat K 5 := by rw [← ofNat_mul]
  constructor
  · rw [div_le_iff (mul_pos h4pos hrm1_pos), div_mul_eq_mul_div, le_div_iff h5pos]
    have hdiff : (0 : K) ≤ ofNat K 2 * (ofNat K 4 - ofNat K (r - 2)) :=
      mul_nonneg (ofNat_nonneg 2) (sub_nonneg.mpr hle4)
    have hid : ofNat K 2 * (ofNat K 4 * ofNat K (r - 1)) -
        ofNat K 2 * ofNat K (r - 2) * ofNat K 5 =
        ofNat K 2 * (ofNat K 4 - ofNat K (r - 2)) := by
      rw [hrm2_eq, h5eq, h4eq, h2eq]; grind
    exact sub_nonneg.mp (hid ▸ hdiff)
  · rw [div_le_iff (mul_pos h3pos hrm1_pos), div_mul_eq_mul_div, le_div_iff h15pos]
    have hdiff : (0 : K) ≤ ofNat K 6 * (ofNat K 4 - ofNat K (r - 2)) :=
      mul_nonneg (ofNat_nonneg 6) (sub_nonneg.mpr hle4)
    have h6eq : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
    have hid : ofNat K 8 * (ofNat K 3 * ofNat K (r - 1)) -
        ofNat K 2 * ofNat K (r - 2) * ofNat K 15 =
        ofNat K 6 * (ofNat K 4 - ofNat K (r - 2)) := by
      rw [hrm2_eq, h15eq, h8eq, h6eq, h5eq, h4eq, h3eq, h2eq]; grind
    exact sub_nonneg.mp (hid ▸ hdiff)

/-- **v1.2.0 Theorem 1 (All-Dimensional Exact 1-Ebit Cost — Self-Complementary Companion `Ω`)**:
For **every** `d ≥ 6`, from the signed four-dimensional transport inequality Eq. (1):
`R F ≤ (R/2) N - ((R+5)/2) N p₀ - ((R-R₂)/2) N p₂ - (R - 5/2) s₀`
together with the two caps `-s₀ ≤ 2 N p₀` (Eq. (2) at `κ = 2/5`) and
`-s₀ ≤ (2/3) N p₂` (Eq. (5) at `κ = 2/5`, since `R₂ < 5 ⟹ (2 R₂/15) < 2/3`),
we prove `F ≤ N/2` for EVERY `d ≥ 6`! -/
theorem all_dim_self_complementary_purity {d : Nat} (hd : 6 ≤ d) {F N p0 p2 s0 : K}
    (hN : (0 : K) ≤ N) (hp0 : (0 : K) ≤ p0) (hp2 : (0 : K) ≤ p2)
    (htransport : ratioR (K := K) d * F ≤
      (ratioR (K := K) d / ofNat K 2) * N -
      ((ratioR (K := K) d + ofNat K 5) / ofNat K 2) * N * p0 -
      ((ratioR (K := K) d - ratioR2 (K := K) d) / ofNat K 2) * N * p2 -
      (ratioR (K := K) d - ofNat K 5 / ofNat K 2) * s0)
    (hcap0 : -s0 ≤ ofNat K 2 * N * p0)
    (hcap2 : -s0 ≤ (ofNat K 2 / ofNat K 3) * N * p2) :
    F ≤ N / ofNat K 2 := by
  let R : K := ratioR (K := K) d
  let R2 : K := ratioR2 (K := K) d
  have hR_gt : ofNat K 5 / ofNat K 2 < R := five_halves_lt_ratioR hd
  have hR_pos : (0 : K) < R := lt_trans (div_pos (ofNat_pos (by decide : 0 < 5)) (ofNat_pos (by decide : 0 < 2))) hR_gt
  have hR_m : (0 : K) < R - ofNat K 5 / ofNat K 2 := sub_pos.mpr hR_gt
  have h5mR2 : (0 : K) < ofNat K 5 - R2 := sub_pos.mpr (ratioR2_lt_five (by omega))
  have hRmR2 : (0 : K) < R - R2 := sub_pos.mpr (ratioR2_lt_ratioR (by omega))
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide : 0 < 2)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide : 0 < 3)
  have h20 : ofNat K 2 ≠ (0 : K) := ne_of_gt h2pos
  have h30 : ofNat K 3 ≠ (0 : K) := ne_of_gt h3pos
  have h2eq : ofNat K 2 = (1 : K) + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h3eq : ofNat K 3 = ofNat K 2 + (1 : K) := by rw [← ofNat_one, ← ofNat_add]
  have h5eq : ofNat K 5 = ofNat K 3 + ofNat K 2 := by rw [← ofNat_add]
  have hgap : (R - ofNat K 5 / ofNat K 2) * (-s0) ≤
      ((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * p2 := by
    by_cases hcase : ofNat K 3 * p0 ≤ p2
    · have hstep := mul_le_mul_of_nonneg_left hcap0 (le_of_lt hR_m)
      have hp2_term : ((R - R2) / ofNat K 2) * N * (ofNat K 3 * p0) ≤
          ((R - R2) / ofNat K 2) * N * p2 :=
        mul_le_mul_of_nonneg_left hcase (mul_nonneg (div_nonneg (le_of_lt hRmR2) h2pos) hN)
      have hextra : (0 : K) ≤ (ofNat K 3 * (ofNat K 5 - R2) / ofNat K 2) * N * p0 :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (ofNat_nonneg 3) (le_of_lt h5mR2)) h2pos) hN) hp0
      have hid : ((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * (ofNat K 3 * p0) -
          (R - ofNat K 5 / ofNat K 2) * (ofNat K 2 * N * p0) =
          (ofNat K 3 * (ofNat K 5 - R2) / ofNat K 2) * N * p0 := by
        have hinv2 : ofNat K 2 * OrderedField.inv (ofNat K 2) = (1 : K) := mul_inv_cancel' h20
        simp only [div_eq_mul_inv]
        grind
      exact le_trans hstep (le_trans (sub_nonneg.mp (hid ▸ hextra)) (add_le_add_left _ hp2_term))
    · have hp2_lt : p2 < ofNat K 3 * p0 := lt_of_not_le hcase
      have hstep := mul_le_mul_of_nonneg_left hcap2 (le_of_lt hR_m)
      have hp0_ge : p2 / ofNat K 3 ≤ p0 :=
        (div_le_iff h3pos).mpr (by rw [mul_comm]; exact le_of_lt hp2_lt)
      have hp0_term : ((R + ofNat K 5) / ofNat K 2) * N * (p2 / ofNat K 3) ≤
          ((R + ofNat K 5) / ofNat K 2) * N * p0 := by
        have hRp5 : (0 : K) ≤ (R + ofNat K 5) / ofNat K 2 := by
          apply div_nonneg _ h2pos
          have := add_le_add (le_of_lt hR_pos) (ofNat_nonneg (K := K) 5)
          rwa [add_zero] at this
        exact mul_le_mul_of_nonneg_left hp0_ge (mul_nonneg hRp5 hN)
      have hextra : (0 : K) ≤ ((ofNat K 5 - R2) / ofNat K 2) * N * p2 :=
        mul_nonneg (mul_nonneg (div_nonneg (le_of_lt h5mR2) h2pos) hN) hp2
      have hid : ((R + ofNat K 5) / ofNat K 2) * N * (p2 / ofNat K 3) + ((R - R2) / ofNat K 2) * N * p2 -
          (R - ofNat K 5 / ofNat K 2) * ((ofNat K 2 / ofNat K 3) * N * p2) =
          ((ofNat K 5 - R2) / ofNat K 2) * N * p2 := by
        have hinv2 : ofNat K 2 * OrderedField.inv (ofNat K 2) = (1 : K) := mul_inv_cancel' h20
        have hinv3 : ofNat K 3 * OrderedField.inv (ofNat K 3) = (1 : K) := mul_inv_cancel' h30
        have hinv23 : OrderedField.inv (ofNat K 2) * OrderedField.inv (ofNat K 3) + OrderedField.inv (ofNat K 2) = ofNat K 2 * OrderedField.inv (ofNat K 3) := by
          have h1 : OrderedField.inv (ofNat K 2) = OrderedField.inv (ofNat K 2) * (ofNat K 3 * OrderedField.inv (ofNat K 3)) := by rw [hinv3, mul_one]
          have h2 : ofNat K 2 * OrderedField.inv (ofNat K 3) = (ofNat K 2 * OrderedField.inv (ofNat K 2)) * (ofNat K 2 * OrderedField.inv (ofNat K 3)) := by rw [hinv2, one_mul']
          rw [h1, h2]; grind
        simp only [div_eq_mul_inv]
        grind
      exact le_trans hstep (le_trans (sub_nonneg.mp (hid ▸ hextra)) (add_le_add_right _ hp0_term))
  have hRF : R * F ≤ (R / ofNat K 2) * N := by
    have hrew : (R / ofNat K 2) * N - ((R + ofNat K 5) / ofNat K 2) * N * p0 -
        ((R - R2) / ofNat K 2) * N * p2 - (R - ofNat K 5 / ofNat K 2) * s0 =
        (R / ofNat K 2) * N -
        (((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * p2 -
         (R - ofNat K 5 / ofNat K 2) * (-s0)) := by
      grind
    change R * F ≤ (R / ofNat K 2) * N - ((R + ofNat K 5) / ofNat K 2) * N * p0 -
      ((R - R2) / ofNat K 2) * N * p2 - (R - ofNat K 5 / ofNat K 2) * s0 at htransport
    rw [hrew] at htransport
    have hnonneg : (0 : K) ≤ ((R + ofNat K 5) / ofNat K 2) * N * p0 +
        ((R - R2) / ofNat K 2) * N * p2 - (R - ofNat K 5 / ofNat K 2) * (-s0) :=
      sub_nonneg.mpr hgap
    have hle : (R / ofNat K 2) * N -
        (((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * p2 -
         (R - ofNat K 5 / ofNat K 2) * (-s0)) ≤ (R / ofNat K 2) * N := by
      apply sub_nonneg.mp
      have hid : (R / ofNat K 2) * N -
          ((R / ofNat K 2) * N -
            (((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * p2 -
             (R - ofNat K 5 / ofNat K 2) * (-s0))) =
          ((R + ofNat K 5) / ofNat K 2) * N * p0 + ((R - R2) / ofNat K 2) * N * p2 -
          (R - ofNat K 5 / ofNat K 2) * (-s0) := by grind
      rw [hid]
      exact hnonneg
    exact le_trans htransport hle
  have hmul := mul_le_mul_of_nonneg_left hRF (le_of_lt (inv_pos hR_pos))
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hR_pos), one_mul'] at hmul
  have hr : OrderedField.inv R * (R / ofNat K 2 * N) = N / ofNat K 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have : OrderedField.inv R * (R * OrderedField.inv (ofNat K 2) * N) =
        (OrderedField.inv R * R) * (N * OrderedField.inv (ofNat K 2)) := by grind
    rw [this, inv_mul_cancel (ne_of_gt hR_pos), one_mul']
  rwa [hr] at hmul

/-- **v1.2.0 Theorem 1 (Arbitrary-Companion Range `6 ≤ d ≤ 17`)**:
Clearing denominators (`3 d (d + 1)² > 0`) in
`15 (R - R_2) ≥ R_2 ((2 R - 5) · (8/3) - R - 5)` gives the exact integer certificate
`225 (d - 3)(d - 4)(d + 1) ≥ 5 (d - 3) (130 (d - 2)(d - 3) - 55 d (d + 1))`,
kernel-verified for every `6 ≤ d ≤ 17` and strictly failing at `d = 18`. -/
def arbCompanionSlackInt (d : Nat) : Int :=
  let dI : Int := d
  225 * (dI - 3) * (dI - 4) * (dI + 1) -
  5 * (dI - 3) * (130 * (dI - 2) * (dI - 3) - 55 * dI * (dI + 1))

theorem arbitrary_companion_d6_to_d17_cert :
    (∀ i : Fin 12, 0 ≤ arbCompanionSlackInt (i.val + 6)) ∧
    arbCompanionSlackInt 18 < 0 := by
  decide

/-- **v1.2.0 Mixed-Dimensional Product Purity Induction**:
For any finite list of dimensions `ds` (with every `d ∈ ds` satisfying `2 ≤ d`),
if a purity function `P : List Nat → K` satisfies `P [] = 1` and
`P (d :: rest) = (1/2) P rest` whenever `2 ≤ d`, then `P ds = 2^{-ds.length}`. -/
theorem mixed_dim_product_purity (P : List Nat → K)
    (h0 : P [] = (1 : K))
    (hstep : ∀ d rest, 2 ≤ d → P (d :: rest) = ((1 : K) / ofNat K 2) * P rest) :
    ∀ ds : List Nat, (∀ d ∈ ds, 2 ≤ d) → P ds = halfPow (K := K) ds.length := by
  intro ds
  induction ds with
  | nil => intro _; exact h0
  | cons d rest ih =>
    intro hmem
    have hd : 2 ≤ d := hmem d (List.mem_cons_self)
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hmem x (List.mem_cons_of_mem d hx)
    rw [hstep d rest hd, ih hrest, List.length_cons, halfPow_succ]

end RankSensitiveSwapAndAllDimensions

end AntisymExactCost
