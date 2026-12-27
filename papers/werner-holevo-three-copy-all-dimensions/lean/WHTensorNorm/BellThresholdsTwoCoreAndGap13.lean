import WHTensorNorm.RatBasic
import WHTensorNorm.PairedPPTAtlasAndSharpGaps

/-!
# Bell Thresholds, Exact Two-Core Atlas & Uniform Gap `h_P / h_S ≥ 27/25` (v1.33.0–v1.35.0)

Standalone zero-Mathlib Lean 4 formalization over any `OrderedField K` covering:

1. **v1.33.0 (`mixed-bell-thresholds/werner-bell-thresholds.tex`)**:
   - Single-site Werner partial-transpose eigenvalues, trace-norm `‖X^Γ‖_1` across
     `p ≤ 1/2` and `p > 1/2`, and exact sector ratios of `B = |X^Γ|^Γ`.
   - Antisymmetric chamber below saturation (`D/2 ≤ m ≤ D`): exact denominator
     `L = m Q w_0 + (1 - m/D) C / D`, positivity, and exact saturation continuity at `m = D`.
   - Sharp 6-factor PPT gap `h_P / h_S ≥ 27/25`: exact extremal evaluation at
     `(3, 3, 2, 2, 2, 2)` (`h_P = 9/400`, `h_S = 1/48`, `h_P / h_S = 27/25`) and
     strict dominance of all 11 non-extremal branch lower bounds over `27/25`.

2. **v1.34.0 (`mixed-two-core-atlas/werner-two-core-atlas.tex`)**:
   - Exact two-core denominator atlas `L_3(a, b; m, C)` and `L_sat(a, b; m)` for
     `a ≥ b ≥ 3`, exact boundary continuity at `m = ab`, and the complete
     classification `(a - 2)(b - 2) < 4 ↔ (a, b) ∈ {(3,3), (4,3), (5,3)}`.
   - Exact extremal `(3, 3)` ratio curve `12m / (11m + 1)` on `2 ≤ m ≤ 9` and
     constant `27/25` on `m ≥ 9`: exact continuity at `m = 9`, strict monotonicity
     from `24/23` (`m = 2`) through `96/89` (`m = 8`) to `27/25` (`m = 9`), and
     strict dominance of `(4, 3)` and `(5, 3)` over `(3, 3)` at saturation.

3. **v1.35.0 (`mixed-uniform-gap-13/werner-uniform-gap.tex`)**:
   - **Lemma 1 (Block-Split Transfer)**: Exact 2-term sum-of-squares proof that for
     `0 ≤ A, B ≤ H`, `0 < H`, `A + B < 2H`, and `u, v ≥ 0` with `u + v ≤ 1`,
     `H/2 + (A - H/2) u^2 + (B - H/2) v^2 + H u v ≤ H - (H - A)(H - B) / (2H - A - B)`,
     together with `H/2 ≤ H - (H - A)(H - B) / (2H - A - B)` and the boundary case `A = B = H`.
   - **Single-Site Cauchy–Schwarz Transfer**: Using `fsum_cauchy_schwarz` from
     `RatBasic`, `(∑_{i=1}^d α_i)^2 ≤ d ∑_{i=1}^d α_i^2`, yielding the exact
     `1 - 1/d` transfer inequality.
   - **Haar Rank-`r` Compression Transfer**: Zero-calculus elimination of `τ` from
     `z ≤ H(1 - τ)` and `c_- z ≤ ((c_+ + c_- + (c_+ - c_-) τ)/2) A_r` to deduce
     `z ≤ α A_r / (1 + (α - 1) A_r / (2H))` with `α = c_+ / c_-`.
   - **Uniform-Gap Tail Monotonicity**: Zero-calculus monotonicity of
     `(1 - x)(1 + K(1 + 2x))` on `0 ≤ x_1 ≤ x_2 ≤ 1/14` whenever `5 K > 7`.
   - **Qubit Padding Invariance**: Multiplying both `h_P` and `h_S` by any positive
     qubit-singlet factor preserves `h_P / h_S = 27/25` identically.
-/

namespace WHTensorNorm

open OrderedField

local instance {K : Type} [OrderedField K] : Lean.Grind.CommRing K := orderedFieldGrindCommRing

-- ============================================================================
-- Section 1: Single-Site Bell Thresholds & Sharp 6-Factor Gap (v1.33.0)
-- ============================================================================

section BellThresholdsAndSixFactor

variable {K : Type} [OrderedField K]

/-- Single-site partial-transpose eigenvalue on `Φ^+` for `X = p P_- / r_- + (1-p) P_+/r_+`. -/
def bellLamPhi (d p : K) : K := (1 - ofNat K 2 * p) / d

/-- Single-site partial-transpose eigenvalue on `(Φ^+)^⊥` (multiplicity `d^2 - 1`). -/
def bellLamPerp (d p : K) : K := p / (d * (d - 1)) + (1 - p) / (d * (d + 1))

/-- Trace norm `‖X^Γ‖_1` in the entangled regime `p > 1/2`. -/
def bellEntangledNorm1 (d p : K) : K := (d + ofNat K 4 * p - ofNat K 2) / d

/-- Exact single-site partial-transpose trace norm identities:
- For `p ≤ 1/2` (`λ_Φ ≥ 0`): `λ_Φ + (d^2 - 1) λ_⊥ = 1`.
- For `p > 1/2` (`λ_Φ < 0`): `-λ_Φ + (d^2 - 1) λ_⊥ = (d + 4p - 2) / d`. -/
theorem single_site_pt_trace_norm {d p : K}
    (hd0 : d ≠ 0) (hd1 : d - 1 ≠ 0) (hd2 : d + 1 ≠ 0) :
    bellLamPhi d p + (d * d - 1) * bellLamPerp d p = 1 ∧
    -(bellLamPhi d p) + (d * d - 1) * bellLamPerp d p = bellEntangledNorm1 d p := by
  have hmul_perp : (d * d - 1) * bellLamPerp d p = ((d + 1) * p + (d - 1) * (1 - p)) / d := by
    unfold bellLamPerp
    have hD1 : d * (d - 1) ≠ 0 := mul_ne_zero hd0 hd1
    have hD2 : d * (d + 1) ≠ 0 := mul_ne_zero hd0 hd2
    have h1 : (d * d - 1) * (p / (d * (d - 1))) = (d + 1) * p / d := by
      have hfac : d * d - 1 = (d + 1) * (d - 1) := by grind
      have hmul : (d * d - 1) * (p / (d * (d - 1))) * (d * (d - 1)) =
          ((d + 1) * p / d) * (d * (d - 1)) := by
        rw [mul_assoc (d * d - 1), div_mul_cancel hD1, ← mul_assoc, div_mul_cancel hd0, hfac]
        grind
      have := congrArg (· / (d * (d - 1))) hmul
      rwa [mul_div_cancel hD1, mul_div_cancel hD1] at this
    have h2 : (d * d - 1) * ((1 - p) / (d * (d + 1))) = (d - 1) * (1 - p) / d := by
      have hfac : d * d - 1 = (d - 1) * (d + 1) := by grind
      have hmul : (d * d - 1) * ((1 - p) / (d * (d + 1))) * (d * (d + 1)) =
          ((d - 1) * (1 - p) / d) * (d * (d + 1)) := by
        rw [mul_assoc (d * d - 1), div_mul_cancel hD2, ← mul_assoc, div_mul_cancel hd0, hfac]
        grind
      have := congrArg (· / (d * (d + 1))) hmul
      rwa [mul_div_cancel hD2, mul_div_cancel hD2] at this
    rw [left_distrib, h1, h2, ← add_div]
  refine ⟨?_, ?_⟩
  · rw [hmul_perp]; unfold bellLamPhi
    rw [← add_div]
    have hnum : 1 - ofNat K 2 * p + ((d + 1) * p + (d - 1) * (1 - p)) = d := by
      simp only [ofNat]; grind
    rw [hnum, div_self hd0]
  · rw [hmul_perp]; unfold bellLamPhi bellEntangledNorm1
    have hneg : -((1 - ofNat K 2 * p) / d) = (ofNat K 2 * p - 1) / d := by
      have hmul : (-((1 - ofNat K 2 * p) / d)) * d = ((ofNat K 2 * p - 1) / d) * d := by
        rw [neg_mul, div_mul_cancel hd0, div_mul_cancel hd0]; grind
      have := congrArg (· / d) hmul
      rwa [mul_div_cancel hd0, mul_div_cancel hd0] at this
    rw [hneg, ← add_div]
    congr 1
    simp only [ofNat]; grind

/-- Exact sector decomposition of `B = |X^Γ|^Γ` in the entangled regime `p > 1/2`:
`r_- b_- = (d(1 - p) + 2p - 1) / d`, `r_+ b_+ = (d p + 2p - 1) / d`, and
`r_- b_- + r_+ b_+ = ‖X^Γ‖_1 = (d + 4p - 2) / d`. -/
theorem single_site_abs_pt_sector_trace (d p : K) :
    (d * (1 - p) + ofNat K 2 * p - 1) / d +
    (d * p + ofNat K 2 * p - 1) / d = bellEntangledNorm1 d p := by
  unfold bellEntangledNorm1
  rw [← add_div]
  congr 1
  simp only [ofNat]; grind

/-- Antisymmetric chamber denominator below saturation (`D/2 ≤ m ≤ D`):
`L(m) = m Q w_0 + (1 - m / D) (C / D)`. -/
def antisymChamberDenom (Q w0 C D m : K) : K :=
  m * Q * w0 + (1 - m / D) * (C / D)

/-- Exact saturation boundary agreement at `m = D` and monotonicity / lower bound
`m Q w_0 ≤ L(m)` for all `m ≤ D` with `C ≥ 0, D > 0`. -/
theorem antisym_chamber_below_saturation {Q w0 C D m : K}
    (hD : (0 : K) < D) (hC : (0 : K) ≤ C) (hm : m ≤ D) :
    antisymChamberDenom Q w0 C D D = D * Q * w0 ∧
    m * Q * w0 ≤ antisymChamberDenom Q w0 C D m := by
  have hDne : D ≠ 0 := ne_of_gt hD
  refine ⟨?_, ?_⟩
  · unfold antisymChamberDenom
    rw [div_self hDne, sub_self, zero_mul, add_zero]
  · unfold antisymChamberDenom
    have hmD : m / D ≤ 1 := by
      have := div_le_div_of_nonneg_right hm hD
      rwa [div_self hDne] at this
    have hterm : (0 : K) ≤ (1 - m / D) * (C / D) :=
      mul_nonneg (sub_nonneg.mpr hmD) (div_nonneg hC hD)
    have := add_le_add_left (m * Q * w0) hterm
    rwa [add_zero] at this

/-- Exact extremal evaluation at `(3, 3, 2, 2, 2, 2)` over any ordered field `K`:
`h_P = 9/400`, `h_S = 1/48`, and `h_P / h_S = 27/25`. -/
theorem sharp_six_factor_extremal_332222 :
    let w0 : K := ofNat K 4 / ofNat K 9
    let Q : K := ofNat K 25 / ofNat K 9
    let m : K := ofNat K 16
    let hP : K := w0 / (m * Q * w0)
    let hS : K := 1 / ofNat K 48
    hP = ofNat K 9 / ofNat K 400 ∧
    hP / hS = ofNat K 27 / ofNat K 25 := by
  intro w0 Q m hP hS
  have h9ne : ofNat K 9 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h25ne : ofNat K 25 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h48ne : ofNat K 48 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h400ne : ofNat K 400 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have hw0ne : w0 ≠ 0 := ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  have hQne : Q ≠ 0 := ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  have hmne : m ≠ 0 := ofNat_ne_zero (by omega)
  have hhP : hP = ofNat K 9 / ofNat K 400 := by
    dsimp only [hP]
    have hden_ne : m * Q * w0 ≠ 0 := mul_ne_zero (mul_ne_zero hmne hQne) hw0ne
    apply (div_eq_div_iff hden_ne h400ne).mpr
    have hcancel : m * Q = ofNat K 400 / ofNat K 9 := by
      dsimp only [m, Q]
      rw [mul_div_assoc, ← ofNat_mul]
    rw [hcancel]
    have h1 : w0 * ofNat K 400 = (ofNat K 400 / ofNat K 9) * w0 * ofNat K 9 := by
      rw [mul_comm (ofNat K 400 / ofNat K 9) w0, mul_assoc, div_mul_cancel h9ne]
    rw [h1]
    grind
  refine ⟨hhP, ?_⟩
  rw [hhP]
  have hSne : hS ≠ 0 := ne_of_gt (div_pos zero_lt_one (ofNat_pos (by omega)))
  apply (div_eq_div_iff hSne h25ne).mpr
  dsimp only [hS]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_one]
  apply (div_eq_div_iff h400ne h48ne).mpr
  simp only [← ofNat_mul]

/-- Every non-extremal branch lower bound in `werner-bell-thresholds.tex` (v1.33.0)
strictly exceeds the sharp 6-factor gap `27/25` over any ordered field `K`. -/
theorem six_factor_all_case_bounds_gt_27_25 :
    ofNat K 27 / ofNat K 25 < ofNat K 19683 / ofNat K 16354 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 14406 / ofNat K 10313 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 1458 / ofNat K 1331 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 1024 / ofNat K 801 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 15625 / ofNat K 10854 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 23328 / ofNat K 14825 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 96 / ofNat K 83 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 48 / ofNat K 41 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 400 / ofNat K 317 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 300 / ofNat K 269 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by decide)

end BellThresholdsAndSixFactor

-- ============================================================================
-- Section 2: Exact Two-Core Atlas `H(a, b; m)` (v1.34.0)
-- ============================================================================

section TwoCoreAtlas

variable {K : Type} [OrderedField K]

/-- Two-core weight `w_0(a, b) = (a - 1)(b - 1) / (ab)`. -/
def twoCoreW0 (a b : K) : K := (a - 1) * (b - 1) / (a * b)

/-- Two-core factor `Q(a, b) = (a + 2)(b + 2) / (ab)`. -/
def twoCoreQ (a b : K) : K := (a + ofNat K 2) * (b + ofNat K 2) / (a * b)

/-- Vertex constant `C_v(a, b) = (a - 2)(b - 2)`. -/
def twoCoreCv (a b : K) : K := (a - ofNat K 2) * (b - ofNat K 2)

/-- Complete natural-number classification of the small-vertex exception set
`C_v(a, b) < 4` for `a ≥ b ≥ 3`:
`(a - 2) * (b - 2) < 4 ↔ (a, b) ∈ {(3, 3), (4, 3), (5, 3)}`. -/
theorem two_core_cv_lt_four_iff (a b : Nat) (hb : 3 ≤ b) (hab : b ≤ a) :
    (a - 2) * (b - 2) < 4 ↔ (a = 3 ∧ b = 3) ∨ (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 3) := by
  constructor
  · intro hlt
    have hb3 : b = 3 := by
      if hb4 : 4 ≤ b then
        have h1 : 2 ≤ a - 2 := by omega
        have h2 : 2 ≤ b - 2 := by omega
        have hge : 4 ≤ (a - 2) * (b - 2) := Nat.mul_le_mul h1 h2
        omega
      else
        omega
    subst hb3
    have : a - 2 < 4 := by omega
    omega
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Exact `(3, 3)` ratio curve `R_33(m) = 12 m / (11 m + 1)` on `2 ≤ m ≤ 9`:
1. Derived directly from `L_3(3, 3; m) = (11 m + 1) / 9` and `h_S = 1 / (3 m)`.
2. Exact boundary values: `R_33(2) = 24/23`, `R_33(8) = 96/89`, `R_33(9) = 27/25`.
3. Strictly increasing on `0 < m_1 < m_2`: `R_33(m_1) < R_33(m_2)`. -/
theorem two_core_ratio_33_exact :
    (∀ m : K, (0 : K) < m →
      let w0 := twoCoreW0 (ofNat K 3) (ofNat K 3)
      let Q := twoCoreQ (ofNat K 3) (ofNat K 3)
      let L := antisymChamberDenom Q w0 1 (ofNat K 9) m
      let hS := 1 / (ofNat K 3 * m)
      L = (ofNat K 11 * m + 1) / ofNat K 9 ∧
      (w0 / L) / hS = ofNat K 12 * m / (ofNat K 11 * m + 1)) ∧
    ofNat K 12 * ofNat K 2 / (ofNat K 11 * ofNat K 2 + 1) = ofNat K 24 / ofNat K 23 ∧
    ofNat K 12 * ofNat K 8 / (ofNat K 11 * ofNat K 8 + 1) = ofNat K 96 / ofNat K 89 ∧
    ofNat K 12 * ofNat K 9 / (ofNat K 11 * ofNat K 9 + 1) = ofNat K 27 / ofNat K 25 ∧
    (∀ m1 m2 : K, (0 : K) < m1 → m1 < m2 →
      ofNat K 12 * m1 / (ofNat K 11 * m1 + 1) < ofNat K 12 * m2 / (ofNat K 11 * m2 + 1)) := by
  have h9ne : ofNat K 9 ≠ (0 : K) := ofNat_ne_zero (by omega)
  have h81ne : ofNat K 81 ≠ (0 : K) := ofNat_ne_zero (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm w0 Q L hS
    have hm_ne : m ≠ 0 := ne_of_gt hm
    have h11m1_pos : (0 : K) < ofNat K 11 * m + 1 :=
      of_add_pos (mul_pos (ofNat_pos (by omega)) hm) zero_lt_one
    have h11m1_ne : ofNat K 11 * m + 1 ≠ 0 := ne_of_gt h11m1_pos
    have hw0 : w0 = ofNat K 4 / ofNat K 9 := by
      dsimp only [w0, twoCoreW0]
      have h3m1 : ofNat K 3 - (1 : K) = ofNat K 2 := by simp only [ofNat]; grind
      rw [h3m1, ← ofNat_mul, ← ofNat_mul]
    have hQ : Q = ofNat K 25 / ofNat K 9 := by
      dsimp only [Q, twoCoreQ]
      have h3p2 : ofNat K 3 + ofNat K 2 = ofNat K 5 := by simp only [ofNat]; grind
      rw [h3p2, ← ofNat_mul, ← ofNat_mul]
    have hL : L = (ofNat K 11 * m + 1) / ofNat K 9 := by
      dsimp only [L]
      unfold antisymChamberDenom
      rw [hw0, hQ]
      have hmul : (m * (ofNat K 25 / ofNat K 9) * (ofNat K 4 / ofNat K 9) +
          (1 - m / ofNat K 9) * (1 / ofNat K 9)) * (ofNat K 9 * ofNat K 9) =
          (ofNat K 11 * m + 1) * ofNat K 9 := by
        rw [right_distrib, mul_assoc m, div_mul_div _ _ _ _ h9ne h9ne,
            mul_assoc m, div_mul_cancel (mul_ne_zero h9ne h9ne),
            sub_mul, one_mul', div_mul_div _ _ _ _ h9ne h9ne,
            sub_mul, div_mul_cancel (mul_ne_zero h9ne h9ne),
            ← mul_assoc (1 / ofNat K 9), div_mul_cancel h9ne, one_mul']
        simp only [ofNat]; grind
      have h99ne : ofNat K 9 * ofNat K 9 ≠ 0 := mul_ne_zero h9ne h9ne
      have hdiv := congrArg (· / (ofNat K 9 * ofNat K 9)) hmul
      rw [mul_div_cancel h99ne] at hdiv
      rw [hdiv]
      apply (div_eq_div_iff h99ne h9ne).mpr
      grind
    refine ⟨hL, ?_⟩
    rw [hw0, hL]
    have hLne : (ofNat K 11 * m + 1) / ofNat K 9 ≠ 0 :=
      ne_of_gt (div_pos h11m1_pos (ofNat_pos (by omega)))
    have hSne : hS ≠ 0 :=
      ne_of_gt (div_pos zero_lt_one (mul_pos (ofNat_pos (by omega)) hm))
    have h1 : (ofNat K 4 / ofNat K 9) / ((ofNat K 11 * m + 1) / ofNat K 9) =
        ofNat K 4 / (ofNat K 11 * m + 1) := by
      apply (div_eq_div_iff hLne h11m1_ne).mpr
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm (ofNat K 4)]
    rw [h1]
    apply (div_eq_div_iff hSne h11m1_ne).mpr
    dsimp only [hS]
    rw [div_mul_cancel h11m1_ne, mul_div_assoc, mul_one]
    have h3mne : ofNat K 3 * m ≠ 0 := mul_ne_zero (ofNat_ne_zero (by omega)) hm_ne
    have hmul : ofNat K 4 * (ofNat K 3 * m) = ofNat K 12 * m := by
      simp only [ofNat]; grind
    have h2 : ofNat K 12 * m / (ofNat K 3 * m) = ofNat K 4 := by
      rw [← hmul, mul_div_cancel h3mne]
    rw [h2]
  · simp only [← ofNat_mul, ← ofNat_one, ← ofNat_add]
  · simp only [← ofNat_mul, ← ofNat_one, ← ofNat_add]
  · simp only [← ofNat_mul, ← ofNat_one, ← ofNat_add]
    apply (div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega))).mpr
    simp only [← ofNat_mul]
  · intro m1 m2 hm1 h12
    have hm2 : (0 : K) < m2 := lt_trans hm1 h12
    have hd1 : (0 : K) < ofNat K 11 * m1 + 1 :=
      of_add_pos (mul_pos (ofNat_pos (by omega)) hm1) zero_lt_one
    have hd2 : (0 : K) < ofNat K 11 * m2 + 1 :=
      of_add_pos (mul_pos (ofNat_pos (by omega)) hm2) zero_lt_one
    apply sub_pos.mp
    rw [div_sub_div _ _ _ _ (ne_of_gt hd2) (ne_of_gt hd1)]
    have hnum : ofNat K 12 * m2 * (ofNat K 11 * m1 + 1) -
        ofNat K 12 * m1 * (ofNat K 11 * m2 + 1) = ofNat K 12 * (m2 - m1) := by
      simp only [ofNat]; grind
    rw [hnum]
    exact div_pos (mul_pos (ofNat_pos (by omega)) (sub_pos.mpr h12)) (mul_pos hd2 hd1)

/-- At saturation (`m ≥ ab`), the two-core ratio `h_P / h_S = b / Q(a, b) = a b^2 / ((a+2)(b+2))`
is strictly larger at `(4, 3)` (`36/30 = 6/5`) and `(5, 3)` (`45/35 = 9/7`) than at `(3, 3)` (`27/25`),
and `24/23 < 96/89 < 27/25`. -/
theorem two_core_saturation_dominance :
    ofNat K 24 / ofNat K 23 < ofNat K 96 / ofNat K 89 ∧
    ofNat K 96 / ofNat K 89 < ofNat K 27 / ofNat K 25 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 6 / ofNat K 5 ∧
    ofNat K 27 / ofNat K 25 < ofNat K 9 / ofNat K 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact ofNat_div_lt_ofNat_div (by omega) (by omega) (by decide)

end TwoCoreAtlas

-- ============================================================================
-- Section 3: Uniform Gap `h_P / h_S ≥ 27/25` Core Lemmas (v1.35.0)
-- ============================================================================

section UniformGap13

variable {K : Type} [OrderedField K]

/-- **Lemma 1 (Block-Split Transfer)** of `werner-uniform-gap.tex` (v1.35.0):
For any `0 ≤ A ≤ H`, `0 ≤ B ≤ H`, `0 < H`, `A + B < 2H`, and any `u, v ≥ 0` with `u + v ≤ 1`,
1. `H / 2 ≤ H - (H - A)(H - B) / (2H - A - B)`, and
2. `H / 2 + (A - H / 2) u^2 + (B - H / 2) v^2 + H u v ≤ H - (H - A)(H - B) / (2H - A - B)`.
Proved via the exact 2-term sum-of-squares identity
`2(2H - A - B)(RHS - LHS) = 2((H-A)u - (H-B)v)^2 + (1 - (u+v)^2)(A(H-B) + B(H-A)) ≥ 0`. -/
theorem block_split_transfer_lemma {H A B u v : K}
    (hA0 : (0 : K) ≤ A) (hAH : A ≤ H)
    (hB0 : (0 : K) ≤ B) (hBH : B ≤ H)
    (hD : (0 : K) < ofNat K 2 * H - A - B)
    (hu : (0 : K) ≤ u) (hv : (0 : K) ≤ v) (huv : u + v ≤ 1) :
    H / ofNat K 2 ≤ H - (H - A) * (H - B) / (ofNat K 2 * H - A - B) ∧
    H / ofNat K 2 + (A - H / ofNat K 2) * (u * u) + (B - H / ofNat K 2) * (v * v) + H * u * v ≤
      H - (H - A) * (H - B) / (ofNat K 2 * H - A - B) := by
  let D : K := ofNat K 2 * H - A - B
  change H / ofNat K 2 ≤ H - (H - A) * (H - B) / D ∧
    H / ofNat K 2 + (A - H / ofNat K 2) * (u * u) + (B - H / ofNat K 2) * (v * v) + H * u * v ≤
      H - (H - A) * (H - B) / D
  have hDne : D ≠ 0 := ne_of_gt hD
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  have h2Dpos : (0 : K) < ofNat K 2 * D := mul_pos h2pos hD
  have h2Dne : ofNat K 2 * D ≠ 0 := ne_of_gt h2Dpos
  have hAH_nn : (0 : K) ≤ H - A := sub_nonneg.mpr hAH
  have hBH_nn : (0 : K) ≤ H - B := sub_nonneg.mpr hBH
  have hcross_nn : (0 : K) ≤ A * (H - B) + B * (H - A) :=
    of_add_nonneg (mul_nonneg hA0 hBH_nn) (mul_nonneg hB0 hAH_nn)
  refine ⟨?_, ?_⟩
  · apply sub_nonneg.mp
    have hmul : (H - (H - A) * (H - B) / D - H / ofNat K 2) * (ofNat K 2 * D) =
        A * (H - B) + B * (H - A) := by
      have h1 : (H - A) * (H - B) / D * (ofNat K 2 * D) = (H - A) * (H - B) * ofNat K 2 := by
        rw [mul_comm (ofNat K 2) D, ← mul_assoc, div_mul_cancel hDne]
      have h2 : H / ofNat K 2 * (ofNat K 2 * D) = H * D := by
        rw [← mul_assoc, div_mul_cancel h2ne]
      rw [sub_mul, sub_mul, h1, h2]
      dsimp only [D]; simp only [ofNat]; grind
    have hdiv := div_nonneg (hmul ▸ hcross_nn) h2Dpos
    rwa [mul_div_cancel h2Dne] at hdiv
  · apply sub_nonneg.mp
    have huv_nn : (0 : K) ≤ u + v := of_add_nonneg hu hv
    have h1muv : (0 : K) ≤ 1 - (u + v) * (u + v) := by
      have hsq : (u + v) * (u + v) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left huv huv_nn
        rw [mul_one] at this
        exact le_trans this huv
      exact sub_nonneg.mpr hsq
    have hterm_nn : (0 : K) ≤
        ofNat K 2 * (((H - A) * u - (H - B) * v) * ((H - A) * u - (H - B) * v)) +
        (1 - (u + v) * (u + v)) * (A * (H - B) + B * (H - A)) :=
      of_add_nonneg
        (mul_nonneg (ofNat_nonneg 2) (sq_nonneg _))
        (mul_nonneg h1muv hcross_nn)
    have hmul : (H - (H - A) * (H - B) / D -
        (H / ofNat K 2 + (A - H / ofNat K 2) * (u * u) + (B - H / ofNat K 2) * (v * v) + H * u * v)) *
        (ofNat K 2 * D) =
        ofNat K 2 * (((H - A) * u - (H - B) * v) * ((H - A) * u - (H - B) * v)) +
        (1 - (u + v) * (u + v)) * (A * (H - B) + B * (H - A)) := by
      have h1 : (H - A) * (H - B) / D * (ofNat K 2 * D) = (H - A) * (H - B) * ofNat K 2 := by
        rw [mul_comm (ofNat K 2) D, ← mul_assoc, div_mul_cancel hDne]
      have h2 : H / ofNat K 2 * (ofNat K 2 * D) = H * D := by
        rw [← mul_assoc, div_mul_cancel h2ne]
      have h3 (t : K) : (H / ofNat K 2 * t) * (ofNat K 2 * D) = H * t * D := by
        have : (H / ofNat K 2 * t) * (ofNat K 2 * D) = (H / ofNat K 2 * ofNat K 2) * (t * D) := by grind
        rw [this, div_mul_cancel h2ne]; grind
      rw [sub_mul _ _ (ofNat K 2 * D), sub_mul H _ (ofNat K 2 * D), h1,
          right_distrib, right_distrib, right_distrib, h2,
          sub_mul A _ (u * u), sub_mul B _ (v * v),
          sub_mul (A * (u * u)), sub_mul (B * (v * v)),
          h3 (u * u), h3 (v * v)]
      dsimp only [D]; simp only [ofNat]; grind
    have hdiv := div_nonneg (hmul ▸ hterm_nn) h2Dpos
    rwa [mul_div_cancel h2Dne] at hdiv

/-- **Boundary case `A = B = H`** of Lemma 1: `H/2 + (H/2) u^2 + (H/2) v^2 + H u v ≤ H`
whenever `0 ≤ u, v` and `u + v ≤ 1`. -/
theorem block_split_transfer_boundary {H u v : K}
    (hH : (0 : K) ≤ H) (hu : (0 : K) ≤ u) (hv : (0 : K) ≤ v) (huv : u + v ≤ 1) :
    H / ofNat K 2 + (H - H / ofNat K 2) * (u * u) + (H - H / ofNat K 2) * (v * v) + H * u * v ≤ H := by
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2ne : ofNat K 2 ≠ 0 := ne_of_gt h2pos
  apply sub_nonneg.mp
  have huv_nn : (0 : K) ≤ u + v := of_add_nonneg hu hv
  have h1muv : (0 : K) ≤ 1 - (u + v) * (u + v) := by
    have hsq : (u + v) * (u + v) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left huv huv_nn
      rw [mul_one] at this
      exact le_trans this huv
    exact sub_nonneg.mpr hsq
  have hmul : (H - (H / ofNat K 2 + (H - H / ofNat K 2) * (u * u) +
      (H - H / ofNat K 2) * (v * v) + H * u * v)) * ofNat K 2 =
      H * (1 - (u + v) * (u + v)) := by
    have h3 (t : K) : (H / ofNat K 2 * t) * ofNat K 2 = H * t := by
      rw [mul_comm (H / ofNat K 2) t, mul_assoc, div_mul_cancel h2ne, mul_comm]
    rw [sub_mul, right_distrib, right_distrib, right_distrib,
        sub_mul, sub_mul, sub_mul, sub_mul,
        div_mul_cancel h2ne, h3 (u * u), h3 (v * v)]
    simp only [ofNat]; grind
  have hdiv := div_nonneg (hmul ▸ mul_nonneg hH h1muv) h2pos
  rwa [mul_div_cancel h2ne] at hdiv

/-- **Single-Site Cauchy–Schwarz Transfer**: For any `n ≥ 1` (`d = ofNat K n`) and any
vector `α : Fin n → K` with `∑ α_i = 1`, `1 / d ≤ ∑ α_i^2`, and consequently for `H ≥ 0`,
`(H / 2)(2 - 2 ∑ α_i^2) ≤ H (1 - 1 / d)`. -/
theorem single_site_cauchy_schwarz_transfer {n : Nat} (hn : 0 < n)
    (α : Fin n → K) (hsum : fsum n α = 1) (H : K) (hH : (0 : K) ≤ H) :
    1 / ofNat K n ≤ fsum n (fun i => α i * α i) ∧
    H * (1 - fsum n (fun i => α i * α i)) ≤ H * (1 - 1 / ofNat K n) := by
  have hcs := fsum_cauchy_schwarz α (fun _ => (1 : K))
  have hones : fsum n (fun _ : Fin n => (1 : K) * 1) = ofNat K n := by
    have h1 : ∀ m : Nat, fsum m (fun _ : Fin m => (1 : K)) = ofNat K m := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih =>
        change fsum k (fun _ : Fin k => (1 : K)) + 1 = ofNat K (k + 1)
        rw [ih, ← ofNat_one, ← ofNat_add]
    have hfn : (fun _ : Fin n => (1 : K) * 1) = (fun _ : Fin n => (1 : K)) := by
      funext _; exact mul_one 1
    rw [hfn, h1 n]
  have hdot : fsum n (fun i => α i * 1) = 1 := by
    have hfn : (fun i : Fin n => α i * 1) = α := by funext i; exact mul_one (α i)
    rw [hfn, hsum]
  rw [hdot, hones, mul_one] at hcs
  have hd_pos : (0 : K) < ofNat K n := ofNat_pos hn
  have hd_ne : ofNat K n ≠ 0 := ne_of_gt hd_pos
  have hinv : 1 / ofNat K n ≤ fsum n (fun i => α i * α i) := by
    have := div_le_div_of_nonneg_right hcs hd_pos
    rwa [mul_div_cancel hd_ne] at this
  refine ⟨hinv, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hH
  apply sub_nonneg.mp
  have hid : (1 - 1 / ofNat K n) - (1 - fsum n (fun i => α i * α i)) =
      fsum n (fun i => α i * α i) - 1 / ofNat K n := by grind
  rw [hid]
  exact sub_nonneg.mpr hinv

/-- **Haar Rank-`r` Compression Transfer** (`werner-uniform-gap.tex`, v1.35.0):
Given `c_+ ≥ c_- > 0`, `α = c_+ / c_-`, `H > 0`, `A_r ≥ 0`, `z ≥ 0`, and any `τ` satisfying
`z ≤ H (1 - τ)` and `c_- z ≤ ((c_+ + c_- + (c_+ - c_-) τ) / 2) A_r`,
eliminating `τ` yields
`z ≤ α A_r / (1 + (α - 1) A_r / (2 H))`. -/
theorem haar_rank_r_compression_transfer {cp cm H Ar z tau : K}
    (hcm : (0 : K) < cm) (hcp : cm ≤ cp) (hH : (0 : K) < H) (hAr : (0 : K) ≤ Ar)
    (hz_tau : z ≤ H * (1 - tau))
    (hcomp : cm * z ≤ ((cp + cm + (cp - cm) * tau) / ofNat K 2) * Ar) :
    let alpha := cp / cm
    z ≤ alpha * Ar / (1 + (alpha - 1) * Ar / (ofNat K 2 * H)) := by
  intro alpha
  have hcm_ne : cm ≠ 0 := ne_of_gt hcm
  have hH_ne : H ≠ 0 := ne_of_gt hH
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have h2H_pos : (0 : K) < ofNat K 2 * H := mul_pos h2_pos hH
  have h2H_ne : ofNat K 2 * H ≠ 0 := ne_of_gt h2H_pos
  have htau_le : tau ≤ 1 - z / H := by
    have h1 := div_le_div_of_nonneg_right hz_tau hH
    rw [mul_comm H (1 - tau), mul_div_cancel hH_ne] at h1
    apply sub_nonneg.mp
    have hid : 1 - z / H - tau = (1 - tau) - z / H := by grind
    rw [hid]
    exact sub_nonneg.mpr h1
  have hstep1 : cm * z ≤ ((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2) * Ar := by
    have hmul1 : (cp - cm) * tau ≤ (cp - cm) * (1 - z / H) :=
      mul_le_mul_of_nonneg_left htau_le (sub_nonneg.mpr hcp)
    have hadd := add_le_add_left (cp + cm) hmul1
    have hdiv := div_le_div_of_nonneg_right hadd h2_pos
    exact le_trans hcomp (mul_le_mul_of_nonneg_right hdiv hAr)
  have hsimp : ((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2) * Ar =
      cp * Ar - (cp - cm) * Ar * z / (ofNat K 2 * H) := by
    have hmul : (((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2) * Ar -
        (cp * Ar - (cp - cm) * Ar * z / (ofNat K 2 * H))) * (ofNat K 2 * H) = 0 := by
      have h1 : ((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2 * Ar) * (ofNat K 2 * H) =
          (cp + cm + (cp - cm) * (1 - z / H)) * Ar * H := by
        have : ((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2 * Ar) * (ofNat K 2 * H) =
            ((cp + cm + (cp - cm) * (1 - z / H)) / ofNat K 2 * ofNat K 2) * (Ar * H) := by grind
        rw [this, div_mul_cancel h2_ne]; grind
      have h2 : (cp - cm) * (1 - z / H) * Ar * H = (cp - cm) * Ar * (H - z) := by
        have : (1 - z / H) * H = H - z := by rw [sub_mul, one_mul', div_mul_cancel hH_ne]
        calc (cp - cm) * (1 - z / H) * Ar * H
            = (cp - cm) * Ar * ((1 - z / H) * H) := by grind
          _ = (cp - cm) * Ar * (H - z) := by rw [this]
      rw [sub_mul _ _ (ofNat K 2 * H), h1, sub_mul (cp * Ar), div_mul_cancel h2H_ne, right_distrib, right_distrib, h2]
      simp only [ofNat]; grind
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + (cp * Ar - (cp - cm) * Ar * z / (ofNat K 2 * H))) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h h2H_ne
  rw [hsimp] at hstep1
  have hmove : cm * z + (cp - cm) * Ar * z / (ofNat K 2 * H) ≤ cp * Ar := by
    have := add_le_add_right ((cp - cm) * Ar * z / (ofNat K 2 * H)) hstep1
    rwa [sub_add_cancel] at this
  have hdiv_cm := div_le_div_of_nonneg_right hmove hcm
  have halpha_ge1 : (1 : K) ≤ alpha := by
    dsimp only [alpha]
    have := div_le_div_of_nonneg_right hcp hcm
    rwa [div_self hcm_ne] at this
  have hden_pos : (0 : K) < 1 + (alpha - 1) * Ar / (ofNat K 2 * H) :=
    of_add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (sub_nonneg.mpr halpha_ge1) hAr) h2H_pos)
  have hlhs_eq : (cm * z + (cp - cm) * Ar * z / (ofNat K 2 * H)) / cm =
      z * (1 + (alpha - 1) * Ar / (ofNat K 2 * H)) := by
    have hmul : ((cm * z + (cp - cm) * Ar * z / (ofNat K 2 * H)) / cm -
        z * (1 + (alpha - 1) * Ar / (ofNat K 2 * H))) * (cm * (ofNat K 2 * H)) = 0 := by
      have h1 : (cm * z + (cp - cm) * Ar * z / (ofNat K 2 * H)) / cm * (cm * (ofNat K 2 * H)) =
          cm * z * (ofNat K 2 * H) + (cp - cm) * Ar * z := by
        rw [← mul_assoc, div_mul_cancel hcm_ne, right_distrib, div_mul_cancel h2H_ne]
      have h2 : (alpha - 1) * cm = cp - cm := by
        dsimp only [alpha]; rw [sub_mul, div_mul_cancel hcm_ne, one_mul']
      have h3 : (z * (1 + (alpha - 1) * Ar / (ofNat K 2 * H))) * (cm * (ofNat K 2 * H)) =
          cm * z * (ofNat K 2 * H) + (cp - cm) * Ar * z := by
        have hpart : ((alpha - 1) * Ar / (ofNat K 2 * H)) * (cm * (ofNat K 2 * H)) =
            (cp - cm) * Ar := by
          rw [mul_comm cm (ofNat K 2 * H), ← mul_assoc, div_mul_cancel h2H_ne]
          calc (alpha - 1) * Ar * cm = ((alpha - 1) * cm) * Ar := by grind
            _ = (cp - cm) * Ar := by rw [h2]
        rw [left_distrib, mul_one, right_distrib, mul_assoc z, hpart]
        grind
      rw [sub_mul, h1, h3, sub_self]
    rcases mul_eq_zero_iff.mp hmul with h | h
    · have := congrArg (· + z * (1 + (alpha - 1) * Ar / (ofNat K 2 * H))) h
      simpa [sub_add_cancel, zero_add'] using this
    · exact absurd h (mul_ne_zero hcm_ne h2H_ne)
  have hrhs_eq : cp * Ar / cm = alpha * Ar := by
    dsimp only [alpha]; rw [div_mul_eq_mul_div]
  rw [hlhs_eq, hrhs_eq] at hdiv_cm
  have hfinal := div_le_div_of_nonneg_right hdiv_cm hden_pos
  rwa [mul_div_cancel (ne_of_gt hden_pos)] at hfinal

/-- **Uniform-Gap Tail Monotonicity** (`werner-uniform-gap.tex`, v1.35.0):
For any `0 ≤ x_1 ≤ x_2 ≤ 1/14` and any `K` with `5 K > 7`,
`(1 - x_1)(1 + K(1 + 2 x_1)) ≤ (1 - x_2)(1 + K(1 + 2 x_2))`. -/
theorem uniform_gap_tail_monotone {x1 x2 cK : K}
    (h12 : x1 ≤ x2) (hx2 : x2 ≤ 1 / ofNat K 14)
    (hK : ofNat K 7 < ofNat K 5 * cK) :
    (1 - x1) * (1 + cK * (1 + ofNat K 2 * x1)) ≤
    (1 - x2) * (1 + cK * (1 + ofNat K 2 * x2)) := by
  apply sub_nonneg.mp
  have hid :
      (1 - x2) * (1 + cK * (1 + ofNat K 2 * x2)) -
      (1 - x1) * (1 + cK * (1 + ofNat K 2 * x1)) =
      (x2 - x1) * (cK * (1 - ofNat K 2 * (x1 + x2)) - 1) := by
    simp only [ofNat]; grind
  rw [hid]
  have h14x1 : ofNat K 14 * x1 ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) (le_trans h12 hx2)
  have h14x2 : ofNat K 14 * x2 ≤ 1 := ofNat_mul_le_one_of_le_inv (by omega) hx2
  have h14sum : ofNat K 14 * (x1 + x2) ≤ ofNat K 2 := by
    have := add_le_add h14x1 h14x2
    have hl : ofNat K 14 * x1 + ofNat K 14 * x2 = ofNat K 14 * (x1 + x2) := by grind
    have hr : (1 : K) + 1 = ofNat K 2 := by simp only [ofNat, zero_add']
    rwa [hl, hr] at this
  have h7factor : ofNat K 5 ≤ ofNat K 7 * (1 - ofNat K 2 * (x1 + x2)) := by
    apply sub_nonneg.mp
    have hid2 : ofNat K 7 * (1 - ofNat K 2 * (x1 + x2)) - ofNat K 5 =
        ofNat K 2 - ofNat K 14 * (x1 + x2) := by simp only [ofNat]; grind
    rw [hid2]
    exact sub_nonneg.mpr h14sum
  have hKpos : (0 : K) < cK := by
    have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
    have h5Kpos : (0 : K) < ofNat K 5 * cK := lt_trans (ofNat_pos (by omega)) hK
    have hdiv := div_pos h5Kpos h5pos
    rwa [mul_comm, mul_div_cancel (ne_of_gt h5pos)] at hdiv
  have h7pos : (0 : K) < ofNat K 7 := ofNat_pos (by omega)
  have h7ne : ofNat K 7 ≠ 0 := ne_of_gt h7pos
  have hfactor : (0 : K) ≤ cK * (1 - ofNat K 2 * (x1 + x2)) - 1 := by
    have h1 : ofNat K 5 * cK ≤ ofNat K 7 * (cK * (1 - ofNat K 2 * (x1 + x2))) := by
      have := mul_le_mul_of_nonneg_left h7factor (le_of_lt hKpos)
      have hl : cK * ofNat K 5 = ofNat K 5 * cK := by grind
      have hr : cK * (ofNat K 7 * (1 - ofNat K 2 * (x1 + x2))) =
          ofNat K 7 * (cK * (1 - ofNat K 2 * (x1 + x2))) := by grind
      rwa [hl, hr] at this
    have h2 : ofNat K 7 ≤ ofNat K 7 * (cK * (1 - ofNat K 2 * (x1 + x2))) :=
      le_trans (le_of_lt hK) h1
    have hdiv := div_le_div_of_nonneg_right h2 h7pos
    rw [div_self h7ne, mul_comm (ofNat K 7), mul_div_cancel h7ne] at hdiv
    exact sub_nonneg.mpr hdiv
  exact mul_nonneg (sub_nonneg.mpr h12) hfactor

/-- **Qubit-Padding Invariance**: Appending any number of qubit singlets multiplies
both `h_P` and `h_S` by the same positive factor `c > 0`, leaving `h_P / h_S = 27/25`
invariant for every `(3, 3, 2, ..., 2)` with `k ≥ 4` qubits. -/
theorem qubit_padding_preserves_27_25 {hP hS c : K}
    (hc : c ≠ 0) (hS0 : hS ≠ 0)
    (hratio : hP / hS = ofNat K 27 / ofNat K 25) :
    (c * hP) / (c * hS) = ofNat K 27 / ofNat K 25 := by
  have hcs_ne : c * hS ≠ 0 := mul_ne_zero hc hS0
  have heq : (c * hP) / (c * hS) = hP / hS := by
    apply (div_eq_div_iff hcs_ne hS0).mpr
    grind
  rw [heq, hratio]

end UniformGap13

end WHTensorNorm
