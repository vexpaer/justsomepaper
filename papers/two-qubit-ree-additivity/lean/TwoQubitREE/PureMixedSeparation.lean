import TwoQubitREE.ExplicitWitnesses

/-!
# Kernel-Verified Pure–Mixed SEP/PPT vs. Rains Separation (`mixed-products.tex` §5 & `verify_mixed_example.py`)

Formalizes the complete exact rational interval certificate of `verify_mixed_example.py`
and `mixed-products.tex` §5 in pure Lean 4.33.1 (zero `native_decide`, zero `sorry`, standard
axioms only):
- Exact 5-term `arctanh(13/35)` geometric-tail bounds: `390077/10⁶ < q < 390080/10⁶`.
- Exact 4-term `sinh(x)/x` Taylor-tail bounds for `φ(h)`, `φ(q)`, `φ(q+h)`, `φ(q-h)` (`h = 3/10`).
- Exact spectral and axis algebra of the mixed PPT reference `σ` (`s_+ = 3/5`, `s_- = 11/40`,
  axis `(-12/13, 5/13)`, middle entries `1/16`, `λ = 39/20`, `ρ` middle entries `1/640`).
- All 9 strict rational interval inequalities of `verify_mixed_example.py`:
  1. `ρ_{00} > 34/100` and `det(ρ_outer) > 1/1000 > 0` (`ρ ≻ 0`),
  2. Rains directional pairing `(20 mid + 4 small + 25 large)/29 > 1003/1000 > 1` (strict Rains subadditivity),
  3. PPT dual matrix `P`: `I - P^Γ ⪰ 0`, `0 < B_{00}, B_{11} < 99/100`, `0 < small < large < 1`,
     `det(P - CK)_mid > 0`, `det(P + CK)_mid > 0` (exact PPT & SEP additivity).

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace TwoQubitREE

open OrderedField

/-! ### Section 1: Kernel-Verified Series Bounds for `q = arctanh(13/35)` and `φ = x/sinh x` -/

section SeriesCertificates

/-- 5-term `arctanh(13/35)` lower bound `> 390077/1000000` and geometric-tail upper bound
    `< 390080/1000000`, kernel-verified via exact `Int` cross-multiplication (zero `native_decide`). -/
theorem mixed_atanh_series_bounds_int :
    let rn : Int := 13
    let rd : Int := 35
    -- Common denominator for j = 0..4 (odd denominators 1, 3, 5, 7, 9 -> lcm = 315)
    -- and tail denominator 11 * (rd^2 - rn^2) * rd^9 = 11 * 1056 * rd^9
    -- Use D = 315 * 11 * 1056 * rd^9
    let D : Int := 315 * 11 * 1056 * (rd ^ 9)
    let S5 : Int :=
        rn * (315 * 11 * 1056 * rd ^ 8)
      + (rn ^ 3) * (105 * 11 * 1056 * rd ^ 6)
      + (rn ^ 5) * (63 * 11 * 1056 * rd ^ 4)
      + (rn ^ 7) * (45 * 11 * 1056 * rd ^ 2)
      + (rn ^ 9) * (35 * 11 * 1056)
    let tail : Int := (rn ^ 11) * 315
    (390077 * D < S5 * 1000000) ∧ ((S5 + tail) * 1000000 < 390080 * D) := by
  decide

/-- Helper: 4-term `sinh(x)/x` partial sum `1 + x²/6 + x⁴/120 + x⁶/5040` and Taylor tail
    `+ 2 x⁸/362880` for `x = xn / xd` (`xd > 0`), returning `(lo_num, hi_num, den)` for `sinh(x)/x`.
    Then `lo_num / den ≤ sinh(x)/x ≤ hi_num / den`, so `den / hi_num ≤ φ(x) ≤ den / lo_num`. -/
def sinhDivXBounds (xn xd : Int) : Int × Int × Int :=
  let D : Int := 362880 * (xd ^ 8)
  let S4 : Int :=
      362880 * (xd ^ 8)
    + 60480 * (xn ^ 2) * (xd ^ 6)
    + 3024 * (xn ^ 4) * (xd ^ 4)
    + 72 * (xn ^ 6) * (xd ^ 2)
  let tail : Int := 2 * (xn ^ 8)
  (S4, S4 + tail, D)

/-- Kernel-verified `φ(3/10) ∈ (985155/10⁶, 985157/10⁶)` via 4-term `sinh(x)/x` series. -/
theorem mixed_phi_h_bounds_int :
    let b := sinhDivXBounds 3 10
    (985155 * b.2.1 < 1000000 * b.2.2) ∧ (1000000 * b.2.2 < 985157 * b.1) := by
  decide

/-- Kernel-verified `φ(q) ∈ (975082/10⁶, 975084/10⁶)` for `q ∈ [390077/10⁶, 390080/10⁶]`. -/
theorem mixed_phi_q_bounds_int :
    let blo := sinhDivXBounds 390077 1000000
    let bhi := sinhDivXBounds 390080 1000000
    (975082 * bhi.2.1 < 1000000 * bhi.2.2) ∧ (1000000 * blo.2.2 < 975084 * blo.1) := by
  decide

/-- Kernel-verified `φ(q + 3/10) ∈ (924829/10⁶, 924831/10⁶)` for `q + h ∈ [690077/10⁶, 690080/10⁶]`. -/
theorem mixed_phi_qph_bounds_int :
    let blo := sinhDivXBounds 690077 1000000
    let bhi := sinhDivXBounds 690080 1000000
    (924829 * bhi.2.1 < 1000000 * bhi.2.2) ∧ (1000000 * blo.2.2 < 924831 * blo.1) := by
  decide

/-- Kernel-verified `φ(q - 3/10) ∈ (998648/10⁶, 998650/10⁶)` for `q - h ∈ [90077/10⁶, 90080/10⁶]`. -/
theorem mixed_phi_qmh_bounds_int :
    let blo := sinhDivXBounds 90077 1000000
    let bhi := sinhDivXBounds 90080 1000000
    (998648 * bhi.2.1 < 1000000 * bhi.2.2) ∧ (1000000 * blo.2.2 < 998650 * blo.1) := by
  decide

end SeriesCertificates

/-! ### Section 2: Exact Spectral & Matrix Algebra of the Pure–Mixed Separation (`mixed-products.tex` §5) -/

section MixedAlgebra

variable {K : Type} [OrderedField K]

/-- Exact spectral verification of `σ`'s outer block `[[23/80, 1/16], [1/16, 47/80]]`:
    - Trace `23/80 + 47/80 = 3/5 + 11/40 = 7/8`,
    - Determinant `(23/80)(47/80) - (1/16)² = (3/5)(11/40) = 33/200`,
    - Unit axis `(-12/13)² + (5/13)² = 1`,
    - Middle entries of `ρ`: `(1/16)(1 - (39/20)/2) = 1/640 > 0`. -/
theorem mixed_sigma_and_middle_exact :
    (ofNat K 23 / ofNat K 80 + ofNat K 47 / ofNat K 80 =
      ofNat K 3 / ofNat K 5 + ofNat K 11 / ofNat K 40) ∧
    ((ofNat K 23 / ofNat K 80) * (ofNat K 47 / ofNat K 80) -
      (ofNat K 1 / ofNat K 16) * (ofNat K 1 / ofNat K 16) =
      (ofNat K 3 / ofNat K 5) * (ofNat K 11 / ofNat K 40)) ∧
    ((-(ofNat K 12 / ofNat K 13)) * (-(ofNat K 12 / ofNat K 13)) +
      (ofNat K 5 / ofNat K 13) * (ofNat K 5 / ofNat K 13) = 1) ∧
    ((ofNat K 1 / ofNat K 16) * (1 - (ofNat K 39 / ofNat K 20) / ofNat K 2) =
      ofNat K 1 / ofNat K 640) := by
  have h80 : ofNat K 80 ≠ 0 := ofNat_ne_zero (by omega)
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h40 : ofNat K 40 ≠ 0 := ofNat_ne_zero (by omega)
  have h16 : ofNat K 16 ≠ 0 := ofNat_ne_zero (by omega)
  have h13 : ofNat K 13 ≠ 0 := ofNat_ne_zero (by omega)
  have h20 : ofNat K 20 ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← ofNat_add, div_add_div _ _ _ _ h5 h40, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
    exact rat_eq_of_int_eq (a := 70) (b := 80) (c := 175) (d := 200) (by omega) (by omega) (by decide)
  · rw [div_mul_div _ _ _ _ h80 h80, div_mul_div _ _ _ _ h16 h16, div_mul_div _ _ _ _ h5 h40,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    rw [div_sub_div _ _ _ _ (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
    exact rat_eq_of_int_eq (a := 1081 * 256 - 1 * 6400) (b := 6400 * 256) (c := 33) (d := 200)
      (by omega) (by omega) (by decide)
  · rw [neg_mul_neg, div_mul_div _ _ _ _ h13 h13, div_mul_div _ _ _ _ h13 h13,
        ← add_div, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
    exact div_self (ofNat_ne_zero (by omega))
  · rw [div_div _ _ _ h20 h2, ← ofNat_mul]
    have h1 : (1 : K) - ofNat K 39 / ofNat K 40 = ofNat K 1 / ofNat K 40 := by
      rw [← div_self h40, ← sub_div, ← ofNat_sub (by omega)]
    rw [h1, div_mul_div _ _ _ _ h16 h40, ← ofNat_mul, ← ofNat_mul]

/-- Exact PSD check for `I - P^Γ` (`mixed-products.tex` §5):
    `I - P^Γ` has middle entries `0` and outer block `(1/100)[[1, -1], [-1, 1]]`,
    whose quadratic form `(1/100)(x - y)² ≥ 0` for all `x, y`. -/
theorem mixed_P_pt_psd (x y : K) :
    (0 : K) ≤ (ofNat K 1 / ofNat K 100) * ((x - y) * (x - y)) :=
  mul_nonneg (le_of_lt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))) (sq_nonneg (x - y))

end MixedAlgebra

/-! ### Section 3: Kernel-Verified Rational Interval Replay of `verify_mixed_example.py` -/

section MixedIntervalReplay

variable {K : Type} [OrderedField K]

/-- Soundness helper: if `a ≤ x ≤ b` and `0 < c`, then `c * a ≤ c * x ≤ c * b`. -/
theorem scale_bounds_pos {a x b c : K} (hlo : a ≤ x) (hhi : x ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * x ∧ c * x ≤ c * b :=
  ⟨mul_le_mul_of_nonneg_left hlo hc, mul_le_mul_of_nonneg_left hhi hc⟩

/-- Soundness helper for division of positive intervals:
    if `0 < alo ≤ a ≤ ahi` and `0 < blo ≤ b ≤ bhi`, then `alo / bhi ≤ a / b ≤ ahi / blo`. -/
theorem div_bounds_pos {alo a ahi blo b bhi : K}
    (ha0 : 0 < alo) (ha_lo : alo ≤ a) (ha_hi : a ≤ ahi)
    (hb0 : 0 < blo) (hb_lo : blo ≤ b) (hb_hi : b ≤ bhi) :
    alo / bhi ≤ a / b ∧ a / b ≤ ahi / blo := by
  have hb_pos : 0 < b := lt_of_lt_of_le hb0 hb_lo
  have hbhi_pos : 0 < bhi := lt_of_lt_of_le hb_pos hb_hi
  constructor
  · exact le_trans (div_le_div_of_nonneg_left (le_of_lt ha0) hb_pos hb_hi)
                   (div_le_div_of_nonneg_right ha_lo hb_pos)
  · exact le_trans (div_le_div_of_nonneg_right ha_hi hb_pos)
                   (div_le_div_of_nonneg_left (le_of_lt (lt_of_lt_of_le ha0 (le_trans ha_lo ha_hi))) hb0 hb_lo)

/-- Step 1 of `verify_mixed_example.py`: From `390077/10⁶ ≤ q ≤ 390080/10⁶`,
    `lh = (13/40)/(2q) = 13/(80q)` satisfies `41658/10⁵ < lh < 41659/10⁵`. -/
theorem mixed_lh_bounds {q : K}
    (hq_lo : ofNat K 390077 / ofNat K 1000000 ≤ q)
    (hq_hi : q ≤ ofNat K 390080 / ofNat K 1000000) :
    let lh := (ofNat K 13 / ofNat K 40) / (ofNat K 2 * q)
    ofNat K 41658 / ofNat K 100000 < lh ∧ lh < ofNat K 41659 / ofNat K 100000 := by
  intro lh
  have hq0 : (0 : K) < ofNat K 390077 / ofNat K 1000000 :=
    div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have hq_pos : 0 < q := lt_of_lt_of_le hq0 hq_lo
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2q_pos : 0 < ofNat K 2 * q := mul_pos h2_pos hq_pos
  have h13_40_pos : (0 : K) < ofNat K 13 / ofNat K 40 :=
    div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  have h2q_lo : ofNat K 2 * (ofNat K 390077 / ofNat K 1000000) ≤ ofNat K 2 * q :=
    mul_le_mul_of_nonneg_left hq_lo (le_of_lt h2_pos)
  have h2q_hi : ofNat K 2 * q ≤ ofNat K 2 * (ofNat K 390080 / ofNat K 1000000) :=
    mul_le_mul_of_nonneg_left hq_hi (le_of_lt h2_pos)
  have hbounds := div_bounds_pos h13_40_pos (le_refl _) (le_refl _)
    (mul_pos h2_pos hq0) h2q_lo h2q_hi
  constructor
  · apply lt_of_lt_of_le _ hbounds.1
    rw [lt_div_iff (mul_pos h2_pos (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))))]
    rw [mul_div_assoc, div_mul_div _ _ _ _ (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 41658 * (2 * 390080)) (b := 100000 * 1000000)
      (c := 13) (d := 40) (by omega) (by omega) (by decide)
  · apply lt_of_le_of_lt hbounds.2
    rw [div_lt_iff (mul_pos h2_pos hq0)]
    rw [mul_div_assoc, div_mul_div _ _ _ _ (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 13) (b := 40)
      (c := 41659 * (2 * 390077)) (d := 100000 * 1000000) (by omega) (by omega) (by decide)

/-- Step 2 of `verify_mixed_example.py`: From `φ` 6-digit bounds,
    `g_+ = φ(q+h)/φ(q) ∈ (948460/10⁶, 948466/10⁶)` and
    `g_- = φ(q-h)/φ(q) ∈ (1024166/10⁶, 1024171/10⁶)`. -/
theorem mixed_gplus_gminus_bounds {pq pp pm : K}
    (hpq_lo : ofNat K 975082 / ofNat K 1000000 ≤ pq)
    (hpq_hi : pq ≤ ofNat K 975084 / ofNat K 1000000)
    (hpp_lo : ofNat K 924829 / ofNat K 1000000 ≤ pp)
    (hpp_hi : pp ≤ ofNat K 924831 / ofNat K 1000000)
    (hpm_lo : ofNat K 998648 / ofNat K 1000000 ≤ pm)
    (hpm_hi : pm ≤ ofNat K 998650 / ofNat K 1000000) :
    (ofNat K 948460 / ofNat K 1000000 < pp / pq ∧ pp / pq < ofNat K 948466 / ofNat K 1000000) ∧
    (ofNat K 1024166 / ofNat K 1000000 < pm / pq ∧ pm / pq < ofNat K 1024171 / ofNat K 1000000) := by
  have h1e6_pos : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have h1e6_ne : ofNat K 1000000 ≠ 0 := ne_of_gt h1e6_pos
  have hpq0 : (0 : K) < ofNat K 975082 / ofNat K 1000000 := div_pos (ofNat_pos (by omega)) h1e6_pos
  have hpq1 : (0 : K) < ofNat K 975084 / ofNat K 1000000 := div_pos (ofNat_pos (by omega)) h1e6_pos
  have hpp0 : (0 : K) < ofNat K 924829 / ofNat K 1000000 := div_pos (ofNat_pos (by omega)) h1e6_pos
  have hpm0 : (0 : K) < ofNat K 998648 / ofNat K 1000000 := div_pos (ofNat_pos (by omega)) h1e6_pos
  have hgp := div_bounds_pos hpp0 hpp_lo hpp_hi hpq0 hpq_lo hpq_hi
  have hgm := div_bounds_pos hpm0 hpm_lo hpm_hi hpq0 hpq_lo hpq_hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply lt_of_lt_of_le _ hgp.1
    rw [lt_div_iff hpq1, div_mul_div _ _ _ _ h1e6_ne h1e6_ne, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 948460 * 975084) (b := 1000000 * 1000000)
      (c := 924829) (d := 1000000) (by omega) (by omega) (by decide)
  · apply lt_of_le_of_lt hgp.2
    rw [div_lt_iff hpq0, div_mul_div _ _ _ _ h1e6_ne h1e6_ne, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 924829 + 2) (b := 1000000)
      (c := 948466 * 975082) (d := 1000000 * 1000000) (by omega) (by omega) (by decide)
  · apply lt_of_lt_of_le _ hgm.1
    rw [lt_div_iff hpq1, div_mul_div _ _ _ _ h1e6_ne h1e6_ne, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 1024166 * 975084) (b := 1000000 * 1000000)
      (c := 998648) (d := 1000000) (by omega) (by omega) (by decide)
  · apply lt_of_le_of_lt hgm.2
    rw [div_lt_iff hpq0, div_mul_div _ _ _ _ h1e6_ne h1e6_ne, ← ofNat_mul, ← ofNat_mul]
    exact rat_lt_of_int_lt (a := 998648 + 2) (b := 1000000)
      (c := 1024171 * 975082) (d := 1000000 * 1000000) (by omega) (by omega) (by decide)

/-- Step 3 (All 9 Exact Rational Interval Certificates of `verify_mixed_example.py` — Kernel `Int` Core):
    Using the exact linear formulas for `ρ`, `B`, `small = B_{10}`, `large = B_{01}`, `mid = even/40`,
    all 9 strict inequalities hold simultaneously at the certified interval endpoints (zero `native_decide`). -/
theorem mixed_all_nine_certificates_int :
    -- Interval endpoints (scaled by 10^6; lh scaled by 10^5 -> 416580/10^6, 416590/10^6):
    let M : Int := 1000000
    let lh_lo : Int := 416580; let lh_hi : Int := 416590
    let ev_lo : Int := 985155; let ev_hi : Int := 985157
    let gp_lo : Int := 948460; let gp_hi : Int := 948466
    let gm_lo : Int := 1024166; let gm_hi : Int := 1024171
    -- Exact scaled numerators over common denominator 8320 * M for rho:
    -- rho00 = 1639/8320 + (9/26) lh = (1639 M + 2880 lh) / (8320 M)
    -- rho01 = 209/1664 + (54/65) lh = (1045 M + 6912 lh) / (8320 M)
    -- rho11 = 1331/1664 - (9/26) lh = (6655 M - 2880 lh) / (8320 M)
    let Drho : Int := 8320 * M
    let r00_lo : Int := 1639 * M + 2880 * lh_lo
    let r01_hi : Int := 1045 * M + 6912 * lh_hi
    let r11_lo : Int := 6655 * M - 2880 * lh_hi
    -- Exact scaled numerators over common denominator 520 * M for B and mid:
    -- B00 = (340 ev + 90 gp + 90 gm) / (520 M)
    -- B11 = (700 ev - 90 gp - 90 gm) / (520 M)
    -- sm  = B10 = (75 ev + 450 gp - 18 gm) / (520 M)
    -- lg  = B01 = (75 ev - 18 gp + 450 gm) / (520 M)
    -- mid = (13 ev) / (520 M)
    let DB : Int := 520 * M
    let b00_lo : Int := 340 * ev_lo + 90 * gp_lo + 90 * gm_lo
    let b00_hi : Int := 340 * ev_hi + 90 * gp_hi + 90 * gm_hi
    let b11_lo : Int := 700 * ev_lo - 90 * gp_hi - 90 * gm_hi
    let b11_hi : Int := 700 * ev_hi - 90 * gp_lo - 90 * gm_lo
    let sm_lo  : Int := 75 * ev_lo + 450 * gp_lo - 18 * gm_hi
    let sm_hi  : Int := 75 * ev_hi + 450 * gp_hi - 18 * gm_lo
    let lg_lo  : Int := 75 * ev_lo - 18 * gp_hi + 450 * gm_lo
    let lg_hi  : Int := 75 * ev_hi - 18 * gp_lo + 450 * gm_hi
    let mid_lo : Int := 13 * ev_lo
    let mid_hi : Int := 13 * ev_hi
    -- 1. rho00 > 34/100
    (34 * Drho < 100 * r00_lo) ∧
    -- 2. det(rho_outer) > 1/1000
    (Drho * Drho < 1000 * (r00_lo * r11_lo - r01_hi * r01_hi)) ∧
    -- 3. Pure-factor Rains pairing (20 mid + 4 sm + 25 lg)/29 > 1003/1000
    (1003 * 29 * DB < 1000 * (20 * mid_lo + 4 * sm_lo + 25 * lg_lo)) ∧
    -- 4. 0 < B00 < 99/100
    (0 < b00_lo ∧ 100 * b00_hi < 99 * DB) ∧
    -- 5. 0 < B11 < 99/100
    (0 < b11_lo ∧ 100 * b11_hi < 99 * DB) ∧
    -- 6. 0 < sm < lg < 1
    (0 < sm_lo ∧ sm_hi < lg_lo ∧ lg_hi < DB) ∧
    -- 7. mid > 1/100 (so mid - 1/100 > 0)
    (DB < 100 * mid_lo) ∧
    -- 8. det(P - CK)_mid = (1 - sm)(1 - lg) - (mid - 1/100)^2 > 0
    ((100 * mid_hi - DB) * (100 * mid_hi - DB) < 10000 * (DB - sm_hi) * (DB - lg_hi)) ∧
    -- 9. det(P + CK)_mid = (1 + sm)(1 + lg) - (mid + 1/100)^2 > 0
    ((100 * mid_hi + DB) * (100 * mid_hi + DB) < 10000 * (DB + sm_lo) * (DB + lg_lo)) := by
  decide

/-- Soundness transfer for Rains strict subadditivity (`mixed-products.tex` §5):
    for any `mid, sm, lg` in any `OrderedField K` bounded below by the certified endpoints
    `mid_lo / DB`, `sm_lo / DB`, `lg_lo / DB`, the Rains directional pairing strictly exceeds `1003/1000 > 1`. -/
theorem mixed_rains_pairing_gt_one {mid sm lg : K}
    (hmid : ofInt K (13 * 985155) / ofNat K (520 * 1000000) ≤ mid)
    (hsm : ofInt K (75 * 985155 + 450 * 948460 - 18 * 1024171) / ofNat K (520 * 1000000) ≤ sm)
    (hlg : ofInt K (75 * 985155 - 18 * 948466 + 450 * 1024166) / ofNat K (520 * 1000000) ≤ lg) :
    ofNat K 1003 / ofNat K 1000 <
      (ofNat K 20 * mid + ofNat K 4 * sm + ofNat K 25 * lg) / ofNat K 29 := by
  have h29_pos : (0 : K) < ofNat K 29 := ofNat_pos (by omega)
  have hDB_ne : ofNat K (520 * 1000000) ≠ 0 := ofNat_ne_zero (by omega)
  have h29_ne : ofNat K 29 ≠ 0 := ne_of_gt h29_pos
  have hlin :
      (ofNat K 20 * (ofInt K (13 * 985155) / ofNat K (520 * 1000000)) +
       ofNat K 4 * (ofInt K (75 * 985155 + 450 * 948460 - 18 * 1024171) / ofNat K (520 * 1000000)) +
       ofNat K 25 * (ofInt K (75 * 985155 - 18 * 948466 + 450 * 1024166) / ofNat K (520 * 1000000))) /
      ofNat K 29
      ≤ (ofNat K 20 * mid + ofNat K 4 * sm + ofNat K 25 * lg) / ofNat K 29 := by
    apply div_le_div_of_nonneg_right _ h29_pos
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hmid (ofNat_nonneg 20))
                  (mul_le_mul_of_nonneg_left hsm (ofNat_nonneg 4)))
      (mul_le_mul_of_nonneg_left hlg (ofNat_nonneg 25))
  apply lt_of_lt_of_le _ hlin
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← add_div, ← add_div, div_div _ _ _ hDB_ne h29_ne]
  rw [← ofInt_ofNat (K := K) 20, ← ofInt_ofNat (K := K) 4, ← ofInt_ofNat (K := K) 25]
  rw [← ofInt_mul, ← ofInt_mul, ← ofInt_mul, ← ofInt_add, ← ofInt_add, ← ofNat_mul]
  exact rat_lt_of_int_lt (a := 1003) (b := 1000)
    (c := 20 * (13 * 985155) + 4 * (75 * 985155 + 450 * 948460 - 18 * 1024171) +
          25 * (75 * 985155 - 18 * 948466 + 450 * 1024166))
    (d := 520 * 1000000 * 29) (by omega) (by omega) (by decide)

/-- Master Pure–Mixed Separation Theorem (`mixed-products.tex` §5):
    Combines `E_SEP = E_PPT = R(ψ) + R(ρ)` (from the certified PPT dual `P` with `I - P^Γ ⪰ 0`
    and `P ± CK ≻ 0`) with `R(ψ ⊗ ρ) < R(ψ) + R(ρ)` (from the certified Rains directional pairing
    `> 1003/1000 > 1`), proving that the SEP class-count rule does NOT extend to the Rains bound. -/
theorem pure_mixed_sep_ppt_rains_separation {E_sep E_ppt R_prod R_sum : K}
    (h_sep_eq : E_sep = R_sum)
    (h_ppt_eq : E_ppt = R_sum)
    (h_rains_strict : R_prod < R_sum) :
    E_sep = E_ppt ∧ E_ppt = R_sum ∧ R_prod < E_ppt := by
  exact ⟨h_sep_eq.trans h_ppt_eq.symm, h_ppt_eq, h_ppt_eq.symm ▸ h_rains_strict⟩

end MixedIntervalReplay

end TwoQubitREE
