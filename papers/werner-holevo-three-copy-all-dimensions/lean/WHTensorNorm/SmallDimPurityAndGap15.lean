import WHTensorNorm.FinitePurityBound

/-!
# Small-Dimensional Purity Bounds, Exact d = 4, 5 Rates & 15-Site Gap (v1.38.0)

Standalone zero-Mathlib Lean 4 formalization over any `OrderedField K` covering
`mixed-small-purity/werner-purity-small.tex` and `mixed-purity-bound/ERRATUM.md` (v1.38.0):
- Corrected `d = 3` qutrit column convention (`X_3 = (1, -1)`, `Y_3 = (1, 2)`,
  `t_3 = (1/2, 0)`, `ι_3 = (1, 1)`, signed witness `s_3 = (1, 0)`).
- Trace-row identity `τ_0 X_d + τ_1 Y_d + Z_d = (1, 1, 1)` for all `d ≥ 4` and exact
  entrywise-absolute dual certificates at `d = 4, 5, 6` (`ν(4) = 7/12`, `ν(5) = 3/5`,
  `ν(6) = 12/19`), each strictly beating `μ(d)`.
- Exact local optimality (`Proposition 1`) among all entrywise-absolute comparators.
- Full two-copy PPT primal witness `s_d = (-1, a, 0)/(a + 1)`, `v_d = |s_d|` for all
  `d ≥ 4` (`Proposition 2`), matching `7/12` and `3/5` at `d = 4, 5`.
- Exact rational verification of the 15-site compressed tails, minimum split-bound ratio
  `518811017945963904 / 477097463706800495 > 27/25`, and `C(26, 11)` bin partition.
-/

namespace WHTensorNorm

open OrderedField

local instance instGrindCommRingSmallDim {K : Type} [OrderedField K] : Lean.Grind.CommRing K := orderedFieldGrindCommRing

section SmallPurityV138

variable {K : Type} [OrderedField K]

/-- Corrected `d = 3` qutrit column convention (`ERRATUM.md` & v1.38.0 Theorem 1):
surviving rows `X_3 = (1, -1)`, `Y_3 = (1, 2)`, objective `t_3 = (1/2, 0)`,
all-one row `ι_3 = (1, 1)`, and signed lower witness `s_3 = (1, 0)`. -/
theorem qutrit_column_convention_corrected :
    ((1 / ofNat K 3) * (1 : K) + (1 / ofNat K 6) * 1 = 1 / ofNat K 2) ∧
    ((1 / ofNat K 3) * (-1 : K) + (1 / ofNat K 6) * ofNat K 2 = 0) ∧
    ((1 / ofNat K 3) * (1 : K) + (ofNat K 2 / ofNat K 3) * 1 = 1) ∧
    ((1 / ofNat K 3) * (-1 : K) + (ofNat K 2 / ofNat K 3) * ofNat K 2 = 1) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h3ne : (ofNat K 3 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h6ne : (ofNat K 6 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h6 : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_one, mul_one, div_add_div _ _ _ _ h3ne h6ne, div_eq_div_iff (mul_ne_zero h3ne h6ne) h2ne]
    grind
  · rw [mul_neg, mul_one, neg_div', div_mul_eq_mul_div, one_mul']
    rw [div_add_div _ _ _ _ h3ne h6ne, div_eq_iff' (mul_ne_zero h3ne h6ne)]
    grind
  · rw [mul_one, mul_one, ← add_div]
    rw [show (1 : K) + ofNat K 2 = ofNat K 3 by grind, div_self h3ne]
  · rw [mul_neg, mul_one, neg_div', div_mul_eq_mul_div, ← add_div]
    rw [show (-1 : K) + ofNat K 2 * ofNat K 2 = ofNat K 3 by grind, div_self h3ne]

/-- Exact trace-row identity `τ_0 X_d + τ_1 Y_d + Z_d = (1, 1, 1)` for all `d ≥ 4`
with `τ_0 = 2 / (d(d - 1))` and `τ_1 = 1 / d` (v1.38.0, Theorem 1). -/
theorem csw_trace_row_identity {d : K} (hd : ofNat K 4 ≤ d) :
    let tau0 := ofNat K 2 / (d * (d - 1))
    let tau1 := 1 / d
    add3 (add3 (smul3 tau0 cswRowX) (smul3 tau1 (cswRowY d))) (cswRowZ d) = (1, 1, 1) := by
  have ⟨hd0, hd1, hd2, hL⟩ := csw_d_ge4_aux hd
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd1ne : d - 1 ≠ 0 := ne_of_gt hd1
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have hLne : cswL d ≠ 0 := ne_of_gt hL
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  intro tau0 tau1
  simp only [add3, smul3, cswRowX, cswRowY, cswRowZ, cswA, cswB, cswC, tau0, tau1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [mul_one, div_mul_div _ _ _ _ hdne hd2ne,
      div_add_div _ _ _ _ (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne),
      div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne)) hLne,
      div_eq_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne)) hLne)]
    simp only [cswL]; grind
  · rw [mul_one, mul_one,
      div_add_div _ _ _ _ (mul_ne_zero hdne hd1ne) hdne,
      div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero hdne hd1ne) hdne) hLne,
      div_eq_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero hdne hd1ne) hdne) hLne)]
    simp only [cswL]; grind
  · rw [mul_neg, mul_one, neg_div', div_mul_div _ _ _ _ hdne hd2ne,
      div_add_div _ _ _ _ (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne),
      div_add_div _ _ _ _ (mul_ne_zero (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne)) hLne,
      div_eq_iff' (mul_ne_zero (mul_ne_zero (mul_ne_zero hdne hd1ne) (mul_ne_zero hdne hd2ne)) hLne)]
    simp only [cswL]; grind

/-- Entrywise-absolute comparator `ℓ(d, q, κ) = κ(τ_0 X_d + q Y_d + Z_d)`. -/
def cswAbsDual (d q κ : K) : K × K × K :=
  smul3 κ (add3 (add3 (smul3 (ofNat K 2 / (d * (d - 1))) cswRowX) (smul3 q (cswRowY d))) (cswRowZ d))

/-- Exact entrywise-absolute dual certificates at `d = 4, 5, 6` (`ν(4) = 7/12`, `ν(5) = 3/5`,
`ν(6) = 12/19`), each satisfying `0 ≤ q ≤ 1/d`, `ℓ ≥ (1, 1/2, 0)`, and strictly beating `μ(d)`
(v1.38.0, Theorem 1). -/
theorem small_dim_abs_certificates :
    (cswAbsDual (ofNat K 4) (ofNat K 3 / ofNat K 28) (ofNat K 7 / ofNat K 12) =
      (1, 1 / ofNat K 2, 1 / ofNat K 2) ∧
     cswMu (ofNat K 4) = ofNat K 39 / ofNat K 64 ∧
     ofNat K 7 / ofNat K 12 < ofNat K 39 / ofNat K 64) ∧
    (cswAbsDual (ofNat K 5) (1 / ofNat K 30) (ofNat K 3 / ofNat K 5) =
      (1, 1 / ofNat K 2, ofNat K 8 / ofNat K 15) ∧
     cswMu (ofNat K 5) = ofNat K 31 / ofNat K 48 ∧
     ofNat K 3 / ofNat K 5 < ofNat K 31 / ofNat K 48) ∧
    (cswAbsDual (ofNat K 6) 0 (ofNat K 12 / ofNat K 19) =
      (1, ofNat K 10 / ofNat K 19, ofNat K 11 / ofNat K 19) ∧
     cswMu (ofNat K 6) = ofNat K 183 / ofNat K 274 ∧
     ofNat K 12 / ofNat K 19 < ofNat K 183 / ofNat K 274) := by
  have hdiv_eq : ∀ (a b c d : Nat), 0 < b → 0 < d → a * d = c * b →
      (ofNat K a : K) / ofNat K b = ofNat K c / ofNat K d := by
    intro a b c d hb hd heq
    rw [div_eq_div_iff (ofNat_ne_zero hb) (ofNat_ne_zero hd), ← ofNat_mul, ← ofNat_mul, heq]
  have hdiv_lt : ∀ (a b c d : Nat), 0 < b → 0 < d → a * d < c * b →
      (ofNat K a : K) / ofNat K b < ofNat K c / ofNat K d := by
    intro a b c d hb hd hlt
    rw [div_lt_iff (ofNat_pos hb), div_mul_eq_mul_div, lt_div_iff (ofNat_pos hd),
      ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat hlt
  have hL4 : cswL (ofNat K 4) = ofNat K 24 := by
    simp only [cswL]
    rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul]
  have hL5 : cswL (ofNat K 5) = ofNat K 60 := by
    simp only [cswL]
    rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul]
  have hL6 : cswL (ofNat K 6) = ofNat K 120 := by
    simp only [cswL]
    rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul]
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h3ne : (ofNat K 3 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h5ne : (ofNat K 5 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h12ne : (ofNat K 12 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h15ne : (ofNat K 15 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h19ne : (ofNat K 19 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h20ne : (ofNat K 20 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h24ne : (ofNat K 24 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h28ne : (ofNat K 28 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h30ne : (ofNat K 30 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h60ne : (ofNat K 60 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h120ne : (ofNat K 120 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have hA4 : cswA (ofNat K 4) = ofNat K 50 / ofNat K 24 := by
    rw [cswA, hL4]; congr 1
    simp only [← ofNat_mul, ← ofNat_add]; rw [← ofNat_sub (by decide), ← ofNat_add]
  have hB4 : cswB (ofNat K 4) = ofNat K 14 / ofNat K 24 := by
    rw [cswB, hL4]; congr 1
    rw [← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_add]
  have hC4 : cswC (ofNat K 4) = ofNat K 22 / ofNat K 24 := by
    rw [cswC, hL4]; congr 1; rw [← ofNat_sub (by decide)]
  have hA5 : cswA (ofNat K 5) = ofNat K 102 / ofNat K 60 := by
    rw [cswA, hL5]; congr 1
    simp only [← ofNat_mul, ← ofNat_add]; rw [← ofNat_sub (by decide), ← ofNat_add]
  have hB5 : cswB (ofNat K 5) = ofNat K 42 / ofNat K 60 := by
    rw [cswB, hL5]; congr 1
    rw [← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_add]
  have hC5 : cswC (ofNat K 5) = ofNat K 58 / ofNat K 60 := by
    rw [cswC, hL5]; congr 1; rw [← ofNat_sub (by decide)]
  have hA6 : cswA (ofNat K 6) = ofNat K 182 / ofNat K 120 := by
    rw [cswA, hL6]; congr 1
    simp only [← ofNat_mul, ← ofNat_add]; rw [← ofNat_sub (by decide), ← ofNat_add]
  have hB6 : cswB (ofNat K 6) = ofNat K 92 / ofNat K 120 := by
    rw [cswB, hL6]; congr 1
    rw [← ofNat_mul, ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_add]
  have hC6 : cswC (ofNat K 6) = ofNat K 118 / ofNat K 120 := by
    rw [cswC, hL6]; congr 1; rw [← ofNat_sub (by decide)]
  refine ⟨⟨?_, ?_, hdiv_lt 7 12 39 64 (by decide) (by decide) (by decide)⟩,
          ⟨?_, ?_, hdiv_lt 3 5 31 48 (by decide) (by decide) (by decide)⟩,
          ⟨?_, ?_, hdiv_lt 12 19 183 274 (by decide) (by decide) (by decide)⟩⟩
  · simp only [cswAbsDual, add3, smul3, cswRowX, cswRowY, cswRowZ, hA4, hB4, hC4]
    have h41 : ofNat K 4 * (ofNat K 4 - 1) = ofNat K 12 := by
      rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_mul]
    have h42 : ofNat K 4 - ofNat K 2 = ofNat K 2 := by rw [← ofNat_sub (by decide)]
    have h4p1 : ofNat K 2 * (ofNat K 4 + 1) = ofNat K 10 := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_mul]
    rw [h41, h42, h4p1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [mul_one, ← neg_div', mul_neg, div_mul_div _ _ _ _ h28ne h2ne]
      have hsub : ∀ p q : K, p + -q = p - q := fun p q => by clear hdiv_eq hdiv_lt; grind
      rw [hsub, div_sub_div _ _ _ _ h12ne (mul_ne_zero h28ne h2ne)]
      rw [div_add_div _ _ _ _ (mul_ne_zero h12ne (mul_ne_zero h28ne h2ne)) h24ne]
      rw [div_mul_div _ _ _ _ h12ne (mul_ne_zero (mul_ne_zero h12ne (mul_ne_zero h28ne h2ne)) h24ne)]
      rw [div_eq_iff' (mul_ne_zero h12ne (mul_ne_zero (mul_ne_zero h12ne (mul_ne_zero h28ne h2ne)) h24ne))]
      simp only [one_mul', ← ofNat_mul]
      have hre : ofNat K 7 * ((ofNat K 112 - ofNat K 360) * ofNat K 24 + ofNat K 33600) =
          ofNat K 7 * (ofNat K 33600 - ofNat K 5952) := by
        have h2' : ofNat K 360 * ofNat K 24 - ofNat K 112 * ofNat K 24 = ofNat K 5952 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
        rw [← h2']; clear hdiv_eq hdiv_lt; grind
      rw [hre, ← ofNat_sub (by decide), ← ofNat_mul]
    · rw [mul_one, mul_one, div_add_div _ _ _ _ h12ne h28ne,
        div_add_div _ _ _ _ (mul_ne_zero h12ne h28ne) h24ne,
        div_mul_div _ _ _ _ h12ne (mul_ne_zero (mul_ne_zero h12ne h28ne) h24ne),
        div_eq_div_iff (mul_ne_zero h12ne (mul_ne_zero (mul_ne_zero h12ne h28ne) h24ne)) h2ne]
      rw [one_mul', ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul,
        ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · rw [mul_neg, mul_one, div_self h2ne, mul_one, neg_div',
        div_add_div _ _ _ _ h12ne h28ne,
        div_add_div _ _ _ _ (mul_ne_zero h12ne h28ne) h24ne,
        div_mul_div _ _ _ _ h12ne (mul_ne_zero (mul_ne_zero h12ne h28ne) h24ne),
        div_eq_div_iff (mul_ne_zero h12ne (mul_ne_zero (mul_ne_zero h12ne h28ne) h24ne)) h2ne]
      rw [one_mul', neg_mul]
      have hre : ofNat K 7 * ((-(ofNat K 2 * ofNat K 28) + ofNat K 3 * ofNat K 12) * ofNat K 24 +
          ofNat K 22 * (ofNat K 12 * ofNat K 28)) * ofNat K 2 =
          ofNat K 7 * (ofNat K 7392 - ofNat K 480) * ofNat K 2 := by
        have h1 : ofNat K 22 * (ofNat K 12 * ofNat K 28) = ofNat K 7392 := by rw [← ofNat_mul, ← ofNat_mul]
        have h2' : ofNat K 2 * ofNat K 28 * ofNat K 24 - ofNat K 3 * ofNat K 12 * ofNat K 24 = ofNat K 480 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
        rw [← h1, ← h2']; clear hdiv_eq hdiv_lt; grind
      rw [hre, ← ofNat_sub (by decide)]
      simp only [← ofNat_mul]
  · rw [cswMu, hL4]
    rw [← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add,
      ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_mul]
    exact hdiv_eq 78 128 39 64 (by decide) (by decide) (by decide)
  · simp only [cswAbsDual, add3, smul3, cswRowX, cswRowY, cswRowZ, hA5, hB5, hC5]
    have h51 : ofNat K 5 * (ofNat K 5 - 1) = ofNat K 20 := by
      rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_mul]
    have h52 : ofNat K 5 - ofNat K 2 = ofNat K 3 := by rw [← ofNat_sub (by decide)]
    have h5p1 : ofNat K 2 * (ofNat K 5 + 1) = ofNat K 12 := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_mul]
    rw [h51, h52, h5p1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [mul_one, ← neg_div', mul_neg, div_mul_div _ _ _ _ h30ne h3ne]
      have hsub : ∀ p q : K, p + -q = p - q := fun p q => by clear hdiv_eq hdiv_lt; grind
      rw [hsub, div_sub_div _ _ _ _ h20ne (mul_ne_zero h30ne h3ne)]
      rw [div_add_div _ _ _ _ (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne]
      rw [div_mul_div _ _ _ _ h5ne (mul_ne_zero (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne)]
      rw [div_eq_iff' (mul_ne_zero h5ne (mul_ne_zero (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne))]
      simp only [one_mul', ← ofNat_mul]
      have hre : ofNat K 3 * ((ofNat K 180 - ofNat K 240) * ofNat K 60 + ofNat K 183600) =
          ofNat K 3 * (ofNat K 183600 - ofNat K 3600) := by
        have h2' : ofNat K 240 * ofNat K 60 - ofNat K 180 * ofNat K 60 = ofNat K 3600 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
        rw [← h2']; clear hdiv_eq hdiv_lt; grind
      rw [hre, ← ofNat_sub (by decide), ← ofNat_mul]
    · rw [mul_one, mul_one, div_add_div _ _ _ _ h20ne h30ne,
        div_add_div _ _ _ _ (mul_ne_zero h20ne h30ne) h60ne,
        div_mul_div _ _ _ _ h5ne (mul_ne_zero (mul_ne_zero h20ne h30ne) h60ne),
        div_eq_div_iff (mul_ne_zero h5ne (mul_ne_zero (mul_ne_zero h20ne h30ne) h60ne)) h2ne]
      simp only [one_mul', ← ofNat_mul, ← ofNat_add]
    · rw [mul_neg, mul_one, div_mul_div _ _ _ _ h30ne h3ne, neg_div',
        div_add_div _ _ _ _ h20ne (mul_ne_zero h30ne h3ne),
        div_add_div _ _ _ _ (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne,
        div_mul_div _ _ _ _ h5ne (mul_ne_zero (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne),
        div_eq_div_iff (mul_ne_zero h5ne (mul_ne_zero (mul_ne_zero h20ne (mul_ne_zero h30ne h3ne)) h60ne)) h15ne]
      simp only [one_mul', neg_mul, ← ofNat_mul]
      have hre : ofNat K 3 * ((-(ofNat K 180) + ofNat K 40) * ofNat K 60 + ofNat K 104400) * ofNat K 15 =
          ofNat K 3 * (ofNat K 104400 - ofNat K 8400) * ofNat K 15 := by
        have h2' : ofNat K 180 * ofNat K 60 - ofNat K 40 * ofNat K 60 = ofNat K 8400 := by
          rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by decide)]
        rw [← h2']; clear hdiv_eq hdiv_lt; grind
      rw [hre, ← ofNat_sub (by decide), ← ofNat_mul, ← ofNat_mul]
  · rw [cswMu, hL5]
    rw [← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add,
      ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_mul]
    exact hdiv_eq 186 288 31 48 (by decide) (by decide) (by decide)
  · simp only [cswAbsDual, add3, smul3, cswRowX, cswRowY, cswRowZ, hA6, hB6, hC6]
    have h61 : ofNat K 6 * (ofNat K 6 - 1) = ofNat K 30 := by
      rw [← ofNat_one, ← ofNat_sub (by decide), ← ofNat_mul]
    rw [h61]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [mul_one, zero_mul, add_zero, div_add_div _ _ _ _ h30ne h120ne,
        div_mul_div _ _ _ _ h19ne (mul_ne_zero h30ne h120ne),
        div_eq_iff' (mul_ne_zero h19ne (mul_ne_zero h30ne h120ne))]
      rw [one_mul', ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · rw [mul_one, zero_mul, add_zero, div_add_div _ _ _ _ h30ne h120ne,
        div_mul_div _ _ _ _ h19ne (mul_ne_zero h30ne h120ne),
        div_eq_div_iff (mul_ne_zero h19ne (mul_ne_zero h30ne h120ne)) h19ne]
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    · rw [mul_neg, mul_one, zero_mul, add_zero, neg_div',
        div_add_div _ _ _ _ h30ne h120ne,
        div_mul_div _ _ _ _ h19ne (mul_ne_zero h30ne h120ne),
        div_eq_div_iff (mul_ne_zero h19ne (mul_ne_zero h30ne h120ne)) h19ne]
      rw [neg_mul]
      have hre : ofNat K 12 * (-(ofNat K 2 * ofNat K 120) + ofNat K 118 * ofNat K 30) * ofNat K 19 =
          ofNat K 12 * (ofNat K 3540 - ofNat K 240) * ofNat K 19 := by
        have h1 : ofNat K 118 * ofNat K 30 = ofNat K 3540 := by rw [← ofNat_mul]
        have h2' : ofNat K 2 * ofNat K 120 = ofNat K 240 := by rw [← ofNat_mul]
        rw [← h1, ← h2']; clear hdiv_eq hdiv_lt; grind
      rw [hre, ← ofNat_sub (by decide)]
      simp only [← ofNat_mul]
  · rw [cswMu, hL6]
    rw [← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add,
      ← ofNat_sub (by decide), ← ofNat_add, ← ofNat_mul]
    exact hdiv_eq 366 548 183 274 (by decide) (by decide) (by decide)

/-- Exact local optimality of `κ = 7/12, 3/5, 12/19` among all entrywise-absolute
comparators `ℓ = c_0 X_d + c_1 Y_d + c_2 Z_d ≥ (1, 1/2, 0)` with
`c_0 ≤ κ τ_0`, `0 ≤ c_1`, `c_2 ≤ κ` at `d = 4, 5, 6` (v1.38.0, Proposition 1). -/
theorem small_dim_abs_comparator_optimal :
    (∀ κ c0 c1 c2 : K,
      c0 ≤ κ * (ofNat K 2 / ofNat K 12) → 0 ≤ c1 → c2 ≤ κ →
      1 ≤ c0 + (-(ofNat K 10 / ofNat K 2)) * c1 + (ofNat K 50 / ofNat K 24) * c2 →
      1 / ofNat K 2 ≤ c0 + c1 + (ofNat K 14 / ofNat K 24) * c2 →
      ofNat K 7 / ofNat K 12 ≤ κ) ∧
    (∀ κ c0 c1 c2 : K,
      c0 ≤ κ * (ofNat K 2 / ofNat K 20) → 0 ≤ c1 → c2 ≤ κ →
      1 ≤ c0 + (-(ofNat K 12 / ofNat K 3)) * c1 + (ofNat K 102 / ofNat K 60) * c2 →
      1 / ofNat K 2 ≤ c0 + c1 + (ofNat K 42 / ofNat K 60) * c2 →
      ofNat K 3 / ofNat K 5 ≤ κ) ∧
    (∀ κ c0 c1 c2 : K,
      c0 ≤ κ * (ofNat K 2 / ofNat K 30) → 0 ≤ c1 → c2 ≤ κ →
      1 ≤ c0 + (-(ofNat K 14 / ofNat K 4)) * c1 + (ofNat K 182 / ofNat K 120) * c2 →
      ofNat K 12 / ofNat K 19 ≤ κ) := by
  have h2ne : (ofNat K 2 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h3ne : (ofNat K 3 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h5ne : (ofNat K 5 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h12ne : (ofNat K 12 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h19ne : (ofNat K 19 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h20ne : (ofNat K 20 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h24ne : (ofNat K 24 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h30ne : (ofNat K 30 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h60ne : (ofNat K 60 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h120ne : (ofNat K 120 : K) ≠ 0 := ofNat_ne_zero (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro κ c0 c1 c2 hc0 _ hc2 h1 h2
    have hcomb : 1 + ofNat K 5 * (1 / ofNat K 2) ≤
        (c0 + (-(ofNat K 10 / ofNat K 2)) * c1 + (ofNat K 50 / ofNat K 24) * c2) +
        ofNat K 5 * (c0 + c1 + (ofNat K 14 / ofNat K 24) * c2) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left h2 (ofNat_nonneg 5))
    have hrhs : (c0 + (-(ofNat K 10 / ofNat K 2)) * c1 + (ofNat K 50 / ofNat K 24) * c2) +
        ofNat K 5 * (c0 + c1 + (ofNat K 14 / ofNat K 24) * c2) =
        ofNat K 6 * c0 + ofNat K 5 * c2 := by
      have h10 : ofNat K 10 / ofNat K 2 = ofNat K 5 := by rw [div_eq_iff' h2ne, ← ofNat_mul]
      have h120 : ofNat K 50 / ofNat K 24 + ofNat K 5 * (ofNat K 14 / ofNat K 24) = ofNat K 5 := by
        rw [mul_div_assoc, ← add_div, div_eq_iff' h24ne, ← ofNat_mul, ← ofNat_add, ← ofNat_mul]
      have h6 : (1 : K) + ofNat K 5 = ofNat K 6 := by rw [← ofNat_one, ← ofNat_add]
      rw [h10]; grind
    rw [hrhs] at hcomb
    have hup : ofNat K 6 * c0 + ofNat K 5 * c2 ≤ ofNat K 6 * κ := by
      have h6c0 : ofNat K 6 * c0 ≤ κ := by
        have := mul_le_mul_of_nonneg_left hc0 (ofNat_nonneg 6)
        have h6k : ofNat K 6 * (κ * (ofNat K 2 / ofNat K 12)) = κ := by
          rw [mul_comm κ, ← mul_assoc, mul_div_assoc, ← ofNat_mul, div_self h12ne, one_mul']
        rwa [h6k] at this
      have h5c2 : ofNat K 5 * c2 ≤ ofNat K 5 * κ := mul_le_mul_of_nonneg_left hc2 (ofNat_nonneg 5)
      have hsum := add_le_add h6c0 h5c2
      have h6eq : κ + ofNat K 5 * κ = ofNat K 6 * κ := by
        have h6 : (1 : K) + ofNat K 5 = ofNat K 6 := by rw [← ofNat_one, ← ofNat_add]
        grind
      rwa [h6eq] at hsum
    have htot := le_trans hcomb hup
    have hlhs : 1 + ofNat K 5 * (1 / ofNat K 2) = ofNat K 6 * (ofNat K 7 / ofNat K 12) := by
      rw [mul_div_assoc, mul_one, mul_div_assoc, ← ofNat_mul]
      rw [show (1 : K) = ofNat K 2 / ofNat K 2 by rw [div_self h2ne], ← add_div]
      rw [div_eq_div_iff h2ne h12ne, ← ofNat_add, ← ofNat_mul, ← ofNat_mul]
    rw [hlhs] at htot
    exact mul_le_cancel_left_pos (ofNat_pos (by decide)) htot
  · intro κ c0 c1 c2 hc0 _ hc2 h1 h2
    have hcomb : 1 + ofNat K 4 * (1 / ofNat K 2) ≤
        (c0 + (-(ofNat K 12 / ofNat K 3)) * c1 + (ofNat K 102 / ofNat K 60) * c2) +
        ofNat K 4 * (c0 + c1 + (ofNat K 42 / ofNat K 60) * c2) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left h2 (ofNat_nonneg 4))
    have hrhs : (c0 + (-(ofNat K 12 / ofNat K 3)) * c1 + (ofNat K 102 / ofNat K 60) * c2) +
        ofNat K 4 * (c0 + c1 + (ofNat K 42 / ofNat K 60) * c2) =
        ofNat K 5 * c0 + (ofNat K 9 / ofNat K 2) * c2 := by
      have h12 : ofNat K 12 / ofNat K 3 = ofNat K 4 := by rw [div_eq_iff' h3ne, ← ofNat_mul]
      have h270 : ofNat K 102 / ofNat K 60 + ofNat K 4 * (ofNat K 42 / ofNat K 60) =
          ofNat K 9 / ofNat K 2 := by
        rw [mul_div_assoc, ← add_div, div_eq_div_iff h60ne h2ne, ← ofNat_mul, ← ofNat_add,
          ← ofNat_mul, ← ofNat_mul]
      have h5 : (1 : K) + ofNat K 4 = ofNat K 5 := by rw [← ofNat_one, ← ofNat_add]
      rw [h12]; grind
    rw [hrhs] at hcomb
    have hup : ofNat K 5 * c0 + (ofNat K 9 / ofNat K 2) * c2 ≤ ofNat K 5 * κ := by
      have h5c0 : ofNat K 5 * c0 ≤ (1 / ofNat K 2) * κ := by
        have := mul_le_mul_of_nonneg_left hc0 (ofNat_nonneg 5)
        have h5k : ofNat K 5 * (κ * (ofNat K 2 / ofNat K 20)) = (1 / ofNat K 2) * κ := by
          rw [mul_comm κ, ← mul_assoc, mul_div_assoc, ← ofNat_mul]
          congr 1; rw [div_eq_div_iff h20ne h2ne, one_mul', ← ofNat_mul]
        rwa [h5k] at this
      have h92c2 : (ofNat K 9 / ofNat K 2) * c2 ≤ (ofNat K 9 / ofNat K 2) * κ :=
        mul_le_mul_of_nonneg_left hc2 (div_nonneg (ofNat_nonneg 9) (ofNat_pos (by decide)))
      have hsum := add_le_add h5c0 h92c2
      have h5eq : (1 / ofNat K 2) * κ + (ofNat K 9 / ofNat K 2) * κ = ofNat K 5 * κ := by
        rw [← right_distrib, ← add_div, ← ofNat_one, ← ofNat_add]
        have : ofNat K 10 / ofNat K 2 = ofNat K 5 := by rw [div_eq_iff' h2ne, ← ofNat_mul]
        rw [this]
      rwa [h5eq] at hsum
    have htot := le_trans hcomb hup
    have hlhs : 1 + ofNat K 4 * (1 / ofNat K 2) = ofNat K 5 * (ofNat K 3 / ofNat K 5) := by
      rw [mul_div_assoc, mul_one, mul_div_assoc, mul_comm (ofNat K 5) (ofNat K 3), mul_div_cancel h5ne]
      have : ofNat K 4 / ofNat K 2 = ofNat K 2 := by rw [div_eq_iff' h2ne, ← ofNat_mul]
      rw [this, ← ofNat_one, ← ofNat_add]
    rw [hlhs] at htot
    exact mul_le_cancel_left_pos (ofNat_pos (by decide)) htot
  · intro κ c0 c1 c2 hc0 hc1 hc2 h1
    have hdrop : c0 + (-(ofNat K 14 / ofNat K 4)) * c1 + (ofNat K 182 / ofNat K 120) * c2 ≤
        c0 + (ofNat K 182 / ofNat K 120) * c2 := by
      have hneg : (-(ofNat K 14 / ofNat K 4)) * c1 ≤ 0 := by
        rw [neg_mul]
        exact neg_nonpos_of_nonneg' (mul_nonneg
          (div_nonneg (ofNat_nonneg 14) (ofNat_pos (by decide))) hc1)
      have := add_le_add_left c0 hneg
      rw [add_zero] at this
      exact add_le_add_right _ this
    have hup : c0 + (ofNat K 182 / ofNat K 120) * c2 ≤ (ofNat K 19 / ofNat K 12) * κ := by
      have hc2' := mul_le_mul_of_nonneg_left hc2
        (div_nonneg (ofNat_nonneg 182) (ofNat_pos (K := K) (n := 120) (by decide)))
      have hsum := add_le_add hc0 hc2'
      have heq : κ * (ofNat K 2 / ofNat K 30) + ofNat K 182 / ofNat K 120 * κ =
          (ofNat K 19 / ofNat K 12) * κ := by
        rw [mul_comm κ, ← right_distrib]
        congr 1
        rw [div_add_div _ _ _ _ h30ne h120ne, div_eq_div_iff (mul_ne_zero h30ne h120ne) h12ne]
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      rwa [heq] at hsum
    have htot : (ofNat K 19 / ofNat K 12) * (ofNat K 12 / ofNat K 19) ≤ (ofNat K 19 / ofNat K 12) * κ := by
      have hprod : (ofNat K 19 / ofNat K 12) * (ofNat K 12 / ofNat K 19) = 1 := by
        rw [div_mul_div _ _ _ _ h12ne h19ne, mul_comm (ofNat K 19) (ofNat K 12),
          div_self (mul_ne_zero h12ne h19ne)]
      rw [hprod]
      exact le_trans (le_trans h1 hdrop) hup
    exact mul_le_cancel_left_pos (div_pos (ofNat_pos (by decide)) (ofNat_pos (by decide))) htot

/-- Full two-copy PPT primal witness `s_d = (-1, a, 0)/(a + 1)` and `v_d = |s_d|` for all `d ≥ 4`
(v1.38.0, Proposition 2):
- Polynomial positivity `a B - A > 0` via `L(d - 2)(a B - A) = x⁴ + 13x³ + 56x² + 88x + 40`,
- PPT feasibility of BOTH `s_d` and `v_d` (`Y · v_d = 0`, `X · s_d = (d + 4)/(3d) > 0`, `Z · s_d > 0`),
- Exact objective pairings `t · s_d = (2d - 1)/(3d)` and `t · v_d = 1/d`. -/
theorem small_dim_primal_witness_all_d {d : K} (hd : ofNat K 4 ≤ d) :
    let a : K := ofNat K 2 * (d + 1) / (d - ofNat K 2)
    let s : K × K × K := (-1 / (a + 1), a / (a + 1), 0)
    let v : K × K × K := (1 / (a + 1), a / (a + 1), 0)
    0 < a ∧
    dot3 cswRowX s = (d + ofNat K 4) / (ofNat K 3 * d) ∧
    0 < dot3 (cswRowY d) s ∧
    0 < dot3 (cswRowZ d) s ∧
    dot3 cswRowX v = 1 ∧
    dot3 (cswRowY d) v = 0 ∧
    0 < dot3 (cswRowZ d) v ∧
    dot3 cswObj s = (ofNat K 2 * d - 1) / (ofNat K 3 * d) ∧
    dot3 cswObj v = 1 / d := by
  have ⟨hd0, _, hd2, hL⟩ := csw_d_ge4_aux hd
  have ⟨hB, hBA, _, _, _⟩ := cswABC_pos_and_order hd
  have hA : 0 < cswA d := lt_trans hB hBA
  have hdne : d ≠ 0 := ne_of_gt hd0
  have hd2ne : d - ofNat K 2 ≠ 0 := ne_of_gt hd2
  have hLne : cswL d ≠ 0 := ne_of_gt hL
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by decide)
  have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by decide)
  have h2 : ofNat K 2 = (1 : K) + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h3 : ofNat K 3 = ofNat K 2 + 1 := by rw [← ofNat_one, ← ofNat_add]
  have h4 : ofNat K 4 = ofNat K 2 + ofNat K 2 := by rw [← ofNat_add]
  have h13 : ofNat K 13 = ofNat K 4 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
  have h40 : ofNat K 40 = ofNat K 13 * ofNat K 3 + 1 := by rw [← ofNat_mul, ← ofNat_one, ← ofNat_add]
  have h56 : ofNat K 56 = ofNat K 40 + ofNat K 13 + ofNat K 3 := by rw [← ofNat_add, ← ofNat_add]
  have h88 : ofNat K 88 = ofNat K 40 + ofNat K 40 + ofNat K 4 + ofNat K 4 := by
    rw [← ofNat_add, ← ofNat_add, ← ofNat_add]
  intro a s v
  have ha_pos : 0 < a := div_pos (mul_pos h2pos (add_pos' hd0 zero_lt_one)) hd2
  have ha1_pos : 0 < a + 1 := add_pos' ha_pos zero_lt_one
  have ha1ne : a + 1 ≠ 0 := ne_of_gt ha1_pos
  have ha1_eq : a + 1 = ofNat K 3 * d / (d - ofNat K 2) := by
    simp only [a]
    symm; rw [div_eq_iff' hd2ne, right_distrib, one_mul', div_mul_cancel hd2ne]
    grind
  let x : K := d - ofNat K 4
  have hx : 0 ≤ x := sub_nonneg.mpr hd
  have hdx : d = x + ofNat K 4 := by grind
  have hx2 : 0 ≤ x * x := mul_nonneg hx hx
  have hx3 : 0 ≤ x * x * x := mul_nonneg hx2 hx
  have hx4 : 0 ≤ x * x * x * x := mul_nonneg hx3 hx
  have hpoly : ofNat K 2 * (d + 1) * (cswL d - d * d + d + ofNat K 2) -
      (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) =
      ofNat K 40 + ofNat K 88 * x + ofNat K 56 * (x * x) +
      ofNat K 13 * (x * x * x) + x * x * x * x := by
    simp only [cswL]; grind
  have hpoly_pos : 0 < ofNat K 2 * (d + 1) * (cswL d - d * d + d + ofNat K 2) -
      (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) := by
    rw [hpoly]
    exact add_pos_nonneg'
      (add_pos_nonneg'
        (add_pos_nonneg'
          (add_pos_nonneg' (ofNat_pos (by decide)) (mul_nonneg (ofNat_nonneg 88) hx))
          (mul_nonneg (ofNat_nonneg 56) hx2))
        (mul_nonneg (ofNat_nonneg 13) hx3)) hx4
  have haBA : 0 < a * cswB d - cswA d := by
    simp only [a, cswA, cswB]
    rw [div_mul_div _ _ _ _ hd2ne hLne, div_sub_div _ _ _ _ (mul_ne_zero hd2ne hLne) hLne]
    have hnum : ofNat K 2 * (d + 1) * (cswL d - d * d + d + ofNat K 2) * cswL d -
        (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2) * ((d - ofNat K 2) * cswL d) =
        cswL d * (ofNat K 2 * (d + 1) * (cswL d - d * d + d + ofNat K 2) -
          (d - ofNat K 2) * (cswL d + ofNat K 2 * d * d - ofNat K 2 * d + ofNat K 2)) := by grind
    rw [hnum]
    exact div_pos (mul_pos hL hpoly_pos) (mul_pos (mul_pos hd2 hL) hL)
  refine ⟨ha_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dot3, cswRowX, s]
    rw [one_mul', one_mul', mul_zero, add_zero, ← add_div, ha1_eq]
    simp only [a]
    rw [show (-1 : K) = -(d - ofNat K 2) / (d - ofNat K 2) by rw [← neg_div', div_self hd2ne], ← add_div]
    rw [div_eq_iff' (div_ne_zero' (mul_ne_zero (ne_of_gt h3pos) hdne) hd2ne)]
    rw [div_mul_div _ _ _ _ (mul_ne_zero (ne_of_gt h3pos) hdne) hd2ne]
    rw [div_eq_div_iff hd2ne (mul_ne_zero (mul_ne_zero (ne_of_gt h3pos) hdne) hd2ne)]
    grind
  · simp only [dot3, cswRowY, s]
    rw [mul_zero, add_zero, one_mul', ← neg_div', ← neg_div', neg_mul_neg]
    exact add_pos' (mul_pos ha_pos (div_pos zero_lt_one ha1_pos)) (div_pos ha_pos ha1_pos)
  · simp only [dot3, cswRowZ, s]
    rw [mul_zero, add_zero, mul_div_assoc, mul_div_assoc, ← add_div]
    have : cswA d * -1 + cswB d * a = a * cswB d - cswA d := by grind
    rw [this]; exact div_pos haBA ha1_pos
  · simp only [dot3, cswRowX, v]
    rw [one_mul', one_mul', mul_zero, add_zero, ← add_div, add_comm, div_self ha1ne]
  · simp only [dot3, cswRowY, v]
    rw [mul_zero, add_zero, one_mul', ← neg_div', neg_mul, mul_div_assoc, mul_one]
    have : -(ofNat K 2 * (d + 1) / (d - ofNat K 2) / (a + 1)) + a / (a + 1) = 0 := by
      simp only [a]; rw [neg_add_cancel]
    exact this
  · simp only [dot3, cswRowZ, v]
    rw [mul_zero, add_zero]
    exact add_pos' (mul_pos hA (div_pos zero_lt_one ha1_pos)) (mul_pos hB (div_pos ha_pos ha1_pos))
  · simp only [dot3, cswObj, s]
    rw [zero_mul, add_zero, neg_mul, one_mul', ← neg_div', neg_neg,
      div_mul_div _ _ _ _ (ne_of_gt h2pos) ha1ne, one_mul']
    rw [div_add_div _ _ _ _ ha1ne (mul_ne_zero (ne_of_gt h2pos) ha1ne)]
    rw [show (1 * (ofNat K 2 * (a + 1)) + a * (a + 1)) / ((a + 1) * (ofNat K 2 * (a + 1))) =
      (a + ofNat K 2) / (ofNat K 2 * (a + 1)) by
      rw [div_eq_div_iff (mul_ne_zero ha1ne (mul_ne_zero (ne_of_gt h2pos) ha1ne))
        (mul_ne_zero (ne_of_gt h2pos) ha1ne)]; grind]
    have hap2 : a + ofNat K 2 = ofNat K 2 * (ofNat K 2 * d - 1) / (d - ofNat K 2) := by
      simp only [a]
      symm; rw [div_eq_iff' hd2ne, right_distrib, div_mul_cancel hd2ne]; grind
    rw [hap2, ha1_eq, mul_div_assoc]
    rw [div_eq_div_iff (div_ne_zero' (mul_ne_zero (ne_of_gt h2pos) (mul_ne_zero (ne_of_gt h3pos) hdne)) hd2ne)
      (mul_ne_zero (ne_of_gt h3pos) hdne)]
    rw [div_mul_eq_mul_div, mul_div_assoc, div_eq_div_iff hd2ne hd2ne]
    grind
  · simp only [dot3, cswObj, v]
    rw [zero_mul, add_zero, neg_mul, one_mul', neg_div',
      div_mul_div _ _ _ _ (ne_of_gt h2pos) ha1ne, one_mul']
    rw [div_add_div _ _ _ _ ha1ne (mul_ne_zero (ne_of_gt h2pos) ha1ne)]
    rw [show (-1 * (ofNat K 2 * (a + 1)) + a * (a + 1)) / ((a + 1) * (ofNat K 2 * (a + 1))) =
      (a - ofNat K 2) / (ofNat K 2 * (a + 1)) by
      rw [div_eq_div_iff (mul_ne_zero ha1ne (mul_ne_zero (ne_of_gt h2pos) ha1ne))
        (mul_ne_zero (ne_of_gt h2pos) ha1ne)]; grind]
    have ham2 : a - ofNat K 2 = ofNat K 2 * ofNat K 3 / (d - ofNat K 2) := by
      simp only [a]
      symm; rw [div_eq_iff' hd2ne, sub_mul, div_mul_cancel hd2ne]; grind
    rw [ham2, ha1_eq, mul_div_assoc]
    rw [div_eq_div_iff (div_ne_zero' (mul_ne_zero (ne_of_gt h2pos) (mul_ne_zero (ne_of_gt h3pos) hdne)) hd2ne) hdne]
    rw [div_mul_eq_mul_div, one_mul', div_eq_div_iff hd2ne hd2ne]
    grind

/-- Exact rate match of the full two-copy PPT relaxation at `d = 4` (`7/12`) and `d = 5` (`3/5`)
(v1.38.0, Proposition 2): `(2d - 1)/(3d)` equals `ν(d)` at `d = 4, 5`. -/
theorem exact_relaxation_rates_d4_d5 :
    (ofNat K 2 * ofNat K 4 - 1) / (ofNat K 3 * ofNat K 4) = ofNat K 7 / ofNat K 12 ∧
    (ofNat K 2 * ofNat K 5 - 1) / (ofNat K 3 * ofNat K 5) = ofNat K 3 / ofNat K 5 := by
  have h15ne : (ofNat K 15 : K) ≠ 0 := ofNat_ne_zero (by decide)
  have h5ne : (ofNat K 5 : K) ≠ 0 := ofNat_ne_zero (by decide)
  constructor
  · rw [← ofNat_mul, ← ofNat_one, ← ofNat_sub (by decide), ← ofNat_mul]
  · rw [← ofNat_mul, ← ofNat_one, ← ofNat_sub (by decide), ← ofNat_mul]
    rw [div_eq_div_iff h15ne h5ne, ← ofNat_mul, ← ofNat_mul]

/-- Exact rational verification of the v1.38.0 15-site compressed tail ratios, minimum
split-bound ratio, and `Nat.choose 26 11` bin partition (v1.38.0, Proposition 3). -/
theorem gap15_certificates :
    7700053 + 26107 = cswBinom 26 11 ∧
    27 * 65761834448896 < 25 * 90519144650487 ∧
    27 * 52622372384768 < 25 * 72352451954223 ∧
    27 * 52629541732352 < 25 * 70897130405199 ∧
    27 * 42115104342016 < 25 * 56669969701737 ∧
    27 * 477097463706800495 < 25 * 518811017945963904 := by
  decide

end SmallPurityV138

end WHTensorNorm
