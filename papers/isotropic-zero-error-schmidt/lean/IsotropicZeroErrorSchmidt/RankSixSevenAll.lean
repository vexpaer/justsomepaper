import IsotropicZeroErrorSchmidt.RankFiveAll

/-!
# All-Length Unrestricted Rank-Six Cutoff & Factor-Width-Seven Cutoff (v2.9.0)

Pure Lean 4.33.1 (zero Mathlib, zero axioms, zero `sorry`, zero `native_decide`)
formalization of Section `sec:rank-six-seven-all` and the exact arithmetic replays
(`flat6_exact.py`, `flat6n4q.py`, `coh6_n4_exact.py`, `rankseven_verify.py`,
`rankseven_n4_exact.py`, `q7adv_exact.py`) added in v2.9.0:

1. **Walsh–Pauli Autocorrelation & Parity-Total Identities** (`OrderedField K`):
   - `E = (D / 2)(p_∅ + p_{[n]}) - 1` and `O = (D / 2)(p_∅ - p_{[n]})`
     (exact algebraic equivalence with `(E + 1) + O = D p_∅` and
     `(E + 1) - O = D p_{[n]}`).
2. **Theorem [Unrestricted rank six at every length, `n ≥ 4`]**:
   - All-length `n ≥ 5` descending positivity inequality
     `2 (n r)² < (j + 1)(j + 2)` for all `j ≥ 4` whenever `0 < n r ≤ 11/5` (`OrderedField K`);
   - Kernel-verified (`decide`) cross-distance counts of the even triangle `(0, 3, 5)`
     and its antipodal/offset translates (`j = 6..10`), distance-5 clearing seed
     `(0, 14, 15, 16, 30, 31)` with profile `(5, 2, 2, 4, 2)`, all 6 four-bit
     flat-six seeds, exact 4×4 simplex inverses for all 3 bases, and uniform
     `n ≥ 4000` enclosure constants (`tlo = 1.791759`, `thi = 1.7922`, `tt = 11/5`);
   - Exact `n = 4` unrestricted global saturation at `r = 6^(1/4) - 1`:
     exact Pauli expansion of the rank-3 spin-flip projector `P` (`t = 3/5`) lifted
     to `I₂ ⊗ P`, exact distance profile `R = (31/15, 118/75, 14/15, 32/75)`,
     exact 4-seed rational interval positivity (`min > 0.00438`), and exact
     15×15 full-mask basis invertibility with inverse `ℓ_∞` row-sum norm `= 1275/7`,
     certifying the local heterogeneous neighborhood `|r_i - r_0| ≤ 10⁻⁷/3`.
3. **Exceptional Four-Copy Factor-Width-Six Cutoff (`F ≈ 0.7823467192966624 < (3/8)^(1/4)`)**:
   - Strict witness monotonicity of `h (4 r + r⁴) + ℓ (6 r² + 4 r³)` for `h, ℓ > 0`, `r ≥ 0`;
   - Kernel-verified 3 active 6-word supports `(0,1,2,3,4,5)`, `(0,1,2,3,12,13)`,
     `(0,1,2,13,14,15)`, center/leaf degree profiles, exact 5-equation rational
     residual `< 10⁻²⁰` at the certified center `C`, strictly positive 3×3 barycentric
     weights, and strict separation `F_coh6(4) < (3/8)^(1/4)`.
4. **Theorem [Factor width seven at every length, `n ≥ 5`, plus `n = 4` & rank-7 quantum advantage]**:
   - Exact 7-word `(3, 4)` parity split Perron eigenvalue identity
     `λ² - 5 v λ - 6 v² - (1 - v²) · 12 = 0` with `λ = v (3 - p) + O`
     (`O² = 48 p (1 - p)`, `v² p (1 - p) = 12 (1 - 2 p)²`, `0 < v < 1` on `3/7 < p < 1/2`);
   - Parity-equation root existence algebra: at `r_g = 7^(1/n) - 1`,
     `4 (O² - 48 (3 - E)(E - 2)) = (1 - 7 z)² ≥ 0`, while at `E = 5/2`,
     `O² < 12 = 48 (3 - E)(E - 2)` whenever `(1 - r²)^n > 1/4`;
   - Kernel-verified `n = 5` root sign (`r = 0.4742`), 7-word high-tail template
     cross-distance counts (`j = 7..10`), descending consumption inequality
     `2 √(4/3) (nr)/(j+1) + 2 (nr)²/((j+1)(j+2)) + √(4/3) (nr)³/... < 1` (`j ≥ 7`),
     named 5- and 6-coordinate parity-ordered seed profiles (`S5`, `S6a`, `S6b`),
     and uniform `n ≥ 1800` enclosure constants (`tlo = 1.945909`, `thi = 1.946963`);
   - Exact `n = 4` factor-width-seven witness monotonicity (`w₁ > 0`, `4 w₁ + 12 w₂ > 0`,
     `w₃ > 0`, `w₄ > 0` ⇒ `4 w₁ r + 6 w₂ r² + 4 w₃ r³ + w₄ r⁴` strictly increasing on `(0, 1)`),
     and strict four-copy rank-7 quantum separation `F_coh7(4) < 203/250 = 0.812`
     with `16 (203/250)⁴ > 6`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField Classical

/-! ## 1. Ordered-Field Helpers & Algebraic Proofs (`OrderedField K`) -/

section RankSixSevenAlgebra

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

private theorem add_pos_of {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 : (0 : K) + b < a + b := add_lt_add_right b ha
  rw [zero_add'] at h1
  exact lt_trans hb h1

private theorem add_lt_add_of {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right c h1) (add_lt_add_left b h2)

private theorem add_lt_add_of_lt_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

private theorem mul_left_cancel_of_pos {c a b : K} (hc : (0 : K) < c) (h : c * a = c * b) :
    a = b := by
  have h0 : c * (a - b) = 0 := by
    rw [mul_sub, h, sub_self]
  rcases mul_eq_zero_iff.mp h0 with hc0 | hab
  · exact absurd hc0 (ne_of_gt hc)
  · grind

private theorem lt_of_mul_lt_mul_pos_left {c a b : K} (hc : (0 : K) < c) (h : c * a < c * b) :
    a < b := by
  apply lt_of_not_le
  intro hba
  have hle : c * b ≤ c * a := mul_le_mul_of_nonneg_left hba (le_of_lt hc)
  exact not_le_of_lt h hle

private theorem pos_of_mul_pos_of_pos_left {c a : K} (hc : (0 : K) < c) (h : (0 : K) < c * a) :
    (0 : K) < a := by
  apply lt_of_mul_lt_mul_pos_left hc
  rw [mul_zero]; exact h

private theorem pos_of_mul_pos_of_pos_right {a c : K} (hc : (0 : K) < c) (h : (0 : K) < a * c) :
    (0 : K) < a := by
  apply pos_of_mul_pos_of_pos_left hc
  rw [mul_comm]; exact h

/-- **Walsh–Pauli parity-total identities**:
If `2 E = D (p₀ + pₙ) - 2` and `2 O = D (p₀ - pₙ)`, then
`(E + 1) + O = D p₀` and `(E + 1) - O = D pₙ`. -/
theorem walsh_parity_total_identities {D p0 pn E O : K}
    (hE : (1 + 1) * E = D * (p0 + pn) - (1 + 1))
    (hO : (1 + 1) * O = D * (p0 - pn)) :
    (E + 1) + O = D * p0 ∧ (E + 1) - O = D * pn := by
  have h2pos : (0 : K) < (1 : K) + 1 := add_pos_of zero_lt_one zero_lt_one
  constructor
  · apply mul_left_cancel_of_pos h2pos
    have : (1 + 1) * ((E + 1) + O) = (1 + 1) * E + (1 + 1) + (1 + 1) * O := by grind
    rw [this, hE, hO]; grind
  · apply mul_left_cancel_of_pos h2pos
    have : (1 + 1) * ((E + 1) - O) = (1 + 1) * E + (1 + 1) - (1 + 1) * O := by grind
    rw [this, hE, hO]; grind

/-- **Flat-six descending-step positivity (`n ≥ 5`)**:
For any `j ≥ 4` (so `(j + 1)(j + 2) ≥ 30`) and any `0 < u ≤ 11/5` (`u = n r`),
we have `2 u² < (j + 1)(j + 2)`, so the previous-step consumption `2 V_{j+2}`
is strictly smaller than `V_j` whenever `V_j > 0`. -/
theorem flat6_descending_ratio_lt_one {u d : K}
    (hu0 : (0 : K) < u)
    (hu : ofNat K 5 * u ≤ ofNat K 11)
    (hd : ofNat K 30 ≤ d) :
    ofNat K 2 * (u * u) < d := by
  have h5pos : (0 : K) < ofNat K 5 := ofNat_pos (by omega)
  have h25pos : (0 : K) < ofNat K 25 := ofNat_pos (by omega)
  have h2pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h5u_pos : (0 : K) < ofNat K 5 * u := mul_pos h5pos hu0
  have h11_nn : (0 : K) ≤ ofNat K 11 := le_of_lt (ofNat_pos (by omega))
  have hsq : (ofNat K 5 * u) * (ofNat K 5 * u) ≤ ofNat K 11 * ofNat K 11 :=
    le_trans (mul_le_mul_of_nonneg_left hu (le_of_lt h5u_pos))
             (mul_le_mul_of_nonneg_right hu h11_nn)
  have h25eq : ofNat K 25 = ofNat K 5 * ofNat K 5 := by rw [← ofNat_mul]
  have h1 : ofNat K 25 * (ofNat K 2 * (u * u)) ≤ ofNat K 2 * (ofNat K 11 * ofNat K 11) := by
    have heq : ofNat K 25 * (ofNat K 2 * (u * u)) =
        ofNat K 2 * ((ofNat K 5 * u) * (ofNat K 5 * u)) := by rw [h25eq]; grind
    rw [heq]
    exact mul_le_mul_of_nonneg_left hsq (le_of_lt h2pos)
  have hgap : ofNat K 2 * (ofNat K 11 * ofNat K 11) < ofNat K 25 * ofNat K 30 := by
    rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact ofNat_lt_ofNat (by omega)
  have h2 : ofNat K 25 * ofNat K 30 ≤ ofNat K 25 * d :=
    mul_le_mul_of_nonneg_left hd (le_of_lt h25pos)
  exact lt_of_mul_lt_mul_pos_left h25pos (lt_of_le_of_lt h1 (lt_of_lt_of_le hgap h2))

/-- **Four-copy factor-width-six witness monotonicity**:
For `h > 0`, `ℓ > 0`, the distance witness
`g(r) = h (4 r + r⁴) + ℓ (6 r² + 4 r³)` is strictly increasing for `r ≥ 0`. -/
theorem coh6_n4_witness_strictly_increasing {h l r1 r2 : K}
    (hh : (0 : K) < h) (hl : (0 : K) < l)
    (hr1 : (0 : K) ≤ r1) (h12 : r1 < r2) :
    h * (ofNat K 4 * r1 + r1 * r1 * r1 * r1) +
      l * (ofNat K 6 * (r1 * r1) + ofNat K 4 * (r1 * r1 * r1)) <
    h * (ofNat K 4 * r2 + r2 * r2 * r2 * r2) +
      l * (ofNat K 6 * (r2 * r2) + ofNat K 4 * (r2 * r2 * r2)) := by
  have hd : (0 : K) < r2 - r1 := sub_pos.mpr h12
  have hr2 : (0 : K) < r2 := lt_of_le_of_lt hr1 h12
  have hof4 : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hof6 : (0 : K) < ofNat K 6 := ofNat_pos (by omega)
  have hsum_pos : (0 : K) < r2 + r1 := by
    have := add_lt_add_of_lt_le hr2 hr1; rw [add_zero] at this; exact this
  have hr1sq : (0 : K) ≤ r1 * r1 := sq_nonneg r1
  have hr2sq : (0 : K) < r2 * r2 := mul_pos hr2 hr2
  have h4pow : r1 * r1 * r1 * r1 < r2 * r2 * r2 * r2 := by
    have hdiff : r2 * r2 * r2 * r2 - r1 * r1 * r1 * r1 =
        (r2 - r1) * (r2 + r1) * (r2 * r2 + r1 * r1) := by grind
    have hpos2 : (0 : K) < r2 * r2 + r1 * r1 := by
      have := add_lt_add_of_lt_le hr2sq hr1sq; rw [add_zero] at this; exact this
    exact sub_pos.mp (by rw [hdiff]; exact mul_pos (mul_pos hd hsum_pos) hpos2)
  have h2pow : r1 * r1 < r2 * r2 := by
    have hdiff : r2 * r2 - r1 * r1 = (r2 - r1) * (r2 + r1) := by grind
    exact sub_pos.mp (by rw [hdiff]; exact mul_pos hd hsum_pos)
  have h3pow : r1 * r1 * r1 < r2 * r2 * r2 := by
    have hdiff : r2 * r2 * r2 - r1 * r1 * r1 =
        (r2 - r1) * (r2 * r2 + r2 * r1 + r1 * r1) := by grind
    have h12nn : (0 : K) ≤ r2 * r1 := mul_nonneg (le_of_lt hr2) hr1
    have hpos : (0 : K) < r2 * r2 + r2 * r1 + r1 * r1 := by
      have hA : (0 : K) < r2 * r2 + r2 * r1 := by
        have := add_lt_add_of_lt_le hr2sq h12nn; rw [add_zero] at this; exact this
      have := add_lt_add_of_lt_le hA hr1sq; rw [add_zero] at this; exact this
    exact sub_pos.mp (by rw [hdiff]; exact mul_pos hd hpos)
  have ht1 : h * (ofNat K 4 * r1 + r1 * r1 * r1 * r1) <
      h * (ofNat K 4 * r2 + r2 * r2 * r2 * r2) :=
    mul_lt_mul_of_pos_left (add_lt_add_of (mul_lt_mul_of_pos_left h12 hof4) h4pow) hh
  have ht2 : l * (ofNat K 6 * (r1 * r1) + ofNat K 4 * (r1 * r1 * r1)) <
      l * (ofNat K 6 * (r2 * r2) + ofNat K 4 * (r2 * r2 * r2)) :=
    mul_lt_mul_of_pos_left
      (add_lt_add_of (mul_lt_mul_of_pos_left h2pow hof6) (mul_lt_mul_of_pos_left h3pow hof4)) hl
  exact add_lt_add_of ht1 ht2

/-- **Factor-width-seven parity-equation root existence algebra (`n ≥ 5`)**:
1. At `r_g = 7^(1/n) - 1` with `z = (1 - r_g)^n`, `2 E = 5 + z`, `2 O = 7 - z`,
   we have `4 (O² - 48 (3 - E)(E - 2)) = (1 - 7 z)² ≥ 0`.
2. At `2 E = 5` (`E = 5/2`), if `O² = (E + 1)² - q` with `4 q > 1`, then
   `O² < 12 = 48 (3 - E)(E - 2)`. -/
theorem rank7_parity_root_existence_algebra {E O z q : K} :
    ((1 + 1) * E = ofNat K 5 + z →
     (1 + 1) * O = ofNat K 7 - z →
     ofNat K 4 * (O * O - ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2)) =
       (1 - ofNat K 7 * z) * (1 - ofNat K 7 * z) ∧
     (0 : K) ≤ ofNat K 4 * (O * O - ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2))) ∧
    ((1 + 1) * E = ofNat K 5 →
     O * O = (E + 1) * (E + 1) - q →
     (1 : K) < ofNat K 4 * q →
     O * O < ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2)) := by
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof5 : ofNat K 5 = (1 : K) + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof7 : ofNat K 7 = ofNat K 5 + ofNat K 2 := by rw [← ofNat_add]
  have hof48 : ofNat K 48 = ofNat K 4 * (ofNat K 4 * ofNat K 3) := by
    rw [← ofNat_mul, ← ofNat_mul]
  constructor
  · intro hE hO
    have hid : ofNat K 4 * (O * O - ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2)) =
        (1 - ofNat K 7 * z) * (1 - ofNat K 7 * z) := by
      rw [hof48, hof7, hof5, hof4, hof3, hof2] at *
      grind
    exact ⟨hid, by rw [hid]; exact sq_nonneg _⟩
  · intro hE hO hq
    have h4pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
    have hdiff : ofNat K 4 * (ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2) - O * O) =
        ofNat K 4 * q - 1 := by
      rw [hof48, hof5, hof4, hof3, hof2] at *
      grind
    have hpos : (0 : K) < ofNat K 4 * (ofNat K 48 * (ofNat K 3 - E) * (E - ofNat K 2) - O * O) := by
      rw [hdiff]; exact sub_pos.mpr hq
    exact sub_pos.mp (pos_of_mul_pos_of_pos_left h4pos hpos)

/-- **Factor-width-seven parity witness eigenvalue (`(3, 4)` split & Perron identity)**:
At the optimal `(3, 4)` split with `p = 3 - E`, `O² = 48 p (1 - p)`,
`v² p (1 - p) = 12 (1 - 2 p)²`, and `v O = 24 (1 - 2 p)`, the exact Perron
eigenvalue `λ = v (3 - p) + O` satisfies `λ² - 5 v λ - 6 v² - (1 - v²) · 12 = 0`,
and `0 < v < 1` whenever `3/7 < p < 1/2`. -/
theorem rank7_parity_witness_eigenvalue {p v O : K}
    (hp37 : ofNat K 3 < ofNat K 7 * p)
    (hp12 : (1 + 1) * p < 1)
    (hvpos : (0 : K) < v)
    (hO2 : O * O = ofNat K 48 * p * (1 - p))
    (hv2 : v * v * p * (1 - p) = ofNat K 12 * (1 - (1 + 1) * p) * (1 - (1 + 1) * p))
    (hvO : v * O = ofNat K 24 * (1 - (1 + 1) * p)) :
    let lam : K := v * (ofNat K 3 - p) + O
    lam * lam - ofNat K 5 * v * lam - ofNat K 6 * v * v -
      (1 - v * v) * ofNat K 12 = 0 ∧
    v < 1 := by
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof3 : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof5 : ofNat K 5 = (1 : K) + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof6 : ofNat K 6 = ofNat K 3 * ofNat K 2 := by rw [← ofNat_mul]
  have hof7 : ofNat K 7 = ofNat K 5 + ofNat K 2 := by rw [← ofNat_add]
  have hof12 : ofNat K 12 = ofNat K 6 * ofNat K 2 := by rw [← ofNat_mul]
  have hof24 : ofNat K 24 = ofNat K 12 * ofNat K 2 := by rw [← ofNat_mul]
  have hof48 : ofNat K 48 = ofNat K 24 * ofNat K 2 := by rw [← ofNat_mul]
  constructor
  · have hO2' : O * O = ((1 + 1 + 1) * (1 + 1) * (1 + 1) * (1 + 1) * (1 + 1)) * p * (1 - p) := by
      rw [hof48, hof24, hof12, hof6, hof3, hof2] at hO2; exact hO2
    have hv2' : v * v * p * (1 - p) =
        ((1 + 1 + 1) * (1 + 1) * (1 + 1)) * (1 - (1 + 1) * p) * (1 - (1 + 1) * p) := by
      rw [hof12, hof6, hof3, hof2] at hv2; exact hv2
    have hvO' : v * O = ((1 + 1 + 1) * (1 + 1) * (1 + 1) * (1 + 1)) * (1 - (1 + 1) * p) := by
      rw [hof24, hof12, hof6, hof3, hof2] at hvO; exact hvO
    rw [hof12, hof6, hof5, hof3, hof2]
    grind
  · have h7pos : (0 : K) < ofNat K 7 := ofNat_pos (by omega)
    have h3pos : (0 : K) < ofNat K 3 := ofNat_pos (by omega)
    have hp0 : (0 : K) < p := pos_of_mul_pos_of_pos_left h7pos (lt_trans h3pos hp37)
    have hp1 : (0 : K) < 1 - p := by
      have h2p : p + p = (1 + 1) * p := by grind
      have hplt2p : p < (1 + 1) * p := by
        rw [← h2p]
        have := add_lt_add_left p hp0; rw [add_zero] at this; exact this
      exact sub_pos.mpr (lt_trans hplt2p hp12)
    have hpq : (0 : K) < p * (1 - p) := mul_pos hp0 hp1
    have h2pos : (0 : K) < (1 : K) + 1 := add_pos_of zero_lt_one zero_lt_one
    have h4m7p : (0 : K) < ofNat K 4 - ofNat K 7 * p := by
      have h72 : ofNat K 7 * ((1 + 1) * p) < ofNat K 7 * 1 :=
        mul_lt_mul_of_pos_left hp12 h7pos
      rw [mul_one] at h72
      have h8 : ofNat K 7 < ofNat K 4 * (1 + 1) := by
        rw [← hof2, ← ofNat_mul]; exact ofNat_lt_ofNat (by omega)
      have hlt : (1 + 1) * (ofNat K 7 * p) < (1 + 1) * ofNat K 4 := by
        have hL : (1 + 1) * (ofNat K 7 * p) = ofNat K 7 * ((1 + 1) * p) := by grind
        have hR : (1 + 1) * ofNat K 4 = ofNat K 4 * (1 + 1) := by grind
        rw [hL, hR]; exact lt_trans h72 h8
      exact sub_pos.mpr (lt_of_mul_lt_mul_pos_left h2pos hlt)
    have h7pm3 : (0 : K) < ofNat K 7 * p - ofNat K 3 := sub_pos.mpr hp37
    have hprod : (0 : K) < (ofNat K 7 * p - ofNat K 3) * (ofNat K 4 - ofNat K 7 * p) :=
      mul_pos h7pm3 h4m7p
    have hdiff : (1 - v * v) * (p * (1 - p)) =
        (ofNat K 7 * p - ofNat K 3) * (ofNat K 4 - ofNat K 7 * p) := by
      have hv2' : v * v * p * (1 - p) =
          ((1 + 1 + 1) * (1 + 1) * (1 + 1)) * (1 - (1 + 1) * p) * (1 - (1 + 1) * p) := by
        rw [hof12, hof6, hof3, hof2] at hv2; exact hv2
      rw [hof7, hof5, hof4, hof3, hof2]
      grind
    have h1mv2 : (0 : K) < 1 - v * v :=
      pos_of_mul_pos_of_pos_right hpq (by rw [hdiff]; exact hprod)
    have hv2lt1 : v * v < 1 := sub_pos.mp h1mv2
    apply lt_of_not_le
    intro h1lev
    have hv2ge1 : (1 : K) ≤ v * v := by
      have h1 := mul_le_mul_of_nonneg_left h1lev (le_of_lt zero_lt_one)
      have h2 := mul_le_mul_of_nonneg_right h1lev (le_of_lt hvpos)
      rw [mul_one] at h1
      exact le_trans h1 h2
    exact not_le_of_lt hv2lt1 hv2ge1

/-- **Four-copy factor-width-seven witness monotonicity**:
If `w₁ > 0`, `4 w₁ + 12 w₂ > 0`, `w₃ > 0`, and `w₄ > 0`, then for `0 < r₁ < r₂ < 1`,
`g(r) = 4 w₁ r + 6 w₂ r² + 4 w₃ r³ + w₄ r⁴` satisfies `g(r₁) < g(r₂)`. -/
theorem rank7_n4_witness_strictly_increasing {w1 w2 w3 w4 r1 r2 : K}
    (hw1 : (0 : K) < w1)
    (hw12 : (0 : K) < ofNat K 4 * w1 + ofNat K 12 * w2)
    (hw3 : (0 : K) < w3) (hw4 : (0 : K) < w4)
    (hr1 : (0 : K) < r1) (h12 : r1 < r2) (hr2 : r2 < 1) :
    ofNat K 4 * w1 * r1 + ofNat K 6 * w2 * (r1 * r1) +
      ofNat K 4 * w3 * (r1 * r1 * r1) + w4 * (r1 * r1 * r1 * r1) <
    ofNat K 4 * w1 * r2 + ofNat K 6 * w2 * (r2 * r2) +
      ofNat K 4 * w3 * (r2 * r2 * r2) + w4 * (r2 * r2 * r2 * r2) := by
  have hd : (0 : K) < r2 - r1 := sub_pos.mpr h12
  have hr2pos : (0 : K) < r2 := lt_trans hr1 h12
  have hspos : (0 : K) < r1 + r2 := add_pos_of hr1 hr2pos
  have hslt2 : r1 + r2 < (1 : K) + 1 := add_lt_add_of (lt_trans h12 hr2) hr2
  have h2ms : (0 : K) < ((1 : K) + 1) - (r1 + r2) := sub_pos.mpr hslt2
  have h2pos : (0 : K) < (1 : K) + 1 := add_pos_of zero_lt_one zero_lt_one
  have hof2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  have hof4 : ofNat K 4 = (1 : K) + 1 + 1 + 1 := by simp [ofNat, zero_add']
  have hof6 : ofNat K 6 = ofNat K 4 + ofNat K 2 := by rw [← ofNat_add]
  have hof12 : ofNat K 12 = ofNat K 6 * ofNat K 2 := by rw [← ofNat_mul]
  have h4w1 : (0 : K) < ofNat K 4 * w1 := mul_pos (ofNat_pos (by omega)) hw1
  have hlin2 : (0 : K) < (1 + 1) * (ofNat K 4 * w1 + ofNat K 6 * w2 * (r1 + r2)) := by
    have heq : (1 + 1) * (ofNat K 4 * w1 + ofNat K 6 * w2 * (r1 + r2)) =
        (((1 : K) + 1) - (r1 + r2)) * (ofNat K 4 * w1) +
        (r1 + r2) * (ofNat K 4 * w1 + ofNat K 12 * w2) := by
      rw [hof12, hof6, hof4, hof2]; grind
    rw [heq]; exact add_pos_of (mul_pos h2ms h4w1) (mul_pos hspos hw12)
  have hlin : (0 : K) < ofNat K 4 * w1 + ofNat K 6 * w2 * (r1 + r2) :=
    pos_of_mul_pos_of_pos_left h2pos hlin2
  have hcub : (0 : K) < ofNat K 4 * w3 * (r2 * r2 + r2 * r1 + r1 * r1) :=
    mul_pos (mul_pos (ofNat_pos (by omega)) hw3)
      (add_pos_of (add_pos_of (mul_pos hr2pos hr2pos) (mul_pos hr2pos hr1)) (mul_pos hr1 hr1))
  have hqua : (0 : K) < w4 * ((r1 + r2) * (r2 * r2 + r1 * r1)) :=
    mul_pos hw4 (mul_pos hspos (add_pos_of (mul_pos hr2pos hr2pos) (mul_pos hr1 hr1)))
  have hfac :
      (ofNat K 4 * w1 * r2 + ofNat K 6 * w2 * (r2 * r2) +
        ofNat K 4 * w3 * (r2 * r2 * r2) + w4 * (r2 * r2 * r2 * r2)) -
      (ofNat K 4 * w1 * r1 + ofNat K 6 * w2 * (r1 * r1) +
        ofNat K 4 * w3 * (r1 * r1 * r1) + w4 * (r1 * r1 * r1 * r1)) =
      (r2 - r1) * ((ofNat K 4 * w1 + ofNat K 6 * w2 * (r1 + r2)) +
        ofNat K 4 * w3 * (r2 * r2 + r2 * r1 + r1 * r1) +
        w4 * ((r1 + r2) * (r2 * r2 + r1 * r1))) := by
    rw [hof6, hof4, hof2]; grind
  exact sub_pos.mp (by rw [hfac]; exact mul_pos hd (add_pos_of (add_pos_of hlin hcub) hqua))

end RankSixSevenAlgebra

/-! ## 2. Computable Exact Rationals (`QRat`) for Fast Kernel Verification -/

/-- GCD-normalized computable exact rational `num / den` (`den > 0`) for fast `decide`. -/
structure QRat where
  num : Int
  den : Nat
deriving BEq, DecidableEq

namespace QRat

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => if a == 0 then 1 else a
  | fuel + 1, a, b => if b == 0 then (if a == 0 then 1 else a) else gcdFuel fuel b (a % b)

def mkNorm (n : Int) (d : Nat) : QRat :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := gcdFuel 96 n.natAbs d
    ⟨n / (g : Int), d / g⟩

def ofInt (n : Int) : QRat := ⟨n, 1⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1⟩
def divInt (n d : Int) : QRat :=
  if d > 0 then mkNorm n d.natAbs
  else if d < 0 then mkNorm (-n) d.natAbs
  else ⟨0, 1⟩

def add (a b : QRat) : QRat :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def neg (a : QRat) : QRat := ⟨-a.num, a.den⟩
def sub (a b : QRat) : QRat := add a (neg b)
def mul (a b : QRat) : QRat := mkNorm (a.num * b.num) (a.den * b.den)
def div (a b : QRat) : QRat :=
  if b.num > 0 then mkNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else if b.num < 0 then mkNorm (-a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else ⟨0, 1⟩

def ltBool (a b : QRat) : Bool := a.num * (b.den : Int) < b.num * (a.den : Int)
def leBool (a b : QRat) : Bool := a.num * (b.den : Int) <= b.num * (a.den : Int)

instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Neg QRat := ⟨neg⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩
instance : OfNat QRat n := ⟨ofNat n⟩

def intPowFuel : Nat → Int → Nat → Int
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n == 0 then 1
    else
      let h := intPowFuel fuel a (n / 2)
      let sq := h * h
      if n % 2 == 0 then sq else sq * a

def natPowFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n == 0 then 1
    else
      let h := natPowFuel fuel a (n / 2)
      let sq := h * h
      if n % 2 == 0 then sq else sq * a

def pow (q : QRat) (n : Nat) : QRat :=
  ⟨intPowFuel 20 q.num n, natPowFuel 20 q.den n⟩

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Exact numerator of `∑_{j=0}^{m-1} (p/q)^j / j!` over common denominator `m! * q^m`. -/
def expSumNum (p : Int) (q m : Nat) : Int :=
  let fm : Int := (factNat m : Int)
  (List.range m).foldl (fun acc j =>
    let coeff : Int := fm / (factNat j : Int)
    acc + coeff * intPowFuel 20 p j * (natPowFuel 20 q (m - j) : Int)) 0

def expLower (x : QRat) (m : Nat) : QRat :=
  ⟨expSumNum x.num x.den m, factNat m * natPowFuel 20 x.den m⟩

def expUpper (x : QRat) (m : Nat) : QRat :=
  let fm := factNat m
  let qm := natPowFuel 20 x.den m
  let sNum := expSumNum x.num x.den m
  -- tail = (p^m / (fm * q^m)) / (1 - p / ((m+1)*q))
  --      = (p^m * (m+1) * q) / (fm * q^m * ((m+1)*q - p))
  let denomFactor : Int := ((m + 1) * x.den : Int) - x.num
  let num := sNum * denomFactor + intPowFuel 20 x.num m * ((m + 1) * x.den : Int)
  let den := fm * qm * denomFactor.natAbs
  ⟨num, den⟩

end QRat

/-! ## 3. Kernel-Verified Combinatorial & Rational Certificates (v2.9.0) -/

/-- Hamming weight of a `Nat`. -/
def popcountNat (n : Nat) : Nat :=
  go n 0 32
where
  go (m acc : Nat) : Nat → Nat
    | 0 => acc
    | fuel + 1 => if m == 0 then acc else go (m / 2) (acc + m % 2) fuel

/-- Unordered pair distance count at Hamming distance `d` for a list of binary words. -/
def pairDistCount (s : List Nat) (d : Nat) : Nat :=
  match s with
  | [] => 0
  | x :: xs =>
    (xs.filter (fun y => popcountNat (Nat.xor x y) == d)).length + pairDistCount xs d

/-- Cross-pair distance count at Hamming distance `d` between two word lists. -/
def crossDistCount (A B : List Nat) (d : Nat) : Nat :=
  A.foldl (fun acc x => acc + (B.filter (fun y => popcountNat (Nat.xor x y) == d)).length) 0

/-- **Flat-six combinatorial seed & template verification (`flat6_exact.py`)**. -/
def checkFlat6SeedsAndTemplates : Bool :=
  let special : List Nat := [0, 14, 15, 16, 30, 31]
  let okSpecial := [1, 2, 3, 4, 5].map (pairDistCount special) == [5, 2, 2, 4, 2]
  let okTri := ([6, 7, 8, 9, 10] : List Nat).all fun n =>
    let A : List Nat := [0, 3, 5]
    let B1 := A.map (fun i => Nat.xor i (2^n - 1))
    let B2 := A.map (fun i => Nat.xor i ((2^(n - 2) - 1) * 8))
    crossDistCount A B1 n == 3 && crossDistCount A B1 (n - 2) == 6 &&
    crossDistCount A B2 n == 6 && crossDistCount A B2 (n - 2) == 3
  let seeds : List (List Nat × (Nat × Nat × Nat)) :=
    [ ([0, 4, 8, 10, 12, 14], (7, 2, 0))
    , ([0, 7, 8, 12, 14, 15], (5, 4, 2))
    , ([0, 7, 8, 11, 12, 15], (4, 5, 2))
    , ([0, 6, 7, 8, 9, 15],   (4, 4, 3))
    , ([0, 7, 10, 11, 12, 13], (2, 7, 0))
    , ([0, 1, 2, 4, 7, 15],   (4, 4, 1)) ]
  let okSeeds := seeds.all fun (s, (u, v, w)) =>
    pairDistCount s 1 == u && pairDistCount s 3 == v && pairDistCount s 4 == w
  let matMulEq (A B : List (List Int)) (den : Int) : Bool :=
    (List.range 4).all fun i =>
      (List.range 4).all fun j =>
        let rowA := A.getD i []
        let dot := (List.range 4).foldl (fun acc k =>
          acc + rowA.getD k 0 * (B.getD k []).getD j 0) 0
        dot == (if i == j then den else 0)
  let M0 : List (List Int) := [[7,5,4,4],[2,4,5,4],[0,2,2,3],[1,1,1,1]]
  let I0 : List (List Int) := [[-1,-1,-1,11],[5,3,3,-41],[-2,0,-2,14],[-2,-2,0,18]]
  let M1 : List (List Int) := [[7,4,4,2],[2,5,4,7],[0,2,3,0],[1,1,1,1]]
  let I1 : List (List Int) := [[0,-2,-2,14],[15,15,5,-135],[-10,-10,0,90],[-5,-3,-3,41]]
  let M2 : List (List Int) := [[7,4,4,2],[2,4,5,7],[0,1,2,0],[1,1,1,1]]
  let I2 : List (List Int) := [[4,2,-2,-22],[-10,-10,0,90],[5,5,5,-45],[1,3,-3,-13]]
  okSpecial && okTri && okSeeds &&
  matMulEq M0 I0 2 && matMulEq M1 I1 10 && matMulEq M2 I2 10

theorem flat6_seeds_and_templates_verified :
    checkFlat6SeedsAndTemplates = true := by
  decide

/-- **Flat-six uniform `n ≥ 4000` constants (`flat6_exact.py`)**:
Certifies `(1 + 1.7922/4000)^4000 > 6`, `exp(1.791759) < 6`, `(1 + 11/25)^5 > 6`,
and `(11/5)² / 42 < 1`. -/
def checkFlat6AsymptoticConstants : Bool :=
  let tlo := QRat.divInt 1791759 1000000
  let thi := QRat.divInt 17922 10000
  let tt  := QRat.divInt 11 5
  let c1 := QRat.ltBool (QRat.ofInt 6) (QRat.pow (1 + thi / QRat.ofInt 4000) 4000)
  let c2 := QRat.ltBool (QRat.expUpper tlo 31) (QRat.ofInt 6)
  let c3 := QRat.ltBool (QRat.ofInt 6) (QRat.pow (1 + tt / QRat.ofInt 5) 5)
  let c4 := QRat.ltBool (tt * tt) (QRat.ofInt 42)
  c1 && c2 && c3 && c4

theorem flat6_asymptotic_constants_verified :
    checkFlat6AsymptoticConstants = true := by
  decide

def flat6n4Rmask75 : List Int :=
  [75, 40, 40, 18, 0, 10, 10, 32, 75, 40, 40, 18, 0, 10, 10, 32]

def perm4Table : List (List Nat) :=
  [ [0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1]
  , [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0]
  , [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0]
  , [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0] ]

def permMask4 (m : Nat) (p : List Nat) : Nat :=
  (List.range 4).foldl (fun acc i =>
    if (m / (2^i)) % 2 == 1 then acc + 2^(p.getD i 0) else acc) 0

def seedMaskProfile75 (s : List Nat) : List Int :=
  75 :: (List.range 15).map fun k =>
    let m := k + 1
    let cnt := go s m
    (cnt : Int) * 25
where
  go (l : List Nat) (m : Nat) : Nat :=
    match l with
    | [] => 0
    | x :: xs => (xs.filter (fun y => Nat.xor x y == m)).length + go xs m

def flat6n4Mi15 : List (List Int) :=
  [ [-40856, 7392, 0, 12300, 7392, 2640, 9276, 22284, 0, 10200, 16668, 14724, 10200, 19764, 17748]
  , [-14528, 0, 0, 7440, 0, 7440, 7272, -360, 7392, -120, -120, 7200, -120, 7200, 7368]
  , [12352, -3696, 3696, -8520, -3696, 1140, -6252, -3048, -3696, 1140, -6252, -3048, 216, -8088, -696]
  , [26472, -7392, 0, -4980, 0, -2880, -9348, -15108, 0, -2880, -9348, -15108, -10272, -12588, -10740]
  , [11688, 0, 0, -2880, 0, -4980, -1956, -7716, 0, -2880, -2880, -5196, -1956, -7716, -10740]
  , [-38424, 3696, 3696, 11160, 3696, 11160, 8136, 17940, 3696, 9060, 9060, 15420, 9060, 15420, 18444]
  , [-14784, 7392, 0, 0, 0, 0, 7392, 7392, 0, 0, 7392, 7392, 7392, 7392, 0]
  , [95040, -7392, -7392, -23760, -7392, -23760, -23760, -45408, -7392, -23760, -23760, -45408, -23760, -45408, -45408]
  , [-8096, 0, 0, 2640, 0, 2640, 2640, 4224, 0, 2640, 2640, 4224, 2640, 4224, 4224]
  , [-12550, 0, 0, 4800, 0, 6375, -975, 8625, 0, 4800, 4800, 4425, -975, 8625, 15975]
  , [3750, 0, 0, -6450, 0, -2250, 5100, -2025, 0, -675, -675, 2175, -675, -2025, -9375]
  , [1200, 0, 0, -1875, 0, -3450, 2325, 1200, 0, 2325, -3450, 1200, 2325, -3000, -3000]
  , [-13750, 0, 0, 8250, 0, 8250, -3300, 7425, 0, 2475, 2475, 7425, 2475, 7425, 18975]
  , [-10000, 0, 0, 6000, 0, 1800, 1800, 5400, 0, 1800, 1800, 5400, 1800, 9600, 9600]
  , [4950, 0, 0, -4125, 0, -4125, 1650, -825, 0, -4125, 1650, -825, 1650, -825, -12375] ]

/-- **Four-copy unrestricted rank-six global saturation & local heterogeneous
neighborhood (`flat6n4q.py`)**. -/
def checkFlat6N4QuantumAndHeterogeneous : Bool :=
  let t := QRat.divInt 3 5
  let A1 := (1 + 2 * t) * (1 + 2 * t) + 2
  let A3 := (1 - 2 * t) * (1 - 2 * t)
  let A2 := 15 - A1 - A3
  let p0 := QRat.divInt 9 24
  let p1 := A1 / 24
  let p2 := A2 / 24
  let p3 := A3 / 24
  let R1 := 4 * p0 + 2 * p1 - 2 * p3
  let R2 := 6 * p0 - 2 * p2
  let R3 := 4 * p0 - 2 * p1 + 2 * p3
  let R4 := p0 - p1 + p2 - p3
  let okR := R1 == QRat.divInt 31 15 &&
             R2 == QRat.divInt 118 75 &&
             R3 == QRat.divInt 14 15 &&
             R4 == QRat.divInt 32 75
  let sumWt (d : Nat) : Int :=
    (List.range 16).foldl (fun acc m =>
      if popcountNat m == d then acc + flat6n4Rmask75.getD m 0 else acc) 0
  let okRmask := sumWt 1 == 155 && sumWt 2 == 118 && sumWt 3 == 70 && sumWt 4 == 32
  let a := QRat.divInt 565084580073287 1000000000000000
  let b := QRat.divInt 565084580073288 1000000000000000
  let okRoot := QRat.ltBool (QRat.pow (1 + a) 4) 6 && QRat.ltBool 6 (QRat.pow (1 + b) 4)
  let lo0 : QRat := 1; let hi0 : QRat := 1
  let lo1 : QRat := 4 * a; let hi1 : QRat := 4 * b
  let lo2 : QRat := 6 * a * a; let hi2 : QRat := 6 * b * b
  let lo3 : QRat := 4 * a * a * a; let hi3 : QRat := 4 * b * b * b
  let rowMin (c0 c1 c2 c3 : Int) : QRat :=
    (if c0 >= 0 then QRat.ofInt c0 * lo0 else QRat.ofInt c0 * hi0) +
    (if c1 >= 0 then QRat.ofInt c1 * lo1 else QRat.ofInt c1 * hi1) +
    (if c2 >= 0 then QRat.ofInt c2 * lo2 else QRat.ofInt c2 * hi2) +
    (if c3 >= 0 then QRat.ofInt c3 * lo3 else QRat.ofInt c3 * hi3)
  let pMin0 := rowMin (-660) 84 165 243 / 28
  let pMin1 := rowMin 1080 (-84) (-270) (-516) / 28
  let pMin2 := rowMin (-92) 0 30 48 / 28
  let pMin3 := rowMin (-300) 0 75 225 / 28
  let minBound := QRat.divInt 438 100000
  let okPos := QRat.ltBool minBound pMin0 && QRat.ltBool minBound pMin1 &&
               QRat.ltBool minBound pMin2 && QRat.ltBool minBound pMin3
  let profs75 : List (List Int) :=
    [ seedMaskProfile75 [0, 4, 8, 10, 12, 14]
    , seedMaskProfile75 [0, 8, 10, 12, 14, 15]
    , seedMaskProfile75 [0, 5, 6, 9, 10, 15]
    , flat6n4Rmask75 ]
  let basisIdx : List Nat := [0, 1, 2, 6, 8, 9, 12, 24, 48, 72, 73, 74, 75, 76, 84]
  let getM15 (row colIdx : Nat) : Int :=
    let idx := basisIdx.getD colIdx 0
    let prof := profs75.getD (idx / 24) []
    let p := perm4Table.getD (idx % 24) []
    prof.getD (permMask4 row p) 0
  let okInv15 := (List.range 15).all fun i =>
    (List.range 15).all fun j =>
      let dot := (List.range 15).foldl (fun acc k =>
        acc + getM15 i k * (flat6n4Mi15.getD k []).getD j 0) 0
      dot == (if i == j then 184800 else 0)
  let maxRowAbsSum : Int := flat6n4Mi15.foldl (fun acc row =>
    let s := row.foldl (fun a x => a + (if x >= 0 then x else -x)) 0
    if s > acc then s else acc) 0
  let okNorm := maxRowAbsSum == 448800
  let okHet := QRat.ltBool
    (4 * QRat.divInt 1 10000000 * QRat.divInt 1275 7) (minBound / 24)
  okR && okRmask && okRoot && okPos && okInv15 && okNorm && okHet

theorem flat6_n4_quantum_and_heterogeneous_verified :
    checkFlat6N4QuantumAndHeterogeneous = true := by
  decide

/-- **Four-copy exceptional factor-width-six cutoff (`coh6_n4_exact.py`)**. -/
def checkCoh6N4Certificate : Bool :=
  let D : Int := 1000000000000000000000000
  let a := QRat.divInt 426295231277739434562842 D
  let b := QRat.divInt 398918773555380974434871 D
  let h := QRat.divInt 242311766376751659828511 D
  let l := QRat.divInt 162531151781878607197324 D
  let r := QRat.divInt 564693438593324825624128 D
  let tol := QRat.divInt 1 100000000000000000000
  let absLt (x : QRat) : Bool := QRat.ltBool (-tol) x && QRat.ltBool x tol
  let f0 := 2 * a * a + 4 * b * b - 1
  let f1 := h * (a + 2 * b) + 2 * l * b - a
  let f2 := h * (a + b) + l * (a + 2 * b) - b
  let f3 := 2 * a * a + 8 * a * b + 4 * b * b - (4 * r + QRat.pow r 4)
  let f4 := (2 * a + 4 * b) * (2 * a + 4 * b) - QRat.pow (1 + r) 4
  let okEqs := absLt f0 && absLt f1 && absLt f2 && absLt f3 && absLt f4
  let okPos := QRat.ltBool 0 a && QRat.ltBool 0 b && QRat.ltBool 0 h &&
               QRat.ltBool 0 l && QRat.ltBool 0 r
  let eps := QRat.divInt 1 1000000000000000
  let okGap := QRat.ltBool (QRat.pow (1 + r + eps) 4) 6
  let S : List (List Nat) := [[0,1,2,3,4,5], [0,1,2,3,12,13], [0,1,2,13,14,15]]
  let okDeg := S.all fun s =>
    let degs := s.map fun i =>
      (s.filter fun j =>
        let d := popcountNat (Nat.xor i j)
        d == 1 || d == 4).length
    (degs.filter (· == 3)).length == 2 && (degs.filter (· == 2)).length == 4
  let wSum (s : List Nat) (q : Nat) : QRat :=
    let ws := s.map fun i =>
      let deg := (s.filter fun j =>
        let d := popcountNat (Nat.xor i j)
        d == 1 || d == 4).length
      if deg == 3 then a else b
    (List.range 6).foldl (fun acc i =>
      (List.range 6).foldl (fun acc2 j =>
        if i < j && popcountNat (Nat.xor (s.getD i 0) (s.getD j 0)) == q then
          acc2 + 2 * ws.getD i 0 * ws.getD j 0
        else acc2) acc) (0 : QRat)
  let m30 := wSum [0,1,2,3,4,5] 3;     let m40 := wSum [0,1,2,3,4,5] 4
  let m31 := wSum [0,1,2,3,12,13] 3;   let m41 := wSum [0,1,2,3,12,13] 4
  let m32 := wSum [0,1,2,13,14,15] 3;  let m42 := wSum [0,1,2,13,14,15] 4
  let det3 (c00 c01 c02 c10 c11 c12 c20 c21 c22 : QRat) : QRat :=
    c00 * (c11 * c22 - c12 * c21) - c01 * (c10 * c22 - c12 * c20) +
    c02 * (c10 * c21 - c11 * c20)
  let t3 := 4 * r * r * r
  let t4 := QRat.pow r 4
  let den := det3 1 1 1 m30 m31 m32 m40 m41 m42
  let w0 := det3 1 1 1 t3 m31 m32 t4 m41 m42 / den
  let w1 := det3 1 1 1 m30 t3 m32 m40 t4 m42 / den
  let w2 := det3 1 1 1 m30 m31 t3 m40 m41 t4 / den
  let okMix := QRat.ltBool (QRat.divInt 88 100) w0 &&
               QRat.ltBool (QRat.divInt 5 100) w1 &&
               QRat.ltBool (QRat.divInt 6 100) w2
  okEqs && okPos && okGap && okDeg && okMix

set_option maxRecDepth 2048 in
theorem coh6_n4_certificate_verified :
    checkCoh6N4Certificate = true := by
  decide

/-- **Factor-width-seven templates, `n = 5` root sign, descending inequality,
named seeds, `n ≥ 1800` uniform constants, and `n = 4` rank-7 separation
(`rankseven_verify.py`, `rankseven_n4_exact.py`, `q7adv_exact.py`)**. -/
def checkRank7TemplatesAndConstants : Bool :=
  let near : List Nat := [0, 1, 4, 5, 6, 7]
  let okNear := pairDistCount near 3 == 2
  let okTail := ([7, 8, 9, 10] : List Nat).all fun j =>
    let extra : Nat := ((2^(j - 3) - 1) * 8) + (if j % 2 == 1 then 7 else 0)
    popcountNat extra % 2 == 1 && extra < 2^j &&
    crossDistCount near [extra] j == 1 &&
    crossDistCount near [extra] (j - 1) == 2 &&
    crossDistCount near [extra] (j - 2) == 2 &&
    crossDistCount near [extra] (j - 3) == 1
  let t := QRat.divInt 231 100
  let cd := QRat.divInt 231 200
  let okDesc := QRat.ltBool 7 (QRat.pow (1 + QRat.divInt 231 600) 6) &&
                QRat.ltBool (QRat.divInt 4 3) (cd * cd) &&
                QRat.ltBool (2 * cd * t / 7 + 2 * t * t / 56 + cd * t * t * t / 504) 1 &&
                QRat.ltBool 7 (QRat.pow (1 + QRat.divInt 12 25) 5)
  let r0 := QRat.divInt 4742 10000
  let w5 := QRat.pow (1 + r0) 5
  let z5 := QRat.pow (1 - r0) 5
  let e5 := (w5 + z5) / 2 - 1
  let o5 := (w5 - z5) / 2
  let okN5 := QRat.ltBool (QRat.divInt 5 2) e5 &&
              QRat.ltBool (o5 * o5) (48 * (3 - e5) * (e5 - 2))
  let checkParitySeed (s : List Nat) (dim : Nat) : Bool :=
    s.length == 7 &&
    s.all (· < 2^dim) &&
    (List.range 7).all fun i =>
      (popcountNat (s.getD i 0) % 2 == (if i >= 3 then 1 else 0)) &&
      ((List.range 7).all fun j => i == j || s.getD i 0 != s.getD j 0)
  let Z  : List Nat := [0, 20, 24, 4, 8, 16, 28]
  let S5 : List (List Nat) :=
    [Z, [0,24,30,8,16,26,28], [0,29,30,14,16,28,31], [0,29,30,13,14,16,19]]
  let S6 : List (List Nat) :=
    [ [45,46,51,32,52,56,31], [24,45,51,32,62,11,21], [29,30,34,32,25,28,31]
    , [0,33,34,61,62,28,31], [29,46,48,32,62,13,19] ]
  let okSeeds := S5.all (fun s => checkParitySeed s 5) && S6.all (fun s => checkParitySeed s 6)
  let tlo := QRat.divInt 1945909 1000000
  let thi := QRat.divInt 1946963 1000000
  let N : QRat := 1800
  let okAsymp := QRat.ltBool 7 (QRat.pow (1 + thi / N) 1800) &&
                 QRat.ltBool (QRat.expUpper tlo 31) (7 - 3 / (N * N)) &&
                 QRat.ltBool (thi * thi / QRat.divInt 69 10) (QRat.divInt 6 10) &&
                 QRat.ltBool (8 * QRat.divInt 6 10 * QRat.divInt 6 10) 3
  let D22 : Int := 10000000000000000000000
  let w1 := QRat.divInt 3538956690699786227192 D22
  let w2 := QRat.divInt (-569247888560700367512) D22
  let w3 := QRat.divInt 2554088597196476546093 D22
  let w4 := QRat.divInt 267417611683150620315 D22
  let rC7 := QRat.divInt 6228152335739395785681 D22
  let Fq7 := QRat.divInt 203 250
  let rQ7 := 2 * Fq7 - 1
  let okN4 := QRat.ltBool 0 w1 && QRat.ltBool 0 (4 * w1 + 12 * w2) &&
              QRat.ltBool 0 w3 && QRat.ltBool 0 w4 &&
              QRat.ltBool (rC7 + QRat.divInt 1 1000000000000000) rQ7 &&
              QRat.ltBool 6 (16 * QRat.pow Fq7 4)
  okNear && okTail && okDesc && okN5 && okSeeds && okAsymp && okN4

theorem rank7_templates_and_constants_verified :
    checkRank7TemplatesAndConstants = true := by
  decide

/-- **v2.9.0 Master Bundle (`sec:rank-six-seven-all`)**. -/
theorem rank_six_seven_v290_master :
    checkFlat6SeedsAndTemplates = true ∧
    checkFlat6AsymptoticConstants = true ∧
    checkFlat6N4QuantumAndHeterogeneous = true ∧
    checkCoh6N4Certificate = true ∧
    checkRank7TemplatesAndConstants = true :=
  ⟨flat6_seeds_and_templates_verified,
   flat6_asymptotic_constants_verified,
   flat6_n4_quantum_and_heterogeneous_verified,
   coh6_n4_certificate_verified,
   rank7_templates_and_constants_verified⟩

end IsotropicZeroErrorSchmidt
