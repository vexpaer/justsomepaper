import AntisymLoccFidelityGap.RatBasic

namespace AntisymLoccFidelityGap

namespace LoccFidelityGap

open OrderedField

variable {K : Type} [OrderedField K]

/-!
# Single-Copy LOCC Closure Fidelity Gap (Sections 1–3, Theorem 1 & Corollary 1)

This module formalizes the exact algebraic and quantitative backbone of **Theorem 1 (`t:gap`)**
and **Corollary 1** from *A Single-Copy Fidelity Gap Between Separable Operations and the
Closure of LOCC*:

1. **Theorem 1 Parameter Positivity & Separation**:
   For `d ≥ 3`, `μ > 0`, `ℓ = 1 - λ_max(φ) ∈ (0, 1)`:
   - `η = min(ℓ / 2, 1 / 4) ∈ (0, 1 / 4]`,
   - `ℓ - η ≥ ℓ / 2 > 0` and `ℓ - η < 1`,
   - `c₀² = 4 η (1 - η) ∈ (0, 3 / 4]`,
   - `L = 1 + 12 / c₀² > 12 / c₀² > 16 > 2`,
   - `gap = (1 / 2) * μ * δ² * (ℓ - η)² > 0`.
2. **Exact Chitambar–Duan Rational Benchmark (`verify.py`)**:
   At `d = 3`, `ℓ = 1/17`, `μ = 1/3`, `η = 1/34`, `c₀² = 33/289`, `L = 1167/11`, and `c = 8/17 < 1/2`.
3. **Section 3 Barrier Concavity & Cut Mass Budget (eq. (3))**:
   - Second-derivative concavity criterion `∑ kᵢ² - L ∑ dᵢ kᵢ² ≤ 0` whenever `dᵢ ≥ 1 / L`.
   - Spectral-boundary mass `≤ H₀ / log(B/δ) ≤ 1/4` whenever `log(B/δ) ≥ 4 H₀`.
   - Trace-boundary mass `≤ 2 d / B = 1 / 4` at `B = 8 d`.
   - Good-node (comparison-boundary + interior-terminal) mass `≥ 1 / 2`.
4. **Section 3 Comparison-Boundary Witness Contraction Lemma**:
   If every wedge `e ∧ v` had squared concurrence `4ab / (a + b + |m - n|²)² ≥ c₀²`,
   then `b ≤ 4a / c₀²`, `|m - n|² ≤ 4a / c₀²`, and for every test vector `z e + v`:
   `|z + n|² + b ≤ 2|z + m|² + (12 / c₀²) a ≤ (12 / c₀²)(|z + m|² + a)`,
   strictly inside `L⁻¹ N ⪯ M ⪯ L N` since `12 / c₀² < L = 1 + 12 / c₀²` — contradiction!
5. **Equation (1) Infidelity Lower Bound & Heralded Conversion Corollary**:
   Summing comparison-boundary infidelity `≥ μ δ² w (ℓ - η)²` and interior-terminal
   infidelity `≥ μ δ² w` over good mass `≥ 1/2` proves `F ≤ 1 - (1/2) μ δ² (ℓ - η)²`.
-/

/-! ## Section 1: Theorem 1 Parameters & Positivity -/

/-- `η = min(ℓ / 2, 1 / 4)`. -/
noncomputable def etaParam (l : K) : K :=
  fmin (l / ofNat K 2) (1 / ofNat K 4)

/-- `c₀² = 4 η (1 - η)`. -/
noncomputable def c0SqParam (l : K) : K :=
  ofNat K 4 * etaParam l * (1 - etaParam l)

/-- `B = 8 d`. -/
def BParam (K : Type) [OrderedField K] (d : Nat) : K :=
  ofNat K (8 * d)

/-- `L = 1 + 12 / c₀²`. -/
noncomputable def LParam (l : K) : K :=
  1 + ofNat K 12 / c0SqParam l

/-- The quantitative fidelity gap `(1 / 2) * μ * δ² * (ℓ - η)²` in eq. (1). -/
noncomputable def fidelityGap (mu delta l : K) : K :=
  (1 / ofNat K 2) * mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l))

/-- Basic bounds on `η`: for `0 < ℓ < 1`, `0 < η ≤ 1 / 4`, `η ≤ ℓ / 2`, and `ℓ / 2 ≤ ℓ - η < 1`. -/
theorem etaParam_bounds {l : K} (hl0 : 0 < l) (hl1 : l < 1) :
    0 < etaParam l ∧
    etaParam l ≤ 1 / ofNat K 4 ∧
    etaParam l ≤ l / ofNat K 2 ∧
    l / ofNat K 2 ≤ l - etaParam l ∧
    0 < l - etaParam l ∧
    l - etaParam l < 1 := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hl2_pos : (0 : K) < l / ofNat K 2 := div_pos hl0 h2_pos
  have h14_pos : (0 : K) < 1 / ofNat K 4 := div_pos zero_lt_one h4_pos
  have heta_pos : 0 < etaParam l := by
    unfold etaParam fmin
    by_cases h : l / ofNat K 2 ≤ 1 / ofNat K 4
    · simp only [if_pos h]; exact hl2_pos
    · simp only [if_neg h]; exact h14_pos
  have heta_le_14 : etaParam l ≤ 1 / ofNat K 4 := fmin_le_right _ _
  have heta_le_l2 : etaParam l ≤ l / ofNat K 2 := fmin_le_left _ _
  have hl_sub : l / ofNat K 2 ≤ l - etaParam l := by
    have hsplit : l - l / ofNat K 2 = l / ofNat K 2 := by
      have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
      rw [eq_div_iff h2_ne, sub_mul, div_mul_cancel h2_ne]
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2, OrderedField.left_distrib, mul_one, add_sub_cancel]
    rw [← hsplit, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    exact OrderedField.add_le_add_left l (neg_le_neg heta_le_l2)
  have hpos_sub : 0 < l - etaParam l := lt_of_lt_of_le hl2_pos hl_sub
  have hlt1_sub : l - etaParam l < 1 := by
    have h1 : l - etaParam l < l := by
      have := OrderedField.add_lt_add_left l (neg_lt_zero heta_pos)
      rwa [add_zero, ← OrderedField.sub_eq_add_neg] at this
    exact lt_trans h1 hl1
  exact ⟨heta_pos, heta_le_14, heta_le_l2, hl_sub, hpos_sub, hlt1_sub⟩

/-- Bounds on `c₀² = 4 η (1 - η)` and `L = 1 + 12 / c₀²`:
for `0 < ℓ < 1`, `0 < c₀² ≤ 3 / 4`, `16 ≤ 12 / c₀²`, `2 < 12 / c₀²`, and `12 / c₀² < L`. -/
theorem c0Sq_and_L_bounds {l : K} (hl0 : 0 < l) (hl1 : l < 1) :
    0 < c0SqParam l ∧
    c0SqParam l ≤ ofNat K 3 / ofNat K 4 ∧
    ofNat K 16 ≤ ofNat K 12 / c0SqParam l ∧
    ofNat K 2 < ofNat K 12 / c0SqParam l ∧
    ofNat K 12 / c0SqParam l < LParam l := by
  have hb := etaParam_bounds hl0 hl1
  have heta0 : 0 < etaParam l := hb.1
  have heta14 : etaParam l ≤ 1 / ofNat K 4 := hb.2.1
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt h4_pos
  have h14_lt1 : (1 : K) / ofNat K 4 < 1 := by
    rw [div_lt_iff h4_pos, one_mul', ← ofNat_one]; exact ofNat_lt_ofNat (by omega)
  have h1m_pos : 0 < 1 - etaParam l := sub_pos.mpr (lt_of_le_of_lt heta14 h14_lt1)
  have hc0_pos : 0 < c0SqParam l := by
    unfold c0SqParam
    exact mul_pos (mul_pos h4_pos heta0) h1m_pos
  have hc0_le : c0SqParam l ≤ ofNat K 3 / ofNat K 4 := by
    -- 3/4 - 4 η (1 - η) = (1 - 2 η)^2 - 1/4 = (1/2 - 2 η)(3/2 - 2 η) ≥ 0 since η ≤ 1/4!
    unfold c0SqParam
    have hfac : ofNat K 3 / ofNat K 4 - ofNat K 4 * etaParam l * (1 - etaParam l) =
        (1 / ofNat K 4 - etaParam l) * (ofNat K 3 - ofNat K 4 * etaParam l) := by
      have hmul : (ofNat K 3 / ofNat K 4 - ofNat K 4 * etaParam l * (1 - etaParam l)) * ofNat K 4 =
          ((1 / ofNat K 4 - etaParam l) * (ofNat K 3 - ofNat K 4 * etaParam l)) * ofNat K 4 := by
        rw [sub_mul, div_mul_cancel h4_ne]
        have hR : (1 / ofNat K 4 - etaParam l) * (ofNat K 3 - ofNat K 4 * etaParam l) * ofNat K 4 =
            ((1 / ofNat K 4 - etaParam l) * ofNat K 4) * (ofNat K 3 - ofNat K 4 * etaParam l) := by ac_rfl
        rw [hR, sub_mul, div_mul_cancel h4_ne]
        have h16 : ofNat K 4 * ofNat K 4 = ofNat K 16 := (ofNat_mul 4 4).symm
        have h12 : ofNat K 4 * ofNat K 3 = ofNat K 12 := (ofNat_mul 4 3).symm
        have h16_split : ofNat K 16 = ofNat K 12 + ofNat K 4 := by rw [← ofNat_add]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
          one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
        have h4x : -(ofNat K 4 * etaParam l * ofNat K 4) = -(ofNat K 16 * etaParam l) := by
          rw [← h16]; ac_rfl
        have h4x2 : ofNat K 4 * etaParam l * etaParam l * ofNat K 4 = ofNat K 16 * (etaParam l * etaParam l) := by
          rw [← h16]; ac_rfl
        have h4x3 : etaParam l * ofNat K 4 * (ofNat K 4 * etaParam l) = ofNat K 16 * (etaParam l * etaParam l) := by
          rw [← h16]; ac_rfl
        have h4x4 : -(etaParam l * ofNat K 4 * ofNat K 3) = -(ofNat K 12 * etaParam l) := by
          rw [← h12]; ac_rfl
        rw [h4x, h4x2, h4x3, h4x4, h16_split, right_distrib, neg_add]
        ac_rfl
      have hdiff0 : ((ofNat K 3 / ofNat K 4 - ofNat K 4 * etaParam l * (1 - etaParam l)) -
          (1 / ofNat K 4 - etaParam l) * (ofNat K 3 - ofNat K 4 * etaParam l)) * ofNat K 4 = 0 := by
        rw [sub_mul, hmul, sub_self]
      rcases mul_eq_zero_iff.mp hdiff0 with h | h
      · have h2 := congrArg (· + (1 / ofNat K 4 - etaParam l) * (ofNat K 3 - ofNat K 4 * etaParam l)) h
        rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          OrderedField.add_comm (-_), add_neg_cancel', add_zero, zero_add'] at h2
        exact h2
      · exact absurd h h4_ne
    have hf1 : (0 : K) ≤ 1 / ofNat K 4 - etaParam l := sub_nonneg.mpr heta14
    have hf2 : (0 : K) ≤ ofNat K 3 - ofNat K 4 * etaParam l := by
      have h4eta : ofNat K 4 * etaParam l ≤ 1 := by
        have := mul_le_mul_of_nonneg_left heta14 (le_of_lt h4_pos)
        rwa [OrderedField.mul_comm (ofNat K 4) (1 / ofNat K 4), div_mul_cancel h4_ne] at this
      have h13 : (1 : K) ≤ ofNat K 3 := by rw [← ofNat_one]; exact ofNat_le_ofNat (by omega)
      exact sub_nonneg.mpr (le_trans h4eta h13)
    exact sub_nonneg.mp (hfac ▸ mul_nonneg hf1 hf2)
  have h16_le : ofNat K 16 ≤ ofNat K 12 / c0SqParam l := by
    rw [le_div_iff hc0_pos]
    have hmul := mul_le_mul_of_nonneg_left hc0_le (ofNat_nonneg (K := K) 16)
    have hR : ofNat K 16 * (ofNat K 3 / ofNat K 4) = ofNat K 12 := by
      rw [mul_div_assoc, div_eq_iff h4_ne, ← ofNat_mul, ← ofNat_mul]
    rwa [hR] at hmul
  have h2_lt : ofNat K 2 < ofNat K 12 / c0SqParam l :=
    lt_of_lt_of_le (ofNat_lt_ofNat (by omega)) h16_le
  have hlt_L : ofNat K 12 / c0SqParam l < LParam l := by
    unfold LParam
    have := OrderedField.add_lt_add_left (ofNat K 12 / c0SqParam l) (zero_lt_one (K := K))
    rw [add_zero, OrderedField.add_comm] at this
    exact this
  exact ⟨hc0_pos, hc0_le, h16_le, h2_lt, hlt_L⟩

/-- Positivity of the Theorem 1 fidelity gap `(1 / 2) * μ * δ² * (ℓ - η)² > 0`. -/
theorem fidelityGap_pos {mu delta l : K}
    (hmu : 0 < mu) (hdelta : 0 < delta) (hl0 : 0 < l) (hl1 : l < 1) :
    0 < fidelityGap mu delta l := by
  unfold fidelityGap
  have hsub := (etaParam_bounds hl0 hl1).2.2.2.2.1
  exact mul_pos (mul_pos (mul_pos (div_pos zero_lt_one (ofNat_pos (by omega))) hmu)
    (mul_pos hdelta hdelta)) (mul_pos hsub hsub)

/-- **Exact Chitambar–Duan Rational Benchmark (`verify.py`)**:
For `d = 3`, target amplitudes `4 : 1` (`ℓ = 1/17`, `μ = 1/3`), we have
`η = 1/34`, `c₀² = 33/289`, `L = 1167/11`, and `c = 8/17 < 1/2`. -/
theorem chitambar_duan_benchmark :
    etaParam (1 / ofNat K 17) = 1 / ofNat K 34 ∧
    c0SqParam (1 / ofNat K 17) = ofNat K 33 / ofNat K 289 ∧
    LParam (1 / ofNat K 17) = ofNat K 1167 / ofNat K 11 ∧
    ofNat K 8 / ofNat K 17 < 1 / ofNat K 2 := by
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h11_ne : ofNat K 11 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h17_ne : ofNat K 17 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h34_ne : ofNat K 34 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h289_ne : ofNat K 289 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h33_ne : ofNat K 33 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have heta : etaParam (1 / ofNat K 17) = 1 / ofNat K 34 := by
    unfold etaParam
    have hdiv : 1 / ofNat K 17 / ofNat K 2 = 1 / ofNat K 34 := by
      rw [div_div _ _ _ h17_ne h2_ne, ← ofNat_mul]
    rw [hdiv]
    apply fmin_eq_left
    rw [div_le_iff (ofNat_pos (by omega)), div_mul_eq_mul_div, one_mul',
      le_div_iff (ofNat_pos (by omega)), ← ofNat_one, ← ofNat_mul]
    exact ofNat_le_ofNat (by omega)
  have hc0 : c0SqParam (1 / ofNat K 17) = ofNat K 33 / ofNat K 289 := by
    unfold c0SqParam
    rw [heta]
    have h1m : (1 : K) - 1 / ofNat K 34 = ofNat K 33 / ofNat K 34 := by
      rw [eq_div_iff h34_ne, sub_mul, one_mul', div_mul_cancel h34_ne]
      have h34 : ofNat K 34 = ofNat K 33 + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [h34, add_sub_cancel]
    rw [h1m, mul_div_assoc (ofNat K 4), mul_one, div_mul_div _ _ _ _ h34_ne h34_ne,
      div_eq_div_iff (mul_ne_zero h34_ne h34_ne) h289_ne, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
  have hL : LParam (1 / ofNat K 17) = ofNat K 1167 / ofNat K 11 := by
    unfold LParam
    rw [hc0]
    have h12div : ofNat K 12 / (ofNat K 33 / ofNat K 289) = ofNat K 1156 / ofNat K 11 := by
      have h33289_ne : ofNat K 33 / ofNat K 289 ≠ 0 := ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
      rw [div_eq_div_iff h33289_ne h11_ne, mul_div_assoc, eq_div_iff h289_ne,
        ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    rw [h12div, eq_div_iff h11_ne, right_distrib, one_mul', div_mul_cancel h11_ne, ← ofNat_add]
  have hlt : ofNat K 8 / ofNat K 17 < 1 / ofNat K 2 := by
    rw [div_lt_iff (ofNat_pos (by omega)), div_mul_eq_mul_div, one_mul',
      lt_div_iff (ofNat_pos (by omega)), ← ofNat_mul]
    exact ofNat_lt_ofNat (by omega)
  exact ⟨heta, hc0, hL, hlt⟩

/-! ## Section 2: Barrier Concavity & Cut Mass Budget (Section 3, eq. (3)) -/

/-- **Barrier Second-Derivative Concavity Core (Section 3, eq. (3))**:
For any finite list of pairs `(dᵢ, kᵢ)` representing eigenvalues of `D = M⁻¹/² N M⁻¹/²`
and diagonal entries of `K = M⁻¹/² U M⁻¹/²`, if `L > 0` and every `dᵢ ≥ 1 / L`, then
`∑ kᵢ² - L ∑ dᵢ kᵢ² ≤ 0`. -/
def sumSq : List (K × K) → K
  | [] => 0
  | (_, k) :: xs => k * k + sumSq xs

def sumWeightedSq : List (K × K) → K
  | [] => 0
  | (d, k) :: xs => d * (k * k) + sumWeightedSq xs

theorem barrier_second_deriv_nonpos {L : K} (hL : 0 < L) :
    ∀ xs : List (K × K),
      (∀ p ∈ xs, 1 / L ≤ p.1) →
      sumSq xs - L * sumWeightedSq xs ≤ 0 := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [sumSq, sumWeightedSq, mul_zero, sub_self]
    exact le_refl 0
  | cons p ps ih =>
    intro hmem
    have hp : 1 / L ≤ p.1 := hmem p (List.Mem.head _)
    have hps : sumSq ps - L * sumWeightedSq ps ≤ 0 :=
      ih (fun q hq => hmem q (List.Mem.tail _ hq))
    have h1 : (1 : K) ≤ L * p.1 := by
      have := mul_le_mul_of_nonneg_left hp (le_of_lt hL)
      rwa [OrderedField.mul_comm L (1 / L), div_mul_cancel (ne_of_gt hL)] at this
    have hk2 : (0 : K) ≤ p.2 * p.2 := sq_nonneg p.2
    have hhead : p.2 * p.2 - L * (p.1 * (p.2 * p.2)) ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_right h1 hk2
      rw [one_mul', OrderedField.mul_assoc] at hmul
      have := sub_nonneg.mpr hmul
      have hneg := neg_le_neg this
      rw [neg_zero] at hneg
      have heq : -(L * (p.1 * (p.2 * p.2)) - p.2 * p.2) =
          p.2 * p.2 - L * (p.1 * (p.2 * p.2)) := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rwa [heq] at hneg
    simp only [sumSq, sumWeightedSq]
    have hsplit : p.2 * p.2 + sumSq ps - L * (p.1 * (p.2 * p.2) + sumWeightedSq ps) =
        (p.2 * p.2 - L * (p.1 * (p.2 * p.2))) + (sumSq ps - L * sumWeightedSq ps) := by
      rw [OrderedField.left_distrib L]
      simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
    rw [hsplit]
    have := add_le_add hhead hps
    rwa [add_zero] at this

/-- **Spectral-Boundary Mass Bound (Section 3)**:
If `H₀ > 0` and `log(B/δ) ≥ 4 H₀`, then `H₀ / log(B/δ) ≤ 1 / 4`. -/
theorem spectral_boundary_mass_le_quarter {H0 logBd : K}
    (hH0 : 0 < H0) (hlog : ofNat K 4 * H0 ≤ logBd) :
    H0 / logBd ≤ 1 / ofNat K 4 := by
  have h4_pos : (0 : K) < ofNat K 4 := ofNat_pos (by omega)
  have hlog_pos : 0 < logBd := lt_of_lt_of_le (mul_pos h4_pos hH0) hlog
  rw [div_le_iff hlog_pos, div_mul_eq_mul_div, one_mul', le_div_iff h4_pos, OrderedField.mul_comm]
  exact hlog

/-- **Trace-Boundary Mass Bound (Section 3)**:
At `B = 8 d` (`d ≥ 1`), `2 d / B = 1 / 4`. -/
theorem trace_boundary_mass_eq_quarter {d : Nat} (hd : 1 ≤ d) :
    ofNat K (2 * d) / BParam K d = 1 / ofNat K 4 := by
  unfold BParam
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h8d_ne : ofNat K (8 * d) ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  rw [div_eq_div_iff h8d_ne h4_ne, one_mul', ← ofNat_mul]
  congr 1; omega

/-- **Good-Node Reference Mass Budget (Section 3)**:
If `p_spec ≤ 1/4` and `p_trace ≤ 1/4`, then `p_good = 1 - p_spec - p_trace ≥ 1/2`. -/
theorem good_node_mass_ge_half {pSpec pTrace : K}
    (hSpec : pSpec ≤ 1 / ofNat K 4) (hTrace : pTrace ≤ 1 / ofNat K 4) :
    1 / ofNat K 2 ≤ 1 - pSpec - pTrace := by
  have h4_ne : ofNat K 4 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt (ofNat_pos (by omega))
  have hsum : pSpec + pTrace ≤ 1 / ofNat K 2 := by
    have hadd := add_le_add hSpec hTrace
    have hq : (1 : K) / ofNat K 4 + 1 / ofNat K 4 = 1 / ofNat K 2 := by
      rw [← add_div, ← ofNat_one, ← ofNat_add, div_eq_div_iff h4_ne h2_ne, ← ofNat_mul, ← ofNat_mul]
    rwa [hq] at hadd
  have h12 : (1 : K) - 1 / ofNat K 2 = 1 / ofNat K 2 := by
    rw [eq_div_iff h2_ne, sub_mul, one_mul', div_mul_cancel h2_ne]
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2, add_sub_cancel]
  have hre : 1 - pSpec - pTrace = 1 - (pSpec + pTrace) := by
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  rw [hre, ← h12, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
  exact OrderedField.add_le_add_left 1 (neg_le_neg hsum)

/-! ## Section 3: Comparison-Boundary Witness Contraction Lemma (Section 3) -/

/-- **Concurrence-to-Ratio Bound (Section 3)**:
Given `a, b > 0`, `c0Sq > 0`, and `m, n : K`, if the squared normalized concurrence
satisfies `4 a b / (a + b + (m - n)²)² ≥ c0Sq`, then
`b ≤ 4 a / c0Sq` and `(m - n)² ≤ 4 a / c0Sq` (and symmetrically for `a, b`). -/
theorem concurrence_implies_ratio_bounds {a b m n c0Sq : K}
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 < c0Sq)
    (hconc : c0Sq ≤ ofNat K 4 * a * b / ((a + b + (m - n) * (m - n)) * (a + b + (m - n) * (m - n)))) :
    b ≤ ofNat K 4 * a / c0Sq ∧
    (m - n) * (m - n) ≤ ofNat K 4 * a / c0Sq ∧
    a ≤ ofNat K 4 * b / c0Sq ∧
    (m - n) * (m - n) ≤ ofNat K 4 * b / c0Sq := by
  let S : K := a + b + (m - n) * (m - n)
  have hmn2 : (0 : K) ≤ (m - n) * (m - n) := sq_nonneg (m - n)
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg (add_pos ha hb) hmn2
  have hS2_pos : 0 < S * S := mul_pos hS_pos hS_pos
  have hcore : c0Sq * (S * S) ≤ ofNat K 4 * a * b := (le_div_iff hS2_pos).mp hconc
  -- Note b ≤ S and (m - n)^2 ≤ S and a ≤ S
  have hb_le_S : b ≤ S := by
    change b ≤ a + b + (m - n) * (m - n)
    have h1 : b ≤ a + b := by
      have := OrderedField.add_le_add_left b (le_of_lt ha)
      rwa [add_zero, OrderedField.add_comm] at this
    exact le_trans h1 (by
      have := OrderedField.add_le_add_left (a + b) hmn2
      rwa [add_zero] at this)
  have ha_le_S : a ≤ S := by
    change a ≤ a + b + (m - n) * (m - n)
    have h1 : a ≤ a + b := by
      have := OrderedField.add_le_add_left a (le_of_lt hb)
      rwa [add_zero] at this
    exact le_trans h1 (by
      have := OrderedField.add_le_add_left (a + b) hmn2
      rwa [add_zero] at this)
  have hmn_le_S : (m - n) * (m - n) ≤ S := by
    change (m - n) * (m - n) ≤ a + b + (m - n) * (m - n)
    have := OrderedField.add_le_add_left ((m - n) * (m - n)) (le_of_lt (add_pos ha hb))
    rwa [add_zero, OrderedField.add_comm] at this
  -- Since b ≤ S, b * b ≤ S * S, so c0Sq * b * b ≤ 4 a b ⇒ c0Sq * b ≤ 4 a!
  have hb_bound : b ≤ ofNat K 4 * a / c0Sq := by
    rw [le_div_iff hc0]
    have hbb : b * b ≤ S * S := mul_le_mul hb_le_S hb_le_S (le_of_lt hb) (le_of_lt hS_pos)
    have h1 : (b * c0Sq) * b ≤ (ofNat K 4 * a) * b := by
      have hL : (b * c0Sq) * b = c0Sq * (b * b) := by ac_rfl
      rw [hL]
      exact le_trans (mul_le_mul_of_nonneg_left hbb (le_of_lt hc0)) hcore
    exact (mul_le_mul_right hb).mp h1
  -- Since (m - n)^2 ≤ S and b ≤ S, (m - n)^2 * b ≤ S * S ⇒ c0Sq * (m - n)^2 * b ≤ 4 a b ⇒ c0Sq * (m - n)^2 ≤ 4 a!
  have hmn_a : (m - n) * (m - n) ≤ ofNat K 4 * a / c0Sq := by
    rw [le_div_iff hc0]
    have hmb : (m - n) * (m - n) * b ≤ S * S :=
      mul_le_mul hmn_le_S hb_le_S (le_of_lt hb) (le_of_lt hS_pos)
    have h1 : ((m - n) * (m - n) * c0Sq) * b ≤ (ofNat K 4 * a) * b := by
      have hL : ((m - n) * (m - n) * c0Sq) * b = c0Sq * ((m - n) * (m - n) * b) := by ac_rfl
      rw [hL]
      exact le_trans (mul_le_mul_of_nonneg_left hmb (le_of_lt hc0)) hcore
    exact (mul_le_mul_right hb).mp h1
  -- Symmetric bounds with a, b swapped
  have ha_bound : a ≤ ofNat K 4 * b / c0Sq := by
    rw [le_div_iff hc0]
    have haa : a * a ≤ S * S := mul_le_mul ha_le_S ha_le_S (le_of_lt ha) (le_of_lt hS_pos)
    have h1 : (a * c0Sq) * a ≤ (ofNat K 4 * b) * a := by
      have hL : (a * c0Sq) * a = c0Sq * (a * a) := by ac_rfl
      have hR : (ofNat K 4 * b) * a = ofNat K 4 * a * b := by ac_rfl
      rw [hL, hR]
      exact le_trans (mul_le_mul_of_nonneg_left haa (le_of_lt hc0)) hcore
    exact (mul_le_mul_right ha).mp h1
  have hmn_b : (m - n) * (m - n) ≤ ofNat K 4 * b / c0Sq := by
    rw [le_div_iff hc0]
    have hma : (m - n) * (m - n) * a ≤ S * S :=
      mul_le_mul hmn_le_S ha_le_S (le_of_lt ha) (le_of_lt hS_pos)
    have h1 : ((m - n) * (m - n) * c0Sq) * a ≤ (ofNat K 4 * b) * a := by
      have hL : ((m - n) * (m - n) * c0Sq) * a = c0Sq * ((m - n) * (m - n) * a) := by ac_rfl
      have hR : (ofNat K 4 * b) * a = ofNat K 4 * a * b := by ac_rfl
      rw [hL, hR]
      exact le_trans (mul_le_mul_of_nonneg_left hma (le_of_lt hc0)) hcore
    exact (mul_le_mul_right ha).mp h1
  exact ⟨hb_bound, hmn_a, ha_bound, hmn_b⟩

/-- Elementary quadratic inequality: `(x + y)² ≤ 2 x² + 2 y²`. -/
theorem add_sq_le_two_sq (x y : K) :
    (x + y) * (x + y) ≤ ofNat K 2 * (x * x) + ofNat K 2 * (y * y) := by
  have hsq : (0 : K) ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) =
      (ofNat K 2 * (x * x) + ofNat K 2 * (y * y)) - (x + y) * (x + y) := by
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      one_mul', mul_neg, neg_mul, neg_add, neg_neg]
    refine Eq.trans (b :=
      (x * x + y * y + -(x * y) + -(x * y)) + (x * x + -(x * x)) + (y * y + -(y * y))) ?_ ?_
    · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]; ac_rfl
    · ac_rfl
  exact sub_nonneg.mp (hexp ▸ hsq)

/-- **Section 3 Comparison-Boundary Witness Contraction Lemma (Full Symbolic Proof)**:
If `a, b > 0`, `0 < c0Sq ≤ 3/4`, and `4 a b / (a + b + (m - n)²)² ≥ c0Sq`, then for
every test scalar `z : K`:
1. `(z + n)² + b ≤ 2 (z + m)² + (12 / c0Sq) a ≤ (12 / c0Sq) ((z + m)² + a)`,
2. `(z + m)² + a ≤ 2 (z + n)² + (12 / c0Sq) b ≤ (12 / c0Sq) ((z + n)² + b)`.
Since `12 / c0Sq < L = 1 + 12 / c0Sq`, this contradicts `M, N` hitting the comparison
boundary `L⁻¹ N ⪯ M ⪯ L N`! -/
theorem witness_contraction_quadratic {a b m n z c0Sq : K}
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 < c0Sq) (h2_le : ofNat K 2 ≤ ofNat K 12 / c0Sq)
    (hconc : c0Sq ≤ ofNat K 4 * a * b / ((a + b + (m - n) * (m - n)) * (a + b + (m - n) * (m - n)))) :
    (z + n) * (z + n) + b ≤ ofNat K 2 * ((z + m) * (z + m)) + (ofNat K 12 / c0Sq) * a ∧
    (z + n) * (z + n) + b ≤ (ofNat K 12 / c0Sq) * ((z + m) * (z + m) + a) ∧
    (z + m) * (z + m) + a ≤ ofNat K 2 * ((z + n) * (z + n)) + (ofNat K 12 / c0Sq) * b ∧
    (z + m) * (z + m) + a ≤ (ofNat K 12 / c0Sq) * ((z + n) * (z + n) + b) := by
  have hrat := concurrence_implies_ratio_bounds ha hb hc0 hconc
  have h12_eq : ofNat K 2 * (ofNat K 4 * a / c0Sq) + ofNat K 4 * a / c0Sq = (ofNat K 12 / c0Sq) * a := by
    rw [mul_div_assoc, ← add_div, div_mul_eq_mul_div]
    congr 1
    have h8 : ofNat K 2 * (ofNat K 4 * a) = ofNat K 8 * a := by
      rw [← OrderedField.mul_assoc, ← ofNat_mul]
    rw [h8, ← right_distrib, ← ofNat_add]
  have h12_eq_b : ofNat K 2 * (ofNat K 4 * b / c0Sq) + ofNat K 4 * b / c0Sq = (ofNat K 12 / c0Sq) * b := by
    rw [mul_div_assoc, ← add_div, div_mul_eq_mul_div]
    congr 1
    have h8 : ofNat K 2 * (ofNat K 4 * b) = ofNat K 8 * b := by
      rw [← OrderedField.mul_assoc, ← ofNat_mul]
    rw [h8, ← right_distrib, ← ofNat_add]
  -- Bound 1: (z + n)^2 + b ≤ 2(z + m)^2 + (12/c0Sq) a
  have hB1 : (z + n) * (z + n) + b ≤ ofNat K 2 * ((z + m) * (z + m)) + (ofNat K 12 / c0Sq) * a := by
    have hzn : z + n = (z + m) + (n - m) := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (z + n) + (m + -m)) ?_ ?_
      · rw [add_neg_cancel', add_zero]
      · ac_rfl
    have hnm_sq : (n - m) * (n - m) = (m - n) * (m - n) := by
      have hneg : n - m = -(m - n) := by
        simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [hneg, neg_mul, mul_neg, neg_neg]
    have htri := add_sq_le_two_sq (z + m) (n - m)
    rw [← hzn, hnm_sq] at htri
    have hstep1 := add_le_add htri hrat.1
    have hstep2 : ofNat K 2 * ((m - n) * (m - n)) ≤ ofNat K 2 * (ofNat K 4 * a / c0Sq) :=
      mul_le_mul_of_nonneg_left hrat.2.1 (ofNat_nonneg _)
    have h2 := OrderedField.add_le_add_left (ofNat K 2 * ((z + m) * (z + m)))
      (add_le_add hstep2 (le_refl (ofNat K 4 * a / c0Sq)))
    rw [h12_eq] at h2
    exact le_trans hstep1 (by rwa [OrderedField.add_assoc])
  have hB1' : (z + n) * (z + n) + b ≤ (ofNat K 12 / c0Sq) * ((z + m) * (z + m) + a) := by
    rw [OrderedField.left_distrib (ofNat K 12 / c0Sq)]
    exact le_trans hB1 (add_le_add_right ((ofNat K 12 / c0Sq) * a) (mul_le_mul_of_nonneg_right h2_le (sq_nonneg (z + m))))
  -- Bound 2: symmetric
  have hB2 : (z + m) * (z + m) + a ≤ ofNat K 2 * ((z + n) * (z + n)) + (ofNat K 12 / c0Sq) * b := by
    have hzm : z + m = (z + n) + (m - n) := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (z + m) + (n + -n)) ?_ ?_
      · rw [add_neg_cancel', add_zero]
      · ac_rfl
    have htri := add_sq_le_two_sq (z + n) (m - n)
    rw [← hzm] at htri
    have hstep1 := add_le_add htri hrat.2.2.1
    have hstep2 : ofNat K 2 * ((m - n) * (m - n)) ≤ ofNat K 2 * (ofNat K 4 * b / c0Sq) :=
      mul_le_mul_of_nonneg_left hrat.2.2.2 (ofNat_nonneg _)
    have h2 := OrderedField.add_le_add_left (ofNat K 2 * ((z + n) * (z + n)))
      (add_le_add hstep2 (le_refl (ofNat K 4 * b / c0Sq)))
    rw [h12_eq_b] at h2
    exact le_trans hstep1 (by rwa [OrderedField.add_assoc])
  have hB2' : (z + m) * (z + m) + a ≤ (ofNat K 12 / c0Sq) * ((z + n) * (z + n) + b) := by
    rw [OrderedField.left_distrib (ofNat K 12 / c0Sq)]
    exact le_trans hB2 (add_le_add_right ((ofNat K 12 / c0Sq) * b) (mul_le_mul_of_nonneg_right h2_le (sq_nonneg (z + n))))
  exact ⟨hB1, hB1', hB2, hB2'⟩

/-! ## Section 4: Equation (1) Infidelity Summation & Theorem 1 Closure -/

/-- **Theorem 1 (`t:gap`, eq. (1)) Infidelity Summation**:
If the comparison-boundary mass `w_cmp ≥ 0` and interior-terminal mass `w_term ≥ 0` satisfy
`w_cmp + w_term ≥ 1 / 2`, and the total infidelity `1 - F` satisfies
`1 - F ≥ μ δ² (ℓ - η)² w_cmp + μ δ² w_term` (with `0 < ℓ < 1`, `μ > 0`, `δ > 0`),
then `F ≤ 1 - (1 / 2) μ δ² (ℓ - η)²`. -/
theorem theorem1_fidelity_upper_bound {mu delta l F wCmp wTerm : K}
    (hmu : 0 < mu) (hdelta : 0 < delta) (hl0 : 0 < l) (hl1 : l < 1)
    (hwTerm : 0 ≤ wTerm)
    (hmass : 1 / ofNat K 2 ≤ wCmp + wTerm)
    (hinfid : mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * wCmp +
              mu * (delta * delta) * wTerm ≤ 1 - F) :
    F ≤ 1 - fidelityGap mu delta l := by
  have hb := etaParam_bounds hl0 hl1
  have hsub_pos : 0 < l - etaParam l := hb.2.2.2.2.1
  have hsub_lt1 : l - etaParam l < 1 := hb.2.2.2.2.2
  have hsq_le1 : (l - etaParam l) * (l - etaParam l) ≤ 1 := by
    have h1 := mul_le_mul (le_of_lt hsub_lt1) (le_of_lt hsub_lt1) (le_of_lt hsub_pos) (le_of_lt zero_lt_one)
    rwa [one_mul'] at h1
  have hmd2_pos : 0 < mu * (delta * delta) := mul_pos hmu (mul_pos hdelta hdelta)
  have hterm_le : mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * wTerm ≤
      mu * (delta * delta) * wTerm := by
    have h1 := mul_le_mul_of_nonneg_left hsq_le1 (le_of_lt hmd2_pos)
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hwTerm
  have hcomb : mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * (wCmp + wTerm) ≤ 1 - F := by
    rw [OrderedField.left_distrib]
    exact le_trans (OrderedField.add_le_add_left _ hterm_le) hinfid
  have hgap_le : fidelityGap mu delta l ≤ 1 - F := by
    unfold fidelityGap
    have hcoeff_nonneg : 0 ≤ mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) :=
      le_of_lt (mul_pos hmd2_pos (mul_pos hsub_pos hsub_pos))
    have hmul := mul_le_mul_of_nonneg_left hmass hcoeff_nonneg
    have hL : mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) * (1 / ofNat K 2) =
        1 / ofNat K 2 * mu * (delta * delta) * ((l - etaParam l) * (l - etaParam l)) := by ac_rfl
    rw [hL] at hmul
    exact le_trans hmul hcomb
  -- 1 - F ≥ gap ⇒ F ≤ 1 - gap
  have h1 := add_le_add_right F hgap_le
  have hR : 1 - F + F = 1 := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
      OrderedField.add_comm (-F), add_neg_cancel', add_zero]
  rw [hR] at h1
  have h2 := sub_le_sub_right h1 (fidelityGap mu delta l)
  have hL : fidelityGap mu delta l + F - fidelityGap mu delta l = F := by
    rw [OrderedField.add_comm, add_sub_cancel]
  rwa [hL] at h2

/-- **Theorem 1 Heralded Exact Conversion Corollary**:
Any heralded exact LOCC protocol with success probability `p_succ` induces a channel
with fidelity `F ≥ p_succ`, hence `p_succ ≤ 1 - (1 / 2) μ δ² (ℓ - η)² < 1`. -/
theorem theorem1_heralded_upper_bound {mu delta l pSucc F : K}
    (hmu : 0 < mu) (hdelta : 0 < delta) (hl0 : 0 < l) (hl1 : l < 1)
    (hpF : pSucc ≤ F) (hF : F ≤ 1 - fidelityGap mu delta l) :
    pSucc ≤ 1 - fidelityGap mu delta l ∧ pSucc < 1 := by
  have hgap := fidelityGap_pos hmu hdelta hl0 hl1
  have h1 : 1 - fidelityGap mu delta l < 1 := by
    have := OrderedField.add_lt_add_left (1 : K) (neg_lt_zero hgap)
    rwa [add_zero, ← OrderedField.sub_eq_add_neg] at this
  exact ⟨le_trans hpF hF, lt_of_le_of_lt (le_trans hpF hF) h1⟩

end LoccFidelityGap

end AntisymLoccFidelityGap
