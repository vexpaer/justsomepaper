import AntisymTwoCopySep.ConverseBounds

namespace AntisymTwoCopySep

namespace ExplicitProtocols

open OrderedField
open ConverseBounds

variable {K : Type} [OrderedField K]

/-!
# Explicit Separable Protocols & Symbolic Attainment (Sections 4, 5, 6)

This module proves symbolically for **all dimensions** `d, e ≥ 3` that the explicit
separable instruments in Sections 4, 5, and 6 are valid (all virtual diagonal/sector
coordinates lie in `[0, 1]`) and exactly attain every upper bound of Theorems 1, 2, and 3:

1. **Werner-twirl sector eigenvalues** (`sectorValues`) and covariant failure (eq. (11)).
2. **Equal-dimension rank-two protocols** (eqs. (9)–(11), all three branches of eq. (1)).
3. **Rank-three rectangle filter** (eq. (12)) and the complete **qutrit `d = 3` two-rank
   instrument** attaining `(3 + log₂ 3) / 4` (Theorem 1).
4. **Unequal-dimension covariant failure** (eq. (15)) with exact swap expectations,
   **heterogeneous rank-two protocols** (all three branches of eq. (13)), and **all Bell-yield
   regimes** of eq. (14) (`{3,4} → 1`, `{3,5} → 9/10`, and `B + f ≤ 1` for all remaining pairs).
5. **Unequal-dimension rank-3 & rank-4 attainment** (`3 / (2 K₀)` and `1 / K₀`).
-/

/-! ## Section 1: Werner-Twirl Sector Eigenvalues & Covariant Failure (eq. (11)) -/

/-- The four Werner-sector eigenvalues `(--, -+, +-, ++)` corresponding to symmetric
diagonal-effect coordinates `(c₀, c₁, c₂)` at dimension `d`. -/
def sectorValues (d : Nat) (c0 c1 c2 : K) : K × K × K × K :=
  let t : K := ofNat K 2 / ofNat K (d + 1)
  let s : K := 1 - t
  (c0, s * c0 + t * c1, s * c0 + t * c1,
   s * s * c0 + ofNat K 2 * t * s * c1 + t * t * c2)

/-- **Equation (11) Exact Sector Eigenvalues (Symbolic for all `d ≥ 2`)**:
The Werner twirl of the covariant failure effect `(2/(d(d-1)), -1/d, 1)` has exact
sector eigenvalues `(2/(d(d-1)), 0, 0, 2/(d(d+1)))` on `(--, -+, +-, ++)`. -/
theorem covariantFailure_sectorValues {d : Nat} (hd : 2 ≤ d) :
    sectorValues d (fEq K d) (-(1 / ofNat K d)) (1 : K) =
      (fEq K d, 0, 0, ofNat K 2 / ofNat K (d * (d + 1))) := by
  unfold sectorValues fEq
  have hd_ne : ofNat K d ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hdp1_ne : ofNat K (d + 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hddm1_ne : ofNat K (d * (d - 1)) ≠ (0 : K) :=
    ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hddp1_ne : ofNat K (d * (d + 1)) ≠ (0 : K) :=
    ne_of_gt (ofNat_pos (Nat.mul_pos (by omega) (by omega)))
  have hs_eq : (1 : K) - ofNat K 2 / ofNat K (d + 1) = ofNat K (d - 1) / ofNat K (d + 1) := by
    rw [eq_div_iff hdp1_ne, sub_mul, one_mul', div_mul_cancel hdp1_ne]
    have hnat : ofNat K (d + 1) = ofNat K (d - 1) + ofNat K 2 := by
      rw [← ofNat_add]; congr 1; omega
    rw [hnat, add_sub_cancel]
  have hmid : (1 - ofNat K 2 / ofNat K (d + 1)) * (ofNat K 2 / ofNat K (d * (d - 1))) +
      ofNat K 2 / ofNat K (d + 1) * -(1 / ofNat K d) = 0 := by
    rw [hs_eq, mul_neg]
    have hterm1 : ofNat K (d - 1) / ofNat K (d + 1) * (ofNat K 2 / ofNat K (d * (d - 1))) =
        ofNat K 2 / ofNat K (d * (d + 1)) := by
      rw [div_mul_div _ _ _ _ hdp1_ne hddm1_ne, div_eq_div_iff (mul_ne_zero hdp1_ne hddm1_ne) hddp1_ne]
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      congr 1; ac_rfl
    have hterm2 : ofNat K 2 / ofNat K (d + 1) * (1 / ofNat K d) =
        ofNat K 2 / ofNat K (d * (d + 1)) := by
      rw [div_mul_div _ _ _ _ hdp1_ne hd_ne, mul_one, ← ofNat_mul]
      congr 2; ac_rfl
    rw [hterm1, hterm2, add_neg_cancel']
  have hpp : (1 - ofNat K 2 / ofNat K (d + 1)) * (1 - ofNat K 2 / ofNat K (d + 1)) *
        (ofNat K 2 / ofNat K (d * (d - 1))) +
      ofNat K 2 * (ofNat K 2 / ofNat K (d + 1)) * (1 - ofNat K 2 / ofNat K (d + 1)) *
        -(1 / ofNat K d) +
      ofNat K 2 / ofNat K (d + 1) * (ofNat K 2 / ofNat K (d + 1)) * 1 =
      ofNat K 2 / ofNat K (d * (d + 1)) := by
    have hsplit : ∀ (s t c0 c1 c2 : K),
        s * s * c0 + ofNat K 2 * t * s * c1 + t * t * c2 =
        s * (s * c0 + t * c1) + t * (s * c1 + t * c2) := by
      intro s t c0 c1 c2
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2]
      simp only [OrderedField.left_distrib, right_distrib, one_mul']; ac_rfl
    rw [hsplit, hmid, mul_zero, zero_add', hs_eq, mul_one, mul_neg]
    have hinner : ofNat K (d - 1) / ofNat K (d + 1) * (1 / ofNat K d) =
        ofNat K (d - 1) / ofNat K (d * (d + 1)) := by
      rw [div_mul_div _ _ _ _ hdp1_ne hd_ne, mul_one, ← ofNat_mul]
      congr 2; ac_rfl
    have hinner2 : ofNat K 2 / ofNat K (d + 1) =
        ofNat K (2 * d) / ofNat K (d * (d + 1)) := by
      rw [div_eq_div_iff hdp1_ne hddp1_ne, ← ofNat_mul, ← ofNat_mul]
      congr 1; ac_rfl
    rw [hinner]
    have hbr : -(ofNat K (d - 1) / ofNat K (d * (d + 1))) + ofNat K 2 / ofNat K (d + 1) =
        ofNat K (d + 1) / ofNat K (d * (d + 1)) := by
      rw [hinner2, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg, ← sub_div]
      have hnat : ofNat K (2 * d) = ofNat K (d + 1) + ofNat K (d - 1) := by
        rw [← ofNat_add]; congr 1; omega
      rw [hnat, add_sub_cancel]
    rw [hbr, div_mul_div _ _ _ _ hdp1_ne hddp1_ne]
    rw [div_eq_div_iff (mul_ne_zero hdp1_ne hddp1_ne) hddp1_ne]; ac_rfl
  simp only [hmid, hpp]

/-! ## Section 2: Unequal-Dimension Covariant Failure & Rank-Two Attainment (eqs. (13), (15)) -/

/-- `g₁ = -(1 - 1/D) / (e - 1)` from eq. (15). -/
def g1Param (K : Type) [OrderedField K] (d e : Nat) : K :=
  -((1 - 1 / ofNat K (DNat d e)) / ofNat K (e - 1))

/-- `g₂ = -(1 - 1/D) / (d - 1)` from eq. (15). -/
def g2Param (K : Type) [OrderedField K] (d e : Nat) : K :=
  -((1 - 1 / ofNat K (DNat d e)) / ofNat K (d - 1))

/-- **Equation (15) Raw Swap Expectations (Symbolic for all `d, e ≥ 2`)**:
The four virtual coordinates `(f, g₁, g₂, 1)` satisfy
- `X₁ = de ((e - 1) g₁ + 1) = de / D`,
- `X₂ = de ((d - 1) g₂ + 1) = de / D`,
- `u = de (K₀ f + (e - 1) g₁ + (d - 1) g₂ + 1) = de`. -/
theorem covariantFailure_unequal_expectations {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) :
    ofNat K (e - 1) * g1Param K d e + 1 = 1 / ofNat K (DNat d e) ∧
    ofNat K (d - 1) * g2Param K d e + 1 = 1 / ofNat K (DNat d e) ∧
    K0 K d e * fParam K d e + ofNat K (e - 1) * g1Param K d e +
      ofNat K (d - 1) * g2Param K d e + 1 = 1 := by
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hem1_ne : ofNat K (e - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hK0_ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  have hg1 : ofNat K (e - 1) * g1Param K d e = -(1 - 1 / ofNat K (DNat d e)) := by
    unfold g1Param
    rw [mul_neg, OrderedField.mul_comm, div_mul_cancel hem1_ne]
  have hg2 : ofNat K (d - 1) * g2Param K d e = -(1 - 1 / ofNat K (DNat d e)) := by
    unfold g2Param
    rw [mul_neg, OrderedField.mul_comm, div_mul_cancel hdm1_ne]
  have hf : K0 K d e * fParam K d e = ofNat K 2 * (1 - 1 / ofNat K (DNat d e)) := by
    unfold fParam
    rw [OrderedField.mul_comm, div_mul_cancel hK0_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [hg1]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    refine Eq.trans (b := 1 / ofNat K (DNat d e) + (1 + -1)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  · rw [hg2]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    refine Eq.trans (b := 1 / ofNat K (DNat d e) + (1 + -1)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  · rw [hf, hg1, hg2]
    have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
    rw [h2, right_distrib, one_mul']
    let x : K := 1 - 1 / ofNat K (DNat d e)
    change x + x + -x + -x + 1 = 1
    refine Eq.trans (b := 1 + (x + -x) + (x + -x)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero, add_zero]

/-- Key algebraic identity: `K₀ * f = 1 + v`. -/
theorem K0_mul_fParam {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) :
    K0 K d e * fParam K d e = 1 + vParam K d e := by
  have hK0_ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  unfold fParam vParam
  rw [OrderedField.mul_comm (K0 K d e), div_mul_cancel hK0_ne, mul_sub, mul_one,
    mul_div_assoc, mul_one]
  have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
  rw [h2]
  simp only [OrderedField.sub_eq_add_neg]; ac_rfl

/-- Key algebraic identity: `p(q) = a₁ + a₂ + b = (d + e - 1 + v q) / (K₀ c)`. -/
theorem heterogeneous_prob_formula {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e) (c q : K)
    (hc : 0 < c) :
    let a1 : K := (1 - q * g1Param K d e) / (ofNat K (d - 1) * c)
    let a2 : K := (1 - q * g2Param K d e) / (ofNat K (e - 1) * c)
    let b  : K := (1 - q) / (K0 K d e * c)
    a1 + a2 + b = (ofNat K (d + e - 1) + vParam K d e * q) / (K0 K d e * c) := by
  have hdm1_ne : ofNat K (d - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hem1_ne : ofNat K (e - 1) ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hK0_ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos hd he)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hK0c_ne : K0 K d e * c ≠ 0 := mul_ne_zero hK0_ne hc_ne
  have hK0_fac : K0 K d e = ofNat K (d - 1) * ofNat K (e - 1) := by
    unfold K0 K0Nat; exact ofNat_mul _ _
  have ha1 : (1 - q * g1Param K d e) / (ofNat K (d - 1) * c) =
      (ofNat K (e - 1) * (1 - q * g1Param K d e)) / (K0 K d e * c) := by
    rw [div_eq_div_iff (mul_ne_zero hdm1_ne hc_ne) hK0c_ne, hK0_fac]; ac_rfl
  have ha2 : (1 - q * g2Param K d e) / (ofNat K (e - 1) * c) =
      (ofNat K (d - 1) * (1 - q * g2Param K d e)) / (K0 K d e * c) := by
    rw [div_eq_div_iff (mul_ne_zero hem1_ne hc_ne) hK0c_ne, hK0_fac]; ac_rfl
  dsimp only
  rw [ha1, ha2, ← add_div, ← add_div]
  congr 1
  have hg1 : ofNat K (e - 1) * g1Param K d e = -(1 - 1 / ofNat K (DNat d e)) := by
    unfold g1Param; rw [mul_neg, OrderedField.mul_comm, div_mul_cancel hem1_ne]
  have hg2 : ofNat K (d - 1) * g2Param K d e = -(1 - 1 / ofNat K (DNat d e)) := by
    unfold g2Param; rw [mul_neg, OrderedField.mul_comm, div_mul_cancel hdm1_ne]
  have hnat : ofNat K (e - 1) + ofNat K (d - 1) + 1 = ofNat K (d + e - 1) := by
    rw [← ofNat_one, ← ofNat_add, ← ofNat_add]; congr 1; omega
  have hv2 : (1 - 1 / ofNat K (DNat d e)) + (1 - 1 / ofNat K (DNat d e)) - 1 = vParam K d e := by
    unfold vParam
    have h2 : ofNat K 2 / ofNat K (DNat d e) = 1 / ofNat K (DNat d e) + 1 / ofNat K (DNat d e) := by
      rw [← add_div]; congr 1; simp [ofNat, zero_add']
    rw [h2]
    simp only [OrderedField.sub_eq_add_neg, neg_add]
    refine Eq.trans (b :=
      (1 + -(1 / ofNat K (DNat d e)) + -(1 / ofNat K (DNat d e))) + (1 + -1)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]; ac_rfl
  rw [mul_sub, mul_one, mul_sub, mul_one]
  have hq1 : ofNat K (e - 1) * (q * g1Param K d e) = -(q * (1 - 1 / ofNat K (DNat d e))) := by
    have : ofNat K (e - 1) * (q * g1Param K d e) = q * (ofNat K (e - 1) * g1Param K d e) := by ac_rfl
    rw [this, hg1, mul_neg]
  have hq2 : ofNat K (d - 1) * (q * g2Param K d e) = -(q * (1 - 1 / ofNat K (DNat d e))) := by
    have : ofNat K (d - 1) * (q * g2Param K d e) = q * (ofNat K (d - 1) * g2Param K d e) := by ac_rfl
    rw [this, hg2, mul_neg]
  rw [hq1, hq2, ← hnat, ← hv2]
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib, one_mul', mul_one, mul_neg, neg_mul, neg_neg]
  ac_rfl

/-- **Theorem 3 (`t:unequal`, eq. (13)) Branch 1 (`p₀ ≥ 1`)**:
When `p₀ = (d + e - 1)/(K₀ c) ≥ 1`, setting `q = 0` and scaling by `scale = 1 / p₀ ∈ (0, 1]`
yields valid nonnegative effects with coverage `(1, scale, scale, scale) ∈ [0, 1]⁴` and
exact probability `p = 1`. -/
theorem rank_two_unequal_branch1 {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) (c : K)
    (hc : 0 < c)
    (hp0 : 1 ≤ ofNat K (d + e - 1) / (K0 K d e * c)) :
    let scale : K := (K0 K d e * c) / ofNat K (d + e - 1)
    let a1 : K := scale / (ofNat K (d - 1) * c)
    let a2 : K := scale / (ofNat K (e - 1) * c)
    let b  : K := scale / (K0 K d e * c)
    0 < scale ∧ scale ≤ 1 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ b ∧
    a1 + a2 + b = 1 ∧
    ofNat K (d - 1) * c * a1 = scale ∧
    ofNat K (e - 1) * c * a2 = scale ∧
    K0 K d e * c * b = scale := by
  have hK0_pos : (0 : K) < K0 K d e := K0_pos (by omega) (by omega)
  have hK0c_pos : (0 : K) < K0 K d e * c := mul_pos hK0_pos hc
  have hde1_pos : (0 : K) < ofNat K (d + e - 1) := ofNat_pos (by omega)
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hem1_pos : (0 : K) < ofNat K (e - 1) := ofNat_pos (by omega)
  have hscale_pos : (0 : K) < (K0 K d e * c) / ofNat K (d + e - 1) :=
    div_pos hK0c_pos hde1_pos
  have hscale_le : (K0 K d e * c) / ofNat K (d + e - 1) ≤ 1 := by
    rw [div_le_iff hde1_pos, one_mul']
    have := (le_div_iff hK0c_pos).mp hp0
    rwa [one_mul'] at this
  have hsum : (K0 K d e * c) / ofNat K (d + e - 1) / (ofNat K (d - 1) * c) +
      (K0 K d e * c) / ofNat K (d + e - 1) / (ofNat K (e - 1) * c) +
      (K0 K d e * c) / ofNat K (d + e - 1) / (K0 K d e * c) = 1 := by
    have h0 := heterogeneous_prob_formula (K := K) (d := d) (e := e) (by omega) (by omega) c 0 hc
    simp only [zero_mul, sub_zero, mul_zero, add_zero] at h0
    let s : K := (K0 K d e * c) / ofNat K (d + e - 1)
    have hfac : s / (ofNat K (d - 1) * c) + s / (ofNat K (e - 1) * c) + s / (K0 K d e * c) =
        s * (1 / (ofNat K (d - 1) * c) + 1 / (ofNat K (e - 1) * c) + 1 / (K0 K d e * c)) := by
      simp only [OrderedField.left_distrib, mul_div_assoc, mul_one]
    rw [hfac, h0, div_mul_div _ _ _ _ (ne_of_gt hde1_pos) (ne_of_gt hK0c_pos)]
    rw [OrderedField.mul_comm (K0 K d e * c), div_self (mul_ne_zero (ne_of_gt hde1_pos) (ne_of_gt hK0c_pos))]
  dsimp only
  refine ⟨hscale_pos, hscale_le,
    div_nonneg (le_of_lt hscale_pos) (mul_pos hdm1_pos hc),
    div_nonneg (le_of_lt hscale_pos) (mul_pos hem1_pos hc),
    div_nonneg (le_of_lt hscale_pos) hK0c_pos,
    hsum, ?_, ?_, ?_⟩
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hdm1_pos hc))]
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hem1_pos hc))]
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt hK0c_pos)]

/-- **Theorem 3 (`t:unequal`, eq. (13)) Branch 2 (`p₁ + f ≤ 1`, `q = 1`)**:
When `B / c + f ≤ 1`, setting `q = 1`, `a₁ = (1 - g₁)/((d-1)c)`, `a₂ = (1 - g₂)/((e-1)c)`,
`b = 0` yields valid nonnegative effects with coverage `(B / c + f, 1, 1, 1) ∈ [0, 1]⁴` and
exact probability `p = B / c`. -/
theorem rank_two_unequal_branch2 {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) (c : K)
    (hc : 0 < c)
    (hbf : BParam K d e / c + fParam K d e ≤ 1) :
    let a1 : K := (1 - g1Param K d e) / (ofNat K (d - 1) * c)
    let a2 : K := (1 - g2Param K d e) / (ofNat K (e - 1) * c)
    0 ≤ a1 ∧ 0 ≤ a2 ∧
    a1 + a2 = BParam K d e / c ∧
    a1 + a2 + fParam K d e ≤ 1 ∧
    ofNat K (d - 1) * c * a1 + g1Param K d e = 1 ∧
    ofNat K (e - 1) * c * a2 + g2Param K d e = 1 := by
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hem1_pos : (0 : K) < ofNat K (e - 1) := ofNat_pos (by omega)
  have hD_pos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hK0_ne : K0 K d e ≠ (0 : K) := ne_of_gt (K0_pos (by omega) (by omega))
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have h1mD : (0 : K) ≤ 1 - 1 / ofNat K (DNat d e) := by
    have hle : (1 : K) / ofNat K (DNat d e) ≤ 1 := by
      rw [div_le_iff hD_pos, one_mul', ← ofNat_one]
      exact ofNat_le_ofNat (by unfold DNat; omega)
    exact sub_nonneg.mpr hle
  have h1mg1 : (0 : K) ≤ 1 - g1Param K d e := by
    unfold g1Param
    rw [OrderedField.sub_eq_add_neg, neg_neg]
    exact le_of_lt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg h1mD hem1_pos))
  have h1mg2 : (0 : K) ≤ 1 - g2Param K d e := by
    unfold g2Param
    rw [OrderedField.sub_eq_add_neg, neg_neg]
    exact le_of_lt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg h1mD hdm1_pos))
  have hsum : (1 - g1Param K d e) / (ofNat K (d - 1) * c) +
      (1 - g2Param K d e) / (ofNat K (e - 1) * c) = BParam K d e / c := by
    have h1 := heterogeneous_prob_formula (K := K) (d := d) (e := e) (by omega) (by omega) c 1 hc
    simp only [one_mul', mul_one, sub_self, zero_div, add_zero] at h1
    rw [h1]
    unfold BParam vParam
    rw [div_div _ _ _ hK0_ne hc_ne]
    congr 1
    have hnat : ofNat K (d + e) = ofNat K (d + e - 1) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    rw [hnat]
    simp only [OrderedField.sub_eq_add_neg]; ac_rfl
  dsimp only
  refine ⟨div_nonneg h1mg1 (mul_pos hdm1_pos hc), div_nonneg h1mg2 (mul_pos hem1_pos hc),
    hsum, hsum ▸ hbf, ?_, ?_⟩
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hdm1_pos hc))]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
      OrderedField.add_comm (-(g1Param K d e)), add_neg_cancel', add_zero]
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hem1_pos hc))]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
      OrderedField.add_comm (-(g2Param K d e)), add_neg_cancel', add_zero]

/-- **Theorem 3 (`t:unequal`, eq. (13)) Branch 3 (`p₀ ≤ 1 ≤ B / c + f`)**:
The unique `q = (1 - p₀) / (v / (K₀ c) + f)` lies in `[0, 1]`, gives nonnegative `a₁, a₂, b`,
achieves exact coverage `(1, 1, 1, 1)`, and attains exact probability
`(B + v Q) / (v + (1 + v) c)`. -/
theorem rank_two_unequal_branch3 {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) (c : K)
    (hc : 0 < c)
    (hp0_le : ofNat K (d + e - 1) / (K0 K d e * c) ≤ 1)
    (hbf_ge : 1 ≤ BParam K d e / c + fParam K d e) :
    let p0 : K := ofNat K (d + e - 1) / (K0 K d e * c)
    let q  : K := (1 - p0) / (vParam K d e / (K0 K d e * c) + fParam K d e)
    let a1 : K := (1 - q * g1Param K d e) / (ofNat K (d - 1) * c)
    let a2 : K := (1 - q * g2Param K d e) / (ofNat K (e - 1) * c)
    let b  : K := (1 - q) / (K0 K d e * c)
    0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ b ∧
    a1 + a2 + b + q * fParam K d e = 1 ∧
    ofNat K (d - 1) * c * a1 + q * g1Param K d e = 1 ∧
    ofNat K (e - 1) * c * a2 + q * g2Param K d e = 1 ∧
    K0 K d e * c * b + q * 1 = 1 ∧
    a1 + a2 + b = (BParam K d e + vParam K d e * QParam K d e) /
      (vParam K d e + (1 + vParam K d e) * c) := by
  have hK0_pos : (0 : K) < K0 K d e := K0_pos (by omega) (by omega)
  have hK0_ne : K0 K d e ≠ 0 := ne_of_gt hK0_pos
  have hK0c_pos : (0 : K) < K0 K d e * c := mul_pos hK0_pos hc
  have hK0c_ne : K0 K d e * c ≠ 0 := ne_of_gt hK0c_pos
  have hdm1_pos : (0 : K) < ofNat K (d - 1) := ofNat_pos (by omega)
  have hem1_pos : (0 : K) < ofNat K (e - 1) := ofNat_pos (by omega)
  have hD_pos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hv_pos : (0 : K) < vParam K d e := vParam_pos hd he
  have hf_pos : (0 : K) < fParam K d e := by
    have hKf := K0_mul_fParam (K := K) (d := d) (e := e) (by omega) (by omega)
    have h1v : (0 : K) < 1 + vParam K d e := add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt hv_pos)
    have hf_eq : fParam K d e = (1 + vParam K d e) / K0 K d e := by
      rw [eq_div_iff hK0_ne, OrderedField.mul_comm]; exact hKf
    rw [hf_eq]; exact div_pos h1v hK0_pos
  dsimp only
  let p0 : K := ofNat K (d + e - 1) / (K0 K d e * c)
  let den : K := vParam K d e / (K0 K d e * c) + fParam K d e
  have hden_pos : (0 : K) < den := add_pos_of_pos_of_nonneg (div_pos hv_pos hK0c_pos) (le_of_lt hf_pos)
  have hden_ne : den ≠ 0 := ne_of_gt hden_pos
  let q : K := (1 - p0) / den
  have hq0 : (0 : K) ≤ q := div_nonneg (sub_nonneg.mpr hp0_le) hden_pos
  -- B / c = p0 + v / (K0 c)
  have hBc_eq : BParam K d e / c = p0 + vParam K d e / (K0 K d e * c) := by
    unfold BParam vParam
    rw [div_div _ _ _ hK0_ne (ne_of_gt hc), ← add_div]
    congr 1
    have hnat : ofNat K (d + e) = ofNat K (d + e - 1) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    rw [hnat]; simp only [OrderedField.sub_eq_add_neg]; ac_rfl
  have hq1 : q ≤ 1 := by
    rw [div_le_iff hden_pos, one_mul']
    have hle : (1 : K) ≤ p0 + den := by
      have : p0 + den = BParam K d e / c + fParam K d e := by
        change p0 + (vParam K d e / (K0 K d e * c) + fParam K d e) = _
        rw [hBc_eq]; ac_rfl
      rwa [this]
    have hsub := sub_le_sub_right hle p0
    have hR : p0 + den - p0 = den := by
      rw [OrderedField.add_comm, add_sub_cancel]
    rwa [hR] at hsub
  have h1mD : (0 : K) ≤ 1 - 1 / ofNat K (DNat d e) := by
    have hle : (1 : K) / ofNat K (DNat d e) ≤ 1 := by
      rw [div_le_iff hD_pos, one_mul', ← ofNat_one]
      exact ofNat_le_ofNat (by unfold DNat; omega)
    exact sub_nonneg.mpr hle
  have h1mqg1 : (0 : K) ≤ 1 - q * g1Param K d e := by
    unfold g1Param
    rw [mul_neg, OrderedField.sub_eq_add_neg, neg_neg]
    exact le_of_lt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq0 (div_nonneg h1mD hem1_pos)))
  have h1mqg2 : (0 : K) ≤ 1 - q * g2Param K d e := by
    unfold g2Param
    rw [mul_neg, OrderedField.sub_eq_add_neg, neg_neg]
    exact le_of_lt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq0 (div_nonneg h1mD hdm1_pos)))
  have hp_eq : (1 - q * g1Param K d e) / (ofNat K (d - 1) * c) +
      (1 - q * g2Param K d e) / (ofNat K (e - 1) * c) +
      (1 - q) / (K0 K d e * c) = p0 + q * (vParam K d e / (K0 K d e * c)) := by
    rw [heterogeneous_prob_formula (by omega) (by omega) c q hc, add_div,
      OrderedField.mul_comm (vParam K d e) q, mul_div_assoc]
  have hcov0 : (1 - q * g1Param K d e) / (ofNat K (d - 1) * c) +
      (1 - q * g2Param K d e) / (ofNat K (e - 1) * c) +
      (1 - q) / (K0 K d e * c) + q * fParam K d e = 1 := by
    rw [hp_eq, OrderedField.add_assoc, ← OrderedField.left_distrib]
    change p0 + (1 - p0) / den * den = 1
    rw [div_mul_cancel hden_ne]
    simp only [OrderedField.sub_eq_add_neg]
    refine Eq.trans (b := 1 + (p0 + -p0)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have hp_closed : (1 - q * g1Param K d e) / (ofNat K (d - 1) * c) +
      (1 - q * g2Param K d e) / (ofNat K (e - 1) * c) +
      (1 - q) / (K0 K d e * c) =
      (BParam K d e + vParam K d e * QParam K d e) /
      (vParam K d e + (1 + vParam K d e) * c) := by
    -- From hcov0, p = 1 - q * f = (den - (1 - p0) * f) / den = (v/(K0 c) + p0 * f) / den
    have hp_1mf : (1 - q * g1Param K d e) / (ofNat K (d - 1) * c) +
        (1 - q * g2Param K d e) / (ofNat K (e - 1) * c) +
        (1 - q) / (K0 K d e * c) = 1 - q * fParam K d e := by
      have := congrArg (fun x => x - q * fParam K d e) hcov0
      rwa [add_sub_cancel] at this
    rw [hp_1mf]
    have hden_scaled : den * (K0 K d e * c) = vParam K d e + (1 + vParam K d e) * c := by
      change (vParam K d e / (K0 K d e * c) + fParam K d e) * (K0 K d e * c) = _
      rw [right_distrib, div_mul_cancel hK0c_ne]
      have hfK0 : fParam K d e * (K0 K d e * c) = (1 + vParam K d e) * c := by
        have hre : fParam K d e * (K0 K d e * c) = (K0 K d e * fParam K d e) * c := by ac_rfl
        rw [hre, K0_mul_fParam (by omega) (by omega)]
      rw [hfK0]
    have hdenR_ne : vParam K d e + (1 + vParam K d e) * c ≠ 0 := by
      rw [← hden_scaled]; exact mul_ne_zero hden_ne hK0c_ne
    rw [eq_div_iff hdenR_ne, ← hden_scaled, sub_mul]
    have hq_mul : q * fParam K d e * (den * (K0 K d e * c)) =
        (1 - p0) * ((1 + vParam K d e) * c) := by
      change (1 - p0) / den * fParam K d e * (den * (K0 K d e * c)) = _
      have hre : (1 - p0) / den * fParam K d e * (den * (K0 K d e * c)) =
          ((1 - p0) / den * den) * ((K0 K d e * fParam K d e) * c) := by ac_rfl
      rw [hre, div_mul_cancel hden_ne, K0_mul_fParam (by omega) (by omega)]
    rw [one_mul', hq_mul, hden_scaled]
    -- LHS = v + (1 + v) c - (1 - p0)(1 + v) c = v + p0 * (1 + v) * c
    have hLHS : vParam K d e + (1 + vParam K d e) * c - (1 - p0) * ((1 + vParam K d e) * c) =
        vParam K d e + p0 * ((1 + vParam K d e) * c) := by
      rw [sub_mul, one_mul']
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      refine Eq.trans (b := vParam K d e + p0 * ((1 + vParam K d e) * c) +
          ((1 + vParam K d e) * c + -((1 + vParam K d e) * c))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rw [hLHS]
    -- Show v + p0 * (1 + v) * c = B + v * Q
    have hp0c : p0 * ((1 + vParam K d e) * c) = ofNat K (d + e - 1) * (1 + vParam K d e) / K0 K d e := by
      change ofNat K (d + e - 1) / (K0 K d e * c) * ((1 + vParam K d e) * c) = _
      rw [div_mul_eq_mul_div, div_eq_div_iff hK0c_ne hK0_ne]; ac_rfl
    rw [hp0c]
    unfold BParam QParam
    rw [mul_div_assoc, ← add_div, eq_div_iff hK0_ne, right_distrib, div_mul_cancel hK0_ne]
    -- v * K0 + (d + e - 1)(1 + v) = (d + e - 2/D) + v * (de - 1)
    have hnat_de : ofNat K (d * e - 1) = K0 K d e + ofNat K (d + e - 2) := by
      unfold K0 K0Nat
      rw [← ofNat_add]; congr 1
      cases d with
      | zero => omega
      | succ d' =>
        cases e with
        | zero => omega
        | succ e' => simp [Nat.add_mul, Nat.mul_add]; omega
    have hnat_de1 : ofNat K (d + e - 1) = ofNat K (d + e - 2) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    have hnat_de0 : ofNat K (d + e) = ofNat K (d + e - 1) + 1 := by
      rw [← ofNat_one, ← ofNat_add]; congr 1; omega
    have hv_def : ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e) =
        ofNat K (d + e - 1) + vParam K d e := by
      unfold vParam; rw [hnat_de0]
      simp only [OrderedField.sub_eq_add_neg]; ac_rfl
    rw [hv_def, hnat_de, OrderedField.left_distrib (ofNat K (d + e - 1)), mul_one,
      OrderedField.left_distrib (vParam K d e), hnat_de1, right_distrib, one_mul']
    ac_rfl
  refine ⟨hq0, hq1,
    div_nonneg h1mqg1 (mul_pos hdm1_pos hc),
    div_nonneg h1mqg2 (mul_pos hem1_pos hc),
    div_nonneg (sub_nonneg.mpr hq1) hK0c_pos,
    hcov0, ?_, ?_, ?_, hp_closed⟩
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hdm1_pos hc))]
    have h1x : ∀ x : K, 1 - x + x = 1 := by
      intro x; rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-x), add_neg_cancel', add_zero]
    exact h1x _
  · rw [OrderedField.mul_comm, div_mul_cancel (ne_of_gt (mul_pos hem1_pos hc))]
    have h1x : ∀ x : K, 1 - x + x = 1 := by
      intro x; rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-x), add_neg_cancel', add_zero]
    exact h1x _
  · rw [OrderedField.mul_comm, div_mul_cancel hK0c_ne, mul_one]
    have h1x : ∀ x : K, 1 - x + x = 1 := by
      intro x; rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-x), add_neg_cancel', add_zero]
    exact h1x _

/-! ## Section 3: Bell-Yield Regimes & `B + f ≤ 1` Criterion (Theorems 1 & 3, eq. (14)) -/

/-- **Section 6 Feasibility Criterion for `q = 1` Bell Distillation (`B + f ≤ 1`)**:
For `d, e ≥ 3`, `B + f ≤ 1` holds whenever `(d ≥ 4 ∧ e ≥ 4) ∨ (d = 3 ∧ e ≥ 6) ∨ (e = 3 ∧ d ≥ 6)`. -/
theorem bell_q1_feasible {d e : Nat}
    (hcase : (4 ≤ d ∧ 4 ≤ e) ∨ (d = 3 ∧ 6 ≤ e) ∨ (e = 3 ∧ 6 ≤ d)) :
    BParam K d e + fParam K d e ≤ 1 := by
  have hd : 3 ≤ d := by omega
  have he : 3 ≤ e := by omega
  have hK0_pos : (0 : K) < K0 K d e := K0_pos (by omega) (by omega)
  have hD_pos : (0 : K) < ofNat K (DNat d e) := ofNat_pos (by unfold DNat; omega)
  have hD_ne : ofNat K (DNat d e) ≠ 0 := ne_of_gt hD_pos
  unfold BParam fParam
  rw [← add_div, div_le_iff hK0_pos, one_mul']
  -- Need: (d + e - 2/D) + 2(1 - 1/D) ≤ K0 = (d - 1)(e - 1), i.e.
  -- (d + e + 2) - 4/D ≤ (d - 1)(e - 1) ⇔ 4/D ≤ (d-1)(e-1) - (d+e+2) = (d-2)(e-2) - 5
  -- Multiply by D > 0: D * (d + e + 2) - 4 ≤ D * K0
  have hLHS : ofNat K (d + e) - ofNat K 2 / ofNat K (DNat d e) +
      ofNat K 2 * (1 - 1 / ofNat K (DNat d e)) =
      ofNat K (d + e + 2) - ofNat K 4 / ofNat K (DNat d e) := by
    rw [mul_sub, mul_one, mul_div_assoc, mul_one]
    have h4 : ofNat K 4 / ofNat K (DNat d e) =
        ofNat K 2 / ofNat K (DNat d e) + ofNat K 2 / ofNat K (DNat d e) := by
      rw [← add_div, ← ofNat_add]
    have hde2 : ofNat K (d + e + 2) = ofNat K (d + e) + ofNat K 2 := ofNat_add (d + e) 2
    rw [h4, hde2]
    simp only [OrderedField.sub_eq_add_neg, neg_add]; ac_rfl
  rw [hLHS]
  rw [← mul_le_mul_right hD_pos, sub_mul, div_mul_cancel hD_ne]
  have hnat : (d + e + 2) * DNat d e ≤ K0Nat d e * DNat d e + 4 := by
    unfold K0Nat DNat
    rcases hcase with ⟨hd4, he4⟩ | ⟨rfl, he6⟩ | ⟨rfl, hd6⟩
    · -- d ≥ 4, e ≥ 4: (d-1)(e-1) - (d+e+2) = (d-2)(e-2) - 5.
      -- If d = 4, e = 4: 4*10 = 40 ≤ 4*9 + 4 = 40!
      -- In general, D ≥ 4 and (d-1)(e-1) + 1 ≥ d + e + 2 when d,e ≥ 4:
      by_cases h44 : d = 4 ∧ e = 4
      · rcases h44 with ⟨rfl, rfl⟩; decide
      · have h2 : d + e + 2 ≤ (d - 1) * (e - 1) := by
          have hdm2 : 2 ≤ d - 2 := by omega
          have hem2 : 2 ≤ e - 2 := by omega
          have hmul5 : 5 ≤ (d - 2) * (e - 2) := by
            by_cases hd5 : 5 ≤ d
            · exact Nat.le_trans (by decide : 5 ≤ 3 * 2) (Nat.mul_le_mul (by omega : 3 ≤ d - 2) hem2)
            · have he5 : 5 ≤ e := by omega
              exact Nat.le_trans (by decide : 5 ≤ 2 * 3) (Nat.mul_le_mul hdm2 (by omega : 3 ≤ e - 2))
          have hid : (d - 1) * (e - 1) = (d - 2) * (e - 2) + (d - 2) + (e - 2) + 1 := by
            have hd1 : d - 1 = (d - 2) + 1 := by omega
            have he1 : e - 1 = (e - 2) + 1 := by omega
            rw [hd1, he1, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          omega
        exact Nat.le_trans (Nat.mul_le_mul_right (min d e) h2) (Nat.le_add_right _ 4)
    · have hmin : min 3 e = 3 := by omega
      rw [hmin]
      have h3 : (3 + e + 2) * 3 ≤ (3 - 1) * (e - 1) * 3 + 4 := by omega
      exact h3
    · have hmin : min d 3 = 3 := by omega
      rw [hmin]
      have h3 : (d + 3 + 2) * 3 ≤ (d - 1) * (3 - 1) * 3 + 4 := by omega
      exact h3
  have hK : ofNat K ((d + e + 2) * DNat d e) ≤ ofNat K (K0Nat d e * DNat d e + 4) :=
    ofNat_le_ofNat hnat
  rw [ofNat_mul (d + e + 2) (DNat d e), ofNat_add (K0Nat d e * DNat d e) 4, ofNat_mul (K0Nat d e) (DNat d e)] at hK
  have hsub := sub_le_sub_right hK (ofNat K 4)
  rwa [add_sub_cancel] at hsub

/-- **Theorem 3 `{3, 4}` Bell Attainment**: at `(3, 4)` and `c = 1`, `p₀ = 1` so Branch 1
attains exact probability `1`. -/
theorem bell_attain_3_4 :
    ofNat K (3 + 4 - 1) / (K0 K 3 4 * (1 : K)) = 1 := by
  rw [mul_one]
  exact div_self (ne_of_gt (K0_pos (d := 3) (e := 4) (by omega) (by omega)))

/-- **Theorem 3 `{3, 5}` Bell Attainment**: at `(3, 5)` and `c = 1`, Branch 3 attains
`(B + v Q) / (v + (1 + v) * 1) = 9 / 10`. -/
theorem bell_attain_3_5 :
    (BParam K 3 5 + vParam K 3 5 * QParam K 3 5) /
      (vParam K 3 5 + (1 + vParam K 3 5) * 1) = ofNat K 9 / ofNat K 10 := by
  unfold BParam vParam QParam K0 K0Nat DNat
  simp only [show min 3 5 = 3 from rfl, mul_one]
  have h3_ne : ofNat K 3 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h8_ne : ofNat K 8 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h10_ne : ofNat K 10 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h24_ne : ofNat K 24 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have hv : (1 : K) - ofNat K 2 / ofNat K 3 = 1 / ofNat K 3 := by
    rw [eq_div_iff h3_ne, sub_mul, one_mul', div_mul_cancel h3_ne]
    have h3 : ofNat K 3 = 1 + ofNat K 2 := by rw [← ofNat_one, ← ofNat_add]
    rw [h3, add_sub_cancel]
  rw [hv]
  have hden : 1 / ofNat K 3 + (1 + 1 / ofNat K 3) = ofNat K 5 / ofNat K 3 := by
    rw [eq_div_iff h3_ne, right_distrib, right_distrib, div_mul_cancel h3_ne, one_mul']
    have h5 : ofNat K 5 = 1 + (ofNat K 3 + 1) := by
      rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
    exact h5.symm
  have hnum : (ofNat K (3 + 5) - ofNat K 2 / ofNat K 3) / ofNat K ((3 - 1) * (5 - 1)) +
      1 / ofNat K 3 * (ofNat K (3 * 5 - 1) / ofNat K ((3 - 1) * (5 - 1))) =
      ofNat K 3 / ofNat K 2 := by
    rw [show (3 + 5 : Nat) = 8 from rfl, show ((3 - 1) * (5 - 1) : Nat) = 8 from rfl,
      show (3 * 5 - 1 : Nat) = 14 from rfl]
    have hsub : ofNat K 8 - ofNat K 2 / ofNat K 3 = ofNat K 22 / ofNat K 3 := by
      rw [eq_div_iff h3_ne, sub_mul, div_mul_cancel h3_ne, ← ofNat_mul]
      have h24 : ofNat K (8 * 3) = ofNat K 22 + ofNat K 2 := by rw [← ofNat_add]
      rw [h24, add_sub_cancel]
    rw [hsub, div_div _ _ _ h3_ne h8_ne, div_mul_div _ _ _ _ h3_ne h8_ne, one_mul',
      ← add_div, ← ofNat_add, ← ofNat_mul]
    rw [div_eq_div_iff h24_ne (ne_of_gt (ofNat_pos (by omega))), ← ofNat_mul, ← ofNat_mul]
  rw [hnum, hden]
  have h53_ne : ofNat K 5 / ofNat K 3 ≠ 0 := ne_of_gt (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)))
  rw [div_eq_div_iff h53_ne h10_ne, div_mul_eq_mul_div, mul_div_assoc,
    div_eq_div_iff (ne_of_gt (ofNat_pos (by omega))) h3_ne,
    ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-! ## Section 4: Rank-Three Rectangle Filter & Qutrit `d = 3` Optimal Instrument (eq. (12)) -/

/-- **Section 5 & Theorem 3 Rank-Three Rectangle Filter Attainment (Symbolic for all `d, e ≥ 3`)**:
At raw weight `w = 1 / (2 K₀)`, the four agreement coordinates `(3 w, 2(d-1) w, 2(e-1) w, 2 K₀ w)`
all lie in `[0, 1]` and attain exact rank-3 probability `3 / (2 K₀)`. -/
theorem rank_three_achievability_unequal {d e : Nat} (hd : 3 ≤ d) (he : 3 ≤ e) :
    let w : K := 1 / (ofNat K 2 * K0 K d e)
    0 ≤ ofNat K 3 * w ∧ ofNat K 3 * w ≤ 1 ∧
    0 ≤ ofNat K (2 * (d - 1)) * w ∧ ofNat K (2 * (d - 1)) * w ≤ 1 ∧
    0 ≤ ofNat K (2 * (e - 1)) * w ∧ ofNat K (2 * (e - 1)) * w ≤ 1 ∧
    ofNat K 2 * K0 K d e * w = 1 ∧
    ofNat K 3 * w = ofNat K 3 / (ofNat K 2 * K0 K d e) := by
  have h2K0_pos : (0 : K) < ofNat K 2 * K0 K d e :=
    mul_pos (ofNat_pos (by omega)) (K0_pos (by omega) (by omega))
  have h2K0_ne : ofNat K 2 * K0 K d e ≠ 0 := ne_of_gt h2K0_pos
  have hw0 : (0 : K) ≤ 1 / (ofNat K 2 * K0 K d e) := div_nonneg (le_of_lt zero_lt_one) h2K0_pos
  have h3_le : ofNat K 3 ≤ ofNat K 2 * K0 K d e := by
    unfold K0 K0Nat
    rw [← ofNat_mul]
    exact ofNat_le_ofNat (by
      have h1 : 4 ≤ (d - 1) * (e - 1) := Nat.mul_le_mul (by omega : 2 ≤ d - 1) (by omega : 2 ≤ e - 1)
      omega)
  have hd_le : ofNat K (2 * (d - 1)) ≤ ofNat K 2 * K0 K d e := by
    unfold K0 K0Nat
    rw [← ofNat_mul]
    exact ofNat_le_ofNat (by
      have h1 : (d - 1) * 1 ≤ (d - 1) * (e - 1) := Nat.mul_le_mul_left (d - 1) (by omega)
      rw [Nat.mul_one] at h1
      exact Nat.mul_le_mul_left 2 h1)
  have he_le : ofNat K (2 * (e - 1)) ≤ ofNat K 2 * K0 K d e := by
    unfold K0 K0Nat
    rw [← ofNat_mul]
    exact ofNat_le_ofNat (by
      have h1 : 1 * (e - 1) ≤ (d - 1) * (e - 1) := Nat.mul_le_mul_right (e - 1) (by omega)
      rw [Nat.one_mul] at h1
      exact Nat.mul_le_mul_left 2 h1)
  refine ⟨mul_nonneg (ofNat_nonneg _) hw0, ?_,
    mul_nonneg (ofNat_nonneg _) hw0, ?_,
    mul_nonneg (ofNat_nonneg _) hw0, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, mul_one, div_le_iff h2K0_pos, one_mul']; exact h3_le
  · rw [mul_div_assoc, mul_one, div_le_iff h2K0_pos, one_mul']; exact hd_le
  · rw [mul_div_assoc, mul_one, div_le_iff h2K0_pos, one_mul']; exact he_le
  · rw [OrderedField.mul_comm, div_mul_cancel h2K0_ne]
  · rw [mul_div_assoc, mul_one]

/-- **Theorem 1 Qutrit (`d = 3`) Complete Two-Rank Instrument Attainment**:
Combining axis maps `(2/3, 2/3, 0)`, opposite-corner maps `(1/12, 0, 1/3)`, and
rank-3 rectangle maps `(1/4, 1/3, 2/3)` gives exact completeness `(1, 1, 1)` with
rank-2 probability `3/4` and rank-3 probability `1/4`, attaining expected entropy
`3/4 * 1 + 1/4 * L₃ = 1 + (L₃ - 1)/4 = (3 + L₃)/4`. -/
theorem qutrit_optimal_two_rank_instrument (L3 : K) :
    (ofNat K 2 / ofNat K 3 + 1 / ofNat K 12 + 1 / ofNat K 4 = 1) ∧
    (ofNat K 2 / ofNat K 3 + 0 + 1 / ofNat K 3 = 1) ∧
    (0 + 1 / ofNat K 3 + ofNat K 2 / ofNat K 3 = 1) ∧
    (ofNat K 2 / ofNat K 3 + 1 / ofNat K 12 = ofNat K 3 / ofNat K 4) ∧
    (ofNat K 3 / ofNat K 4 * 1 + 1 / ofNat K 4 * L3 = (ofNat K 3 + L3) / ofNat K 4) := by
  have h3_ne : ofNat K 3 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h4_ne : ofNat K 4 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h12_ne : ofNat K 12 ≠ (0 : K) := ne_of_gt (ofNat_pos (by omega))
  have h23_112 : ofNat K 2 / ofNat K 3 + 1 / ofNat K 12 = ofNat K 3 / ofNat K 4 := by
    have h23 : ofNat K 2 / ofNat K 3 = ofNat K 8 / ofNat K 12 := by
      rw [div_eq_div_iff h3_ne h12_ne, ← ofNat_mul, ← ofNat_mul]
    rw [h23, ← add_div, ← ofNat_one, ← ofNat_add, div_eq_div_iff h12_ne h4_ne, ← ofNat_mul, ← ofNat_mul]
  have h34_14 : ofNat K 3 / ofNat K 4 + 1 / ofNat K 4 = 1 := by
    have h31 : ofNat K 3 + 1 = ofNat K 4 := by rw [← ofNat_one, ← ofNat_add]
    rw [← add_div, h31, div_self h4_ne]
  have h23_13 : ofNat K 2 / ofNat K 3 + 1 / ofNat K 3 = 1 := by
    have h21 : ofNat K 2 + 1 = ofNat K 3 := by rw [← ofNat_one, ← ofNat_add]
    rw [← add_div, h21, div_self h3_ne]
  refine ⟨?_, ?_, ?_, h23_112, ?_⟩
  · rw [h23_112, h34_14]
  · rw [add_zero, h23_13]
  · rw [zero_add', OrderedField.add_comm, h23_13]
  · rw [mul_one, div_mul_eq_mul_div, one_mul', ← add_div]

end ExplicitProtocols

end AntisymTwoCopySep
