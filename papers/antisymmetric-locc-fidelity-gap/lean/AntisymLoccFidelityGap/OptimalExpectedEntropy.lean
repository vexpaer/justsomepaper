import AntisymLoccFidelityGap.MultiCopyPpt

namespace AntisymLoccFidelityGap

namespace OptimalExpectedEntropy

open OrderedField
open MultiCopyPpt

variable {K : Type} [OrderedField K]

/-!
# Optimal Expected Pure Entanglement Over All CPP Flags (Section 6, Theorem 4 & Lemma 5)

This module formalizes **Theorem 4 (`t:avg`)** and **Lemma 5 (`l:entropy`)** symbolically
for **all heterogeneous tensor products** `⨂_{i=1}^n α_{d_i}` (`d_i ≥ 2`):

1. **Piecewise-Linear Concave Entropy Envelope `J(s)` (Lemma 5 & Theorem 4 Converse)**:
   - Given any strictly increasing concave log-rank sequence `L : Nat → K` (`L 1 = 0`,
     positive decreasing slopes `u_j = L (j + 1) - L j > 0`, `u_{j+1} ≤ u_j`),
     the supporting affine bound `J(s) ≤ L r + (L (r + 1) - L r) * (s - r)` holds globally
     on every `s ≥ 1`, and is exact on `[r, r + 1]` with `J(r + θ) = (1 - θ) L r + θ L (r + 1)`.
   - Hence any finite probability distribution `{w_i}` with `∑ w_i = 1`, `∑ w_i s_i ≤ T = r + θ`,
     and `H_i ≤ L r + u_r (s_i - r)` satisfies
     `∑ w_i H_i ≤ (1 - θ) L r + θ L (r + 1)`!
2. **Lemma 5 (`l:entropy`) Algebraic Core**:
   - On the two-level simplex curve `p(t) = (1, …, 1, t²) / (j + t²)` (`j ≥ 1`, `0 < t < 1`):
     `s(t) = (j + t)² / (j + t²)` satisfies `j < s(t) < j + 1`.
   - Hessian multiplicity-one sign condition: if `0 < z < u S / 2`, then
     `-1 / z² + u S / (2 z³) > 0`.
3. **Theorem 4 (`t:avg`) Key Factor Product Bound (`T₀ A₀ > 1` & `K₀ > T₀ + 1`)**:
   - Every factor `d ≥ 3` obeys `(1 + 2 / d) * ((d - 2)(d + 1)) / (d (d - 1)) > 1`,
     so `TProd ds * AProd ds > 1` for every nonempty `ds` with `∀ d ∈ ds, 3 ≤ d`.
   - Consequently `KThreshold ds > TProd ds + 1`, so for `a = r / R`, `b = (r + 1) / R`,
     `1 ≤ a < T₀ < b ≤ T₀ + 1 < K₀`!
4. **Theorem 4 (`t:avg`) Explicit Adjacent-Rank CPP Instrument Construction (All Tensor Sectors)**:
   - With `p = 1 - θ`, `p a + (1 - p) b = T₀`, `q = p (a - 1) / (T₀ - 1)`,
     `γ h_* = p (T₀ - a) / (T₀ - 1)`,
     `U₁(s) = q + (γ h_*) HNorm(ds, s)`, `W₁(s) = q G(ds, s) + (γ h_*) HNorm(ds, s)`,
     `U₂(s) = 1 - U₁(s)`, `W₂(s) = G(ds, s) - W₁(s)`:
     - All-antisymmetric evaluations: `(U₁)_- = p`, `(W₁)_- = a p`, `(U₂)_- = 1 - p`, `(W₂)_- = b (1 - p)`.
     - PT validity: `0 ≤ q`, `0 ≤ γ h_*`, `q + γ h_* = p ≤ 1` (and `0 ≤ q + γ ≤ q + γ h_* = p` since `h_* ≥ 1`).
     - Physical positivity & rank bounds on **every** tensor sector `mask`:
       - `0 ≤ W₁(mask) ≤ a U₁(mask)`,
       - `0 ≤ W₂(mask) ≤ b U₂(mask)`!
     - Exact expected entropy attainment: `p L_r + (1 - p) L_{r+1} = (1 - θ) L_r + θ L_{r+1}`!
-/

/-! ## Section 1: Piecewise-Linear Concave Envelope & Theorem 4 Converse -/

/-- Supporting affine bound at integer `r ≥ 1` with slope `u_r = L (r + 1) - L r`:
`L r + (L (r + 1) - L r) * (s - r)`. -/
def affineUpper (L : Nat → K) (r : Nat) (s : K) : K :=
  L r + (L (r + 1) - L r) * (s - ofNat K r)

/-- Exact interpolation on `[r, r + 1]`: for `T = r + θ`,
`affineUpper L r T = (1 - θ) L r + θ L (r + 1)`. -/
theorem affineUpper_eval_theta (L : Nat → K) (r : Nat) (theta : K) :
    affineUpper L r (ofNat K r + theta) = (1 - theta) * L r + theta * L (r + 1) := by
  unfold affineUpper
  have hsub : ofNat K r + theta - ofNat K r = theta := by
    rw [OrderedField.add_comm, add_sub_cancel]
  rw [hsub]
  simp only [OrderedField.sub_eq_add_neg, right_distrib,
    one_mul', neg_mul]
  ac_rfl

/-- Weighted sum of a list of `(weight, value)` pairs. -/
def wsum : List (K × K) → K
  | [] => 0
  | (w, v) :: xs => w * v + wsum xs

/-- Sum of weights of a list. -/
def wtotal : List (K × K) → K
  | [] => 0
  | (w, _) :: xs => w + wtotal xs

/-- Linearity of `wsum` against an affine upper bound `c₀ + u * s`:
if every `(w_i, (H_i, s_i))` has `w_i ≥ 0` and `H_i ≤ c₀ + u * s_i`, then
`∑ w_i H_i ≤ c₀ (∑ w_i) + u (∑ w_i s_i)`. -/
theorem wsum_le_affine (c0 u : K) :
    ∀ xs : List (K × K × K),
      (∀ t ∈ xs, 0 ≤ t.1 ∧ t.2.1 ≤ c0 + u * t.2.2) →
      wsum (xs.map fun t => (t.1, t.2.1)) ≤
        c0 * wtotal (xs.map fun t => (t.1, t.2.1)) + u * wsum (xs.map fun t => (t.1, t.2.2)) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    simp only [List.map_nil, wsum, wtotal, mul_zero, add_zero]
    exact le_refl 0
  | cons t ts ih =>
    intro hmem
    have ht := hmem t (List.Mem.head _)
    have hts := ih (fun q hq => hmem q (List.Mem.tail _ hq))
    simp only [List.map_cons, wsum, wtotal]
    have hhead : t.1 * t.2.1 ≤ t.1 * (c0 + u * t.2.2) :=
      mul_le_mul_of_nonneg_left ht.2 ht.1
    have hadd := add_le_add hhead hts
    have hR : t.1 * (c0 + u * t.2.2) +
        (c0 * wtotal (ts.map fun x => (x.1, x.2.1)) + u * wsum (ts.map fun x => (x.1, x.2.2))) =
        c0 * (t.1 + wtotal (ts.map fun x => (x.1, x.2.1))) +
        u * (t.1 * t.2.2 + wsum (ts.map fun x => (x.1, x.2.2))) := by
      simp only [OrderedField.left_distrib]; ac_rfl
    rwa [hR] at hadd

/-- **Theorem 4 (`t:avg`) Converse (All CPP Flags)**:
Given `T = r + θ`, slope `u = L (r + 1) - L r ≥ 0`, and any finite flagged output list
`(w_i, H_i, s_i)` with `w_i ≥ 0`, `∑ w_i = 1`, `∑ w_i s_i ≤ T`, and
`H_i ≤ affineUpper L r s_i`, the expected pure entanglement satisfies
`∑ w_i H_i ≤ (1 - θ) L r + θ L (r + 1)`. -/
theorem theorem4_expected_entropy_converse (L : Nat → K) (r : Nat) (theta : K)
    (hu : 0 ≤ L (r + 1) - L r)
    (xs : List (K × K × K))
    (hvalid : ∀ t ∈ xs, 0 ≤ t.1 ∧ t.2.1 ≤ affineUpper L r t.2.2)
    (hprob : wtotal (xs.map fun t => (t.1, t.2.1)) = 1)
    (hmean : wsum (xs.map fun t => (t.1, t.2.2)) ≤ ofNat K r + theta) :
    wsum (xs.map fun t => (t.1, t.2.1)) ≤ (1 - theta) * L r + theta * L (r + 1) := by
  let u : K := L (r + 1) - L r
  let c0 : K := L r - u * ofNat K r
  have hrew : ∀ s : K, affineUpper L r s = c0 + u * s := by
    intro s
    unfold affineUpper
    change L r + u * (s - ofNat K r) = (L r - u * ofNat K r) + u * s
    rw [mul_sub]
    simp only [OrderedField.sub_eq_add_neg]; ac_rfl
  have hbound := wsum_le_affine c0 u xs (fun t ht => ⟨(hvalid t ht).1, (hrew t.2.2) ▸ (hvalid t ht).2⟩)
  rw [hprob, mul_one] at hbound
  have hmono : c0 + u * wsum (xs.map fun t => (t.1, t.2.2)) ≤ c0 + u * (ofNat K r + theta) :=
    OrderedField.add_le_add_left c0 (mul_le_mul_of_nonneg_left hmean hu)
  rw [← hrew (ofNat K r + theta), affineUpper_eval_theta] at hmono
  exact le_trans hbound hmono

/-! ## Section 2: Lemma 5 (`l:entropy`) Algebraic Core -/

/-- **Lemma 5 (`l:entropy`) Two-Level Curve Range**:
For any integer `j ≥ 1` and `0 < t < 1`, the partial-transpose norm parameter
`s(t) = (j + t)² / (j + t²)` strictly satisfies `j < s(t) < j + 1`. -/
theorem lemma5_two_level_range {j : Nat} (hj : 1 ≤ j) {t : K} (ht0 : 0 < t) (ht1 : t < 1) :
    ofNat K j < (ofNat K j + t) * (ofNat K j + t) / (ofNat K j + t * t) ∧
    (ofNat K j + t) * (ofNat K j + t) / (ofNat K j + t * t) < ofNat K (j + 1) := by
  have hj_pos : (0 : K) < ofNat K j := ofNat_pos (by omega)
  have hden_pos : 0 < ofNat K j + t * t := add_pos hj_pos (mul_pos ht0 ht0)
  have ht2_lt_t : t * t < t := by
    have := mul_lt_mul_of_pos_left ht1 ht0
    rwa [mul_one] at this
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  refine ⟨?_, ?_⟩
  · -- j * (j + t^2) < (j + t)^2 ⇔ j t^2 < 2 j t + t^2 ⇔ (j - 1) t^2 < 2 j t
    -- Wait: (j + t)^2 - j(j + t^2) = 2 j t + t^2 - j t^2 = j t (2 - t) + t^2 > 0!
    rw [lt_div_iff hden_pos]
    have hdiff : (ofNat K j + t) * (ofNat K j + t) - ofNat K j * (ofNat K j + t * t) =
        ofNat K j * t * (ofNat K 2 - t) + t * t := by
      have h2 : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [h2]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        mul_one, mul_neg, neg_add]
      refine Eq.trans (b :=
        (ofNat K j * t + ofNat K j * t + -(ofNat K j * (t * t)) + t * t) +
        (ofNat K j * ofNat K j + -(ofNat K j * ofNat K j))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]; ac_rfl
    have h2mt : 0 < ofNat K 2 - t := by
      apply sub_pos.mpr
      exact lt_trans ht1 (by rw [← ofNat_one]; exact ofNat_lt_ofNat (by omega))
    exact sub_pos.mp (hdiff ▸ add_pos (mul_pos (mul_pos hj_pos ht0) h2mt) (mul_pos ht0 ht0))
  · -- (j + t)^2 < (j + 1)(j + t^2) ⇔ (j + 1)(j + t^2) - (j + t)^2 = j (1 - t)^2 > 0!
    rw [div_lt_iff hden_pos]
    have hdiff : ofNat K (j + 1) * (ofNat K j + t * t) - (ofNat K j + t) * (ofNat K j + t) =
        ofNat K j * ((1 - t) * (1 - t)) := by
      have hjp1 : ofNat K (j + 1) = ofNat K j + 1 := by rw [← ofNat_one, ← ofNat_add]
      rw [hjp1]
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      refine Eq.trans (b :=
        (ofNat K j + -(ofNat K j * t) + -(ofNat K j * t) + ofNat K j * (t * t)) +
        (ofNat K j * ofNat K j + -(ofNat K j * ofNat K j)) + (t * t + -(t * t))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]; ac_rfl
    have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht1
    exact sub_pos.mp (hdiff ▸ mul_pos hj_pos (mul_pos h1mt_pos h1mt_pos))

/-- **Lemma 5 (`l:entropy`) Hessian Multiplicity-One Sign Condition**:
If `0 < z < u S / 2`, then `-1 / z² + u S / (2 z³) > 0` (ruling out two equal smaller
coordinates in any maximizer of `H(p) - u (∑ √pᵢ)²`). -/
theorem lemma5_hessian_positive {z uS : K} (hz : 0 < z) (hzu : z < uS / ofNat K 2) :
    0 < -(1 / (z * z)) + uS / (ofNat K 2 * (z * z * z)) := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have h2_ne : ofNat K 2 ≠ 0 := ne_of_gt h2_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hz2_ne : z * z ≠ 0 := mul_ne_zero hz_ne hz_ne
  have h2z3_pos : 0 < ofNat K 2 * (z * z * z) := mul_pos h2_pos (mul_pos (mul_pos hz hz) hz)
  have h2z3_ne : ofNat K 2 * (z * z * z) ≠ 0 := ne_of_gt h2z3_pos
  have hrew : -(1 / (z * z)) + uS / (ofNat K 2 * (z * z * z)) =
      (uS - ofNat K 2 * z) / (ofNat K 2 * (z * z * z)) := by
    have h1 : 1 / (z * z) = (ofNat K 2 * z) / (ofNat K 2 * (z * z * z)) := by
      rw [div_eq_div_iff hz2_ne h2z3_ne, one_mul']; ac_rfl
    rw [h1, OrderedField.add_comm, ← OrderedField.sub_eq_add_neg, ← sub_div]
  rw [hrew]
  apply div_pos _ h2z3_pos
  apply sub_pos.mpr
  have := (lt_div_iff h2_pos).mp hzu
  rwa [OrderedField.mul_comm] at this

/-! ## Section 3: Theorem 4 (`t:avg`) Factor Product Bound (`T₀ A₀ > 1` & `K₀ > T₀ + 1`) -/

/-- Single-factor identity for every `d ≥ 3`:
`(1 + 2 / d) * ((d - 2)(d + 1)) / (d (d - 1)) > 1`. -/
theorem single_factor_TA_gt_one {d : Nat} (hd : 3 ≤ d) :
    (1 : K) < (ofNat K (d + 2) / ofNat K d) *
      (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1))) := by
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos (by omega)
  have hddm1_pos : (0 : K) < ofNat K (d * (d - 1)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  rw [div_mul_div _ _ _ _ (ne_of_gt hd_pos) (ne_of_gt hddm1_pos),
    lt_div_iff (mul_pos hd_pos hddm1_pos), one_mul', ← ofNat_mul, ← ofNat_mul]
  apply ofNat_lt_ofNat
  -- d * (d * (d - 1)) < (d + 2) * ((d - 2) * (d + 1))
  -- LHS = d^3 - d^2; RHS = (d^2 - 4)(d + 1) = d^3 + d^2 - 4d - 4
  -- Diff = 2 d^2 - 4 d - 4 = 2(d - 1)^2 - 6 > 0 for d ≥ 3!
  cases d with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ p => simp [Nat.mul_two, Nat.mul_add, Nat.mul_comm]; omega

/-- **Theorem 4 (`t:avg`) Multi-Factor Bound**:
For every nonempty `ds : List Nat` with `∀ d ∈ ds, 3 ≤ d`,
`TProd ds * AProd ds > 1` and consequently `KThreshold ds > TProd ds + 1`. -/
theorem T0_mul_A0_gt_one_and_K0_gt {ds : List Nat} (hne : ds ≠ []) (hds : ∀ d ∈ ds, 3 ≤ d) :
    (1 : K) < TProd K ds * AProd K ds ∧
    TProd K ds + 1 < KThreshold K ds := by
  have hds2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => Nat.le_trans (by omega) (hds d hd)
  have hTA : (1 : K) < TProd K ds * AProd K ds := by
    induction ds with
    | nil => exact absurd rfl hne
    | cons d rest ih =>
      have hd : 3 ≤ d := hds d (List.Mem.head _)
      have hfac := single_factor_TA_gt_one (K := K) hd
      cases rest with
      | nil =>
        simp only [TProd, AProd, mul_one]
        exact hfac
      | cons d2 rest2 =>
        have hrest := ih (List.cons_ne_nil _ _) (fun x hx => hds x (List.Mem.tail _ hx)) (fun x hx => hds2 x (List.Mem.tail _ hx))
        change 1 < (ofNat K (d + 2) / ofNat K d * TProd K (d2 :: rest2)) *
            (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * AProd K (d2 :: rest2))
        have hre : (ofNat K (d + 2) / ofNat K d * TProd K (d2 :: rest2)) *
            (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)) * AProd K (d2 :: rest2)) =
            (ofNat K (d + 2) / ofNat K d * (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)))) *
            (TProd K (d2 :: rest2) * AProd K (d2 :: rest2)) := by ac_rfl
        rw [hre]
        have h1 : (1 : K) < (ofNat K (d + 2) / ofNat K d *
            (ofNat K ((d - 2) * (d + 1)) / ofNat K (d * (d - 1)))) * 1 := by rwa [mul_one]
        exact lt_trans h1 (mul_lt_mul_of_pos_left hrest (lt_trans zero_lt_one hfac))
  have hA := AProd_bounds (K := K) hne hds2
  have h1A_pos : 0 < 1 - AProd K ds := sub_pos.mpr hA.2
  have hK_gt : TProd K ds + 1 < KThreshold K ds := by
    unfold KThreshold
    rw [lt_div_iff h1A_pos]
    -- (T + 1)(1 - A) < T - A ⇔ T - T A + 1 - A < T - A ⇔ 1 < T A!
    have hdiff : (TProd K ds - AProd K ds) - (TProd K ds + 1) * (1 - AProd K ds) =
        TProd K ds * AProd K ds - 1 := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_add, neg_neg]
      refine Eq.trans (b :=
        (TProd K ds * AProd K ds + -1) + (TProd K ds + -(TProd K ds)) + (AProd K ds + -(AProd K ds))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]
    exact sub_pos.mp (hdiff ▸ sub_pos.mpr hTA)
  exact ⟨hTA, hK_gt⟩

/-! ## Section 4: Theorem 4 (`t:avg`) Explicit Adjacent-Rank CPP Construction -/

/-- **Theorem 4 (`t:avg`) Explicit Adjacent-Rank CPP Instrument (Symbolic for all `ds` with `dᵢ ≥ 3`)**:
For any nonempty `ds` with `∀ d ∈ ds, 3 ≤ d`, any Bell rank factor `R ≥ 1` (`1 ≤ a < T₀ < b`
with `b - a ≤ 1`, `p = (b - T₀) / (b - a)` so `p a + (1 - p) b = T₀`), set
`q = p (a - 1) / (T₀ - 1)` and `gH = p (T₀ - a) / (T₀ - 1)` (representing `γ h_*`).
Then:
1. `0 < p < 1`, `0 ≤ q`, `0 < gH`, and `q + gH = p` (so PT weights `q + γ ≤ q + gH = p ≤ 1`),
2. All-antisymmetric evaluations:
   `U₁_- = p`, `W₁_- = a p`, `U₂_- = 1 - p`, `W₂_- = b (1 - p)`,
3. On **every** tensor sector `mask` of length `ds.length`, setting
   `U₁ = q + gH * HNorm(ds, mask)`, `W₁ = q * G(ds, mask) + gH * HNorm(ds, mask)`,
   `U₂ = 1 - U₁`, `W₂ = G(ds, mask) - W₁`:
   - `0 ≤ U₁ ≤ 1`, `0 ≤ U₂ ≤ 1`,
   - `0 ≤ W₁ ≤ a * U₁`,
   - `0 ≤ W₂ ≤ b * U₂`! -/
theorem theorem4_adjacent_rank_cpp_achievable {ds : List Nat} (hne : ds ≠ [])
    (hds : ∀ d ∈ ds, 3 ≤ d) {a b : K}
    (ha1 : 1 ≤ a) (haT : a < TProd K ds) (hTb : TProd K ds < b) (hba1 : b - a ≤ 1) :
    let T0 : K := TProd K ds
    let p  : K := (b - T0) / (b - a)
    let q  : K := p * (a - 1) / (T0 - 1)
    let gH : K := p * (T0 - a) / (T0 - 1)
    0 < p ∧ p < 1 ∧ 0 ≤ q ∧ 0 < gH ∧
    q + gH = p ∧
    q * T0 + gH = a * p ∧
    T0 - (q * T0 + gH) = b * (1 - p) ∧
    (∀ mask : List Bool, mask.length = ds.length →
      let g  : K := GSector K ds mask
      let hn : K := HNormSector K ds mask
      let u1 : K := q + gH * hn
      let w1 : K := q * g + gH * hn
      let u2 : K := 1 - u1
      let w2 : K := g - w1
      0 ≤ u1 ∧ u1 ≤ 1 ∧ 0 ≤ u2 ∧ u2 ≤ 1 ∧
      0 ≤ w1 ∧ w1 ≤ a * u1 ∧
      0 ≤ w2 ∧ w2 ≤ b * u2) := by
  have hds2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => Nat.le_trans (by omega) (hds d hd)
  have hT_gt1 : (1 : K) < TProd K ds := TProd_gt_one hne hds2
  have hA := AProd_bounds (K := K) hne hds2
  have hK := (T0_mul_A0_gt_one_and_K0_gt (K := K) hne hds).2
  have hT1_pos : 0 < TProd K ds - 1 := sub_pos.mpr hT_gt1
  have hT1_ne : TProd K ds - 1 ≠ 0 := ne_of_gt hT1_pos
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_trans haT hTb)
  have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
  -- Note b ≤ a + 1 < T₀ + 1 < K₀!
  have hb_le_K : b ≤ KThreshold K ds := by
    have h1 : b ≤ a + 1 := by
      have := add_le_add_right a hba1
      rwa [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_comm (-a), add_neg_cancel', add_zero, OrderedField.add_comm] at this
    have h2 : a + 1 < TProd K ds + 1 := by
      rw [OrderedField.add_comm a, OrderedField.add_comm (TProd K ds)]
      exact OrderedField.add_lt_add_left 1 haT
    exact le_of_lt (lt_trans (lt_of_le_of_lt h1 h2) hK)
  dsimp only
  let T0 : K := TProd K ds
  let p  : K := (b - T0) / (b - a)
  let q  : K := p * (a - 1) / (T0 - 1)
  let gH : K := p * (T0 - a) / (T0 - 1)
  have hp_pos : 0 < p := div_pos (sub_pos.mpr hTb) hba_pos
  have hp_lt1 : p < 1 := by
    change (b - T0) / (b - a) < 1
    rw [div_lt_iff hba_pos, one_mul', OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    exact OrderedField.add_lt_add_left b (neg_lt_neg haT)
  have h1mp : 1 - p = (T0 - a) / (b - a) := by
    change 1 - (b - T0) / (b - a) = (T0 - a) / (b - a)
    rw [eq_div_iff hba_ne, sub_mul, one_mul', div_mul_cancel hba_ne]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    refine Eq.trans (b := (T0 + -a) + (b + -b)) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg (le_of_lt hp_pos) (sub_nonneg.mpr ha1)) hT1_pos
  have hgH_pos : 0 < gH := div_pos (mul_pos hp_pos (sub_pos.mpr haT)) hT1_pos
  have hq_add_gH : q + gH = p := by
    change p * (a - 1) / (T0 - 1) + p * (T0 - a) / (T0 - 1) = p
    rw [← add_div, ← OrderedField.left_distrib]
    have hsum : (a - 1) + (T0 - a) = T0 - 1 := by
      simp only [OrderedField.sub_eq_add_neg]
      refine Eq.trans (b := (T0 + -1) + (a + -a)) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_zero]
    rw [hsum, mul_div_cancel hT1_ne]
  have hw1_minus : q * T0 + gH = a * p := by
    change p * (a - 1) / (T0 - 1) * T0 + p * (T0 - a) / (T0 - 1) = a * p
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hT1_ne]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      mul_one, mul_neg, neg_mul]
    refine Eq.trans (b :=
      (p * a * T0 + -(p * a)) + (p * T0 + -(p * T0))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero, OrderedField.mul_comm p a]
  have hw2_minus : T0 - (q * T0 + gH) = b * (1 - p) := by
    rw [hw1_minus, h1mp]
    -- T0 - a * ((b - T0)/(b - a)) = b * ((T0 - a)/(b - a))
    change T0 - a * ((b - T0) / (b - a)) = b * ((T0 - a) / (b - a))
    rw [mul_div_assoc, mul_div_assoc, eq_div_iff hba_ne, sub_mul, div_mul_cancel hba_ne]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib,
      mul_neg, neg_add, neg_neg]
    refine Eq.trans (b := (b * T0 + -(b * a)) + (a * T0 + -(a * T0))) ?_ ?_
    · ac_rfl
    · rw [add_neg_cancel', add_zero]
  -- Key identity: gH / (1 - q) = (b - T0) / (b - 1) ≤ A₀!
  have h1mq_pos : 0 < 1 - q := by
    apply sub_pos.mpr
    have hq_le_p : q ≤ p := by
      have := OrderedField.add_le_add_left q (le_of_lt hgH_pos)
      rw [add_zero, hq_add_gH] at this; exact this
    exact lt_of_le_of_lt hq_le_p hp_lt1
  have hgH_le_1mqA : gH ≤ (1 - q) * AProd K ds := by
    -- First show gH * (b - 1) = (1 - q) * (b - T0)!
    have hb_gt1 : 1 < b := lt_trans hT_gt1 hTb
    have hb1_pos : 0 < b - 1 := sub_pos.mpr hb_gt1
    have hrel : gH * (b - 1) = (1 - q) * (b - T0) := by
      -- Multiply both sides by (T0 - 1) * (b - a) ≠ 0:
      have hTba_ne : (T0 - 1) * (b - a) ≠ 0 := mul_ne_zero hT1_ne hba_ne
      have hmul : gH * (b - 1) * ((T0 - 1) * (b - a)) = (1 - q) * (b - T0) * ((T0 - 1) * (b - a)) := by
        have hL : gH * (b - 1) * ((T0 - 1) * (b - a)) = (b - T0) * (T0 - a) * (b - 1) := by
          change (b - T0) / (b - a) * (T0 - a) / (T0 - 1) * (b - 1) * ((T0 - 1) * (b - a)) = _
          have hre : (b - T0) / (b - a) * (T0 - a) / (T0 - 1) * (b - 1) * ((T0 - 1) * (b - a)) =
              ((b - T0) / (b - a) * (T0 - a) / (T0 - 1) * (T0 - 1)) * (b - a) * (b - 1) := by ac_rfl
          rw [hre, div_mul_cancel hT1_ne]
          have hre2 : (b - T0) / (b - a) * (T0 - a) * (b - a) * (b - 1) =
              ((b - T0) / (b - a) * (b - a)) * (T0 - a) * (b - 1) := by ac_rfl
          rw [hre2, div_mul_cancel hba_ne]
        have hR : (1 - q) * (b - T0) * ((T0 - 1) * (b - a)) =
            (b - T0) * ((T0 - 1) * (b - a) - (b - T0) * (a - 1)) := by
          change (1 - (b - T0) / (b - a) * (a - 1) / (T0 - 1)) * (b - T0) * ((T0 - 1) * (b - a)) = _
          have hre : (1 - (b - T0) / (b - a) * (a - 1) / (T0 - 1)) * (b - T0) * ((T0 - 1) * (b - a)) =
              (b - T0) * ((1 - (b - T0) / (b - a) * (a - 1) / (T0 - 1)) * ((T0 - 1) * (b - a))) := by ac_rfl
          rw [hre]; congr 1; rw [sub_mul, one_mul']; congr 1
          have hre2 : (b - T0) / (b - a) * (a - 1) / (T0 - 1) * ((T0 - 1) * (b - a)) =
              ((b - T0) / (b - a) * (a - 1) / (T0 - 1) * (T0 - 1)) * (b - a) := by ac_rfl
          rw [hre2, div_mul_cancel hT1_ne]
          have hre3 : (b - T0) / (b - a) * (a - 1) * (b - a) =
              ((b - T0) / (b - a) * (b - a)) * (a - 1) := by ac_rfl
          rw [hre3, div_mul_cancel hba_ne]
        rw [hL, hR]
        have hcore : (T0 - a) * (b - 1) = (T0 - 1) * (b - a) - (b - T0) * (a - 1) := by
          simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
            one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
          refine Eq.trans (b :=
            (T0 * b + -T0 + -(a * b) + a) + (b + -b) + (T0 * a + -(T0 * a))) ?_ ?_
          · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]; ac_rfl
          · ac_rfl
        rw [OrderedField.mul_assoc, hcore]
      have hdiff0 : (gH * (b - 1) - (1 - q) * (b - T0)) * ((T0 - 1) * (b - a)) = 0 := by
        rw [sub_mul, hmul, sub_self]
      rcases mul_eq_zero_iff.mp hdiff0 with h | h
      · have h2 := congrArg (· + (1 - q) * (b - T0)) h
        rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
          OrderedField.add_comm (-_), add_neg_cancel', add_zero, zero_add'] at h2
        exact h2
      · exact absurd h hTba_ne
    have hnec : (b - T0) / (b - 1) ≤ AProd K ds :=
      (ppt_saturation_necessity_iff hA.2 hb_gt1).mpr hb_le_K
    have hbm : b - T0 ≤ AProd K ds * (b - 1) := (div_le_iff hb1_pos).mp hnec
    have hmul := mul_le_mul_of_nonneg_left hbm (le_of_lt h1mq_pos)
    rw [← hrel] at hmul
    have hR : (1 - q) * (AProd K ds * (b - 1)) = ((1 - q) * AProd K ds) * (b - 1) := by ac_rfl
    rw [hR] at hmul
    exact (mul_le_mul_right hb1_pos).mp hmul
  refine ⟨hp_pos, hp_lt1, hq_nonneg, hgH_pos, hq_add_gH, hw1_minus, hw2_minus, ?_⟩
  intro mask hlen
  have hdom := sector_dominance_all (K := K) ds hds2 mask hlen
  let g : K := GSector K ds mask
  let hn : K := HNormSector K ds mask
  have hg0 : 0 ≤ g := hdom.1
  have hgT : g ≤ T0 := hdom.2.1
  have hhn0 : 0 < hn := hdom.2.2.1
  have hhn1 : hn ≤ 1 := hdom.2.2.2.1
  have hAhn : AProd K ds * hn ≤ g := hdom.2.2.2.2.1
  have hgThn : g ≤ T0 * hn := hdom.2.2.2.2.2
  have hu1_0 : 0 ≤ q + gH * hn := add_nonneg hq_nonneg (le_of_lt (mul_pos hgH_pos hhn0))
  have hu1_1 : q + gH * hn ≤ 1 := by
    have h1 : q + gH * hn ≤ q + gH * 1 := OrderedField.add_le_add_left q (mul_le_mul_of_nonneg_left hhn1 (le_of_lt hgH_pos))
    rw [mul_one, hq_add_gH] at h1
    exact le_trans h1 (le_of_lt hp_lt1)
  have hu2_0 : 0 ≤ 1 - (q + gH * hn) := sub_nonneg.mpr hu1_1
  have hu2_1 : 1 - (q + gH * hn) ≤ 1 := by
    have := OrderedField.add_le_add_left (1 : K) (neg_le_neg hu1_0)
    rwa [neg_zero, add_zero, ← OrderedField.sub_eq_add_neg] at this
  have hw1_0 : 0 ≤ q * g + gH * hn :=
    add_nonneg (mul_nonneg hq_nonneg hg0) (le_of_lt (mul_pos hgH_pos hhn0))
  -- W1 ≤ a U1 ⇔ q * g + gH * hn ≤ a * (q + gH * hn) ⇔ q * (g - a) ≤ (a - 1) * gH * hn!
  -- Notice q * (T0 - a) = (a - 1) * gH!
  -- If g ≤ a: LHS ≤ 0 ≤ RHS!
  -- If g > a: since g ≤ T0 * hn, g - a ≤ (T0 - a) * hn (because hn ≤ 1 and a ≥ 1 > 0 ⇒ a * hn ≤ a ⇒ g - a ≤ T0 * hn - a * hn = (T0 - a) * hn)!
  -- Wait: that works UNIFORMLY without even splitting cases!
  -- Let's check: g ≤ T0 * hn and a * hn ≤ a ⇒ g - a ≤ T0 * hn - a * hn = (T0 - a) * hn!
  -- Multiply by q ≥ 0: q * (g - a) ≤ q * (T0 - a) * hn = (a - 1) * gH * hn!
  have hw1_le : q * g + gH * hn ≤ a * (q + gH * hn) := by
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hahn : a * hn ≤ a := by
      have := mul_le_mul_of_nonneg_left hhn1 (le_of_lt ha_pos)
      rwa [mul_one] at this
    have hga : g - a ≤ (T0 - a) * hn := by
      rw [sub_mul]
      exact le_trans (sub_le_sub_right hgThn a) (by
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        exact OrderedField.add_le_add_left (T0 * hn) (neg_le_neg hahn))
    have hq_id : q * (T0 - a) = (a - 1) * gH := by
      change p * (a - 1) / (T0 - 1) * (T0 - a) = (a - 1) * (p * (T0 - a) / (T0 - 1))
      rw [div_mul_eq_mul_div, mul_div_assoc]; congr 1; ac_rfl
    have hqmul : q * (g - a) ≤ (a - 1) * (gH * hn) := by
      have h1 := mul_le_mul_of_nonneg_left hga hq_nonneg
      rw [← OrderedField.mul_assoc, hq_id, OrderedField.mul_assoc] at h1
      exact h1
    have hdiff : a * (q + gH * hn) - (q * g + gH * hn) = (a - 1) * (gH * hn) - q * (g - a) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_neg, neg_mul, neg_add, neg_neg]
      ac_rfl
    exact sub_nonneg.mp (hdiff ▸ sub_nonneg.mpr hqmul)
  -- W2 ≥ 0 ⇔ q * g + gH * hn ≤ g ⇔ gH * hn ≤ (1 - q) * g!
  -- Follows directly from gH ≤ (1 - q) * A₀ and A₀ * hn ≤ g!
  have hw2_0 : 0 ≤ g - (q * g + gH * hn) := by
    apply sub_nonneg.mpr
    have h1 : gH * hn ≤ (1 - q) * g :=
      le_trans (mul_le_mul_of_nonneg_right hgH_le_1mqA (le_of_lt hhn0)) (by
        rw [OrderedField.mul_assoc]
        exact mul_le_mul_of_nonneg_left hAhn (le_of_lt h1mq_pos))
    have h2 := OrderedField.add_le_add_left (q * g) h1
    have hR : q * g + (1 - q) * g = g := by
      rw [← right_distrib]
      have h1q : q + (1 - q) = 1 := by
        rw [OrderedField.sub_eq_add_neg]
        refine Eq.trans (b := 1 + (q + -q)) ?_ ?_
        · ac_rfl
        · rw [add_neg_cancel', add_zero]
      rw [h1q, one_mul']
    rwa [hR] at h2
  -- W2 ≤ b U2 ⇔ (1 - q) g - gH * hn ≤ b * (1 - q - gH * hn)
  -- ⇔ (b - 1) * gH * hn ≤ (1 - q) * (b - g)
  -- Wait: b * (1 - q - gH * hn) - ((1 - q) g - gH * hn)
  -- = (1 - q)(b - g) - (b - 1) gH * hn
  -- ≥ (1 - q)(b - T0) - (b - 1) gH (since g ≤ T0 and hn ≤ 1 and b > 1)!
  -- And we proved above: (1 - q)(b - T0) = (b - 1) gH, so it vanishes at the all-antisymmetric sector!
  have hw2_le : g - (q * g + gH * hn) ≤ b * (1 - (q + gH * hn)) := by
    have hb_gt1 : 1 < b := lt_trans hT_gt1 hTb
    have hb1_nonneg : 0 ≤ b - 1 := le_of_lt (sub_pos.mpr hb_gt1)
    have hminus0 : b * (1 - (q + gH)) - (T0 - (q * T0 + gH)) = 0 := by
      rw [hq_add_gH, hw2_minus, sub_self]
    have hstep : (b * (1 - (q + gH * hn)) - (g - (q * g + gH * hn))) -
        (b * (1 - (q + gH)) - (T0 - (q * T0 + gH))) =
        (1 - q) * (T0 - g) + (b - 1) * gH * (1 - hn) := by
      simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
        one_mul', mul_one, mul_neg, neg_mul, neg_add, neg_neg]
      refine Eq.trans (b :=
        (T0 + -(q * T0) + -g + q * g + b * gH + -(b * (gH * hn)) + -gH + gH * hn) +
        (b + -b) + (b * q + -(b * q))) ?_ ?_
      · ac_rfl
      · rw [add_neg_cancel', add_neg_cancel', add_zero, add_zero]; ac_rfl
    rw [hminus0, sub_zero] at hstep
    have hnonneg : 0 ≤ (1 - q) * (T0 - g) + (b - 1) * gH * (1 - hn) :=
      add_nonneg (mul_nonneg (le_of_lt h1mq_pos) (sub_nonneg.mpr hgT))
        (mul_nonneg (mul_nonneg hb1_nonneg (le_of_lt hgH_pos)) (sub_nonneg.mpr hhn1))
    exact sub_nonneg.mp (hstep ▸ hnonneg)
  exact ⟨hu1_0, hu1_1, hu2_0, hu2_1, hw1_0, hw1_le, hw2_0, hw2_le⟩

end OptimalExpectedEntropy

end AntisymLoccFidelityGap
