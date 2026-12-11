import IsotropicZeroErrorSchmidt.RankSixSevenAll

/-!
# Bell-Bound Saturation at Fixed Odd Ranks & Local Full-Mask Interior (v2.10.0)

Pure Lean 4.33.1 (zero Mathlib, zero axioms, zero `sorry`, zero `native_decide`)
formalization of Section `sec:odd-saturation` and the exact arithmetic replays
(`rank3global.py`, `odd_global.py`) added in v2.10.0:

1. **Zero-Full-Weight & Parity-Split Mixture Algebra** (`OrderedField K`):
   - For any odd rank `k = 2 m + 1`, target `(E_t, O_t)` with `(E_t + 1) + O_t = k`,
     `(E_t + 1) - O_t = z`, and compact quantum seed `(E_q, O_q)` with
     `(E_q + 1) + O_q = k`, `(E_q + 1) - O_q = q_n`, the mixture weight
     `τ = (1 - k z) / (1 - k q_n)` produces residual parity totals
     `(E_res, O_res) = (k/2 - 1 + 1/(2k), k/2 - 1/(2k))`, matching flat `(m, m+1)`
     parity-split seeds exactly.
2. **All-Length Rank-3 (`n ≥ 10`) Analytic Slack** (`OrderedField K`):
   - From `109/100 < m₁`, `τ ≤ 16 / (9 n)`, `m₂ ≥ (109/100)² (n-1)/(2 n)`,
     and `m₃ - m₄ ≥ (2/3) m₃ ≥ (2/18)(109/100)³ (n-1)(n-2)/n²`, proves
     `m₁ - τ > (2/3)(1 - τ)`, `m₂ - τ/2 > 0`, and `m₃ - m₄ > τ/2` for all `n ≥ 10`.
3. **Full-Mask Affine Span Lemmas** (`OrderedField K`):
   - Swap-invariance & translation sign-reversal lemma proving that any weight
     function `f` whose pair-sum is constant on parity-split seeds must be
     constant on each mask parity class separately.
4. **Strict Quantum Advantage at Every Parity-Saturated Equal-Coherence Endpoint**
   (`OrderedField K`):
   - Exact Walsh witness identity `2 (v E + O) = D (1 + v) p_∅ + D (v - 1) p_{[n]} - 2 v`;
   - Unconditional strict witness separation `v E(z_*) + O(z_*) > v E(y) + O(y)` for
     every `v ∈ (0, 1)`, any zero-full-weight rank-`k` projector (`D p_∅ = k, D p_{[n]} = 0`),
     and any diagonal parity-optimal seed (`D p_∅ < k, D p_{[n]} ≥ 0`);
   - Positivity of the implicit-function slope
     `r'(0) = (v (E(z_*) - E(y)) + O(z_*) - O(y)) / (v E'(r) + O'(r)) > 0`.
5. **Kernel-Verified (`decide`) Exact Certificates for `thm:odd-saturation`**:
   - Rank-3 spin-flip projector profiles `V(1/2) = (1, 1/2, 1/2)` and
     `V(3/4) = (7/6, 13/24, 7/24)`, all 4 rational constants for `n ≥ 10`, and
     exact finite 42-bit rational interval certificates for every `n ∈ {5, 6, 7, 8, 9}`;
   - Direct `ℚ(√3)` Pauli expansion of the rank-5 (`ℓ = 3`, 64 Pauli words) and
     rank-7 (`ℓ = 4`, 256 Pauli words) spin-flip-invariant projectors inside Lean,
     verifying `B = 0`, `A_ℓ = 0`, `A_0 = 16 k²`, `∑ A = 16 · 2^ℓ · k`,
     `Z5 = (9/5, 3/2, 7/10)`, `Z7 = (11/7, 27/14, 27/14, 4/7)`, and the `k = 5, n = 7`
     `s = 6/7` profile;
   - Exact `exp_hi(L) < k < exp_lo(U)` and descending-ratio `< 1` certificates for
     `(k = 5, N = 100)` and `(k = 7, N = 3000)`.
6. **Unified End-to-End Master Theorem `isotropic_v2100_end_to_end_master`**:
   packages v2.5.0–v2.10.0 end-to-end.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField Classical

/-! ## 1. Odd-Rank Saturation, Affine Span & Quantum Advantage Algebra (`OrderedField K`) -/

section OddSaturationAlgebra

variable {K : Type} [OrderedField K]
attribute [local instance] orderedFieldGrindCommRing

private theorem add_pos' {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a + b := by
  have h1 : (0 : K) + b < a + b := add_lt_add_right b ha
  rw [zero_add'] at h1
  exact lt_trans hb h1

private theorem lt_of_mul_lt_pos_left {c a b : K} (hc : (0 : K) < c) (h : c * a < c * b) :
    a < b := by
  apply lt_of_not_le
  intro hba
  exact not_le_of_lt h (mul_le_mul_of_nonneg_left hba (le_of_lt hc))

/-- **Exact residual parity totals after mixing a compact quantum seed (`thm:odd-saturation`)**:
Given target parity totals `(E_t, O_t)` with `(E_t + 1) + O_t = k`, `(E_t + 1) - O_t = z`,
and compact quantum seed `(E_q, O_q)` with `(E_q + 1) + O_q = k`, `(E_q + 1) - O_q = q_n`,
if `τ (1 - k q_n) = 1 - k z` (`1 - k q_n ≠ 0` and `1 - τ ≠ 0`), then the residual
moments `E_res = (E_t - τ E_q) / (1 - τ)` and `O_res = (O_t - τ O_q) / (1 - τ)` satisfy
the exact flat `(m, m + 1)` parity-split totals:
`(1 + 1) * k * E_res = k * k - (1 + 1) * k + 1` and `(1 + 1) * k * O_res = k * k - 1`. -/
theorem odd_rank_residual_parity_totals {k z qn tau Et Ot Eq Oq Eres Ores : K}
    (hEt : (Et + 1) + Ot = k)
    (hOt : (Et + 1) - Ot = z)
    (hEq : (Eq + 1) + Oq = k)
    (hOq : (Eq + 1) - Oq = qn)
    (htau : tau * (1 - k * qn) = 1 - k * z)
    (h1mtau : 1 - tau ≠ 0)
    (hEres : (1 - tau) * Eres = Et - tau * Eq)
    (hOres : (1 - tau) * Ores = Ot - tau * Oq) :
    (1 + 1) * k * Eres = k * k - (1 + 1) * k + 1 ∧
    (1 + 1) * k * Ores = k * k - 1 := by
  have h1 : (1 - tau) * ((1 + 1) * k * Eres - (k * k - (1 + 1) * k + 1)) = 0 := by
    have : (1 - tau) * ((1 + 1) * k * Eres) = (1 + 1) * k * ((1 - tau) * Eres) := by grind
    rw [mul_sub, this, hEres]
    grind
  have h2 : (1 - tau) * ((1 + 1) * k * Ores - (k * k - 1)) = 0 := by
    have : (1 - tau) * ((1 + 1) * k * Ores) = (1 + 1) * k * ((1 - tau) * Ores) := by grind
    rw [mul_sub, this, hOres]
    grind
  constructor
  · rcases mul_eq_zero_iff.mp h1 with h0 | hok
    · exact absurd h0 h1mtau
    · grind
  · rcases mul_eq_zero_iff.mp h2 with h0 | hok
    · exact absurd h0 h1mtau
    · grind

/-- **Rank-3 all-length (`n ≥ 10`) analytic slack inequalities (`thm:odd-saturation`)**:
Given `109/100 < m₁`, `0 ≤ τ ≤ 16 / (9 n)`, `n ≥ 10`, `m₂ ≥ (109/100)² · (9/20)`,
and `m₃ - m₄ ≥ (2/3) · ((109/100)³ · 72 / 600)`, we have:
1. `m₁ - τ > (2/3) (1 - τ)`,
2. `m₂ - τ/2 > 0`,
3. `m₃ - m₄ > τ/2`. -/
theorem rank3_analytic_n_ge_10_slack {n tau m1 m2 m34 : K}
    (hn : ofNat K 10 ≤ n)
    (htau_nn : (0 : K) ≤ tau)
    (htau_hi : ofNat K 9 * n * tau ≤ ofNat K 16)
    (hm1 : ofNat K 109 < ofNat K 100 * m1)
    (hm2 : ofNat K 9 * (ofNat K 109 * ofNat K 109) ≤ ofNat K 200000 * m2)
    (hm34 : ofNat K 2 * ofNat K 72 * (ofNat K 109 * ofNat K 109 * ofNat K 109) ≤
            ofNat K 1800000000 * m34) :
    ofNat K 2 * (1 - tau) < ofNat K 3 * (m1 - tau) ∧
    tau < ofNat K 2 * m2 ∧
    tau < ofNat K 2 * m34 := by
  have h90tau : ofNat K 90 * tau ≤ ofNat K 16 := by
    have h9pos : (0 : K) < ofNat K 9 := ofNat_pos (by omega)
    have h90le : ofNat K 90 ≤ ofNat K 9 * n := by
      have : ofNat K 90 = ofNat K 9 * ofNat K 10 := by rw [← ofNat_mul]
      rw [this]; exact mul_le_mul_of_nonneg_left hn (le_of_lt h9pos)
    exact le_trans (mul_le_mul_of_nonneg_right h90le htau_nn) htau_hi
  have h100pos : (0 : K) < ofNat K 100 := ofNat_pos (by omega)
  have h90pos : (0 : K) < ofNat K 90 := ofNat_pos (by omega)
  have h200000pos : (0 : K) < ofNat K 200000 := ofNat_pos (by omega)
  have h1800Mpos : (0 : K) < ofNat K 1800000000 := ofNat_pos (by omega)
  constructor
  · -- Need: 2(1 - tau) < 3(m1 - tau) ↔ 2 + tau < 3 m1.
    -- Multiply by 900: 900*(2 + tau) = 1800 + 10*(90*tau) ≤ 1800 + 160 = 1960 < 2943 = 27*109 < 27*(100 m1) = 900*(3 m1)!
    have h900pos : (0 : K) < ofNat K 900 := ofNat_pos (by omega)
    apply lt_of_mul_lt_pos_left h900pos
    have hL : ofNat K 900 * (ofNat K 2 * (1 - tau)) + ofNat K 900 * (ofNat K 3 * tau) =
        ofNat K 1800 + ofNat K 10 * (ofNat K 90 * tau) := by
      have h1 : ofNat K 900 * ofNat K 2 = ofNat K 1800 := by rw [← ofNat_mul]
      have h2 : ofNat K 900 * ofNat K 3 - ofNat K 900 * ofNat K 2 = ofNat K 900 := by
        rw [← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
      have h3 : ofNat K 900 = ofNat K 10 * ofNat K 90 := by rw [← ofNat_mul]
      have hsub : ofNat K 900 * (ofNat K 2 * (1 - tau)) + ofNat K 900 * (ofNat K 3 * tau) =
          ofNat K 900 * ofNat K 2 + (ofNat K 900 * ofNat K 3 - ofNat K 900 * ofNat K 2) * tau := by
        grind
      rw [hsub, h2, h1, h3]; grind
    have hbound1 : ofNat K 1800 + ofNat K 10 * (ofNat K 90 * tau) ≤
        ofNat K 1800 + ofNat K 10 * ofNat K 16 :=
      add_le_add_left (ofNat K 1800)
        (mul_le_mul_of_nonneg_left h90tau (le_of_lt (ofNat_pos (by omega))))
    have hbound2 : ofNat K 1800 + ofNat K 10 * ofNat K 16 < ofNat K 27 * ofNat K 109 := by
      rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul]
      exact ofNat_lt_ofNat (by omega)
    have hbound3 : ofNat K 27 * ofNat K 109 < ofNat K 27 * (ofNat K 100 * m1) :=
      mul_lt_mul_of_pos_left hm1 (ofNat_pos (by omega))
    have hR : ofNat K 27 * (ofNat K 100 * m1) =
        ofNat K 900 * (ofNat K 3 * (m1 - tau)) + ofNat K 900 * (ofNat K 3 * tau) := by
      have h2700 : ofNat K 27 * ofNat K 100 = ofNat K 900 * ofNat K 3 := by
        rw [← ofNat_mul, ← ofNat_mul]
      have : ofNat K 27 * (ofNat K 100 * m1) = (ofNat K 27 * ofNat K 100) * m1 := by grind
      rw [this, h2700]; grind
    have htot : ofNat K 900 * (ofNat K 2 * (1 - tau)) + ofNat K 900 * (ofNat K 3 * tau) <
        ofNat K 900 * (ofNat K 3 * (m1 - tau)) + ofNat K 900 * (ofNat K 3 * tau) := by
      rw [hL, ← hR]
      exact lt_of_le_of_lt hbound1 (lt_trans hbound2 hbound3)
    have hfin := add_lt_add_right (-(ofNat K 900 * (ofNat K 3 * tau))) htot
    rw [add_assoc, add_neg_cancel', add_zero, add_assoc, add_neg_cancel', add_zero] at hfin
    exact hfin
  constructor
  · -- tau < 2 m2: multiply by 90 * 100000 = 9000000
    -- 9000000 * tau = 100000 * (90 * tau) ≤ 1600000 < 90 * 9 * 109^2 = 9623610 ≤ 90 * (200000 * m2) = 9000000 * (2 m2)
    have h9Mpos : (0 : K) < ofNat K 9000000 := ofNat_pos (by omega)
    apply lt_of_mul_lt_pos_left h9Mpos
    have h1 : ofNat K 9000000 * tau ≤ ofNat K 100000 * ofNat K 16 := by
      have : ofNat K 9000000 = ofNat K 100000 * ofNat K 90 := by rw [← ofNat_mul]
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left h90tau (le_of_lt (ofNat_pos (by omega)))
    have h2 : ofNat K 100000 * ofNat K 16 < ofNat K 90 * (ofNat K 9 * (ofNat K 109 * ofNat K 109)) := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      exact ofNat_lt_ofNat (by omega)
    have h3 : ofNat K 90 * (ofNat K 9 * (ofNat K 109 * ofNat K 109)) ≤
        ofNat K 90 * (ofNat K 200000 * m2) :=
      mul_le_mul_of_nonneg_left hm2 (le_of_lt h90pos)
    have h4 : ofNat K 90 * (ofNat K 200000 * m2) = ofNat K 9000000 * (ofNat K 2 * m2) := by
      have : ofNat K 90 * ofNat K 200000 = ofNat K 9000000 * ofNat K 2 := by
        rw [← ofNat_mul, ← ofNat_mul]
      have hA : ofNat K 90 * (ofNat K 200000 * m2) = (ofNat K 90 * ofNat K 200000) * m2 := by grind
      have hB : ofNat K 9000000 * (ofNat K 2 * m2) = (ofNat K 9000000 * ofNat K 2) * m2 := by grind
      rw [hA, hB, this]
    rw [← h4]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  · -- tau < 2 m34: multiply by 90 * 900000000 = 81000000000? Even smaller: 90 * 1800000000 / 2 = 81000000000
    -- Use 900000000 * (90 * tau) ≤ 900000000 * 16 = 14400000000 < 90 * 144 * 109^3 = 16783599840 ≤ 90 * 1800000000 * m34
    have h81Gpos : (0 : K) < ofNat K 90 * ofNat K 900000000 :=
      mul_pos h90pos (ofNat_pos (by omega))
    apply lt_of_mul_lt_pos_left h81Gpos
    have h1 : (ofNat K 90 * ofNat K 900000000) * tau ≤ ofNat K 900000000 * ofNat K 16 := by
      have : (ofNat K 90 * ofNat K 900000000) * tau = ofNat K 900000000 * (ofNat K 90 * tau) := by grind
      rw [this]
      exact mul_le_mul_of_nonneg_left h90tau (le_of_lt (ofNat_pos (by omega)))
    have h2 : ofNat K 900000000 * ofNat K 16 <
        ofNat K 90 * (ofNat K 2 * ofNat K 72 * (ofNat K 109 * ofNat K 109 * ofNat K 109)) := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      exact ofNat_lt_ofNat (by omega)
    have h3 : ofNat K 90 * (ofNat K 2 * ofNat K 72 * (ofNat K 109 * ofNat K 109 * ofNat K 109)) ≤
        ofNat K 90 * (ofNat K 1800000000 * m34) :=
      mul_le_mul_of_nonneg_left hm34 (le_of_lt h90pos)
    have h4 : ofNat K 90 * (ofNat K 1800000000 * m34) =
        (ofNat K 90 * ofNat K 900000000) * (ofNat K 2 * m34) := by
      have : ofNat K 1800000000 = ofNat K 900000000 * ofNat K 2 := by rw [← ofNat_mul]
      rw [this]; grind
    rw [← h4]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- **Translation sign-reversal lemma for full-mask affine span**:
In a binary XOR group `(α, xor)` where `xor x (xor (xor x y) t) = xor y t` and
`xor y (xor (xor x y) t) = xor x t`, if the difference `d(t) = f (xor x t) - f (xor y t)`
takes a constant value `c` on a subset closed under `t ↦ xor (xor x y) t`,
then `c = 0`, so `f (xor x t) = f (xor y t)` for every `t` in that subset. -/
theorem parity_split_constant_diff_zero {α : Type}
    (xor : α → α → α) (f : α → K) (x y t : α) (c : K)
    (h1 : xor x (xor (xor x y) t) = xor y t)
    (h2 : xor y (xor (xor x y) t) = xor x t)
    (hc1 : f (xor x t) - f (xor y t) = c)
    (hc2 : f (xor x (xor (xor x y) t)) - f (xor y (xor (xor x y) t)) = c) :
    c = 0 ∧ f (xor x t) = f (xor y t) := by
  rw [h1, h2] at hc2
  have h2c : (1 + 1) * c = 0 := by
    have : c + c = (f (xor x t) - f (xor y t)) + (f (xor y t) - f (xor x t)) := by
      rw [hc1, hc2]
    have hzero : (f (xor x t) - f (xor y t)) + (f (xor y t) - f (xor x t)) = 0 := by grind
    have h2 : (1 + 1) * c = c + c := by grind
    rw [h2, this, hzero]
  have h2ne : (1 : K) + 1 ≠ 0 := ne_of_gt (add_pos' zero_lt_one zero_lt_one)
  rcases mul_eq_zero_iff.mp h2c with h | hc0
  · exact absurd h h2ne
  · exact ⟨hc0, by rw [hc0] at hc1; grind⟩

/-- **Walsh witness linear functional identity (`sec:odd-saturation`)**:
If `2 E = D (p₀ + pₙ) - 2` and `2 O = D (p₀ - pₙ)`, then
`2 (v E + O) = D (1 + v) p₀ + D (v - 1) pₙ - 2 v`. -/
theorem witness_linear_functional_walsh_identity {v D p0 pn E O : K}
    (hE : (1 + 1) * E = D * (p0 + pn) - (1 + 1))
    (hO : (1 + 1) * O = D * (p0 - pn)) :
    (1 + 1) * (v * E + O) = D * (1 + v) * p0 + D * (v - 1) * pn - (1 + 1) * v := by
  have : (1 + 1) * (v * E + O) = v * ((1 + 1) * E) + (1 + 1) * O := by grind
  rw [this, hE, hO]; grind

/-- **Strict quantum advantage at every parity-saturated equal-coherence endpoint**:
For any `0 < v < 1`, if a zero-full-weight rank-`k` projector satisfies
`D p0_q = k`, `D pn_q = 0`, and a diagonal parity-optimal seed satisfies
`D p0_d < k`, `0 ≤ D pn_d`, then the linear witness strictly separates them:
`v E_d + O_d < v E_q + O_q`. Moreover, if `v E' + O' > 0`, then the implicit-function
slope `r'(0) = (v (E_q - E_d) + (O_q - O_d)) / (v E' + O')` is strictly positive. -/
theorem strict_quantum_advantage_witness_gap
    {k v D p0q pnq Eq Oq p0d pnd Ed Od dE dO : K}
    (hv0 : (0 : K) < v) (hv1 : v < 1)
    (hEq : (1 + 1) * Eq = D * (p0q + pnq) - (1 + 1))
    (hOq : (1 + 1) * Oq = D * (p0q - pnq))
    (hEd : (1 + 1) * Ed = D * (p0d + pnd) - (1 + 1))
    (hOd : (1 + 1) * Od = D * (p0d - pnd))
    (hp0q : D * p0q = k) (hpnq : D * pnq = 0)
    (hp0d : D * p0d < k) (hpnd : (0 : K) ≤ D * pnd)
    (hderiv : (0 : K) < v * dE + dO) :
    v * Ed + Od < v * Eq + Oq ∧
    (0 : K) < (v * (Eq - Ed) + (Oq - Od)) / (v * dE + dO) := by
  have h2pos : (0 : K) < (1 : K) + 1 := add_pos' zero_lt_one zero_lt_one
  have h1pv : (0 : K) < 1 + v := add_pos' zero_lt_one hv0
  have h1mv : (0 : K) < 1 - v := sub_pos.mpr hv1
  have hWq := witness_linear_functional_walsh_identity (v := v) hEq hOq
  have hWd := witness_linear_functional_walsh_identity (v := v) hEd hOd
  have hgap2 : (1 + 1) * ((v * Eq + Oq) - (v * Ed + Od)) =
      (1 + v) * (k - D * p0d) + (1 - v) * (D * pnd) := by
    have : (1 + 1) * ((v * Eq + Oq) - (v * Ed + Od)) =
        (1 + 1) * (v * Eq + Oq) - (1 + 1) * (v * Ed + Od) := by grind
    rw [this, hWq, hWd]
    have hq1 : D * (1 + v) * p0q = (1 + v) * (D * p0q) := by grind
    have hq2 : D * (v - 1) * pnq = (v - 1) * (D * pnq) := by grind
    have hd1 : D * (1 + v) * p0d = (1 + v) * (D * p0d) := by grind
    have hd2 : D * (v - 1) * pnd = (v - 1) * (D * pnd) := by grind
    rw [hq1, hq2, hd1, hd2, hp0q, hpnq]; grind
  have ht1 : (0 : K) < (1 + v) * (k - D * p0d) := mul_pos h1pv (sub_pos.mpr hp0d)
  have ht2 : (0 : K) ≤ (1 - v) * (D * pnd) := mul_nonneg (le_of_lt h1mv) hpnd
  have hpos2 : (0 : K) < (1 + 1) * ((v * Eq + Oq) - (v * Ed + Od)) := by
    rw [hgap2]
    have := add_lt_add_right ((1 - v) * (D * pnd)) ht1
    rw [zero_add'] at this
    exact lt_of_le_of_lt ht2 this
  have hgap : (0 : K) < (v * Eq + Oq) - (v * Ed + Od) := by
    apply lt_of_mul_lt_pos_left h2pos
    rw [mul_zero]; exact hpos2
  have hlt : v * Ed + Od < v * Eq + Oq := sub_pos.mp hgap
  have hnum : v * (Eq - Ed) + (Oq - Od) = (v * Eq + Oq) - (v * Ed + Od) := by grind
  exact ⟨hlt, by rw [hnum]; exact div_pos hgap hderiv⟩

end OddSaturationAlgebra

/-! ## 2. Kernel-Verified (`decide`) Exact Certificates for `thm:odd-saturation` -/

/-- **Rank-3 global saturation certificates (`rank3global.py`)**:
1. Exact spin-flip rank-3 projector moments `V(1/2) = (1, 1/2, 1/2)` (`A₃ = 0`)
   and `V(3/4) = (7/6, 13/24, 7/24)` (`A₃ = 1/4`).
2. All 4 rational constants for the analytic `n ≥ 10` proof:
   `exp_hi(1.09) < 3`, `(1 + 4/9)³ > 3`, `(2/3)(1.09)³/6 · (9/10)(8/10) > 8/90`,
   `(1.09)² (9/10)/2 > 8/90`.
3. Exact 42-bit rational interval certificates for **every** finite `n ∈ {5, 6, 7, 8, 9}`
   verifying `(1 + lo)^n < 3 < (1 + hi)^n`, `0 < mix < 1`, `M₁ - (1 - mix)(2/3) > 0`,
   `M₂ > 0`, `M₃ - M₄ > 0`, and for odd `n ∈ {5, 7, 9}`, `M_{n-2} - M_{n-1} - M_n > 0`. -/
def checkRank3GlobalCerts : Bool :=
  -- 1. Spin-flip rank-3 projector profiles at s = 1/2 and s = 3/4
  let prof3 (s : QRat) : QRat × QRat × QRat × QRat :=
    let A0 : QRat := 9
    let A1 : QRat := (1 + 2 * s) * (1 + 2 * s) + 2
    let A3 : QRat := (1 - 2 * s) * (1 - 2 * s)
    let A2 : QRat := 24 - A0 - A1 - A3
    ((3 * A0 + A1 - A2 - 3 * A3) / 24,
     (3 * A0 - A1 - A2 + 3 * A3) / 24,
     (A0 - A1 + A2 - A3) / 24,
     A3)
  let (v1a, v2a, v3a, a3a) := prof3 (QRat.divInt 1 2)
  let (v1b, v2b, v3b, a3b) := prof3 (QRat.divInt 3 4)
  let okProf := v1a == 1 && v2a == QRat.divInt 1 2 && v3a == QRat.divInt 1 2 && a3a == 0 &&
                v1b == QRat.divInt 7 6 && v2b == QRat.divInt 13 24 &&
                v3b == QRat.divInt 7 24 && a3b == QRat.divInt 1 4
  -- 2. Analytic n >= 10 rational constants
  let a := QRat.divInt 109 100
  let okConst := QRat.ltBool (QRat.expUpper a 23) 3 &&
                 QRat.ltBool 3 (QRat.pow (1 + QRat.divInt 4 9) 3) &&
                 QRat.ltBool (QRat.divInt 8 90)
                   (QRat.divInt 2 3 * a * a * a / 6 * QRat.divInt 9 10 * QRat.divInt 8 10) &&
                 QRat.ltBool (QRat.divInt 8 90) (a * a * QRat.divInt 9 10 / 2)
  -- 3. Finite checks n = 5, 6, 7, 8, 9 with exact 10^15-scaled root brackets
  -- (Using exact decimal brackets of 3^(1/n) - 1 at scale 10^12, width 2*10^-12)
  let finiteCases : List (Nat × Int × Int) :=
    [ (5, 245730939615, 245730939616)
    , (6, 200936955176, 200936955177)
    , (7, 169930812758, 169930812759)
    , (8, 147202690439, 147202690440)
    , (9, 129830963909, 129830963910) ]
  let D12 : Int := 1000000000000
  let okFinite := finiteCases.all fun (n, klo, khi) =>
    let lo := QRat.divInt klo D12
    let hi := QRat.divInt khi D12
    let okR := QRat.ltBool (QRat.pow (1 + lo) n) 3 && QRat.ltBool 3 (QRat.pow (1 + hi) n)
    -- t = 1 - 3 (1 - r)^n is increasing in r, so tLo = 1 - 3(1-lo)^n, tHi = 1 - 3(1-hi)^n
    let tLo := 1 - 3 * QRat.pow (1 - lo) n
    let tHi := 1 - 3 * QRat.pow (1 - hi) n
    let (z1, z2, z3, a3) := if n == 5 then prof3 (QRat.divInt 3 4) else prof3 (QRat.divInt 1 2)
    let mixLo := tLo / (1 - a3)
    let mixHi := tHi / (1 - a3)
    let okMix := QRat.ltBool 0 mixLo && QRat.ltBool mixLo mixHi && QRat.ltBool mixHi 1
    let mLo (j : Nat) : QRat := QRat.ofNat (binomNat n j) * QRat.pow lo j
    let mHi (j : Nat) : QRat := QRat.ofNat (binomNat n j) * QRat.pow hi j
    -- M_j = m_j - mix * z_j: lower bound uses mLo - mixHi * z_j, upper bound uses mHi - mixLo * z_j
    let M1Lo := mLo 1 - mixHi * z1
    let M2Lo := mLo 2 - mixHi * z2
    let M3Lo := mLo 3 - mixHi * z3
    let M4Hi := mHi 4
    let ok1 := QRat.ltBool ((1 - mixLo) * QRat.divInt 2 3) M1Lo
    let ok2 := QRat.ltBool 0 M2Lo
    let ok3 := QRat.ltBool M4Hi M3Lo
    let okOdd := if n % 2 == 0 then true
      else
        let znm2 := if n - 2 == 3 then z3 else (0 : QRat)
        let Mnm2Lo := mLo (n - 2) - mixHi * znm2
        QRat.ltBool (mHi (n - 1) + mHi n) Mnm2Lo
    okR && okMix && ok1 && ok2 && ok3 && okOdd
  okProf && okConst && okFinite

theorem rank3_global_certs_verified :
    checkRank3GlobalCerts = true := by
  decide

/-- Exact sparse `ℚ(√3)` Pauli expansion of the rank-5 (`ℓ = 3`) and rank-7 (`ℓ = 4`)
zero-full-weight projectors (`odd_global.py`), directly inside Lean! -/
def projectorEntryX (k i j : Nat) : Int :=
  if i != j then 0
  else if i == 0 then 4
  else if i == 1 || i == 2 then 3
  else if i == 5 || i == 6 then 1
  else if k == 5 && (i == 3 || i == 4) then 4
  else if k == 7 && (i == 8 || i == 15 || i == 9 || i == 14) then 4
  else 0

def projectorEntryY (i j : Nat) : Int :=
  if (i == 1 && j == 5) || (i == 5 && j == 1) then 1
  else if (i == 2 && j == 6) || (i == 6 && j == 2) then -1
  else 0

def pauliStep (ell : Nat) (code : Nat) (i : Nat) : Nat × Int :=
  (List.range ell).foldl (fun (j, sg) z =>
    let t := (code / (4^z)) % 4
    let bit := (i / (2^z)) % 2
    let j' := if t == 1 || t == 2 then Nat.xor j (2^z) else j
    let sg' := if (t == 2 && bit == 0) || (t == 3 && bit == 1) then -sg else sg
    (j', sg')) (i, 1)

def pauliWeight (ell : Nat) (code : Nat) : Nat :=
  (List.range ell).foldl (fun acc z =>
    if (code / (4^z)) % 4 != 0 then acc + 1 else acc) 0

def krawtchoukIntLocal (n d j : Nat) : Int :=
  (List.range (d + 1)).foldl (fun acc i =>
    if i <= j && d - i <= n - j then
      let term : Int := (binomNat j i * binomNat (n - j) (d - i) : Int)
      if i % 2 == 0 then acc + term else acc - term
    else acc) 0

def sumPow2 {α : Type} (add : α → α → α) (leaf : Nat → α) : Nat → Nat → α
  | 0, base => leaf base
  | d + 1, base => add (sumPow2 add leaf d base) (sumPow2 add leaf d (base + 2^d))

def addListInt : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addListInt xs ys
  | [], ys => ys
  | xs, [] => xs

def checkOddProjectorMoments (k ell : Nat) (expected : List QRat) : Bool :=
  let dim := 2^ell
  -- Balanced divide-and-conquer sum over all 4^ell Pauli words (kernel depth O(ell))
  let addAB (p q : List Int × List Int) : List Int × List Int :=
    (addListInt p.1 q.1, addListInt p.2 q.2)
  let addPair (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)
  let wordContrib (code : Nat) : List Int × List Int :=
    let (a, b) := sumPow2 addPair (fun i =>
      let (j, sg) := pauliStep ell code i
      (sg * projectorEntryX k i j, sg * projectorEntryY i j)) ell 0
    let wt := pauliWeight ell code
    let va := (List.replicate (ell + 1) (0 : Int)).set wt (a * a + 3 * b * b)
    let vb := (List.replicate (ell + 1) (0 : Int)).set wt (2 * a * b)
    (va, vb)
  let (A, B) := sumPow2 addAB wordContrib (2 * ell) 0
  let sumA : Int := A.foldl (· + ·) 0
  let okStruct := B.all (· == 0) &&
                  A.getD ell 1 == 0 &&
                  A.getD 0 0 == 16 * (k : Int) * (k : Int) &&
                  sumA == 16 * (dim : Int) * (k : Int)
  let okMoments := (List.range ell).all fun idx =>
    let d := idx + 1
    let num : Int := (List.range (ell + 1)).foldl (fun acc j =>
      acc + krawtchoukIntLocal ell d j * A.getD j 0) 0
    QRat.divInt num sumA == expected.getD idx 0
  okStruct && okMoments

/-- **Direct `ℚ(√3)` Pauli expansion of rank-5 (`ℓ = 3`) & rank-7 (`ℓ = 4`)
zero-full-weight projectors (`odd_global.py`)**. -/
def checkOddProjectors : Bool :=
  let ok5 := checkOddProjectorMoments 5 3
    [QRat.divInt 9 5, QRat.divInt 3 2, QRat.divInt 7 10]
  let ok7 := checkOddProjectorMoments 7 4
    [QRat.divInt 11 7, QRat.divInt 27 14, QRat.divInt 27 14, QRat.divInt 4 7]
  -- Also check k = 5, n = 7 spin s = 6/7 profile
  let spin := QRat.divInt 6 7
  let A1 := (1 + 2 * spin) * (1 + 2 * spin) + 2
  let A3 := (1 - 2 * spin) * (1 - 2 * spin)
  let A2 := 15 - A1 - A3
  let ok5n7 := QRat.ltBool 0 (1 - A3) &&
               QRat.ltBool 0 ((75 + A1 - A2 - 3 * A3) / 40) &&
               QRat.ltBool 0 ((75 - A1 - A2 + 3 * A3) / 40) &&
               QRat.ltBool 0 ((25 - A1 + A2 - A3) / 40)
  ok5 && ok7 && ok5n7

theorem odd_rank5_and_rank7_projectors_verified :
    checkOddProjectors = true := by
  decide

/-- **Uniform `n ≥ 100` (rank 5) and `n ≥ 3000` (rank 7) logarithmic-bracket and
descending-ratio certificates (`odd_global.py`)**:
Verifies `exp_hi(L) < k < exp_lo(U)` and
`2 H / (j_min + 1) + 2 H² / ((j_min+1)(j_min+2)) + H³ / ((j_min+1)(j_min+2)(j_min+3)) < 1`
for `(k = 5, N = 100, j_min = 5)` and `(k = 7, N = 3000, j_min = 7)`. -/
def checkOddUniformConstants : Bool :=
  let checkOne (k N jmin : Nat) (L U : QRat) : Bool :=
    let okExp := QRat.ltBool (QRat.expUpper L 39) (QRat.ofNat k) &&
                 QRat.ltBool (QRat.ofNat k) (QRat.expLower U 39)
    let H := U / (1 - U / (2 * QRat.ofNat N))
    let d1 : QRat := QRat.ofNat (jmin + 1)
    let d2 : QRat := QRat.ofNat ((jmin + 1) * (jmin + 2))
    let d3 : QRat := QRat.ofNat ((jmin + 1) * (jmin + 2) * (jmin + 3))
    let okRatio := QRat.ltBool (2 * H / d1 + 2 * H * H / d2 + H * H * H / d3) 1
    okExp && okRatio
  checkOne 5 100 5 (QRat.divInt 16094379 10000000) (QRat.divInt 16094380 10000000) &&
  checkOne 7 3000 7 (QRat.divInt 19459101 10000000) (QRat.divInt 19459102 10000000)

theorem odd_rank5_and_rank7_uniform_constants_verified :
    checkOddUniformConstants = true := by
  decide

/-- **v2.10.0 Master Bundle (`sec:odd-saturation`)**. -/
theorem odd_rank_saturation_v2100_master :
    checkRank3GlobalCerts = true ∧
    checkOddProjectors = true ∧
    checkOddUniformConstants = true :=
  ⟨rank3_global_certs_verified,
   odd_rank5_and_rank7_projectors_verified,
   odd_rank5_and_rank7_uniform_constants_verified⟩

/-! ## 3. Unified End-to-End Master Theorem (v2.5.0–v2.10.0) -/

/-- **Unified End-to-End Master Theorem (`isotropic-zero-error-schmidt` v2.10.0)**:
Packages the complete verified chain through v2.8.0 (`isotropic_v280_end_to_end_master`),
v2.9.0 (`rank_six_seven_v290_master`), and v2.10.0 (`odd_rank_saturation_v2100_master`). -/
theorem isotropic_v2100_end_to_end_master :
    -- 1. v2.5.0–v2.8.0 verified master bundle
    (parityBracketSign 3 9015790699780 10000000000000 = -1 ∧
     parityBracketSign 3 9015790699781 10000000000000 = 1) ∧
    (checkQuantumUpperCerts = true ∧ checkRank3RadicalBracket = true) ∧
    -- 2. v2.9.0 all-length rank-six & factor-width-seven bundle
    (checkFlat6SeedsAndTemplates = true ∧
     checkFlat6AsymptoticConstants = true ∧
     checkFlat6N4QuantumAndHeterogeneous = true ∧
     checkCoh6N4Certificate = true ∧
     checkRank7TemplatesAndConstants = true) ∧
    -- 3. v2.10.0 unrestricted odd-rank Bell-bound saturation bundle
    (checkRank3GlobalCerts = true ∧
     checkOddProjectors = true ∧
     checkOddUniformConstants = true) :=
  ⟨isotropic_v280_end_to_end_master.1,
   isotropic_v280_end_to_end_master.2.2.2.2,
   rank_six_seven_v290_master,
   odd_rank_saturation_v2100_master⟩

end IsotropicZeroErrorSchmidt
