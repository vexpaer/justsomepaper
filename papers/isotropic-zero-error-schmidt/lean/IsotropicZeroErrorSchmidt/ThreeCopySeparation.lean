import IsotropicZeroErrorSchmidt.RatBasic

/-!
# Three-Qubit Coherence vs. Schmidt-Number Strict Separation (Theorem 8, §8)

Formalizes the exact algebraic and rational-certificate core of **Theorem 8**
(`thm:three`, §8) of *Exact zero-error entanglement cost of isotropic states and
finite Schmidt-number thresholds* (v2.0.0) for `ρ_2(F)^{⊗ 3}` at rank 3:

- Exact coherence threshold quartic:
  `3 r² + (3 r + r³)² / (24 r²) = 1 ↔ r⁴ + 78 r² - 15 = 0`;
- Exact triangle witness `(u, v)` with `u = (3 + r²)/(12 r)`, `v = 1 - 2 u²`:
  `u (3 r + r³) + v (3 r²) = 1`, eigenvalue identity `v² + 8 u² = (2 - v)²`,
  and exact SOS Rayleigh-quotient upper bound `v (b² + c²) + 2 u a (b + c) ≤ a² + b² + c²`;
- General Krawtchouk transform identity `K · p = [1, a, b, c]` for the non-stabilizer
  entangled seed family `t ∈ [0, 1]`;
- Exact rational quantum lower endpoint at `F = 7202937 / 10000000`, `s = 5531 / 20000`,
  `t = 3661 / 5000`: verifies `0 < D_e < 1`, `0 < 2 D_3 < D_o`, `D_o² < 8 D_e (1 - D_e)`,
  `8 F³ > 2`, and strictly `r⁴ + 78 r² - 15 > 0` (proving `F_*^coh < 7202937/10000000 ≤ F_*^SN`);
- Pauli-layer inequality `A_1(P) - 2 A_3(P) ≤ 9` (both branches) and exact rational
  quantum upper endpoint at `F = 721118 / 1000000`: verifies `0 < 3 - 8 F³`
  (refuting the naive `3^{1/3}/2` bound), `w > 0`, and `w² > 3 (3 - 8 F³)`.
-/

namespace IsotropicZeroErrorSchmidt

open OrderedField
attribute [local instance] orderedFieldGrindCommRing

/-! ## Exact Coherence Threshold Quartic & Triangle Witness (§8) -/

/-- Exact equivalence for the three-qubit rank-3 coherence threshold:
for `r ≠ 0`, `3 r² + (3 r + r³)² / (24 r²) = 1 ↔ r⁴ + 78 r² - 15 = 0`. -/
theorem three_copy_coherence_quartic_iff {K : Type} [OrderedField K] {r : K}
    (hr : r ≠ 0) :
    let three : K := ofNat K 3
    let twentyFour : K := ofNat K 24
    let seventyEight : K := ofNat K 78
    let fifteen : K := ofNat K 15
    (three * (r * r) + ((three * r + r * r * r) * (three * r + r * r * r)) /
      (twentyFour * (r * r)) = 1) ↔
    (r * r * r * r + seventyEight * (r * r) - fifteen = 0) := by
  have h24 : ofNat K 24 ≠ 0 := ofNat_ne_zero (by omega)
  have hden : ofNat K 24 * (r * r) ≠ 0 := mul_ne_zero h24 (mul_ne_zero hr hr)
  have h3 : ofNat K 3 = (1 + 1 + 1 : K) := by
    show ofNat K (2 + 1) = 1 + 1 + 1
    rw [ofNat_add, ofNat_one]; show ofNat K (1 + 1) + 1 = 1 + 1 + 1
    rw [ofNat_add, ofNat_one]
  have h24eq : ofNat K 24 = ofNat K 3 * (ofNat K 8) := by rw [← ofNat_mul]
  have h78eq : ofNat K 78 = ofNat K 24 * ofNat K 3 + ofNat K 6 := by
    rw [← ofNat_mul, ← ofNat_add]
  have h15eq : ofNat K 15 + ofNat K 9 = ofNat K 24 := by rw [← ofNat_add]
  have h6eq : ofNat K 6 = ofNat K 3 + ofNat K 3 := by rw [← ofNat_add]
  have h9eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
  dsimp only
  constructor
  · intro h
    have hmul := congrArg (fun x => x * (ofNat K 24 * (r * r))) h
    rw [right_distrib, div_mul_cancel hden, one_mul'] at hmul
    have hfact : (r * r) * (r * r * r * r + ofNat K 78 * (r * r) - ofNat K 15) = 0 := by
      clear h h24 hden h3 h24eq
      grind
    cases mul_eq_zero_iff.mp hfact with
    | inl hrr => exact absurd hrr (mul_ne_zero hr hr)
    | inr hq => exact hq
  · intro hq
    have hnum : ofNat K 3 * (r * r) * (ofNat K 24 * (r * r)) +
        (ofNat K 3 * r + r * r * r) * (ofNat K 3 * r + r * r * r) =
        ofNat K 24 * (r * r) := by
      have : (r * r) * (r * r * r * r + ofNat K 78 * (r * r) - ofNat K 15) = 0 := by
        rw [hq, mul_zero]
      grind
    have hlhs : ofNat K 3 * (r * r) +
        (ofNat K 3 * r + r * r * r) * (ofNat K 3 * r + r * r * r) / (ofNat K 24 * (r * r)) =
        (ofNat K 3 * (r * r) * (ofNat K 24 * (r * r)) +
          (ofNat K 3 * r + r * r * r) * (ofNat K 3 * r + r * r * r)) / (ofNat K 24 * (r * r)) := by
      rw [add_div, mul_div_cancel hden]
    rw [hlhs, hnum, div_self hden]

/-- Exact triangle witness optimality and eigenvalue identity at `r⁴ + 78 r² - 15 = 0`:
with `u = (3 + r²) / (12 r)` and `v = 1 - 2 u²`:
1. `u · (3 r + r³) + v · (3 r²) = 1`;
2. `v² + 8 u² = (2 - v)²` (so top triangle eigenvalue `(v + (2 - v))/2 = 1`). -/
theorem three_copy_triangle_witness_exact {K : Type} [OrderedField K] {r : K}
    (hr : r ≠ 0)
    (hquart : r * r * r * r + ofNat K 78 * (r * r) - ofNat K 15 = 0) :
    let u := (ofNat K 3 + r * r) / (ofNat K 12 * r)
    let v := 1 - ofNat K 2 * (u * u)
    (u * (ofNat K 3 * r + r * r * r) + v * (ofNat K 3 * (r * r)) = 1) ∧
    (v * v + ofNat K 8 * (u * u) = (ofNat K 2 - v) * (ofNat K 2 - v)) := by
  have h12 : ofNat K 12 ≠ 0 := ofNat_ne_zero (by omega)
  have hden : ofNat K 12 * r ≠ 0 := mul_ne_zero h12 hr
  have h2eq : ofNat K 2 = (1 + 1 : K) := by
    show ofNat K (1 + 1) = 1 + 1; rw [ofNat_add, ofNat_one]
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 2 * ofNat K 2 := by
    rw [← ofNat_mul, ← ofNat_mul]
  have h144 : ofNat K 12 * ofNat K 12 = ofNat K 144 := by rw [← ofNat_mul]
  have h12_2 : ofNat K 12 = ofNat K 2 * ofNat K 6 := by rw [← ofNat_mul]
  have h36 : ofNat K 3 * ofNat K 12 = ofNat K 36 := by rw [← ofNat_mul]
  have h6_3 : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
  have h144_2 : ofNat K 144 = ofNat K 6 * ofNat K 24 := by rw [← ofNat_mul]
  have h24_3 : ofNat K 72 = ofNat K 3 * ofNat K 24 := by rw [← ofNat_mul]
  have h78_eq : ofNat K 78 = ofNat K 72 + ofNat K 6 := by rw [← ofNat_add]
  have h15_eq : ofNat K 24 = ofNat K 15 + ofNat K 9 := by rw [← ofNat_add]
  have h9_eq : ofNat K 9 = ofNat K 3 * ofNat K 3 := by rw [← ofNat_mul]
  dsimp only
  constructor
  · have hmul : (ofNat K 3 + r * r) / (ofNat K 12 * r) * (ofNat K 3 * r + r * r * r) =
        ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 12 := by
      rw [div_mul_eq_mul_div]
      have hnum : (ofNat K 3 + r * r) * (ofNat K 3 * r + r * r * r) =
          ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) * r := by grind
      rw [hnum, mul_comm (ofNat K 12) r, ← div_div _ _ _ hr h12, mul_div_cancel hr]
    have hu2 : ((ofNat K 3 + r * r) / (ofNat K 12 * r)) *
        ((ofNat K 3 + r * r) / (ofNat K 12 * r)) * (ofNat K 3 * (r * r)) =
        ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 48 := by
      rw [div_mul_div _ _ _ _ hden hden, div_mul_eq_mul_div]
      have h48 : ofNat K 48 ≠ 0 := ofNat_ne_zero (by omega)
      have h48_3 : ofNat K 48 * ofNat K 3 = ofNat K 144 := by rw [← ofNat_mul]
      rw [div_eq_div_iff (mul_ne_zero hden hden) h48]
      grind
    rw [hmul, sub_mul, one_mul']
    have h2u2 : ofNat K 2 * ((ofNat K 3 + r * r) / (ofNat K 12 * r) *
        ((ofNat K 3 + r * r) / (ofNat K 12 * r))) * (ofNat K 3 * (r * r)) =
        ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 24 := by
      have h24 : ofNat K 24 ≠ 0 := ofNat_ne_zero (by omega)
      have h48 : ofNat K 48 ≠ 0 := ofNat_ne_zero (by omega)
      have h2_24 : ofNat K 2 * ofNat K 24 = ofNat K 48 := by rw [← ofNat_mul]
      have hassoc : ofNat K 2 * ((ofNat K 3 + r * r) / (ofNat K 12 * r) *
          ((ofNat K 3 + r * r) / (ofNat K 12 * r))) * (ofNat K 3 * (r * r)) =
          ofNat K 2 * (((ofNat K 3 + r * r) / (ofNat K 12 * r) *
          ((ofNat K 3 + r * r) / (ofNat K 12 * r))) * (ofNat K 3 * (r * r))) := by grind
      rw [hassoc, hu2, mul_div_assoc, div_eq_div_iff h48 h24]
      grind
    rw [h2u2]
    have h24 : ofNat K 24 ≠ 0 := ofNat_ne_zero (by omega)
    have h12_24 : ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 12 -
        ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 24 =
        ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 24 := by
      have h12_eq : ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 12 =
          (ofNat K 2 * ((ofNat K 3 + r * r) * (ofNat K 3 + r * r))) / ofNat K 24 := by
        have h2_12 : ofNat K 2 * ofNat K 12 = ofNat K 24 := by rw [← ofNat_mul]
        rw [div_eq_div_iff h12 h24]; grind
      rw [h12_eq, ← sub_div]
      congr 1; grind
    have hcomb : ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 12 +
        (ofNat K 3 * (r * r) - ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 24) =
        ofNat K 3 * (r * r) + ((ofNat K 3 + r * r) * (ofNat K 3 + r * r)) / ofNat K 24 := by
      have hrearr : ∀ x y z : K, x + (y - z) = y + (x - z) := by intro x y z; grind
      rw [hrearr, h12_24]
    rw [hcomb]
    have hq_form : ofNat K 3 * (r * r) * ofNat K 24 +
        (ofNat K 3 + r * r) * (ofNat K 3 + r * r) = ofNat K 24 := by
      clear hmul hu2 h2u2 h12_24 hcomb h144 h12_2 h36 h144_2 h8eq h2eq h12 h24 hden
      have h72_6 : ofNat K 3 * ofNat K 24 + ofNat K 6 = ofNat K 78 := by
        rw [← ofNat_mul, ← ofNat_add]
      have h9_15 : ofNat K 9 + ofNat K 15 = ofNat K 24 := by
        rw [← ofNat_add]
      have h6_3 : ofNat K 3 + ofNat K 3 = ofNat K 6 := by
        rw [← ofNat_add]
      have h9_3 : ofNat K 3 * ofNat K 3 = ofNat K 9 := by
        rw [← ofNat_mul]
      grind
    have hdiv_all : ofNat K 3 * (r * r) +
        (ofNat K 3 + r * r) * (ofNat K 3 + r * r) / ofNat K 24 =
        (ofNat K 3 * (r * r) * ofNat K 24 + (ofNat K 3 + r * r) * (ofNat K 3 + r * r)) /
        ofNat K 24 := by
      rw [add_div, mul_div_cancel h24]
    rw [hdiv_all, hq_form, div_self h24]
  · grind

/-- Exact SOS Rayleigh-quotient upper bound for the 3-vertex triangle operator (§8):
when `v = 1 - 2 u²`, for ALL `a, b, c ∈ K`,
`v (b² + c²) + 2 u a (b + c) ≤ a² + b² + c²`.
The slack is identically `(a - u(b + c))² + u² (b - c)² ≥ 0`. -/
theorem triangle_rayleigh_upper_bound {K : Type} [OrderedField K] (u a b c : K) :
    let v := 1 - (1 + 1) * (u * u)
    v * (b * b + c * c) + (1 + 1) * u * a * (b + c) ≤ a * a + b * b + c * c := by
  dsimp only
  have hdiff : (a * a + b * b + c * c) -
      ((1 - (1 + 1) * (u * u)) * (b * b + c * c) + (1 + 1) * u * a * (b + c)) =
      (a - u * (b + c)) * (a - u * (b + c)) + (u * (b - c)) * (u * (b - c)) := by
    grind
  have hnn : (0 : K) ≤ (a - u * (b + c)) * (a - u * (b + c)) + (u * (b - c)) * (u * (b - c)) := by
    have := add_le_add (sq_nonneg (a - u * (b + c))) (sq_nonneg (u * (b - c)))
    rw [add_zero] at this; exact this
  exact sub_nonneg.mp (by rw [hdiff]; exact hnn)

/-! ## Krawtchouk Transform Identity for the Non-Stabilizer Seed (§8) -/

/-- Exact Krawtchouk transform `K · p = [1, a, b, c]` for the three-qubit entangled
seed parameterized by `t ∈ K`. -/
theorem krawtchouk_seed_transform {K : Type} [OrderedField K] (t : K) :
    let p0 : K := ofNat K 3 / ofNat K 8
    let p1 : K := ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24
    let p3 : K := ((1 - ofNat K 2 * t) * (1 - ofNat K 2 * t)) / ofNat K 24
    let p2 : K := ofNat K 5 / ofNat K 8 - p1 - p3
    let a : K := (ofNat K 2 + ofNat K 2 * t) / ofNat K 3
    let b : K := 1 / ofNat K 2 + ((1 - ofNat K 2 * t) * (1 - ofNat K 2 * t)) / ofNat K 6
    let c : K := (ofNat K 2 * (1 - t * t)) / ofNat K 3
    (p0 + p1 + p2 + p3 = 1) ∧
    (ofNat K 3 * p0 + p1 - p2 - ofNat K 3 * p3 = a) ∧
    (ofNat K 3 * p0 - p1 - p2 + ofNat K 3 * p3 = b) ∧
    (p0 - p1 + p2 - p3 = c) := by
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h3 : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h6 : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h24 : ofNat K 24 ≠ 0 := ofNat_ne_zero (by omega)
  have h3_5 : ofNat K 3 + ofNat K 5 = ofNat K 8 := by rw [← ofNat_add]
  have h3_8 : ofNat K 3 * ofNat K 8 = ofNat K 24 := by rw [← ofNat_mul]
  have h4_6 : ofNat K 4 * ofNat K 6 = ofNat K 24 := by rw [← ofNat_mul]
  have h12_2 : ofNat K 12 * ofNat K 2 = ofNat K 24 := by rw [← ofNat_mul]
  have h2eq : ofNat K 2 = (1 + 1 : K) := by
    show ofNat K (1 + 1) = 1 + 1; rw [ofNat_add, ofNat_one]
  have h3eq : ofNat K 3 = (1 + 1 + 1 : K) := by
    show ofNat K (2 + 1) = 1 + 1 + 1; rw [ofNat_add, ofNat_one, h2eq]
  have h4eq : ofNat K 4 = ofNat K 2 * ofNat K 2 := by rw [← ofNat_mul]
  have h5eq : ofNat K 5 = ofNat K 2 + ofNat K 3 := by rw [← ofNat_add]
  have h6eq : ofNat K 6 = ofNat K 2 * ofNat K 3 := by rw [← ofNat_mul]
  have h8eq : ofNat K 8 = ofNat K 2 * ofNat K 4 := by rw [← ofNat_mul]
  have h12eq : ofNat K 12 = ofNat K 3 * ofNat K 4 := by rw [← ofNat_mul]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ofNat K 3 / ofNat K 8 + ofNat K 5 / ofNat K 8 = 1 := by
      rw [← add_div, h3_5, div_self h8]
    grind
  · have hmul24 : (ofNat K 3 * (ofNat K 3 / ofNat K 8) +
        ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 -
        (ofNat K 5 / ofNat K 8 -
          ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 -
          (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24) -
        ofNat K 3 * ((1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24)) * ofNat K 24 =
        ((ofNat K 2 + ofNat K 2 * t) / ofNat K 3) * ofNat K 24 := by
      have ha8 : (ofNat K 3 / ofNat K 8) * ofNat K 24 = ofNat K 3 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hb8 : (ofNat K 5 / ofNat K 8) * ofNat K 24 = ofNat K 5 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hc3 : ((ofNat K 2 + ofNat K 2 * t) / ofNat K 3) * ofNat K 24 =
          (ofNat K 2 + ofNat K 2 * t) * ofNat K 8 := by
        rw [← h3_8, div_mul_eq_mul_div, mul_comm (ofNat K 3) (ofNat K 8),
            ← mul_assoc, mul_comm ((ofNat K 2 + ofNat K 2 * t) * ofNat K 8),
            mul_comm (ofNat K 3), mul_div_cancel h3]
      rw [hc3]
      simp only [sub_mul, right_distrib, mul_assoc, div_mul_cancel h24]
      rw [ha8, hb8]
      grind
    have hdiv := congrArg (fun x => x / ofNat K 24) hmul24
    rw [mul_div_cancel h24, mul_div_cancel h24] at hdiv
    exact hdiv
  · have hmul24 : (ofNat K 3 * (ofNat K 3 / ofNat K 8) -
        ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 -
        (ofNat K 5 / ofNat K 8 -
          ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 -
          (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24) +
        ofNat K 3 * ((1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24)) * ofNat K 24 =
        (1 / ofNat K 2 + (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 6) * ofNat K 24 := by
      have ha8 : (ofNat K 3 / ofNat K 8) * ofNat K 24 = ofNat K 3 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hb8 : (ofNat K 5 / ofNat K 8) * ofNat K 24 = ofNat K 5 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hc2 : (1 / ofNat K 2) * ofNat K 24 = ofNat K 12 := by
        rw [← h12_2, div_mul_eq_mul_div, one_mul', mul_div_cancel h2]
      have hc6 : ((1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 6) * ofNat K 24 =
          (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) * ofNat K 4 := by
        rw [← h4_6, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h6]
      have hrhs : (1 / ofNat K 2 + (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 6) * ofNat K 24 =
          ofNat K 12 + (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) * ofNat K 4 := by
        rw [right_distrib, hc2, hc6]
      rw [hrhs]
      simp only [sub_mul, right_distrib, mul_assoc, div_mul_cancel h24]
      rw [ha8, hb8]
      grind
    have hdiv := congrArg (fun x => x / ofNat K 24) hmul24
    rw [mul_div_cancel h24, mul_div_cancel h24] at hdiv
    exact hdiv
  · have hmul24 : (ofNat K 3 / ofNat K 8 -
        ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 +
        (ofNat K 5 / ofNat K 8 -
          ((1 + ofNat K 2 * t) * (1 + ofNat K 2 * t) + ofNat K 2) / ofNat K 24 -
          (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24) -
        (1 - ofNat K 2 * t) * (1 - ofNat K 2 * t) / ofNat K 24) * ofNat K 24 =
        (ofNat K 2 * (1 - t * t) / ofNat K 3) * ofNat K 24 := by
      have ha8 : (ofNat K 3 / ofNat K 8) * ofNat K 24 = ofNat K 3 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hb8 : (ofNat K 5 / ofNat K 8) * ofNat K 24 = ofNat K 5 * ofNat K 3 := by
        rw [← h3_8, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel h8]
      have hc3 : (ofNat K 2 * (1 - t * t) / ofNat K 3) * ofNat K 24 =
          ofNat K 2 * (1 - t * t) * ofNat K 8 := by
        rw [← h3_8, div_mul_eq_mul_div, mul_comm (ofNat K 3) (ofNat K 8),
            ← mul_assoc, mul_div_cancel h3]
      rw [hc3]
      simp only [sub_mul, right_distrib, mul_assoc, div_mul_cancel h24]
      rw [ha8, hb8]
      grind
    have hdiv := congrArg (fun x => x / ofNat K 24) hmul24
    rw [mul_div_cancel h24, mul_div_cancel h24] at hdiv
    exact hdiv

/-! ## Exact Rational Lower & Upper Certificates (Theorem 8, §8, Zero `native_decide`) -/

/-- Exact integer verification of the quantum lower endpoint at
`F = 7202937/10000000`, `r = 2202937/5000000`, `s = 5531/20000`, `t = 3661/5000`:
1. `0 < D_e < 1` (`D_e = 1550486796601 / 2583750000000`);
2. `0 < 2 D_3 < D_o`;
3. `D_o² < 8 D_e (1 - D_e)`;
4. `8 F³ > 2`;
5. **Strict coherence-vs-quantum separation**: `r⁴ + 78 r² - 15 > 0`
   (proving `F_*^coh < 7202937/10000000 ≤ F_*^SN`). -/
theorem three_copy_lower_endpoint_cert :
    let F_num : Int := 7202937
    let F_den : Int := 10000000
    let r_num : Int := 2202937
    let r_den : Int := 5000000
    let e_num : Int := 1550486796601
    let e_den : Int := 2583750000000
    let o_num : Int := 125300410705229870953
    let o_den : Int := 90431250000000000000
    let d_num : Int := 42735076623651
    let d_den : Int := 30143750000000000000
    -- Consistency of r = 2F - 1
    (r_num * F_den = (2 * F_num - F_den) * r_den) ∧
    -- 0 < D_e < 1
    (0 < e_num ∧ e_num < e_den) ∧
    -- 0 < 2 D_3 < D_o
    (0 < d_num ∧ 2 * d_num * o_den < o_num * d_den) ∧
    -- D_o² < 8 D_e (1 - D_e)
    (o_num * o_num * e_den * e_den < 8 * e_num * (e_den - e_num) * o_den * o_den) ∧
    -- 8 F³ > 2
    (2 * F_den * F_den * F_den < 8 * F_num * F_num * F_num) ∧
    -- Strict separation from coherence: r⁴ + 78 r² - 15 > 0
    (15 * r_den * r_den * r_den * r_den <
      r_num * r_num * r_num * r_num + 78 * r_num * r_num * r_den * r_den) := by
  omega

/-- Exact consistency of the reduced rational values `(D_e, D_o, D_3)` with the
defining formulas at `r = 2202937/5000000`, `s = 5531/20000`, `t = 3661/5000`. -/
theorem three_copy_lower_endpoint_identities :
    let r_n : Int := 2202937; let r_d : Int := 5000000
    let s_n : Int := 5531;    let s_d : Int := 20000
    let t_n : Int := 3661;    let t_d : Int := 5000
    let a_n : Int := 2887;    let a_d : Int := 2500
    let b_n : Int := 6699307; let b_d : Int := 12500000
    let c_n : Int := 3865693; let c_d : Int := 12500000
    let e_n : Int := 1550486796601;          let e_d : Int := 2583750000000
    let o_n : Int := 125300410705229870953;  let o_d : Int := 90431250000000000000
    let d_n : Int := 42735076623651;         let d_d : Int := 30143750000000000000
    -- a = (2 + 2t)/3, b = 1/2 + (1 - 2t)²/6, c = 2(1 - t²)/3
    (3 * a_n * t_d = (2 * t_d + 2 * t_n) * a_d) ∧
    (6 * b_n * t_d * t_d = (3 * t_d * t_d + (t_d - 2 * t_n) * (t_d - 2 * t_n)) * b_d) ∧
    (3 * c_n * t_d * t_d = 2 * (t_d * t_d - t_n * t_n) * c_d) ∧
    -- (1 - s) D_e = 3 r² - s b
    ((s_d - s_n) * e_n * r_d * r_d * b_d =
      (3 * r_n * r_n * s_d * b_d - s_n * b_n * r_d * r_d) * e_d) ∧
    -- (1 - s) D_3 = r³ - s c
    ((s_d - s_n) * d_n * r_d * r_d * r_d * c_d =
      (r_n * r_n * r_n * s_d * c_d - s_n * c_n * r_d * r_d * r_d) * d_d) ∧
    -- (1 - s) D_o = 3 r + r³ - s (a + c)
    ((s_d - s_n) * o_n * r_d * r_d * r_d * a_d * c_d =
      ((3 * r_n * r_d * r_d + r_n * r_n * r_n) * s_d * a_d * c_d -
        s_n * (a_n * c_d + c_n * a_d) * r_d * r_d * r_d) * o_d) := by
  omega

/-- Pauli-layer inequality of Theorem 8 (§8), Branch 1:
if `a1 ≤ 9` and `0 ≤ a3`, then `a1 - 2 a3 ≤ 9`. -/
theorem pauli_layer_inequality_case1 {K : Type} [OrderedField K] {a1 a3 : K}
    (ha1 : a1 ≤ ofNat K 9) (ha3 : (0 : K) ≤ a3) :
    a1 - ofNat K 2 * a3 ≤ ofNat K 9 := by
  have h2 : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  have h2a3 : (0 : K) ≤ ofNat K 2 * a3 := mul_nonneg h2 ha3
  have hsub : a1 - ofNat K 2 * a3 ≤ a1 := by
    have := add_le_add_left a1 (neg_nonpos_aux h2a3)
    rw [add_zero, ← sub_eq_add_neg] at this
    exact this
  exact le_trans hsub ha1
  where
    neg_nonpos_aux {x : K} (hx : (0 : K) ≤ x) : -x ≤ 0 := by
      have := neg_le_neg hx
      rw [neg_zero] at this
      exact this

/-- Pauli-layer inequality of Theorem 8 (§8), Branch 2:
if `a1 ≤ 9 + 2 (m1 - 2)²` and `(m1 - 2)² ≤ a3`, then `a1 - 2 a3 ≤ 9`. -/
theorem pauli_layer_inequality_case2 {K : Type} [OrderedField K] {a1 a3 m1 : K}
    (ha1 : a1 ≤ ofNat K 9 + ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2)))
    (ha3 : (m1 - ofNat K 2) * (m1 - ofNat K 2) ≤ a3) :
    a1 - ofNat K 2 * a3 ≤ ofNat K 9 := by
  have h2 : (0 : K) ≤ ofNat K 2 := ofNat_nonneg 2
  have hmul : ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2)) ≤ ofNat K 2 * a3 :=
    mul_le_mul_of_nonneg_left ha3 h2
  have hstep : a1 - ofNat K 2 * a3 ≤
      (ofNat K 9 + ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2))) - ofNat K 2 * a3 := by
    have := add_le_add_right (- (ofNat K 2 * a3)) ha1
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hstep2 : (ofNat K 9 + ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2))) - ofNat K 2 * a3 ≤
      ofNat K 9 := by
    have hdiff : ofNat K 9 -
        ((ofNat K 9 + ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2))) - ofNat K 2 * a3) =
        ofNat K 2 * a3 - ofNat K 2 * ((m1 - ofNat K 2) * (m1 - ofNat K 2)) := by grind
    exact sub_nonneg.mp (by rw [hdiff]; exact sub_nonneg.mpr hmul)
  exact le_trans hstep hstep2

/-- Exact integer verification of the quantum upper endpoint at `F = 721118/1000000 = 360559/500000`:
1. `0 < 3 - 8 F³` (strictly below the naive `3^{1/3}/2` prediction);
2. `w = 3 F² (1 - F) - 2 (1 - F)³ - 3/8 > 0`;
3. `w² > 3 (3 - 8 F³)`. -/
theorem three_copy_upper_endpoint_cert :
    let F_n : Int := 360559
    let F_d : Int := 500000
    let gap_n : Int := 1323145843121
    let gap_d : Int := 15625000000000000
    let w_n : Int := 2085634424343121
    let w_d : Int := 125000000000000000
    -- Consistency of gap = 3 - 8 F³
    (gap_n * F_d * F_d * F_d = (3 * F_d * F_d * F_d - 8 * F_n * F_n * F_n) * gap_d) ∧
    -- Consistency of w = 3 F² (1 - F) - 2 (1 - F)³ - 3/8
    (8 * w_n * F_d * F_d * F_d =
      (8 * (3 * F_n * F_n * (F_d - F_n) - 2 * (F_d - F_n) * (F_d - F_n) * (F_d - F_n)) -
        3 * F_d * F_d * F_d) * w_d) ∧
    -- 0 < 3 - 8 F³ (refutes naive 3^{1/3}/2 bound)
    (0 < gap_n) ∧
    -- w > 0
    (0 < w_n) ∧
    -- w² > 3 (3 - 8 F³)
    (3 * gap_n * w_d * w_d < w_n * w_n * gap_d) := by
  omega

end IsotropicZeroErrorSchmidt
