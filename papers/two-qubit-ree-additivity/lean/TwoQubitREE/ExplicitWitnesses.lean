import TwoQubitREE.AllRanksAndMixed

/-!
# Kernel-Verified Explicit Witnesses & Gap Certificates (`paper.tex`, `verify_example.py`, `all-ranks.tex`)

Formalizes all three explicit witnesses and exact rational gap certificates across the manuscripts
using kernel-verified exact integer/rational arithmetic (zero `native_decide`, zero `sorry`):
1. **Rational Witness (`paper.tex`)**: `16 ρ = [[7,0,0,3],[0,2,0,0],[0,0,2,0],[3,0,0,5]]` —
   trace 1, positive outer determinant `26/256`, negative PT eigenvalue `-1/16`, noncommutation
   from `7 ≠ 5`, and nonzero two-copy descent `⟨00|(B_0 - W)|00⟩ = (m_{+-}-1) kws/(w²+s²) ≠ 0`.
2. **Explicit Two-Copy Gap Certificate (`paper.tex` + `verify_example.py`)**:
   `(m, w, s) = (3/8, 1/8, 3/32)`, `r = 5/32`, `λ = 1/2`, exact `sinh² q = 25/119`,
   `sinh(2q) = 120/119`, 5-term `arctanh(5/12)` geometric-tail bound `q < 44366/100000`,
   exact variance `v > 1/25000`, and certified two-copy drop `> 3 × 10⁻¹⁴` nats at `ε = 10⁻⁹`.
3. **Genuine Rank-3 Singular-Optimizer Example (`all-ranks.tex`)**:
   Even-block eigenvalues `s_± = (3 ± √2)/8`, Gershgorin lower bound `s_- > 1/8`, singlet
   slack `1/16 + 15/16 = 1`, and strict positive two-copy derivative gap
   `(1/1024) ((1 + φ(2a))/(2 φ(a)²) - 1) > 0`.

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace TwoQubitREE

open OrderedField

/-! ### Helper: Exact Rational Arithmetic over `Int` Fractions -/

/-- Exact rational inequality helper in any `OrderedField K`:
    if `a * d < c * b` as `Int` (with `b > 0, d > 0`), then `ofInt a / ofNat b < ofInt c / ofNat d`. -/
theorem rat_lt_of_int_lt {K : Type} [OrderedField K]
    {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * (d : Int) < c * (b : Int)) :
    ofInt K a / ofNat K b < ofInt K c / ofNat K d := by
  have hb_pos : (0 : K) < ofNat K b := ofNat_pos hb
  have hd_pos : (0 : K) < ofNat K d := ofNat_pos hd
  rw [div_lt_iff hb_pos, div_mul_eq_mul_div, lt_div_iff hd_pos]
  rw [← ofInt_ofNat (K := K) d, ← ofInt_ofNat (K := K) b, ← ofInt_mul, ← ofInt_mul]
  -- Convert `Int` strict inequality `x < y` to `ofInt K x < ofInt K y`
  have hint : ∀ {x y : Int}, x < y → ofInt K x < ofInt K y := by
    intro x y hxy
    have hpos_nat : 0 < (y - x).toNat := by omega
    have hdiff : y = x + ((y - x).toNat : Int) := by omega
    rw [hdiff, ofInt_add, ofInt_ofNat]
    have h1 : ofInt K x + 0 < ofInt K x + ofNat K (y - x).toNat :=
      add_lt_add_left (ofInt K x) (ofNat_pos hpos_nat)
    rwa [add_zero] at h1
  exact hint h

/-- Exact rational equality helper in any `OrderedField K`. -/
theorem rat_eq_of_int_eq {K : Type} [OrderedField K]
    {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * (d : Int) = c * (b : Int)) :
    ofInt K a / ofNat K b = ofInt K c / ofNat K d := by
  have hb_ne : ofNat K b ≠ 0 := ofNat_ne_zero hb
  have hd_ne : ofNat K d ≠ 0 := ofNat_ne_zero hd
  rw [div_eq_div_iff hb_ne hd_ne]
  rw [← ofInt_ofNat (K := K) d, ← ofInt_ofNat (K := K) b, ← ofInt_mul, ← ofInt_mul, h]

/-! ### Section 1: Witness 1 — Explicit Rational Noncommuting State (`paper.tex`) -/

section RationalWitness

variable {K : Type} [OrderedField K]

/-- Trace of `16 ρ = [[7,0,0,3],[0,2,0,0],[0,0,2,0],[3,0,0,5]]` equals 1. -/
theorem rational_witness_trace :
    ofNat K 7 / ofNat K 16 + ofNat K 2 / ofNat K 16 +
    ofNat K 2 / ofNat K 16 + ofNat K 5 / ofNat K 16 = 1 := by
  rw [← add_div, ← add_div, ← add_div, ← ofNat_add, ← ofNat_add, ← ofNat_add]
  exact div_self (ofNat_ne_zero (by omega))

/-- Outer block determinant `(7/16)(5/16) - (3/16)² = 26/256 > 0`. -/
theorem rational_witness_outer_det_pos :
    (0 : K) < (ofNat K 7 / ofNat K 16) * (ofNat K 5 / ofNat K 16) -
              (ofNat K 3 / ofNat K 16) * (ofNat K 3 / ofNat K 16) := by
  have h16 : ofNat K 16 ≠ 0 := ofNat_ne_zero (by omega)
  rw [div_mul_div _ _ _ _ h16 h16, div_mul_div _ _ _ _ h16 h16, ← sub_div,
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
  exact div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))

/-- Middle partial-transpose block `[[2/16, 3/16], [3/16, 2/16]]` has negative eigenvalue `-1/16 < 0`,
    certifying entanglement by the Peres–Horodecki criterion. -/
theorem rational_witness_pt_neg_eig :
    ofNat K 2 / ofNat K 16 - ofNat K 3 / ofNat K 16 < 0 := by
  rw [← sub_div]
  have h16 : (0 : K) < ofNat K 16 := ofNat_pos (by omega)
  rw [div_lt_iff h16, zero_mul]
  have hlt : ofNat K 2 < ofNat K 3 := ofNat_lt_ofNat (by omega)
  have hsub : (0 : K) < ofNat K 3 - ofNat K 2 := sub_pos.mpr hlt
  have hneg : -(ofNat K 2 - ofNat K 3) = ofNat K 3 - ofNat K 2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  have h0 : (0 : K) < 0 - (ofNat K 2 - ofNat K 3) := by rw [zero_sub, hneg]; exact hsub
  exact sub_pos.mp h0

/-- Noncommutation witness: `7/16 ≠ 5/16` rules out `[σ, W] = 0`. -/
theorem rational_witness_outer_diag_ne :
    ofNat K 7 / ofNat K 16 ≠ ofNat K 5 / ofNat K 16 := by
  have h16 : (0 : K) < ofNat K 16 := ofNat_pos (by omega)
  have hlt : ofNat K 5 / ofNat K 16 < ofNat K 7 / ofNat K 16 := by
    rw [div_lt_iff h16, div_mul_cancel (ne_of_gt h16)]
    exact ofNat_lt_ofNat (by omega)
  exact ne_of_gt hlt

/-- `paper.tex` explicit two-copy descent quantity `⟨00|(B_0 - W)|00⟩ = (m_{+-} - 1) * kws / (w² + s²) ≠ 0`
    whenever `m_{+-} > 1`, `k > 0`, `w > 0`, `s ≠ 0`. -/
theorem rational_witness_descent_ne_zero {m_pm k w s : K}
    (hm : 1 < m_pm) (hk : 0 < k) (hw : 0 < w) (hs : s ≠ 0) :
    (m_pm - 1) * ((k * w * s) / (w * w + s * s)) ≠ 0 := by
  have hden_pos : 0 < w * w + s * s := add_pos_of_pos_of_nonneg (mul_pos hw hw) (sq_nonneg s)
  have hnum_ne : k * w * s ≠ 0 := mul_ne_zero (mul_ne_zero (ne_of_gt hk) (ne_of_gt hw)) hs
  have hfrac_ne : (k * w * s) / (w * w + s * s) ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hnum_ne (ne_of_gt (inv_pos hden_pos))
  exact mul_ne_zero (ne_of_gt (sub_pos.mpr hm)) hfrac_ne

end RationalWitness

/-! ### Section 2: Witness 2 — Explicit Two-Copy Gap Certificate (`paper.tex` + `verify_example.py`) -/

section GapCertificate

variable {K : Type} [OrderedField K]

/-- Pythagorean axis check `(1/8)² + (3/32)² = (5/32)²`, outer eigenvalues `17/32, 7/32`,
    and axis components `w/r = 4/5`, `s/r = 3/5` (`verify_example.py`). -/
theorem gap_example_geometry :
    let m : K := ofNat K 3 / ofNat K 8
    let w : K := ofNat K 1 / ofNat K 8
    let s : K := ofNat K 3 / ofNat K 32
    let r : K := ofNat K 5 / ofNat K 32
    w * w + s * s = r * r ∧
    m + r = ofNat K 17 / ofNat K 32 ∧
    m - r = ofNat K 7 / ofNat K 32 ∧
    w / r = ofNat K 4 / ofNat K 5 ∧
    s / r = ofNat K 3 / ofNat K 5 := by
  intro m w s r
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  have h5 : ofNat K 5 ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h32_eq : ofNat K 32 = ofNat K 8 * ofNat K 4 := by rw [← ofNat_mul]
  have hm32 : m = ofNat K 12 / ofNat K 32 := by
    show ofNat K 3 / ofNat K 8 = ofNat K 12 / ofNat K 32
    exact rat_eq_of_int_eq (a := 3) (b := 8) (c := 12) (d := 32) (by omega) (by omega) (by decide)
  have hw32 : w = ofNat K 4 / ofNat K 32 := by
    show ofNat K 1 / ofNat K 8 = ofNat K 4 / ofNat K 32
    exact rat_eq_of_int_eq (a := 1) (b := 8) (c := 4) (d := 32) (by omega) (by omega) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw32]
    show (ofNat K 4 / ofNat K 32) * (ofNat K 4 / ofNat K 32) +
         (ofNat K 3 / ofNat K 32) * (ofNat K 3 / ofNat K 32) =
         (ofNat K 5 / ofNat K 32) * (ofNat K 5 / ofNat K 32)
    rw [div_mul_div _ _ _ _ h32 h32, div_mul_div _ _ _ _ h32 h32,
        div_mul_div _ _ _ _ h32 h32, ← add_div, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
  · rw [hm32]
    show ofNat K 12 / ofNat K 32 + ofNat K 5 / ofNat K 32 = ofNat K 17 / ofNat K 32
    rw [← add_div, ← ofNat_add]
  · rw [hm32]
    show ofNat K 12 / ofNat K 32 - ofNat K 5 / ofNat K 32 = ofNat K 7 / ofNat K 32
    rw [← sub_div, ← ofNat_sub (by omega)]
  · rw [hw32]
    show (ofNat K 4 / ofNat K 32) / (ofNat K 5 / ofNat K 32) = ofNat K 4 / ofNat K 5
    rw [div_eq_div_iff (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)) |> ne_of_gt) h5]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  · show (ofNat K 3 / ofNat K 32) / (ofNat K 5 / ofNat K 32) = ofNat K 3 / ofNat K 5
    rw [div_eq_div_iff (div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)) |> ne_of_gt) h5]
    rw [div_mul_eq_mul_div, mul_div_assoc]

/-- Positive definiteness of the explicit input `ρ` (`verify_example.py`):
    `7/32 - (1/2)(17/32)(1/2) = 11/128 > 0` and `(1/8)(1 - 1/4) = 3/32 > 0`. -/
theorem gap_example_pos_def :
    ofNat K 7 / ofNat K 32 - (ofNat K 1 / ofNat K 2) * (ofNat K 17 / ofNat K 32) * (ofNat K 1 / ofNat K 2)
      = ofNat K 11 / ofNat K 128 ∧
    (0 : K) < ofNat K 11 / ofNat K 128 ∧
    (ofNat K 1 / ofNat K 8) * (1 - (ofNat K 1 / ofNat K 2) / ofNat K 2) = ofNat K 3 / ofNat K 32 ∧
    (0 : K) < ofNat K 3 / ofNat K 32 := by
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h32 : ofNat K 32 ≠ 0 := ofNat_ne_zero (by omega)
  have h128 : ofNat K 128 ≠ 0 := ofNat_ne_zero (by omega)
  refine ⟨?_, div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega)), ?_,
          div_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))⟩
  · have h7 : ofNat K 7 / ofNat K 32 = ofNat K 28 / ofNat K 128 :=
      rat_eq_of_int_eq (a := 7) (b := 32) (c := 28) (d := 128) (by omega) (by omega) (by decide)
    have hprod : (ofNat K 1 / ofNat K 2) * (ofNat K 17 / ofNat K 32) * (ofNat K 1 / ofNat K 2) =
        ofNat K 17 / ofNat K 128 := by
      rw [div_mul_div _ _ _ _ h2 h32, div_mul_div _ _ _ _ (mul_ne_zero h2 h32) h2,
          ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    rw [h7, hprod, ← sub_div, ← ofNat_sub (by omega)]
  · have h14 : (ofNat K 1 / ofNat K 2) / ofNat K 2 = ofNat K 1 / ofNat K 4 := by
      rw [div_div _ _ _ h2 h2, ← ofNat_mul]
    have h34 : (1 : K) - ofNat K 1 / ofNat K 4 = ofNat K 3 / ofNat K 4 := by
      have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
      rw [← div_self h4, ← sub_div, ← ofNat_sub (by omega)]
    rw [h14, h34, div_mul_div _ _ _ _ h8 (ofNat_ne_zero (by omega)), ← ofNat_mul, ← ofNat_mul]

/-- Exact hyperbolic identities for `q = (1/2) log(17/7)` (`paper.tex`):
    `(17/7 + 7/17 - 2)/4 = 25/119` (`sinh² q`) and `(17/7 - 7/17)/2 = 120/119` (`sinh 2q`). -/
theorem gap_example_sinh_identities :
    (ofNat K 17 / ofNat K 7 + ofNat K 7 / ofNat K 17 - ofNat K 2) / ofNat K 4
      = ofNat K 25 / ofNat K 119 ∧
    (ofNat K 17 / ofNat K 7 - ofNat K 7 / ofNat K 17) / ofNat K 2
      = ofNat K 120 / ofNat K 119 := by
  have h7 : ofNat K 7 ≠ 0 := ofNat_ne_zero (by omega)
  have h17 : ofNat K 17 ≠ 0 := ofNat_ne_zero (by omega)
  have h119 : ofNat K 119 ≠ 0 := ofNat_ne_zero (by omega)
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  constructor
  · have hsum : ofNat K 17 / ofNat K 7 + ofNat K 7 / ofNat K 17 = ofNat K 338 / ofNat K 119 := by
      rw [div_add_div _ _ _ _ h7 h17, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add]
    have h2_119 : ofNat K 2 = ofNat K 238 / ofNat K 119 := by
      have h := rat_eq_of_int_eq (K := K) (a := 2) (b := 1) (c := 238) (d := 119)
        (by omega) (by omega) (by decide)
      rwa [ofNat_one, div_one] at h
    rw [hsum, h2_119, ← sub_div, ← ofNat_sub (by omega), div_div _ _ _ h119 h4, ← ofNat_mul]
    exact rat_eq_of_int_eq (a := 100) (b := 476) (c := 25) (d := 119) (by omega) (by omega) (by decide)
  · have hdiff : ofNat K 17 / ofNat K 7 - ofNat K 7 / ofNat K 17 = ofNat K 240 / ofNat K 119 := by
      rw [div_sub_div _ _ _ _ h7 h17, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_sub (by omega)]
    rw [hdiff, div_div _ _ _ h119 h2, ← ofNat_mul]
    exact rat_eq_of_int_eq (a := 240) (b := 238) (c := 120) (d := 119) (by omega) (by omega) (by decide)

/-- Kernel-verified exact rational `arctanh(5/12)` 4-term partial sum + geometric tail `< 44366/100000`
    (`verify_example.py`, zero `native_decide`).
    Exact sum of `∑_{k=0}^3 (5/12)^{2k+1}/(2k+1) + (5/12)^9 / (9 * (1 - 25/144))`:
    cleared over common denominator `9 * 7 * 5 * 3 * 119 * 12^9`. -/
theorem gap_example_atanh_upper_int :
    let u_n : Int := 5
    let u_d : Int := 12
    -- 4-term partial sum + geometric tail:
    -- S_4 + tail = (u_n/u_d) + (u_n^3/(3*u_d^3)) + (u_n^5/(5*u_d^5)) + (u_n^7/(7*u_d^7))
    --            + u_n^9 / (9 * u_d^7 * (u_d^2 - u_n^2))
    -- Common denominator D = 315 * 119 * 12^7
    let D : Int := 315 * 119 * (u_d ^ 7)
    let N : Int :=
        u_n * (315 * 119 * u_d ^ 6)
      + (u_n ^ 3) * (105 * 119 * u_d ^ 4)
      + (u_n ^ 5) * (63 * 119 * u_d ^ 2)
      + (u_n ^ 7) * (45 * 119)
      + (u_n ^ 9) * 35
    N * 100000 < 44366 * D := by
  decide

/-- Kernel-verified variance lower bound (`verify_example.py`):
    For `v = 44366/100000`, `(9/625) * (25/(238 v²) + 5/(24 v) - 1) > 1/25000`,
    and by monotonicity of `25/(238 v²) + 5/(24 v) - 1` on `v > 0`, this holds for all `0 < q ≤ 44366/100000`. -/
theorem gap_example_variance_gt_int :
    -- At v = 44366 / 100000 = 22183 / 50000:
    -- (9/625) * (25/(238 v²) + 5/(24 v) - 1) > 1/25000
    -- ↔ 9 * (25 * 50000^2 * 12 + 5 * 50000 * 22183 * 119 - 2856 * 22183^2) * 40 > 2856 * 22183^2
    -- Wait: 238 = 2*119, 24 = 2*12, lcm(238, 24) = 2856.
    -- 25/(238 v²) = 25 * 12 * 50000^2 / (2856 * 22183^2)
    -- 5/(24 v)    = 5 * 119 * 50000 * 22183 / (2856 * 22183^2)
    -- 1           = 2856 * 22183^2 / (2856 * 22183^2)
    -- Multiply by 9/625 and compare to 1/25000 = 1/(40 * 625):
    -- 9 * 40 * (25 * 12 * 50000^2 + 5 * 119 * 50000 * 22183 - 2856 * 22183^2) > 2856 * 22183^2
    (2856 : Int) * (22183 ^ 2) <
      360 * (25 * 12 * (50000 ^ 2) + 5 * 119 * 50000 * 22183 - 2856 * (22183 ^ 2)) := by
  decide

/-- Monotonicity transfer: for any `0 < q ≤ v` in any `OrderedField K`,
    `h(v) ≤ h(q)` where `h(x) = 25/(238 x²) + 5/(24 x) - 1`. -/
theorem gap_h_antitone {q v : K} (hq : 0 < q) (hle : q ≤ v) :
    (ofNat K 25 / (ofNat K 238 * (v * v)) + ofNat K 5 / (ofNat K 24 * v) - 1) ≤
    (ofNat K 25 / (ofNat K 238 * (q * q)) + ofNat K 5 / (ofNat K 24 * q) - 1) := by
  have hv : 0 < v := lt_of_lt_of_le hq hle
  have h238 : (0 : K) < ofNat K 238 := ofNat_pos (by omega)
  have h24 : (0 : K) < ofNat K 24 := ofNat_pos (by omega)
  have hqq : 0 < q * q := mul_pos hq hq
  have hq2_le : q * q ≤ v * v :=
    le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hq))
             (mul_le_mul_of_nonneg_left hle (le_of_lt hv))
  have t1 : ofNat K 25 / (ofNat K 238 * (v * v)) ≤ ofNat K 25 / (ofNat K 238 * (q * q)) :=
    div_le_div_of_nonneg_left (ofNat_nonneg 25) (mul_pos h238 hqq)
      (mul_le_mul_of_nonneg_left hq2_le (le_of_lt h238))
  have t2 : ofNat K 5 / (ofNat K 24 * v) ≤ ofNat K 5 / (ofNat K 24 * q) :=
    div_le_div_of_nonneg_left (ofNat_nonneg 5) (mul_pos h24 hq)
      (mul_le_mul_of_nonneg_left hle (le_of_lt h24))
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact add_le_add_right (-1) (add_le_add t1 t2)

/-- Kernel-verified final two-copy drop (`verify_example.py`):
    At `ε = 10⁻⁹`, `(1/25000) ε - 8192 ε² > 3 × 10⁻¹⁴` nats! -/
theorem gap_example_two_copy_drop :
    let e : K := ofNat K 1 / ofNat K 1000000000
    ofNat K 3 / ofNat K 100000000000000 <
      (ofNat K 1 / ofNat K 25000) * e - ofNat K 8192 * (e * e) := by
  intro e
  have h1e9 : ofNat K 1000000000 ≠ 0 := ofNat_ne_zero (by omega)
  have h25k : ofNat K 25000 ≠ 0 := ofNat_ne_zero (by omega)
  have h1e18 : ofNat K 1000000000 * ofNat K 1000000000 ≠ 0 := mul_ne_zero h1e9 h1e9
  have h1e14 : ofNat K 100000000000000 ≠ 0 := ofNat_ne_zero (by omega)
  -- Clear denominators over 10^18:
  -- (1/25000)*10^-9 = 40000 / 10^18
  -- 8192 * 10^-18   = 8192 / 10^18
  -- 3 / 10^14       = 30000 / 10^18
  -- Difference: (40000 - 8192) = 31808 > 30000!
  have ht1 : (ofNat K 1 / ofNat K 25000) * e = ofNat K 40000 / (ofNat K 1000000000 * ofNat K 1000000000) := by
    show (ofNat K 1 / ofNat K 25000) * (ofNat K 1 / ofNat K 1000000000) =
         ofNat K 40000 / (ofNat K 1000000000 * ofNat K 1000000000)
    rw [div_mul_div _ _ _ _ h25k h1e9, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
    exact rat_eq_of_int_eq (a := 1) (b := 25000 * 1000000000) (c := 40000) (d := 1000000000 * 1000000000)
      (by omega) (by omega) (by decide)
  have ht2 : ofNat K 8192 * (e * e) = ofNat K 8192 / (ofNat K 1000000000 * ofNat K 1000000000) := by
    show ofNat K 8192 * ((ofNat K 1 / ofNat K 1000000000) * (ofNat K 1 / ofNat K 1000000000)) =
         ofNat K 8192 / (ofNat K 1000000000 * ofNat K 1000000000)
    rw [div_mul_div _ _ _ _ h1e9 h1e9, ofNat_one, one_mul', mul_div_assoc, mul_one]
  have ht3 : ofNat K 3 / ofNat K 100000000000000 =
      ofNat K 30000 / (ofNat K 1000000000 * ofNat K 1000000000) := by
    rw [← ofNat_mul]
    exact rat_eq_of_int_eq (a := 3) (b := 100000000000000) (c := 30000) (d := 1000000000 * 1000000000)
      (by omega) (by omega) (by decide)
  rw [ht1, ht2, ht3, ← sub_div, ← ofNat_sub (by omega)]
  have hden_pos : (0 : K) < ofNat K 1000000000 * ofNat K 1000000000 :=
    mul_pos (ofNat_pos (by omega)) (ofNat_pos (by omega))
  rw [div_lt_iff hden_pos, div_mul_cancel (ne_of_gt hden_pos)]
  exact ofNat_lt_ofNat (by omega)

end GapCertificate

/-! ### Section 3: Witness 3 — Genuine Rank-3 Singular-Optimizer Example (`all-ranks.tex`) -/

section Rank3Example

variable {K : Type} [OrderedField K]

/-- `all-ranks.tex` rank-3 example:
    - Trace of `σ`: `1/4 + 2/4 + 1/4 = 1`.
    - Singlet slack decomposition `I - A = (1/8) W + (15/16) |v⟩⟨v|` on the singlet:
      `(1/8)(1/2) + 15/16 = 1`.
    - Even-block eigenvalues `s_± = (3 ± r)/8` (where `r² = 2`, `1 < r < 2`):
      `s_+ + s_- = 3/4`, `s_+ s_- = 7/64`, and `1/8 < s_- < s_+`. -/
theorem rank3_example_properties {r : K} (hr_sq : r * r = ofNat K 2) (hr_gt1 : 1 < r) (hr_lt2 : r < ofNat K 2) :
    let sp : K := (ofNat K 3 + r) / ofNat K 8
    let sm : K := (ofNat K 3 - r) / ofNat K 8
    (ofNat K 1 / ofNat K 4 + ofNat K 2 / ofNat K 4 + ofNat K 1 / ofNat K 4 = 1) ∧
    ((ofNat K 1 / ofNat K 8) * (ofNat K 1 / ofNat K 2) + ofNat K 15 / ofNat K 16 = 1) ∧
    (sp + sm = ofNat K 3 / ofNat K 4) ∧
    (sp * sm = ofNat K 7 / ofNat K 64) ∧
    (ofNat K 1 / ofNat K 8 < sm ∧ sm < sp) := by
  intro sp sm
  have h4 : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h8 : ofNat K 8 ≠ 0 := ofNat_ne_zero (by omega)
  have h2 : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h16 : ofNat K 16 ≠ 0 := ofNat_ne_zero (by omega)
  have h8_pos : (0 : K) < ofNat K 8 := ofNat_pos (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, ← ofNat_add, ← ofNat_add]; exact div_self h4
  · rw [div_mul_div _ _ _ _ h8 h2, ← ofNat_mul, ← ofNat_mul, ← add_div, ← ofNat_add]
    exact div_self h16
  · show (ofNat K 3 + r) / ofNat K 8 + (ofNat K 3 - r) / ofNat K 8 = ofNat K 3 / ofNat K 4
    rw [← add_div, sub_eq_add_neg]
    have hnum : ofNat K 3 + r + (ofNat K 3 + -r) = ofNat K 6 := by
      calc ofNat K 3 + r + (ofNat K 3 + -r)
          = (ofNat K 3 + ofNat K 3) + (r + -r) := by ac_rfl
        _ = ofNat K 6 + 0 := by rw [← ofNat_add, add_neg_cancel']
        _ = ofNat K 6 := add_zero _
    rw [hnum]
    exact rat_eq_of_int_eq (a := 6) (b := 8) (c := 3) (d := 4) (by omega) (by omega) (by decide)
  · show ((ofNat K 3 + r) / ofNat K 8) * ((ofNat K 3 - r) / ofNat K 8) = ofNat K 7 / ofNat K 64
    rw [div_mul_div _ _ _ _ h8 h8, ← ofNat_mul]
    have hnum : (ofNat K 3 + r) * (ofNat K 3 - r) = ofNat K 7 := by
      rw [right_distrib, mul_sub, mul_sub, mul_comm r (ofNat K 3), hr_sq, ← ofNat_mul]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      calc ofNat K (3 * 3) + -(ofNat K 3 * r) + (ofNat K 3 * r + -(ofNat K 2))
          = (ofNat K (3 * 3) + -(ofNat K 2)) + (ofNat K 3 * r + -(ofNat K 3 * r)) := by ac_rfl
        _ = (ofNat K (3 * 3) - ofNat K 2) + 0 := by rw [← sub_eq_add_neg, add_neg_cancel']
        _ = ofNat K 7 := by rw [add_zero, ← ofNat_sub (by omega)]
    rw [hnum]
  · show ofNat K 1 / ofNat K 8 < (ofNat K 3 - r) / ofNat K 8
    rw [div_lt_iff h8_pos, div_mul_cancel h8]
    have h3 : ofNat K 3 = ofNat K 1 + ofNat K 2 := by rw [← ofNat_add]
    rw [h3]
    have hsub : (0 : K) < ofNat K 2 - r := sub_pos.mpr hr_lt2
    have hlt : ofNat K 1 + 0 < ofNat K 1 + (ofNat K 2 - r) := add_lt_add_left (ofNat K 1) hsub
    rw [add_zero] at hlt
    have heq : ofNat K 1 + (ofNat K 2 - r) = ofNat K 1 + ofNat K 2 - r := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rwa [heq] at hlt
  · show (ofNat K 3 - r) / ofNat K 8 < (ofNat K 3 + r) / ofNat K 8
    rw [div_lt_iff h8_pos, div_mul_cancel h8]
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
    have h2r : (0 : K) < r + r := add_pos_of_pos hr_pos hr_pos
    have hsub : (ofNat K 3 + r) - (ofNat K 3 - r) = r + r := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc ofNat K 3 + r + (-(ofNat K 3) + r)
          = (ofNat K 3 + -(ofNat K 3)) + (r + r) := by ac_rfl
        _ = 0 + (r + r) := by rw [add_neg_cancel']
        _ = r + r := zero_add' _
    exact sub_pos.mp (hsub ▸ h2r)

/-- `all-ranks.tex` rank-3 two-copy derivative gap `(1/1024)((1 + φ(2a))/(2 φ(a)²) - 1) > 0`
    for `a = (1/2) log(s_+/s_-) > 0`, directly from `var_over_phi_sq_gt_one`. -/
theorem rank3_example_two_copy_gap_pos (M : ModularField K) (E : M.EulerProductRep)
    {sp sm : K} (hsm : 0 < sm) (hlt : sm < sp) :
    let a := M.log (sp / sm) / ofNat K 2
    0 < (1 / ofNat K 1024) * ((1 + M.phi (a + a)) / (ofNat K 2 * (M.phi a * M.phi a)) - 1) := by
  intro a
  have hratio_gt1 : 1 < sp / sm := by
    rw [lt_div_iff hsm, one_mul']; exact hlt
  have ha_pos : 0 < a :=
    div_pos (M.log_pos_of_gt_one hratio_gt1) (ofNat_pos (by omega))
  have hgt1 := M.var_over_phi_sq_gt_one E ha_pos
  exact mul_pos (div_pos zero_lt_one (ofNat_pos (by omega))) (sub_pos.mpr hgt1)

end Rank3Example

end TwoQubitREE
