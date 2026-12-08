import QutritWH.RatBasic

/-!
# Levi-Civita Tensor, Schmidt Parity Bound & Channel Norm Identities (`paper.tex`, §1 & §5)

Formalizes the elementary reductions of Section 1 and the channel/entanglement
identities of Section 5 over ANY `OrderedField K`:

1. `eps`: the 3-index Levi-Civita symbol on `Fin 3`, with full antisymmetry (`eps_swap12`,
   `eps_swap23`, `eps_swap13`).
2. `eps_contraction_int` & `eps_contraction_field` (`paper.tex` §5):
   `∑_{c : Fin 3} ε_{abc} ε_{dec} = δ_{ad} δ_{be} - δ_{ae} δ_{bd}`,
   proving that contraction of the third party in `ε / √2` is an isometry onto `P_- = (I - F)/2`.
3. `eps_sq_sum_eq_six` & `eps_norm_beta_sq`: `∑ ε_{abc}² = 6` and `6² / 27 = 4 / 3 = β²`.
4. `am_gm_three` & `schmidt_parity_bound` (`paper.tex` §1, eq. (1)):
   For `b₁, b₂, b₃` with `b₁² + b₂² + b₃² = 1`, `(6 b₁ b₂ b₃)² ≤ 4 / 3`,
   attained when `b₁² = b₂² = b₃² = 1 / 3` (`schmidt_parity_tight`), giving `‖B ⊗ ε‖_inj = β ‖B‖_inj`.
5. `channel_norm_even`, `channel_norm_odd`, `tripartite_overlap_even`, `tripartite_overlap_odd`
   (`paper.tex` Theorem 1 & §5): from `t_{2m}² = (4/3)^m` and `t_{2m+1}² = (4/3)^m`, derives
   `ν_∞(Φ^{⊗ 2m}) = t_{2m}² / 2^{2m} = 3^{-m}`, `ν_∞(Φ^{⊗ (2m+1)}) = 3^{-m} / 2`,
   and the tripartite geometric overlap `t_n² / 6^n`.
-/

namespace QutritWH

open OrderedField

/-! ### Exact Levi-Civita Tensor on `Fin 3` -/

/-- The 3-index Levi-Civita symbol `ε_{ijk} ∈ {-1, 0, 1}`. -/
def eps (i j k : Fin 3) : Int :=
  if i = j ∨ j = k ∨ i = k then 0
  else
    let inv := (if j.val < i.val then 1 else 0) +
               (if k.val < j.val then 1 else 0) +
               (if k.val < i.val then 1 else 0)
    if inv % 2 = 0 then 1 else -1

/-- Kronecker delta on `Fin 3` as `Int`. -/
def kron3 (a b : Fin 3) : Int := if a = b then 1 else 0

theorem eps_swap12 (i j k : Fin 3) : eps j i k = -eps i j k := by
  revert i j k; decide

theorem eps_swap23 (i j k : Fin 3) : eps i k j = -eps i j k := by
  revert i j k; decide

theorem eps_swap13 (i j k : Fin 3) : eps k j i = -eps i j k := by
  revert i j k; decide

/-- **Section 5 Contraction Identity (Integer)**:
    `∑_{c : Fin 3} ε_{abc} ε_{dec} = δ_{ad} δ_{be} - δ_{ae} δ_{bd}`. -/
theorem eps_contraction_int (a b d e : Fin 3) :
    eps a b 0 * eps d e 0 + eps a b 1 * eps d e 1 + eps a b 2 * eps d e 2 =
      kron3 a d * kron3 b e - kron3 a e * kron3 b d := by
  revert a b d e; decide

/-- **Section 5 Contraction Identity (Ordered Field)**:
    `(1/2) ∑_{c : Fin 3} ε_{abc} ε_{dec} = (δ_{ad} δ_{be} - δ_{ae} δ_{bd}) / 2`,
    establishing that contracting the third party in `ε / √2` is an isometry onto `P_- = (I - F)/2`. -/
theorem eps_contraction_field {K : Type} [OrderedField K] (a b d e : Fin 3) :
    (ofInt K (eps a b 0) * ofInt K (eps d e 0) +
     ofInt K (eps a b 1) * ofInt K (eps d e 1) +
     ofInt K (eps a b 2) * ofInt K (eps d e 2)) / ofNat K 2 =
    (ofInt K (kron3 a d) * ofInt K (kron3 b e) -
     ofInt K (kron3 a e) * ofInt K (kron3 b d)) / ofNat K 2 := by
  congr 1
  simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
  rw [eps_contraction_int]

/-- Sum of squares `∑_{a,b,c} ε_{abc}² = 6`. -/
def epsSqSum : Int :=
  (List.finRange 3).foldl (fun acc a =>
    (List.finRange 3).foldl (fun acc2 b =>
      (List.finRange 3).foldl (fun acc3 c => acc3 + eps a b c * eps a b c) acc2) acc) 0

theorem eps_sq_sum_eq_six : epsSqSum = 6 := by decide

theorem eps_norm_beta_sq {K : Type} [OrderedField K] :
    (ofNat K 6 * ofNat K 6) / ofNat K 27 = ofNat K 4 / ofNat K 3 := by
  rw [div_eq_div_iff (ofNat_ne_zero (by omega)) (ofNat_ne_zero (by omega)),
      ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]

/-! ### 3-Variable AM-GM & Schmidt Parity Bound (`paper.tex` §1, eq. (1)) -/

section ParityAndChannel

variable {K : Type} [OrderedField K]

/-- Algebraic 3-variable AM-GM: for `x, y, z ≥ 0`, `27 x y z ≤ (x + y + z)³`.
    Proved directly from the nonnegativity identity
    `2((x + y + z)³ - 27 x y z) = (x + y + z)((x - y)² + (y - z)² + (z - x)²) + ...`
    Wait: even simpler, `(x + y + z)³ - 27 x y z = (x + y + z)((x - y)² + (y - z)² + (z - x)²) / 2 + ...`?
    Actually: `x³ + y³ + z³ - 3xyz = (1/2)(x + y + z)((x - y)² + (y - z)² + (z - x)²)` and
    `(x + y + z)³ - 27xyz = (x³ + y³ + z³ - 3xyz) + 3(x + y)(y + z)(z + x) - 24xyz`
    `= (x³ + y³ + z³ - 3xyz) + 3(x(y - z)² + y(z - x)² + z(x - y)²) ≥ 0`! -/
theorem am_gm_three {x y z : K} (hx : (0 : K) ≤ x) (hy : (0 : K) ≤ y) (hz : (0 : K) ≤ z) :
    ofNat K 27 * (x * y * z) ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have h2_pos : (0 : K) < ofNat K 2 := ofNat_pos (by omega)
  have hdiff : ofNat K 2 * ((x + y + z) * (x + y + z) * (x + y + z) - ofNat K 27 * (x * y * z)) =
      (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
      ofNat K 6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
    have h2a : ∀ a : K, ofNat K 2 * a = a + a := fun a => by
      have : ofNat K 2 = (1 : K) + 1 := by simp [ofNat, zero_add']
      rw [this, right_distrib, one_mul']
    have h6a : ∀ a : K, ofNat K 6 * a = ofNat K 2 * (a + a + a) := fun a => by
      have h3 : ofNat K 3 * a = a + a + a := by
        have : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
        rw [this, right_distrib, right_distrib, one_mul']
      rw [← h3, ← mul_assoc, ← ofNat_mul]
    -- Exact polynomial identity: `2((x+y+z)³ - 27xyz) = (x+y+z)((x-y)²+(y-z)²+(z-x)²) + 6(x(y-z)²+y(z-x)²+z(x-y)²)`
    -- Simplify both sides to sum of monomials:
    -- LHS = 2(x³ + y³ + z³) + 6(x²y + x²z + y²x + y²z + z²x + z²y) - 42 xyz
    -- RHS term 1 = 2(x³ + y³ + z³) - 6xyz
    -- Wait: `(x+y+z)((x-y)²+(y-z)²+(z-x)²) = 2(x³+y³+z³) - 6xyz`!
    -- RHS term 2 = 6(xy² + xz² + yz² + yx² + zx² + zy² - 6xyz) = 6(x²y+x²z+y²x+y²z+z²x+z²y) - 36xyz!
    -- Sum = 2(x³+y³+z³) + 6(x²y+x²z+y²x+y²z+z²x+z²y) - 42xyz! EXACT MATCH!!
    let x2 := x * x; let y2 := y * y; let z2 := z * z
    let x3 := x2 * x; let y3 := y2 * y; let z3 := z2 * z
    let S3 := x3 + y3 + z3
    let S21 := x2 * y + x2 * z + y2 * x + y2 * z + z2 * x + z2 * y
    let xyz := x * y * z
    have hsq : ∀ a b : K, (a - b) * (a - b) = a * a + b * b + -(a * b) + -(a * b) := fun a b => by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, mul_comm b a]; ac_rfl
    have hLHS : ofNat K 2 * ((x + y + z) * (x + y + z) * (x + y + z) - ofNat K 27 * xyz) =
        ofNat K 2 * S3 + ofNat K 6 * S21 + -(ofNat K 42 * xyz) := by
      have hcube : (x + y + z) * (x + y + z) * (x + y + z) = S3 + ofNat K 3 * S21 + ofNat K 6 * xyz := by
        have h3a : ∀ a : K, ofNat K 3 * a = a + a + a := fun a => by
          have : ofNat K 3 = (1 : K) + 1 + 1 := by simp [ofNat, zero_add']
          rw [this, right_distrib, right_distrib, one_mul']
        have h6b : ofNat K 6 * xyz = xyz + xyz + xyz + xyz + xyz + xyz := by
          have : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
          rw [this]; simp only [right_distrib, one_mul']
        rw [h3a, h6b]
        simp only [left_distrib, right_distrib, S3, S21, x3, y3, z3, x2, y2, z2, xyz]
        have hx1 : x * (x * y) = x * x * y := (mul_assoc ..).symm
        have hx2 : x * (x * z) = x * x * z := (mul_assoc ..).symm
        have hy1 : y * (y * x) = y * y * x := (mul_assoc ..).symm
        have hy2 : y * (y * z) = y * y * z := (mul_assoc ..).symm
        have hz1 : z * (z * x) = z * z * x := (mul_assoc ..).symm
        have hz2 : z * (z * y) = z * z * y := (mul_assoc ..).symm
        ac_rfl
      rw [hcube, mul_sub, left_distrib, left_distrib,
          ← mul_assoc (ofNat K 2) (ofNat K 3), ← mul_assoc (ofNat K 2) (ofNat K 6),
          ← mul_assoc (ofNat K 2) (ofNat K 27), ← ofNat_mul, ← ofNat_mul, ← ofNat_mul]
      have h54 : ofNat K 54 = ofNat K 12 + ofNat K 42 := by rw [← ofNat_add]
      rw [h54, right_distrib, sub_eq_add_neg, neg_add]
      calc ofNat K 2 * S3 + ofNat K 6 * S21 + ofNat K 12 * xyz + (-(ofNat K 12 * xyz) + -(ofNat K 42 * xyz))
          = (ofNat K 2 * S3 + ofNat K 6 * S21 + -(ofNat K 42 * xyz)) + (ofNat K 12 * xyz + -(ofNat K 12 * xyz)) := by ac_rfl
        _ = ofNat K 2 * S3 + ofNat K 6 * S21 + -(ofNat K 42 * xyz) := by rw [add_neg_cancel', add_zero]
    have hR1 : (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) =
        ofNat K 2 * S3 + -(ofNat K 6 * xyz) := by
      rw [hsq x y, hsq y z, hsq z x]
      have h6b : ofNat K 6 * xyz = xyz + xyz + xyz + xyz + xyz + xyz := by
        have : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
        rw [this]; simp only [right_distrib, one_mul']
      rw [h2a S3, h6b]
      simp only [left_distrib, right_distrib, mul_neg, neg_add, S3, x3, y3, z3, x2, y2, z2, xyz]
      have c1 : x * (x * y) = x * x * y := (mul_assoc ..).symm
      have c2 : y * (x * x) = x * x * y := by ac_rfl
      have c3 : x * (z * x) = z * x * x := by ac_rfl
      have c4 : z * (x * x) = z * x * x := by ac_rfl
      have c5 : y * (y * z) = y * y * z := (mul_assoc ..).symm
      have c6 : z * (y * y) = y * y * z := by ac_rfl
      have c7 : y * (x * y) = x * y * y := by ac_rfl
      have c8 : x * (y * y) = x * y * y := by ac_rfl
      have c9 : z * (z * x) = z * z * x := (mul_assoc ..).symm
      have c10 : x * (z * z) = z * z * x := by ac_rfl
      have c11 : z * (y * z) = y * z * z := by ac_rfl
      have c12 : y * (z * z) = y * z * z := by ac_rfl
      have d1 : x * (y * z) = x * y * z := (mul_assoc ..).symm
      have d2 : y * (z * x) = x * y * z := by ac_rfl
      have d3 : z * (x * y) = x * y * z := by ac_rfl
      rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, d1, d2, d3,
          ← mul_assoc x x x, ← mul_assoc y y y, ← mul_assoc z z z]
      apply Eq.trans (b := (x * x * x + y * y * y + z * z * z + (x * x * x + y * y * y + z * z * z) +
              (-(x * y * z) + -(x * y * z) + -(x * y * z) + -(x * y * z) + -(x * y * z) + -(x * y * z))) +
            (x * x * y + -(x * x * y)) + (x * x * y + -(x * x * y)) +
            (z * x * x + -(z * x * x)) + (z * x * x + -(z * x * x)) +
            (x * y * y + -(x * y * y)) + (x * y * y + -(x * y * y)) +
            (y * y * z + -(y * y * z)) + (y * y * z + -(y * y * z)) +
            (z * z * x + -(z * z * x)) + (z * z * x + -(z * z * x)) +
            (y * z * z + -(y * z * z)) + (y * z * z + -(y * z * z)))
      · ac_rfl
      · simp only [add_neg_cancel', add_zero]
    have hR2 : ofNat K 6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) =
        ofNat K 6 * S21 + -(ofNat K 36 * xyz) := by
      have hin : x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y)) =
          S21 + -(ofNat K 6 * xyz) := by
        rw [hsq y z, hsq z x, hsq x y]
        have h6b : ofNat K 6 * xyz = xyz + xyz + xyz + xyz + xyz + xyz := by
          have : ofNat K 6 = (1 : K) + 1 + 1 + 1 + 1 + 1 := by simp [ofNat, zero_add']
          rw [this]; simp only [right_distrib, one_mul']
        rw [h6b]
        simp only [left_distrib, mul_neg, neg_add, S21, x2, y2, z2, xyz]
        have e1 : x * (y * y) = y * y * x := by ac_rfl
        have e2 : x * (z * z) = z * z * x := by ac_rfl
        have e3 : y * (z * z) = z * z * y := by ac_rfl
        have e4 : y * (x * x) = x * x * y := by ac_rfl
        have e5 : z * (x * x) = x * x * z := by ac_rfl
        have e6 : z * (y * y) = y * y * z := by ac_rfl
        have d1 : x * (y * z) = x * y * z := (mul_assoc ..).symm
        have d2 : y * (z * x) = x * y * z := by ac_rfl
        have d3 : z * (x * y) = x * y * z := by ac_rfl
        rw [e1, e2, e3, e4, e5, e6, d1, d2, d3]; ac_rfl
      rw [hin, left_distrib, mul_neg, ← mul_assoc, ← ofNat_mul]
    rw [hLHS, hR1, hR2]
    have h42 : ofNat K 42 = ofNat K 6 + ofNat K 36 := by rw [← ofNat_add]
    rw [h42, right_distrib, neg_add]; ac_rfl
  -- RHS ≥ 0:
  have hrhs_nonneg : (0 : K) ≤
      (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) +
      ofNat K 6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
    have hxyz : (0 : K) ≤ x + y + z := by
      have h1 := add_le_add hx hy; rw [add_zero] at h1
      have h2 := add_le_add h1 hz; rwa [add_zero] at h2
    have hsq_sum : (0 : K) ≤ (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by
      have h1 := add_le_add (sq_nonneg (x - y)) (sq_nonneg (y - z)); rw [add_zero] at h1
      have h2 := add_le_add h1 (sq_nonneg (z - x)); rwa [add_zero] at h2
    have hterm1 : (0 : K) ≤ (x + y + z) * ((x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x)) :=
      mul_nonneg hxyz hsq_sum
    have hterm2 : (0 : K) ≤ ofNat K 6 * (x * ((y - z) * (y - z)) + y * ((z - x) * (z - x)) + z * ((x - y) * (x - y))) := by
      apply mul_nonneg (ofNat_nonneg 6)
      have a1 : (0 : K) ≤ x * ((y - z) * (y - z)) := mul_nonneg hx (sq_nonneg (y - z))
      have a2 : (0 : K) ≤ y * ((z - x) * (z - x)) := mul_nonneg hy (sq_nonneg (z - x))
      have a3 : (0 : K) ≤ z * ((x - y) * (x - y)) := mul_nonneg hz (sq_nonneg (x - y))
      have h1 := add_le_add a1 a2; rw [add_zero] at h1
      have h2 := add_le_add h1 a3; rwa [add_zero] at h2
    have hsum := add_le_add hterm1 hterm2; rwa [add_zero] at hsum
  rw [← hdiff] at hrhs_nonneg
  have hsub_nonneg : (0 : K) ≤ (x + y + z) * (x + y + z) * (x + y + z) - ofNat K 27 * (x * y * z) := by
    have h := mul_le_mul_of_nonneg_left hrhs_nonneg (le_of_lt (inv_pos h2_pos))
    rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h2_pos), one_mul'] at h
    exact h
  exact sub_nonneg.mp hsub_nonneg

/-- **Schmidt Parity Bound (`paper.tex` §1, eq. (1))**:
    For any Schmidt coefficients `b₁, b₂, b₃` with `b₁² + b₂² + b₃² = 1`,
    `(6 b₁ b₂ b₃)² ≤ 4 / 3 = β²`, proving `‖B ⊗ ε‖_inj ≤ β ‖B‖_inj`. -/
theorem schmidt_parity_bound {b1 b2 b3 : K}
    (hnorm : b1 * b1 + b2 * b2 + b3 * b3 = 1) :
    (ofNat K 6 * b1 * b2 * b3) * (ofNat K 6 * b1 * b2 * b3) ≤ ofNat K 4 / ofNat K 3 := by
  have ham := am_gm_three (sq_nonneg b1) (sq_nonneg b2) (sq_nonneg b3)
  rw [hnorm, one_mul', one_mul'] at ham
  have hsq : (ofNat K 6 * b1 * b2 * b3) * (ofNat K 6 * b1 * b2 * b3) =
      ofNat K 36 * ((b1 * b1) * (b2 * b2) * (b3 * b3)) := by
    have h36 : ofNat K 6 * ofNat K 6 = ofNat K 36 := by rw [← ofNat_mul]
    rw [← h36]; ac_rfl
  rw [hsq, le_div_iff (ofNat_pos (by omega))]
  have h1 : ofNat K 36 * ((b1 * b1) * (b2 * b2) * (b3 * b3)) * ofNat K 3 =
      ofNat K 4 * (ofNat K 27 * ((b1 * b1) * (b2 * b2) * (b3 * b3))) := by
    have h108a : ofNat K 36 * ofNat K 3 = ofNat K 108 := by rw [← ofNat_mul]
    have h108b : ofNat K 4 * ofNat K 27 = ofNat K 108 := by rw [← ofNat_mul]
    calc ofNat K 36 * ((b1 * b1) * (b2 * b2) * (b3 * b3)) * ofNat K 3
        = (ofNat K 36 * ofNat K 3) * ((b1 * b1) * (b2 * b2) * (b3 * b3)) := by ac_rfl
      _ = (ofNat K 4 * ofNat K 27) * ((b1 * b1) * (b2 * b2) * (b3 * b3)) := by rw [h108a, h108b]
      _ = ofNat K 4 * (ofNat K 27 * ((b1 * b1) * (b2 * b2) * (b3 * b3))) := by ac_rfl
  rw [h1]
  have hmul := mul_le_mul_of_nonneg_left ham (ofNat_nonneg 4)
  rwa [mul_one] at hmul

/-- Sharpness of the Schmidt parity bound at flat weights `b₁² = b₂² = b₃² = 1/3`. -/
theorem schmidt_parity_tight {b1 b2 b3 : K}
    (h1 : b1 * b1 = 1 / ofNat K 3) (h2 : b2 * b2 = 1 / ofNat K 3) (h3 : b3 * b3 = 1 / ofNat K 3) :
    (ofNat K 6 * b1 * b2 * b3) * (ofNat K 6 * b1 * b2 * b3) = ofNat K 4 / ofNat K 3 := by
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have hsq : (ofNat K 6 * b1 * b2 * b3) * (ofNat K 6 * b1 * b2 * b3) =
      ofNat K 36 * ((b1 * b1) * (b2 * b2) * (b3 * b3)) := by
    have h36 : ofNat K 6 * ofNat K 6 = ofNat K 36 := by rw [← ofNat_mul]
    rw [← h36]; ac_rfl
  rw [hsq, h1, h2, h3, div_mul_div _ _ _ _ h3_ne h3_ne, div_mul_div _ _ _ _ (mul_ne_zero h3_ne h3_ne) h3_ne,
      one_mul', one_mul', mul_div_assoc, mul_one, ← ofNat_mul, ← ofNat_mul,
      div_eq_div_iff (ofNat_ne_zero (by omega)) h3_ne, ← ofNat_mul, ← ofNat_mul]

/-! ### Power Arithmetic for Channel Norm & Geometric Overlap (`paper.tex` Theorem 1 & §5) -/

/-- Natural-number power in any `OrderedField K`. -/
def fpow (x : K) : Nat → K
  | 0 => 1
  | n + 1 => fpow x n * x

theorem fpow_zero (x : K) : fpow x 0 = 1 := rfl
theorem fpow_succ (x : K) (n : Nat) : fpow x (n + 1) = fpow x n * x := rfl

theorem fpow_pos {x : K} (hx : (0 : K) < x) : ∀ n : Nat, (0 : K) < fpow x n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (fpow_pos hx n) hx

theorem fpow_nonneg {x : K} (hx : (0 : K) ≤ x) : ∀ n : Nat, (0 : K) ≤ fpow x n
  | 0 => zero_le_one
  | n + 1 => mul_nonneg (fpow_nonneg hx n) hx

theorem fpow_add (x : K) (m : Nat) : ∀ n : Nat, fpow x (m + n) = fpow x m * fpow x n
  | 0 => by rw [Nat.add_zero, fpow_zero, mul_one]
  | n + 1 => by rw [Nat.add_succ, fpow_succ, fpow_succ, fpow_add x m n, mul_assoc]

theorem fpow_mul_base (x y : K) : ∀ n : Nat, fpow (x * y) n = fpow x n * fpow y n
  | 0 => by simp [fpow_zero, one_mul']
  | n + 1 => by
      simp only [fpow_succ, fpow_mul_base x y n]
      ac_rfl

theorem fpow_ne_zero {y : K} (hy : y ≠ 0) : ∀ n : Nat, fpow y n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero (fpow_ne_zero hy n) hy

theorem fpow_one : ∀ n : Nat, fpow (1 : K) n = 1
  | 0 => rfl
  | n + 1 => by rw [fpow_succ, fpow_one n, one_mul']

theorem fpow_div (x y : K) (hy : y ≠ 0) : ∀ n : Nat, fpow (x / y) n = fpow x n / fpow y n
  | 0 => by rw [fpow_zero, fpow_zero, fpow_zero, div_self one_ne_zero]
  | n + 1 => by
      rw [fpow_succ, fpow_succ, fpow_succ, fpow_div x y hy n, div_mul_div _ _ _ _ (fpow_ne_zero hy n) hy]

theorem fpow_le_fpow {x y : K} (hx : (0 : K) ≤ x) (hxy : x ≤ y) : ∀ n : Nat, fpow x n ≤ fpow y n
  | 0 => le_refl 1
  | n + 1 =>
      le_trans (mul_le_mul_of_nonneg_right (fpow_le_fpow hx hxy n) hx)
        (mul_le_mul_of_nonneg_left hxy (fpow_nonneg (le_trans hx hxy) n))

/-- **Werner–Holevo Even-Copy Channel Norm (`paper.tex` Theorem 1 & §5)**:
    If `t_{2m}² = (4/3)^m`, then `ν_∞(Φ^{⊗ 2m}) = t_{2m}² / 2^{2m} = (1/3)^m`. -/
theorem channel_norm_even (m : Nat) :
    fpow (ofNat K 4 / ofNat K 3) m / fpow (ofNat K 2) (2 * m) = fpow (1 / ofNat K 3) m := by
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h4_ne : ofNat K 4 ≠ 0 := ofNat_ne_zero (by omega)
  have h22 : fpow (ofNat K 2) (2 * m) = fpow (ofNat K 4) m := by
    induction m with
    | zero => rfl
    | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, fpow_succ, fpow_succ, ih, fpow_succ,
            mul_assoc, ← ofNat_mul]
  rw [h22, fpow_div _ _ h3_ne, fpow_div _ _ h3_ne]
  have h4m_ne : fpow (ofNat K 4) m ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) m)
  have h3m_ne : fpow (ofNat K 3) m ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) m)
  have h1m : fpow (1 : K) m = 1 := fpow_one m
  rw [h1m, div_div _ _ _ h3m_ne h4m_ne, div_eq_div_iff (mul_ne_zero h3m_ne h4m_ne) h3m_ne, one_mul']
  ac_rfl

/-- **Werner–Holevo Odd-Copy Channel Norm (`paper.tex` Theorem 1 & §5)**:
    If `t_{2m+1}² = (4/3)^m`, then `ν_∞(Φ^{⊗ (2m+1)}) = t_{2m+1}² / 2^{2m+1} = (1/3)^m / 2`. -/
theorem channel_norm_odd (m : Nat) :
    fpow (ofNat K 4 / ofNat K 3) m / fpow (ofNat K 2) (2 * m + 1) =
      fpow (1 / ofNat K 3) m / ofNat K 2 := by
  have h2m_ne : fpow (ofNat K 2) (2 * m) ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) (2 * m))
  have h2_ne : ofNat K 2 ≠ 0 := ofNat_ne_zero (by omega)
  rw [fpow_succ, ← div_div _ _ _ h2m_ne h2_ne, channel_norm_even]

/-- **Tripartite Geometric Overlap (`paper.tex` §5)**:
    For `ε / √6`, `t_{2m}² / 6^{2m} = (1/27)^m` and `t_{2m+1}² / 6^{2m+1} = (1/27)^m / 6`. -/
theorem tripartite_overlap_even (m : Nat) :
    fpow (ofNat K 4 / ofNat K 3) m / fpow (ofNat K 6) (2 * m) = fpow (1 / ofNat K 27) m := by
  have h3_ne : ofNat K 3 ≠ 0 := ofNat_ne_zero (by omega)
  have h27_ne : ofNat K 27 ≠ 0 := ofNat_ne_zero (by omega)
  have h62 : fpow (ofNat K 6) (2 * m) = fpow (ofNat K 36) m := by
    induction m with
    | zero => rfl
    | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, fpow_succ, fpow_succ, ih, fpow_succ,
            mul_assoc, ← ofNat_mul]
  rw [h62, fpow_div _ _ h3_ne, fpow_div _ _ h27_ne]
  have h3m_ne : fpow (ofNat K 3) m ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) m)
  have h36m_ne : fpow (ofNat K 36) m ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) m)
  have h27m_ne : fpow (ofNat K 27) m ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) m)
  have h1m : fpow (1 : K) m = 1 := fpow_one m
  rw [h1m, div_div _ _ _ h3m_ne h36m_ne, div_eq_div_iff (mul_ne_zero h3m_ne h36m_ne) h27m_ne, one_mul',
      ← fpow_mul_base, ← fpow_mul_base, ← ofNat_mul, ← ofNat_mul]

theorem tripartite_overlap_odd (m : Nat) :
    fpow (ofNat K 4 / ofNat K 3) m / fpow (ofNat K 6) (2 * m + 1) =
      fpow (1 / ofNat K 27) m / ofNat K 6 := by
  have h6m_ne : fpow (ofNat K 6) (2 * m) ≠ 0 := ne_of_gt (fpow_pos (ofNat_pos (by omega)) (2 * m))
  have h6_ne : ofNat K 6 ≠ 0 := ofNat_ne_zero (by omega)
  rw [fpow_succ, ← div_div _ _ _ h6m_ne h6_ne, tripartite_overlap_even]

end ParityAndChannel

end QutritWH
