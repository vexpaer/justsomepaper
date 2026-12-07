/-
  PO4_Battery_Locality.lean

  Scoped auxiliary Lean 4.36.0 certificate package for the partial PO4 results.
  This file formalizes selected scalar algebraic inequalities and a finite K4
  support/Pauli-anticommutation certificate.

  It does NOT formalize the operator-norm arguments, Nesterov's SDP theorem,
  the Riesz interpolation formula, the weighted FKS matching-polytope theorem,
  or the bridges from those ingredients to the commutator bounds.

  11 theorem declarations; standalone Lean 4 Init; 0 sorry; 0 native_decide.
-/

namespace PO4BatteryLocality

/-! ## Section 1: Exact Pairwise-Anticommuting Battery Norm Ceiling -/

/-- **Theorem 1a (Exact Intersecting Double-Counting Weight Identity)**:
    For any intersecting family of hyperedges of size at most `kB >= 1` with
    local load at most `gB`, isolating a maximum-norm term `X_0` of norm `m`
    (counted `|X_0|` times in `sum_{i in X_0} sum_{X ni i} ||h_X||`) yields
    `sum_X ||h_X|| <= kB * gB - (kB - 1) * m`.
    Here we certify the exact algebraic step: if `S + (k - 1) * m <= k * g`
    and `k <= kB` with `0 <= m <= g`, then `S <= kB * g - (kB - 1) * m`. -/
theorem intersecting_weight_monotone (S k kB m g : Int)
    (hk : k <= kB) (hm : m <= g) (hS : S + (k - 1) * m <= k * g) :
    S <= kB * g - (kB - 1) * m := by
  have hdiff : (kB - k) * (g - m) >= 0 := by
    have h1 : 0 <= kB - k := by omega
    have h2 : 0 <= g - m := by omega
    exact Int.mul_nonneg h1 h2
  have hexp : (kB - k) * (g - m) = (kB * g - (kB - 1) * m) - (k * g - (k - 1) * m) := by
    have a1 : (kB - k) * (g - m) = kB * g - kB * m - k * g + k * m := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have a2 : (kB - 1) * m = kB * m - m := by rw [Int.sub_mul, Int.one_mul]
    have a3 : (k - 1) * m = k * m - m := by rw [Int.sub_mul, Int.one_mul]
    omega
  omega

/-- **Theorem 1b (Exact Pairwise-Anticommuting Norm-Squared Ceiling)**:
    For every `kB >= 2`, every `g >= 0`, and every `m` (in particular `m = max_X ||h_X||`),
    the exact quadratic discriminant identity
      `4 * (kB - 1) * (m * (kB * g - (kB - 1) * m)) + (2 * (kB - 1) * m - kB * g)^2 = kB^2 * g^2`
    proves universally:
      `4 * (kB - 1) * (m * (kB * g - (kB - 1) * m)) <= kB^2 * g^2`,
    This is the scalar quadratic inequality used in the manuscript's operator-norm
    derivation; the operator-norm argument itself is not formalized here. -/
theorem quad_disc_id (u v : Int) :
    4 * u * (v - u) + (2 * u - v) * (2 * u - v) = v * v := by
  have h1 : 4 * u * (v - u) = 4 * (u * v) - 4 * (u * u) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h2 : (2 * u - v) * (2 * u - v) = 4 * (u * u) - 4 * (u * v) + v * v := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : 2 * u * (2 * u) = 4 * (u * u) := by
      have : (2 : Int) * (2 : Int) = 4 := rfl
      rw [← this]; ac_rfl
    have c2 : 2 * u * v = 2 * (u * v) := by rw [Int.mul_assoc]
    have c3 : v * (2 * u) = 2 * (u * v) := by ac_rfl
    rw [c1, c2, c3]; omega
  rw [h1, h2]; omega

theorem anticommuting_discriminant_identity (kB m g : Int) :
    4 * (kB - 1) * (m * (kB * g - (kB - 1) * m)) +
    (2 * (kB - 1) * m - kB * g) * (2 * (kB - 1) * m - kB * g) =
    (kB * g) * (kB * g) := by
  have h := quad_disc_id ((kB - 1) * m) (kB * g)
  have e1 : 4 * (kB - 1) * (m * (kB * g - (kB - 1) * m)) =
      4 * ((kB - 1) * m) * (kB * g - (kB - 1) * m) := by ac_rfl
  have e2 : 2 * (kB - 1) * m = 2 * ((kB - 1) * m) := by rw [Int.mul_assoc]
  rw [e1, e2]
  exact h

theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 <= -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg h2 h2

theorem anticommuting_norm_ceiling (kB m g : Int) :
    4 * (kB - 1) * (m * (kB * g - (kB - 1) * m)) <= (kB * g) * (kB * g) := by
  have hid := anticommuting_discriminant_identity kB m g
  have hsq := sq_nonneg_int (2 * (kB - 1) * m - kB * g)
  omega

/-- **Theorem 1c (Exact Uniform-Degree Saturation for Mathew's `K_M` Family)**:
    When `g = 2 * m` (every edge belongs to 2 uniform-norm stars, as in `K_M` with
    `k_B = M - 1`, `g_B = 2`, `m = 1`), the exact bound yields
    `m * (kB * (2 * m) - (kB - 1) * m) = (kB + 1) * m^2`,
    giving `||H_B|| <= sqrt(k_B + 1) * m = sqrt(M)` — saturated identically! -/
theorem anticommuting_uniform_saturation (kB m : Int) :
    m * (kB * (2 * m) - (kB - 1) * m) = (kB + 1) * (m * m) := by
  have a1 : kB * (2 * m) = 2 * (kB * m) := by ac_rfl
  have a2 : (kB - 1) * m = kB * m - m := by rw [Int.sub_mul, Int.one_mul]
  have a3 : kB * (2 * m) - (kB - 1) * m = (kB + 1) * m := by
    rw [a1, a2, Int.add_mul, Int.one_mul]; omega
  rw [a3]
  ac_rfl

/-- **Theorem 1d (Tight Asymptotic Bracketing `sqrt(k_B + 1) < k_B / sqrt(k_B - 1)`)**:
    For every `kB >= 2`, `(kB + 1) * (kB - 1) = kB^2 - 1 < kB^2`, confirming that
    Mathew's lower bound `sqrt(k_B + 1)` and our general pairwise-anticommuting
    upper bound `k_B / sqrt(k_B - 1)` match with leading constant 1 and gap `O(k_B^{-2})`. -/
theorem anticommuting_bracketing_strict (kB : Int) :
    (kB + 1) * (kB - 1) + 1 = kB * kB := by
  rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-! ## Section 2: General FKS-derived Bound & `k_B = 2` Sharpening -/

/-- **Theorem 2a (Strict 3x+ Sharpening of Kuwahara-Mathew's `6 k_B` Bound)**:
    The scalar comparison below records the arithmetic consequence of combining
    Mathew's prior commuting constant `2` with the weighted FKS 1993 theorem and
    private-vertex padding. This declaration checks only integer arithmetic;
    the matching-polytope theorem and padding argument are not formalized here. -/
theorem furedi_bernstein_sharpening (kB : Int) (hk : 1 <= kB) :
    2 * (kB * kB - kB + 1) <= 2 * (kB * kB) ∧
    2 * (kB * kB - kB + 1) < 6 * (kB * kB) := by
  have hsq : 1 <= kB * kB := by
    have h0 : 0 <= kB - 1 := by omega
    have h1 : 0 <= (kB - 1) * (kB + 1) := Int.mul_nonneg h0 (by omega)
    have h2 : (kB - 1) * (kB + 1) = kB * kB - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    omega
  constructor <;> omega

/-- **Theorem 2b (Exact `k_B = 2` Edmonds-Bernstein Bound `F(2) <= 3`)**:
    At `k_B = 2` the scalar constant is `3`; this declaration proves only the
    arithmetic identity, not Edmonds' matching-polytope theorem. -/
theorem furedi_bernstein_k2 :
    2 * (2 * 2 - 2 + 1) = 3 * 2 ∧ (3 : Int) * 4 = 6 * 2 := by
  decide

/-! ## Section 3: Exact Ancilla-Free `k_C^eff = 1` Ceiling -/

/-- **Theorem 3 (Ancilla-Free `k_C^eff = 1` Spread-vs-Norm Bound)**:
    For any list of real (modeled over `Int`) eigenvalue intervals `[b_i, a_i]`
    with `b_i <= a_i`, the half-sum of spreads `(1/2) sum (a_i - b_i)` is bounded
    by `max(|sum a_i|, |sum b_i|) = ||H_C||`. Cleared of the factor `2`:
    `sum (a_i - b_i) <= 2 * max(|sum a_i|, |sum b_i|)`.
    This is the scalar spectral-spread inequality used in the ancilla-free
    commutator proof; the operator argument is not formalized here. -/
theorem ancilla_free_spread_bound (A B : Int) (_h : B <= A) :
    (A - B <= 2 * A ∨ A - B <= -2 * A) ∨ (A - B <= 2 * B ∨ A - B <= -2 * B) := by
  by_cases h1 : 0 <= A + B
  · left; left; omega
  · right; right; omega

/-! ## Section 4: Zero-Axiom `K_4` Clifford Algebra & Exact Ratio Certificate -/

/-- Pauli index: `0 = I`, `1 = X`, `2 = Y`, `3 = Z`.
    Two single-qubit Paulis anticommute iff both are nonzero and distinct. -/
def pauliAnti (p q : Nat) : Nat :=
  if p != 0 && q != 0 && p != q then 1 else 0

/-- Mathew's noncommuting star `P_a^NC` on `K_4` (`4` vertices, `6` edges:
    `0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3)`). -/
def starK4 (a e : Nat) : Nat :=
  let (u, v) := match e with
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
    | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
  if u == a then 1 else if v == a then 3 else 0

/-- Parity of anticommuting edge sites between star `a` and star `b` on `K_4`. -/
def starAntiCountK4 (a b : Nat) : Nat :=
  pauliAnti (starK4 a 0) (starK4 b 0) +
  pauliAnti (starK4 a 1) (starK4 b 1) +
  pauliAnti (starK4 a 2) (starK4 b 2) +
  pauliAnti (starK4 a 3) (starK4 b 3) +
  pauliAnti (starK4 a 4) (starK4 b 4) +
  pauliAnti (starK4 a 5) (starK4 b 5)

/-- **Theorem 4 (Zero-Axiom `K_4` Pairwise Anticommutation & Support/Pauli-Parity Certificate)**:
    Verifies directly in the Lean 4 kernel (0 axioms) that:
    1. Every star `P_a^NC` on `K_4` has support weight exactly `k_B = 3`;
    2. Every edge belongs to exactly `g_B = 2` stars;
    3. Every distinct pair `a != b` of stars anticommutes (`starAntiCountK4 a b % 2 = 1`);
    4. Each matching edge `e in {0, 5}` (`Y_e` = Pauli `2`) anticommutes with exactly
       `2` stars (`0, 1` for edge `0`; `2, 3` for edge `5`). -/
theorem cert_po4_k4_algebra :
    -- 1. Every star has weight k_B = 3
    (∀ a : Fin 4,
      (if starK4 a.val 0 != 0 then 1 else 0) +
      (if starK4 a.val 1 != 0 then 1 else 0) +
      (if starK4 a.val 2 != 0 then 1 else 0) +
      (if starK4 a.val 3 != 0 then 1 else 0) +
      (if starK4 a.val 4 != 0 then 1 else 0) +
      (if starK4 a.val 5 != 0 then 1 else 0) = 3) ∧
    -- 2. Every edge has degree g_B = 2
    (∀ e : Fin 6,
      (if starK4 0 e.val != 0 then 1 else 0) +
      (if starK4 1 e.val != 0 then 1 else 0) +
      (if starK4 2 e.val != 0 then 1 else 0) +
      (if starK4 3 e.val != 0 then 1 else 0) = 2) ∧
    -- 3. All distinct pairs anticommute
    (∀ a : Fin 4, ∀ b : Fin 4, a ≠ b → starAntiCountK4 a.val b.val % 2 = 1) ∧
    -- 4. Matching edges 0 and 5 each anticommute with exactly 2 stars under Y (2)
    (pauliAnti (starK4 0 0) 2 + pauliAnti (starK4 1 0) 2 +
     pauliAnti (starK4 2 0) 2 + pauliAnti (starK4 3 0) 2 = 2) ∧
    (pauliAnti (starK4 0 5) 2 + pauliAnti (starK4 1 5) 2 +
     pauliAnti (starK4 2 5) 2 + pauliAnti (starK4 3 5) 2 = 2) := by
  decide

end PO4BatteryLocality

-- Axiom audit of all top-level theorems:
#print axioms PO4BatteryLocality.intersecting_weight_monotone
#print axioms PO4BatteryLocality.quad_disc_id
#print axioms PO4BatteryLocality.sq_nonneg_int
#print axioms PO4BatteryLocality.anticommuting_discriminant_identity
#print axioms PO4BatteryLocality.anticommuting_norm_ceiling
#print axioms PO4BatteryLocality.anticommuting_uniform_saturation
#print axioms PO4BatteryLocality.anticommuting_bracketing_strict
#print axioms PO4BatteryLocality.furedi_bernstein_sharpening
#print axioms PO4BatteryLocality.furedi_bernstein_k2
#print axioms PO4BatteryLocality.ancilla_free_spread_bound
#print axioms PO4BatteryLocality.cert_po4_k4_algebra
