import OddMoments.OrderedField
import OddMoments.HermiteCD

/-!
# Theorem 1a & 1b: Global Strict Hyperbolicity of Morin–McDonald at `M = 5` & Sharp `η = 1` Rigidity

Proves the complete `M = 5` (`n = 3`) hyperbolicity dichotomy for Bandopadhyay's interpolated
realizability-interior family `C_{η,3}` (arXiv:2606.26032v2) and the Morin–McDonald closure (`η = 1`):

1. **Theorem 1a (`theorem1a_morin_mcdonald_M5_globally_strictly_hyperbolic`)**:
   For EVERY realizable standardized state `(a1, a2 ∈ F, b2 > 0)` (covering every realizable
   moment vector `U ∈ F⁶` with `H₂(U) ≻ 0` by exact affine covariance), the Morin–McDonald
   characteristic polynomial `P_MM_M5 a1 a2 b2` has **6 strictly ordered, pairwise distinct real roots**
   interlacing the roots `r₀ < s₀ < r₁ < s₁ < r₂` of `p₃` and `p₂`:
   - At both roots `s` of `p₂`: `P_MM(s) = 2 b₂² s² > 0` identically.
   - At all three roots `r` of `p₃`: `P_MM(r) = -D_MM(r) < 0` identically, proved via an exact
     3-case sum-of-squares identity on `2 r² D_MM(r)`.
2. **Theorem 1b (`theorem1b_eta_lt_one_not_hyperbolic`)**:
   For EVERY `η < 1`, on the explicit symmetric realizable ray `U(r) = (1, 0, 1, 0, 2 r³ + 1, 0)`
   (`H₂(U(r)) ≻ 0` for all `r > 0`), choosing `r = absMax 2 (2 / (1 - η)) + 1 > 0` forces
   `Q_η(0) = 2(1 - η) r⁵ - 2 η r³ - 5(1 - η) r² - η > 0`, which contradicts any factorization
   into 3 nonnegative `μ = λ²` roots (proving a purely imaginary eigenvalue pair).
-/

namespace OddMoments

section M5Algebra

variable {F : Type} [OrdField F]

def p2_M5 (a1 : F) : Poly F := [-1, -a1, 1]

def p3_M5 (a1 a2 b2 : F) : Poly F := [a2, a1 * a2 - 1 - b2, -(a1 + a2), 1]

theorem eval_p2_M5 (a1 x : F) :
    evalPoly (p2_M5 a1) x = x * x - a1 * x - 1 := by
  unfold p2_M5
  simp only [evalPoly, mul_zero', add_zero', mul_one', OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
  ac_rfl

theorem eval_p3_M5 (a1 a2 b2 x : F) :
    evalPoly (p3_M5 a1 a2 b2) x = (x - a2) * evalPoly (p2_M5 a1) x - b2 * x := by
  rw [eval_p2_M5]
  unfold p3_M5
  simp only [evalPoly, mul_zero', add_zero', mul_one', OrdField.sub_eq_add_neg,
    OrdField.left_distrib, right_distrib', neg_mul', mul_neg', neg_add', neg_neg']
  have h2 : x * (x * a1) = x * (a1 * x) := by ac_rfl
  have h3 : x * (x * a2) = a2 * (x * x) := by ac_rfl
  have h4 : x * (a1 * a2) = a2 * (a1 * x) := by ac_rfl
  have h5 : x * b2 = b2 * x := OrdField.mul_comm x b2
  rw [h2, h3, h4, h5]; ac_rfl

/-- Exact doubled derivative polynomial `2 * D_MM(a1, a2, b2; x)` of the `M = 5` Morin–McDonald margin. -/
def twoD_MM_M5 (a1 a2 b2 : F) : Poly F :=
  let d0 := a1 * a1 - 2 * (a2 * a2) + 2 * b2 + 2
  let d1 := 2 * (a1 * a1 * a1) - 4 * (a1 * (a2 * a2)) + 2 * a1 + 10 * (a2 * b2) + 4 * a2
  let d2 := a1 * a1 * a1 * a1 - 2 * (a1 * a1 * (a2 * a2)) - 2 * (a1 * a1 * b2) - 4 * (a1 * a1) +
            10 * (a1 * a2 * b2) + 8 * (a1 * a2) + 4 * (a2 * a2) - 2 * (b2 * b2) - 6 * b2 - 4
  let d3 := -(4 * (a1 * a1 * a1)) + 4 * (a1 * a1 * a2) + 4 * (a1 * (a2 * a2)) -
            2 * (a1 * b2) - 10 * (a2 * b2) - 8 * a2
  let d4 := 5 * (a1 * a1) - 8 * (a1 * a2) - 2 * (a2 * a2) + 4 * b2 + 2
  let d5 := -(2 * a1) + 4 * a2
  [d0, d1, d2, d3, d4, d5]

/-- Exact Morin–McDonald `M = 5` characteristic polynomial `P_MM(x) = p₃(x)² - D_MM(x)`. -/
def P_MM_M5 (a1 a2 b2 : F) : Poly F :=
  polySub (polyMul (p3_M5 a1 a2 b2) (p3_M5 a1 a2 b2)) (polyScale (1 / 2) (twoD_MM_M5 a1 a2 b2))

theorem eval_P_MM_M5 (a1 a2 b2 x : F) :
    evalPoly (P_MM_M5 a1 a2 b2) x =
      evalPoly (p3_M5 a1 a2 b2) x * evalPoly (p3_M5 a1 a2 b2) x -
      (1 / 2) * evalPoly (twoD_MM_M5 a1 a2 b2) x := by
  unfold P_MM_M5
  rw [evalPoly_sub, evalPoly_mul, evalPoly_scale]

def Q_D_p2 (a1 a2 b2 : F) : Poly F :=
  let q0 := -(a1 * a1) + 2 * (a2 * a2) - 2 * (b2 * b2) - 2 * b2 - 2
  let q1 := -(a1 * a1 * a1) + 2 * (a1 * (a2 * a2)) + 2 * (a1 * b2) - 10 * (a2 * b2) - 4 * a2
  let q2 := 3 * (a1 * a1) - 4 * (a1 * a2) - 2 * (a2 * a2) + 4 * b2 + 2
  let q3 := -(2 * a1) + 4 * a2
  [q0, q1, q2, q3]

/-- Exact polynomial identity: `2 D_MM(x) = p₂(x) · Q_D_p2(x) - 2 b₂² (a₁ x + 1)`. -/
theorem twoD_MM_mod_p2 (a1 a2 b2 x : F) :
    evalPoly (twoD_MM_M5 a1 a2 b2) x =
      evalPoly (p2_M5 a1) x * evalPoly (Q_D_p2 a1 a2 b2) x - 2 * (b2 * b2) * (a1 * x + 1) := by
  let q0 := -(a1 * a1) + 2 * (a2 * a2) - 2 * (b2 * b2) - 2 * b2 - 2
  let q1 := -(a1 * a1 * a1) + 2 * (a1 * (a2 * a2)) + 2 * (a1 * b2) - 10 * (a2 * b2) - 4 * a2
  let q2 := 3 * (a1 * a1) - 4 * (a1 * a2) - 2 * (a2 * a2) + 4 * b2 + 2
  let q3 := -(2 * a1) + 4 * a2
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
  have h5 : (5 : F) = 3 + 2 := by change natCast (3 + 2) = natCast 3 + natCast 2; exact natCast_add 3 2
  have h6 : (6 : F) = 4 + 2 := by change natCast (4 + 2) = natCast 4 + natCast 2; exact natCast_add 4 2
  have h8 : (8 : F) = 4 + 4 := by change natCast (4 + 4) = natCast 4 + natCast 4; exact natCast_add 4 4
  have hc0 : -q0 - 2 * (b2 * b2) = a1 * a1 - 2 * (a2 * a2) + 2 * b2 + 2 := by
    unfold q0; simp only [OrdField.sub_eq_add_neg, neg_add', neg_neg']
    have hcancel : 2 * (b2 * b2) + -(2 * (b2 * b2)) = 0 := OrdField.add_neg_cancel _
    calc a1 * a1 + -(2 * (a2 * a2)) + 2 * (b2 * b2) + 2 * b2 + 2 + -(2 * (b2 * b2))
        = a1 * a1 + -(2 * (a2 * a2)) + 2 * b2 + 2 + (2 * (b2 * b2) + -(2 * (b2 * b2))) := by ac_rfl
      _ = _ := by rw [hcancel, add_zero']
  have hc1 : -(a1 * q0) - q1 - 2 * (b2 * b2) * a1 =
      2 * (a1 * a1 * a1) - 4 * (a1 * (a2 * a2)) + 2 * a1 + 10 * (a2 * b2) + 4 * a2 := by
    unfold q0 q1; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', neg_add', neg_neg']
    have m1 : a1 * (a1 * a1) = a1 * a1 * a1 := by ac_rfl
    have m2 : a1 * (2 * (a2 * a2)) = 2 * (a1 * (a2 * a2)) := by ac_rfl
    have m3 : a1 * (2 * (b2 * b2)) = 2 * (b2 * b2) * a1 := by ac_rfl
    have m4 : a1 * (2 * b2) = 2 * (a1 * b2) := by ac_rfl
    have m5 : a1 * 2 = 2 * a1 := OrdField.mul_comm _ _
    rw [m1, m2, m3, m4, m5]
    have c1 : a1 * a1 * a1 + a1 * a1 * a1 = 2 * (a1 * a1 * a1) := by
      rw [h2, right_distrib', OrdField.one_mul]
    have c2 : -(2 * (a1 * (a2 * a2))) + -(2 * (a1 * (a2 * a2))) = -(4 * (a1 * (a2 * a2))) := by
      rw [h4, right_distrib', neg_add']
    have k1 : 2 * (b2 * b2) * a1 + -(2 * (b2 * b2) * a1) = 0 := OrdField.add_neg_cancel _
    have k2 : 2 * (a1 * b2) + -(2 * (a1 * b2)) = 0 := OrdField.add_neg_cancel _
    calc _ = (a1 * a1 * a1 + a1 * a1 * a1) + (-(2 * (a1 * (a2 * a2))) + -(2 * (a1 * (a2 * a2)))) +
              2 * a1 + 10 * (a2 * b2) + 4 * a2 +
              ((2 * (b2 * b2) * a1 + -(2 * (b2 * b2) * a1)) + (2 * (a1 * b2) + -(2 * (a1 * b2)))) := by ac_rfl
      _ = _ := by rw [c1, c2, k1, k2, OrdField.zero_add, add_zero']
  have hc2 : q0 - a1 * q1 - q2 =
      a1 * a1 * a1 * a1 - 2 * (a1 * a1 * (a2 * a2)) - 2 * (a1 * a1 * b2) - 4 * (a1 * a1) +
      10 * (a1 * a2 * b2) + 8 * (a1 * a2) + 4 * (a2 * a2) - 2 * (b2 * b2) - 6 * b2 - 4 := by
    unfold q0 q1 q2; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', neg_add', neg_neg']
    have m1 : a1 * (a1 * a1 * a1) = a1 * a1 * a1 * a1 := by ac_rfl
    have m2 : a1 * (2 * (a1 * (a2 * a2))) = 2 * (a1 * a1 * (a2 * a2)) := by ac_rfl
    have m3 : a1 * (2 * (a1 * b2)) = 2 * (a1 * a1 * b2) := by ac_rfl
    have m4 : a1 * (10 * (a2 * b2)) = 10 * (a1 * a2 * b2) := by ac_rfl
    have m5 : a1 * (4 * a2) = 4 * (a1 * a2) := by ac_rfl
    rw [m1, m2, m3, m4, m5]
    have c_a1sq : -(a1 * a1) + -(3 * (a1 * a1)) = -(4 * (a1 * a1)) := by
      have h31 : (4 : F) = 1 + 3 := by change natCast (1 + 3) = 1 + natCast 3; rw [natCast_add, natCast_one]
      rw [h31, right_distrib', OrdField.one_mul, neg_add']
    have c_a1a2 : 4 * (a1 * a2) + 4 * (a1 * a2) = 8 * (a1 * a2) := by rw [h8, right_distrib']
    have c_a2sq : 2 * (a2 * a2) + 2 * (a2 * a2) = 4 * (a2 * a2) := by rw [h4, right_distrib']
    have c_b2 : -(2 * b2) + -(4 * b2) = -(6 * b2) := by rw [h6, right_distrib', neg_add', OrdField.add_comm]
    have c_const : -(2 : F) + -2 = -4 := by rw [h4, neg_add']
    calc _ = a1 * a1 * a1 * a1 + -(2 * (a1 * a1 * (a2 * a2))) + -(2 * (a1 * a1 * b2)) +
              (-(a1 * a1) + -(3 * (a1 * a1))) + 10 * (a1 * a2 * b2) +
              (4 * (a1 * a2) + 4 * (a1 * a2)) + (2 * (a2 * a2) + 2 * (a2 * a2)) +
              -(2 * (b2 * b2)) + (-(2 * b2) + -(4 * b2)) + (-(2 : F) + -2) := by ac_rfl
      _ = _ := by rw [c_a1sq, c_a1a2, c_a2sq, c_b2, c_const]
  have hc3 : q1 - a1 * q2 - q3 =
      -(4 * (a1 * a1 * a1)) + 4 * (a1 * a1 * a2) + 4 * (a1 * (a2 * a2)) -
      2 * (a1 * b2) - 10 * (a2 * b2) - 8 * a2 := by
    unfold q1 q2 q3; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', neg_add', neg_neg']
    have m1 : a1 * (3 * (a1 * a1)) = 3 * (a1 * a1 * a1) := by ac_rfl
    have m2 : a1 * (4 * (a1 * a2)) = 4 * (a1 * a1 * a2) := by ac_rfl
    have m3 : a1 * (2 * (a2 * a2)) = 2 * (a1 * (a2 * a2)) := by ac_rfl
    have m4 : a1 * (4 * b2) = 4 * (a1 * b2) := by ac_rfl
    have m5 : a1 * 2 = 2 * a1 := OrdField.mul_comm _ _
    rw [m1, m2, m3, m4, m5]
    have c1 : -(a1 * a1 * a1) + -(3 * (a1 * a1 * a1)) = -(4 * (a1 * a1 * a1)) := by
      have h13 : (4 : F) = 1 + 3 := by change natCast (1 + 3) = 1 + natCast 3; rw [natCast_add, natCast_one]
      rw [h13, right_distrib', OrdField.one_mul, neg_add']
    have c2 : 2 * (a1 * (a2 * a2)) + 2 * (a1 * (a2 * a2)) = 4 * (a1 * (a2 * a2)) := by rw [h4, right_distrib']
    have c3 : 2 * (a1 * b2) + -(4 * (a1 * b2)) = -(2 * (a1 * b2)) := by
      rw [h4, right_distrib', neg_add', ← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add]
    have c4 : -(4 * a2) + -(4 * a2) = -(8 * a2) := by rw [h8, right_distrib', neg_add']
    have c5 : -(2 * a1) + 2 * a1 = 0 := by rw [OrdField.add_comm, OrdField.add_neg_cancel]
    calc _ = (-(a1 * a1 * a1) + -(3 * (a1 * a1 * a1))) + 4 * (a1 * a1 * a2) +
              (2 * (a1 * (a2 * a2)) + 2 * (a1 * (a2 * a2))) +
              (2 * (a1 * b2) + -(4 * (a1 * b2))) + -(10 * (a2 * b2)) +
              (-(4 * a2) + -(4 * a2)) + (-(2 * a1) + 2 * a1) := by ac_rfl
      _ = _ := by rw [c1, c2, c3, c4, c5, add_zero']
  have hc4 : q2 - a1 * q3 = 5 * (a1 * a1) - 8 * (a1 * a2) - 2 * (a2 * a2) + 4 * b2 + 2 := by
    unfold q2 q3; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', neg_add', neg_neg']
    have m1 : a1 * (2 * a1) = 2 * (a1 * a1) := by ac_rfl
    have m2 : a1 * (4 * a2) = 4 * (a1 * a2) := by ac_rfl
    rw [m1, m2]
    have c1 : 3 * (a1 * a1) + 2 * (a1 * a1) = 5 * (a1 * a1) := by rw [h5, right_distrib']
    have c2 : -(4 * (a1 * a2)) + -(4 * (a1 * a2)) = -(8 * (a1 * a2)) := by rw [h8, right_distrib', neg_add']
    calc _ = (3 * (a1 * a1) + 2 * (a1 * a1)) + (-(4 * (a1 * a2)) + -(4 * (a1 * a2))) +
              -(2 * (a2 * a2)) + 4 * b2 + 2 := by ac_rfl
      _ = _ := by rw [c1, c2]
  rw [eval_p2_M5]
  unfold twoD_MM_M5 Q_D_p2
  change evalPoly [a1 * a1 - 2 * (a2 * a2) + 2 * b2 + 2,
      2 * (a1 * a1 * a1) - 4 * (a1 * (a2 * a2)) + 2 * a1 + 10 * (a2 * b2) + 4 * a2,
      a1 * a1 * a1 * a1 - 2 * (a1 * a1 * (a2 * a2)) - 2 * (a1 * a1 * b2) - 4 * (a1 * a1) +
        10 * (a1 * a2 * b2) + 8 * (a1 * a2) + 4 * (a2 * a2) - 2 * (b2 * b2) - 6 * b2 - 4,
      -(4 * (a1 * a1 * a1)) + 4 * (a1 * a1 * a2) + 4 * (a1 * (a2 * a2)) - 2 * (a1 * b2) - 10 * (a2 * b2) - 8 * a2,
      5 * (a1 * a1) - 8 * (a1 * a2) - 2 * (a2 * a2) + 4 * b2 + 2,
      q3] x =
    (x * x - a1 * x - 1) * evalPoly [q0, q1, q2, q3] x - 2 * (b2 * b2) * (a1 * x + 1)
  rw [← hc0, ← hc1, ← hc2, ← hc3, ← hc4]
  have hhorner : ∀ (A0 A1 A2 A3 C : F),
      evalPoly [-A0 - C, -(a1 * A0) - A1 - C * a1, A0 - a1 * A1 - A2, A1 - a1 * A2 - A3, A2 - a1 * A3, A3] x =
      (x * x - a1 * x - 1) * evalPoly [A0, A1, A2, A3] x - C * (a1 * x + 1) := by
    intro A0 A1 A2 A3 C
    simp only [evalPoly, mul_zero', add_zero', OrdField.sub_eq_add_neg, OrdField.left_distrib,
      right_distrib', mul_neg', neg_mul', neg_add', OrdField.one_mul, mul_one']
    have e1 : x * (C * a1) = C * (a1 * x) := by ac_rfl
    have e2 : x * (a1 * A0) = a1 * x * A0 := by ac_rfl
    have e3 : x * (x * A0) = x * x * A0 := by ac_rfl
    have e4 : x * (x * (a1 * A1)) = a1 * x * (x * A1) := by ac_rfl
    have e5 : x * (x * (x * A1)) = x * x * (x * A1) := by ac_rfl
    have e6 : x * (x * (x * (a1 * A2))) = a1 * x * (x * (x * A2)) := by ac_rfl
    have e7 : x * (x * (x * (x * A2))) = x * x * (x * (x * A2)) := by ac_rfl
    have e8 : x * (x * (x * (x * (a1 * A3)))) = a1 * x * (x * (x * (x * A3))) := by ac_rfl
    have e9 : x * (x * (x * (x * (x * A3)))) = x * x * (x * (x * (x * A3))) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; ac_rfl
  exact hhorner q0 q1 q2 q3 (2 * (b2 * b2))

/-- **Key Sign Lemma 1**: At both roots `s` of `p₂(s) = 0`, `P_MM_M5(s) = 2 b₂² s² > 0`. -/
theorem P_MM_M5_pos_at_p2_root {a1 a2 b2 s : F} (hb2 : 0 < b2)
    (hs : evalPoly (p2_M5 a1) s = 0) :
    0 < evalPoly (P_MM_M5 a1 a2 b2) s := by
  have hs_sq : a1 * s + 1 = s * s := by
    rw [eval_p2_M5] at hs
    have h1 := congrArg (· + (a1 * s + 1)) hs
    rw [OrdField.zero_add, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg] at h1
    have h2 : s * s + -(a1 * s) + -1 + (a1 * s + 1) = s * s := by
      calc s * s + -(a1 * s) + -1 + (a1 * s + 1)
          = s * s + (a1 * s + -(a1 * s)) + (1 + -1) := by ac_rfl
        _ = s * s := by rw [OrdField.add_neg_cancel, OrdField.add_neg_cancel, add_zero', add_zero']
    rw [h2] at h1; exact h1.symm
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, mul_zero', mul_zero', OrdField.zero_add] at hs_sq
    exact ne_of_gt' OrdField.zero_lt_one hs_sq
  have hp3_s : evalPoly (p3_M5 a1 a2 b2) s = -(b2 * s) := by
    rw [eval_p3_M5, hs, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add]
  have h2D_s : evalPoly (twoD_MM_M5 a1 a2 b2) s = -(2 * (b2 * b2) * (s * s)) := by
    rw [twoD_MM_mod_p2, hs, zero_mul', OrdField.sub_eq_add_neg, OrdField.zero_add, hs_sq]
  rw [eval_P_MM_M5, hp3_s, h2D_s, neg_mul_neg']
  have hhalf : (1 / 2 : F) * -(2 * (b2 * b2) * (s * s)) = -((b2 * b2) * (s * s)) := by
    have h2ne : (2 : F) ≠ 0 := ne_of_gt' (pos_of_natCast_succ 1)
    rw [mul_neg', ← OrdField.mul_assoc (1 / 2 : F), ← OrdField.mul_assoc (1 / 2 : F) 2,
        div_mul_cancel' h2ne, OrdField.one_mul]
  rw [hhalf, OrdField.sub_eq_add_neg, neg_neg']
  have hprod : (b2 * s) * (b2 * s) = (b2 * b2) * (s * s) := by ac_rfl
  rw [hprod]
  have hpos : 0 < (b2 * b2) * (s * s) := OrdField.mul_pos (OrdField.mul_pos hb2 hb2) (sq_pos_of_ne_zero' hs_ne)
  exact add_pos' hpos hpos

/-- Helper: exact algebraic identity for `R * (2 D_MM(r))` in terms of `A = a1 * r`, `B = a2 * r`, `R = r²`, `X = b2 * r²`. -/
private theorem twoD_MM_scaled_ABRX (a1 a2 b2 r : F) :
    let A := a1 * r
    let B := a2 * r
    let R := r * r
    let X := b2 * R
    let y := R - 1 - A
    R * evalPoly (twoD_MM_M5 a1 a2 b2) r =
      -(2 * (B * y) * (B * y)) + (4 * R * y - 10 * X) * (B * y) -
      2 * (X * X) + 2 * X * y * (2 * R + A - 1) + (y * y) * (A * A - 2 * A * R + 2 * R) := by
  intro A B R X y
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
  have h5 : (5 : F) = 4 + 1 := by change natCast (4 + 1) = natCast 4 + 1; rw [natCast_add, natCast_one]
  have h6 : (6 : F) = 4 + 2 := by change natCast (4 + 2) = natCast 4 + natCast 2; exact natCast_add 4 2
  have h8 : (8 : F) = 4 + 4 := by change natCast (4 + 4) = natCast 4 + natCast 4; exact natCast_add 4 4
  -- Sub-identity 1: coeff of B^2
  have hB2 : (-(2 : F) - 4 * A - 2 * (A * A) + 4 * R + 4 * (A * R) - 2 * (R * R)) * (B * B) =
      -(2 * (B * y) * (B * y)) := by
    have h1 : -(2 : F) - 4 * A - 2 * (A * A) + 4 * R + 4 * (A * R) - 2 * (R * R) = -(2 * (y * y)) := by
      unfold y; rw [h4, h2]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
        mul_neg', neg_mul', neg_add', neg_neg', OrdField.one_mul, mul_one']
      ac_rfl
    rw [h1, neg_mul']; congr 1; ac_rfl
  -- Sub-identity 2: coeff of B
  have hB1 : (10 * X + 4 * R + 10 * (A * X) + 8 * (A * R) + 4 * (A * A * R) -
      10 * (X * R) - 8 * (R * R) - 8 * (A * R * R) + 4 * (R * R * R)) * B =
      (4 * R * y - 10 * X) * (B * y) := by
    have h1 : 10 * X + 4 * R + 10 * (A * X) + 8 * (A * R) + 4 * (A * A * R) -
        10 * (X * R) - 8 * (R * R) - 8 * (A * R * R) + 4 * (R * R * R) =
        4 * R * (y * y) - 10 * X * y := by
      unfold y; rw [h8]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
        mul_neg', neg_mul', neg_add', neg_neg', OrdField.one_mul, mul_one']
      have m1 : 4 * R * (R * R) = 4 * (R * R * R) := by ac_rfl
      have m2 : 4 * R * (R * A) = 4 * (A * R * R) := by ac_rfl
      have m3 : 4 * R * (A * R) = 4 * (A * R * R) := by ac_rfl
      have m4 : 4 * R * (A * A) = 4 * (A * A * R) := by ac_rfl
      have m5 : 4 * R * R = 4 * (R * R) := by ac_rfl
      have m6 : 4 * R * A = 4 * (A * R) := by ac_rfl
      have m7 : 10 * X * R = 10 * (X * R) := by ac_rfl
      have m8 : 10 * X * A = 10 * (A * X) := by ac_rfl
      rw [m1, m2, m3, m4, m5, m6, m7, m8]; ac_rfl
    rw [h1]
    simp only [OrdField.sub_eq_add_neg, right_distrib', neg_mul']
    congr 1; ac_rfl; congr 1; ac_rfl
  -- Sub-identity 3: X^1 part of B^0
  have hX1 : 2 * X - 2 * (A * A * X) - 6 * (X * R) - 2 * (A * X * R) + 4 * (X * R * R) =
      2 * X * y * (2 * R + A - 1) := by
    unfold y; rw [h6, h4, h2]
    simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
      mul_neg', neg_mul', neg_add', neg_neg', OrdField.one_mul, mul_one']
    have k1 : X * R * A + -(X * R * A) = 0 := OrdField.add_neg_cancel _
    have k2 : X * A + -(X * A) = 0 := OrdField.add_neg_cancel _
    -- Expand 2*X*(R - 1 - A)*(2*R + A - 1) cleanly:
    have e1 : X * (R * R) = X * R * R := by ac_rfl
    have e2 : X * (A * A) = A * A * X := by ac_rfl
    have e3 : X * (A * R) = A * X * R := by ac_rfl
    have e4 : X * (R * A) = A * X * R := by ac_rfl
    have e5 : A * A * X = A * A * X := rfl
    have p1 : (X + X) * R * (R + R) = X * R * R + X * R * R + (X * R * R + X * R * R) := by
      simp only [OrdField.left_distrib, right_distrib']
    have p2 : (X + X) * R * A = A * X * R + A * X * R := by
      simp only [right_distrib']; congr 1 <;> ac_rfl
    have p3 : (X + X) * A * (R + R) = A * X * R + A * X * R + (A * X * R + A * X * R) := by
      simp only [OrdField.left_distrib, right_distrib']; ac_rfl
    have p4 : (X + X) * A * A = A * A * X + A * A * X := by
      simp only [right_distrib']; congr 1 <;> ac_rfl
    have p5 : (X + X) * (R + R) = X * R + X * R + (X * R + X * R) := by
      simp only [OrdField.left_distrib, right_distrib']
    have p6 : (X + X) * R = X * R + X * R := right_distrib' _ _ _
    have p7 : (X + X) * A = X * A + X * A := right_distrib' _ _ _
    try rw [p1]
    try rw [p2]
    try rw [p3]
    try rw [p4]
    try rw [p5]
    try rw [p6]
    try rw [p7]
    have kAR : A * X * R + -(A * X * R) = 0 := OrdField.add_neg_cancel _
    calc _ = (X + X) + (-(A * A * X) + -(A * A * X)) +
              (-(X * R) + -(X * R) + (-(X * R) + -(X * R)) + (-(X * R) + -(X * R))) +
              (-(A * X * R) + -(A * X * R)) +
              (X * R * R + X * R * R + (X * R * R + X * R * R)) +
              ((A * X * R + -(A * X * R)) + (A * X * R + -(A * X * R)) +
               (X * A + -(X * A)) + (X * A + -(X * A))) := by
            rw [kAR, k2, OrdField.zero_add, OrdField.zero_add, OrdField.zero_add, add_zero']
      _ = _ := by ac_rfl
  -- Sub-identity 4: X^0 part of B^0
  have hX0 : A * A + 2 * R + 2 * (A * A * A) + 2 * (A * R) + A * A * A * A -
      4 * (A * A * R) - 4 * (R * R) - 4 * (A * A * A * R) + 5 * (A * A * R * R) +
      2 * (R * R * R) - 2 * (A * R * R * R) =
      (y * y) * (A * A - 2 * A * R + 2 * R) := by
    unfold y
    have hy2 : (R - 1 - A) * (R - 1 - A) = R * R + 1 + A * A - 2 * R - 2 * (A * R) + 2 * A := by
      rw [h2]; simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
        mul_neg', neg_mul', neg_add', neg_neg', OrdField.one_mul, mul_one']
      have m : R * A = A * R := OrdField.mul_comm _ _
      rw [m]; ac_rfl
    rw [hy2, h5, h4, h2]
    simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
      mul_neg', neg_mul', neg_add', neg_neg', OrdField.one_mul]
    -- Cancel identical ± monomials!
    have c1 : R * R * (A * R) + -(R * R * (A * R)) = 0 := OrdField.add_neg_cancel _
    have c2 : R * R * R + -(R * R * R) = 0 := OrdField.add_neg_cancel _
    have c3 : A * R + -(A * R) = 0 := OrdField.add_neg_cancel _
    have c4 : A * A * R + -(A * A * R) = 0 := OrdField.add_neg_cancel _
    have c5 : A * A * A + -(A * A * A) = 0 := OrdField.add_neg_cancel _
    -- Normalize products to canonical monomials:
    have n1 : R * R * (A * A) = A * A * R * R := by ac_rfl
    have n2 : R * R * (A * R) = A * R * R * R := by ac_rfl
    have n3 : R * R * R = R * R * R := rfl
    have n4 : A * A * (A * A) = A * A * A * A := by ac_rfl
    have n5 : A * A * (A * R) = A * A * A * R := by ac_rfl
    have n6 : R * (A * A) = A * A * R := by ac_rfl
    have n7 : R * (A * R) = A * R * R := by ac_rfl
    have n8 : A * R * (A * A) = A * A * A * R := by ac_rfl
    have n9 : A * R * (A * R) = A * A * R * R := by ac_rfl
    have n10 : A * R * R = A * R * R := rfl
    have n11 : A * (A * A) = A * A * A := by ac_rfl
    have n12 : A * (A * R) = A * A * R := by ac_rfl
    rw [n1, n2, n4, n5, n6, n7, n8, n9, n11, n12]
    have kARR : A * R * R + -(A * R * R) = 0 := OrdField.add_neg_cancel _
    have kAAR : A * A * R + -(A * A * R) = 0 := OrdField.add_neg_cancel _
    have kARRR : A * R * R * R + -(A * R * R * R) = 0 := OrdField.add_neg_cancel _
    have kRRR : R * R * R + -(R * R * R) = 0 := OrdField.add_neg_cancel _
    -- Wait: check exact monomial counts on RHS:
    -- R^2*A^2 (1) + 4*A^2*R^2 (from -2AR * -2AR) = 5 A^2 R^2!
    -- -2*A*R^3 (from R^2 * -2AR) + 0 = -2 A R^3!
    -- +2*R^3 (from R^2 * 2R) = +2 R^3!
    -- A^2 (from 1*A^2) = A^2!
    -- -2*AR (from 1*-2AR) + 4*AR (from 2A*2R) = +2 AR!
    -- +2R (from 1*2R) = +2R!
    -- A^4 (from A^2*A^2) = A^4!
    -- -2*A^3*R (from A^2*-2AR) - 2*A^3*R (from -2AR*A^2) = -4 A^3 R!
    -- +2*A^2*R (from A^2*2R) - 2*A^2*R (from -2R*A^2) - 4*A^2*R (from 2A*-2AR) = -4 A^2 R!
    -- +4*A*R^2 (from -2R*-2AR) - 4*A*R^2 (from -2AR*2R) = 0!
    -- -4*R^2 (from -2R*2R) = -4 R^2!
    -- +2*A^3 (from 2A*A^2) = +2 A^3!
    have hRHS_clean :
        A * A * R * R + A * A + A * A * A * A + (-(A * A * R) + -(A * A * R)) +
        (-(A * A * A * R) + -(A * A * A * R)) + (A * A * A + A * A * A) +
        (-(A * R * R * R + A * R * R * R) + -(A * R + A * R) +
         (-(A * A * A * R + A * A * A * R)) + (A * R * R + A * R * R + (A * R * R + A * R * R)) +
         (A * A * R * R + A * A * R * R + (A * A * R * R + A * A * R * R)) +
         (-(A * A * R + A * A * R) + -(A * A * R + A * A * R))) +
        (R * R * R + R * R * R + (R + R) + (A * A * R + A * A * R) +
         (-(R * R + R * R) + -(R * R + R * R)) +
         (-(A * R * R + A * R * R) + -(A * R * R + A * R * R)) +
         (A * R + A * R + (A * R + A * R))) =
        A * A + (R + R) + (A * A * A + A * A * A) + (A * R + A * R) + A * A * A * A +
        (-(A * A * R) + -(A * A * R) + (-(A * A * R) + -(A * A * R))) +
        (-(R * R) + -(R * R) + (-(R * R) + -(R * R))) +
        (-(A * A * A * R) + -(A * A * A * R) + (-(A * A * A * R) + -(A * A * A * R))) +
        (A * A * R * R + A * A * R * R + (A * A * R * R + A * A * R * R) + A * A * R * R) +
        (R * R * R + R * R * R) + (-(A * R * R * R) + -(A * R * R * R)) := by
      simp only [neg_add']
      calc _ = A * A + (R + R) + (A * A * A + A * A * A) + (A * R + A * R) + A * A * A * A +
              (-(A * A * R) + -(A * A * R) + (-(A * A * R) + -(A * A * R))) +
              (-(R * R) + -(R * R) + (-(R * R) + -(R * R))) +
              (-(A * A * A * R) + -(A * A * A * R) + (-(A * A * A * R) + -(A * A * A * R))) +
              (A * A * R * R + A * A * R * R + (A * A * R * R + A * A * R * R) + A * A * R * R) +
              (R * R * R + R * R * R) + (-(A * R * R * R) + -(A * R * R * R)) +
              ((A * R + -(A * R)) + (A * R + -(A * R)) +
               (A * A * R + -(A * A * R)) + (A * A * R + -(A * A * R)) +
               (A * R * R + -(A * R * R)) + (A * R * R + -(A * R * R)) +
               (A * R * R + -(A * R * R)) + (A * R * R + -(A * R * R))) := by ac_rfl
        _ = _ := by rw [c3, kAAR, kARR]; simp only [add_zero']
    rw [← hRHS_clean]
    simp only [neg_add']; ac_rfl
  -- Combine R * evalPoly (twoD_MM_M5 a1 a2 b2) r = hB2 + hB1 - 2 X^2 + hX1 + hX0!
  rw [← hB2, ← hB1, ← hX1, ← hX0]
  unfold twoD_MM_M5
  simp only [evalPoly, mul_zero', add_zero', OrdField.sub_eq_add_neg, OrdField.left_distrib,
    right_distrib', mul_neg', neg_mul']
  -- Convert every r-product into A, B, R, X!
  have t01 : R * (a1 * a1) = A * A := by dsimp only [A, B, X, R]; ac_rfl
  have t02 : R * (2 * (a2 * a2)) = 2 * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t03 : R * (2 * b2) = 2 * X := by dsimp only [A, B, X, R]; ac_rfl
  have t04 : R * 2 = 2 * R := OrdField.mul_comm _ _
  have t11 : R * (r * (2 * (a1 * a1 * a1))) = 2 * (A * A * A) := by dsimp only [A, B, X, R]; ac_rfl
  have t12 : R * (r * (4 * (a1 * (a2 * a2)))) = 4 * A * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t13 : R * (r * (2 * a1)) = 2 * (A * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t14 : R * (r * (10 * (a2 * b2))) = 10 * X * B := by dsimp only [A, B, X, R]; ac_rfl
  have t15 : R * (r * (4 * a2)) = 4 * R * B := by dsimp only [A, B, X, R]; ac_rfl
  have t21 : R * (r * (r * (a1 * a1 * a1 * a1))) = A * A * A * A := by dsimp only [A, B, X, R]; ac_rfl
  have t22 : R * (r * (r * (2 * (a1 * a1 * (a2 * a2))))) = 2 * (A * A) * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t23 : R * (r * (r * (2 * (a1 * a1 * b2)))) = 2 * (A * A * X) := by dsimp only [A, B, X, R]; ac_rfl
  have t24 : R * (r * (r * (4 * (a1 * a1)))) = 4 * (A * A * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t25 : R * (r * (r * (10 * (a1 * a2 * b2)))) = 10 * (A * X) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t26 : R * (r * (r * (8 * (a1 * a2)))) = 8 * (A * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t27 : R * (r * (r * (4 * (a2 * a2)))) = 4 * R * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t28 : R * (r * (r * (2 * (b2 * b2)))) = 2 * (X * X) := by dsimp only [A, B, X, R]; ac_rfl
  have t29 : R * (r * (r * (6 * b2))) = 6 * (X * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t20 : R * (r * (r * 4)) = 4 * (R * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t31 : R * (r * (r * (r * (4 * (a1 * a1 * a1))))) = 4 * (A * A * A * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t32 : R * (r * (r * (r * (4 * (a1 * a1 * a2))))) = 4 * (A * A * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t33 : R * (r * (r * (r * (4 * (a1 * (a2 * a2)))))) = 4 * (A * R) * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t34 : R * (r * (r * (r * (2 * (a1 * b2))))) = 2 * (A * X * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t35 : R * (r * (r * (r * (10 * (a2 * b2))))) = 10 * (X * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t36 : R * (r * (r * (r * (8 * a2)))) = 8 * (R * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t41 : R * (r * (r * (r * (r * (5 * (a1 * a1)))))) = 5 * (A * A * R * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t42 : R * (r * (r * (r * (r * (8 * (a1 * a2)))))) = 8 * (A * R * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  have t43 : R * (r * (r * (r * (r * (2 * (a2 * a2)))))) = 2 * (R * R) * (B * B) := by dsimp only [A, B, X, R]; ac_rfl
  have t44 : R * (r * (r * (r * (r * (4 * b2))))) = 4 * (X * R * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t45 : R * (r * (r * (r * (r * 2)))) = 2 * (R * R * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t51 : R * (r * (r * (r * (r * (r * (2 * a1)))))) = 2 * (A * R * R * R) := by dsimp only [A, B, X, R]; ac_rfl
  have t52 : R * (r * (r * (r * (r * (r * (4 * a2)))))) = 4 * (R * R * R) * B := by dsimp only [A, B, X, R]; ac_rfl
  rw [t01, t02, t03, t04, t11, t12, t13, t14, t15,
      t21, t22, t23, t24, t25, t26, t27, t28, t29, t20,
      t31, t32, t33, t34, t35, t36, t41, t42, t43, t44, t45, t51, t52]
  ac_rfl

/-- Exact root-evaluation formula for `R * (2 D_MM(r))` whenever `p₃(r) = 0`. -/
theorem twoD_MM_at_p3_root_formula {a1 a2 b2 r : F} (hr : evalPoly (p3_M5 a1 a2 b2) r = 0) :
    let y := evalPoly (p2_M5 a1) r
    let R := r * r
    let X := b2 * R
    R * evalPoly (twoD_MM_M5 a1 a2 b2) r =
      6 * (X * X) - 2 * y * (2 * R + y + 2) * X + y * y * (R * R + 2 * R + (y + 1) * (y + 1)) := by
  intro y R X
  have hy_eq : y = R - 1 - a1 * r := by
    unfold y R; rw [eval_p2_M5, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
      OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]; ac_rfl
  have ha2y : a2 * y = r * y - b2 * r := by
    rw [eval_p3_M5] at hr
    have h1 := congrArg (· + (a2 * y + b2 * r)) hr
    change ((r - a2) * y - b2 * r) + (a2 * y + b2 * r) = 0 + (a2 * y + b2 * r) at h1
    rw [OrdField.zero_add, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, right_distrib', neg_mul'] at h1
    have k1 : a2 * y + -(a2 * y) = 0 := OrdField.add_neg_cancel _
    have k2 : b2 * r + -(b2 * r) = 0 := OrdField.add_neg_cancel _
    have hL : r * y + -(a2 * y) + -(b2 * r) + (a2 * y + b2 * r) = r * y := by
      calc r * y + -(a2 * y) + -(b2 * r) + (a2 * y + b2 * r)
          = r * y + (a2 * y + -(a2 * y)) + (b2 * r + -(b2 * r)) := by ac_rfl
        _ = r * y := by rw [k1, k2, add_zero', add_zero']
    rw [hL] at h1
    have h2 := congrArg (· + -(b2 * r)) h1.symm
    rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', ← OrdField.sub_eq_add_neg] at h2
    exact h2
  have hBy : (a2 * r) * y = R * y - X := by
    unfold X R
    calc a2 * r * y = r * (a2 * y) := by ac_rfl
      _ = r * (r * y - b2 * r) := by rw [ha2y]
      _ = (r * r) * y - b2 * (r * r) := by
          rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
          congr 1; ac_rfl; congr 1; ac_rfl
  have hA : a1 * r = R - 1 - y := by
    rw [hy_eq]; simp only [OrdField.sub_eq_add_neg, neg_add', neg_neg']
    have k1 : R + -R = 0 := OrdField.add_neg_cancel R
    have k2 : (1 : F) + -1 = 0 := OrdField.add_neg_cancel 1
    calc a1 * r = a1 * r + (R + -R) + (1 + -1) := by rw [k1, k2, add_zero', add_zero']
      _ = _ := by ac_rfl
  have hbase := twoD_MM_scaled_ABRX a1 a2 b2 r
  dsimp only at hbase
  change R * evalPoly (twoD_MM_M5 a1 a2 b2) r = _ at hbase
  rw [← hy_eq] at hbase
  rw [hbase, hBy]
  have h2R_A : 2 * R + a1 * r - 1 = 3 * R - y - 2 := by
    rw [hA]
    have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
    have h3 : (3 : F) = 2 + 1 := rfl
    rw [h3, h2]
    simp only [OrdField.sub_eq_add_neg, right_distrib', OrdField.one_mul, neg_add']; ac_rfl
  have hA_sq : a1 * r * (a1 * r) - 2 * (a1 * r) * R + 2 * R = (y + 1) * (y + 1) + 2 * R - R * R := by
    have hy1 : y + 1 = R - a1 * r := by
      rw [hy_eq, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]
      have k1 : (1 : F) + -1 = 0 := OrdField.add_neg_cancel 1
      calc R + -1 + -(a1 * r) + 1 = R + -(a1 * r) + (1 + -1) := by ac_rfl
        _ = R + -(a1 * r) := by rw [k1, add_zero']
    rw [hy1]
    have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
    rw [h2]
    simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
      mul_neg', neg_mul', neg_neg', neg_add', OrdField.one_mul]
    have kR : R * R + -(R * R) = 0 := OrdField.add_neg_cancel _
    have m1 : R * (a1 * r) = a1 * r * R := OrdField.mul_comm _ _
    rw [m1]
    calc _ = a1 * r * (a1 * r) + (-(a1 * r * R) + -(a1 * r * R)) + (R + R) + (R * R + -(R * R)) := by
          rw [kR, add_zero']
      _ = _ := by ac_rfl
  rw [h2R_A, hA_sq]
  -- Now pure polynomial in (R, X, y)!
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have h3 : (3 : F) = 2 + 1 := rfl
  have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
  have h6 : (6 : F) = 4 + 2 := by change natCast (4 + 2) = natCast 4 + natCast 2; exact natCast_add 4 2
  have h10 : (10 : F) = 6 + 4 := by change natCast (6 + 4) = natCast 6 + natCast 4; exact natCast_add 6 4
  -- Check coefficient-by-coefficient in X:
  -- X^2: -2 + 10 - 2 = 6
  -- X^1: +4 R y - 14 R y + 6 R y - 2 y^2 - 4 y = -4 R y - 2 y^2 - 4 y = -2 y (2 R + y + 2)
  -- X^0: -2 R^2 y^2 + 4 R^2 y^2 - R^2 y^2 + y^2((y+1)^2 + 2 R) = y^2(R^2 + 2 R + (y+1)^2)
  have hclean : ∀ (U V W : F),
      -(2 * (U - X) * (U - X)) + (4 * U - 10 * X) * (U - X) - 2 * (X * X) +
      2 * X * (3 * U - V - 2 * y) + (y * y) * (W + 2 * R - R * R) =
      6 * (X * X) - 2 * (2 * U + V + 2 * y) * X + (2 * (U * U) + (y * y) * (W + 2 * R - R * R)) := by
    intro U V W
    have h14 : (14 : F) = 10 + 4 := by change natCast (10 + 4) = natCast 10 + natCast 4; exact natCast_add 10 4
    simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
      mul_neg', neg_mul', neg_add', neg_neg']
    have e1 : 2 * U * X = 2 * (U * X) := by ac_rfl
    have e2 : 2 * X * U = 2 * (U * X) := by ac_rfl
    have e3 : 2 * X * X = 2 * (X * X) := by ac_rfl
    have e4 : 4 * U * X = 4 * (U * X) := by ac_rfl
    have e5 : 10 * X * U = 10 * (U * X) := by ac_rfl
    have e6 : 10 * X * X = 10 * (X * X) := by ac_rfl
    have e7 : 2 * X * (3 * U) = 6 * (U * X) := by
      have h6_23 : (6 : F) = 2 * 3 := by change natCast 6 = natCast 2 * natCast 3; rw [← natCast_mul]
      rw [h6_23]; ac_rfl
    have e8 : 2 * X * V = 2 * (V * X) := by ac_rfl
    have e9 : 2 * X * (2 * y) = 4 * (y * X) := by
      rw [h4, h2]; simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul]; ac_rfl
    have e10 : 2 * (2 * U) * X = 4 * (U * X) := by
      have h4_22 : (4 : F) = 2 * 2 := by change natCast 4 = natCast 2 * natCast 2; rw [← natCast_mul]
      rw [h4_22]; ac_rfl
    have e11 : 2 * (2 * y) * X = 4 * (y * X) := by
      have h4_22 : (4 : F) = 2 * 2 := by change natCast 4 = natCast 2 * natCast 2; rw [← natCast_mul]
      rw [h4_22]; ac_rfl
    have e12 : 2 * U * U = 2 * (U * U) := by ac_rfl
    have e13 : 4 * U * U = 4 * (U * U) := by ac_rfl
    have e14 : 2 * V * X = 2 * (V * X) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
    have cX2 : -(2 * (X * X)) + 10 * (X * X) + -(2 * (X * X)) = 6 * (X * X) := by
      rw [h10, h4, right_distrib', right_distrib']
      have k : 2 * (X * X) + -(2 * (X * X)) = 0 := OrdField.add_neg_cancel _
      calc -(2 * (X * X)) + (6 * (X * X) + (2 * (X * X) + 2 * (X * X))) + -(2 * (X * X))
          = 6 * (X * X) + ((2 * (X * X) + -(2 * (X * X))) + (2 * (X * X) + -(2 * (X * X)))) := by ac_rfl
        _ = 6 * (X * X) := by rw [k, OrdField.zero_add, add_zero']
    have cU2 : -(2 * (U * U)) + 4 * (U * U) = 2 * (U * U) := by
      rw [h4, right_distrib']
      have k : 2 * (U * U) + -(2 * (U * U)) = 0 := OrdField.add_neg_cancel _
      calc -(2 * (U * U)) + (2 * (U * U) + 2 * (U * U))
          = 2 * (U * U) + (2 * (U * U) + -(2 * (U * U))) := by ac_rfl
        _ = 2 * (U * U) := by rw [k, add_zero']
    have cUX : 2 * (U * X) + 2 * (U * X) + -(4 * (U * X)) + -(10 * (U * X)) + 6 * (U * X) = -(4 * (U * X)) := by
      rw [h10, h4]; simp only [right_distrib', neg_add']
      have k2 : 2 * (U * X) + -(2 * (U * X)) = 0 := OrdField.add_neg_cancel _
      have k6 : 6 * (U * X) + -(6 * (U * X)) = 0 := OrdField.add_neg_cancel _
      calc _ = (-(2 * (U * X)) + -(2 * (U * X))) +
                ((2 * (U * X) + -(2 * (U * X))) + (2 * (U * X) + -(2 * (U * X))) + (6 * (U * X) + -(6 * (U * X)))) := by ac_rfl
        _ = -(2 * (U * X)) + -(2 * (U * X)) := by rw [k2, k6, OrdField.zero_add, OrdField.zero_add, add_zero']
        _ = _ := by ac_rfl
    calc _ = (-(2 * (X * X)) + 10 * (X * X) + -(2 * (X * X))) +
              (2 * (U * X) + 2 * (U * X) + -(4 * (U * X)) + -(10 * (U * X)) + 6 * (U * X)) +
              -(2 * (V * X)) + -(4 * (y * X)) +
              (-(2 * (U * U)) + 4 * (U * U)) +
              ((y * y) * W + (y * y) * (2 * R) + -((y * y) * (R * R))) := by ac_rfl
      _ = _ := by rw [cX2, cU2, cUX]; ac_rfl
  have h1 := hclean (R * y) (y * y) ((y + 1) * (y + 1))
  have hL_match : 2 * X * y * (3 * R - y - 2) = 2 * X * (3 * (R * y) - y * y - 2 * y) := by
    simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
    congr 1; congr 1; ac_rfl; ac_rfl; congr 1; ac_rfl
  have hR_match1 : 2 * y * (2 * R + y + 2) * X = 2 * (2 * (R * y) + y * y + 2 * y) * X := by
    simp only [OrdField.left_distrib, right_distrib']
    congr 1; congr 1; congr 1; ac_rfl; ac_rfl; ac_rfl
  have hR_match2 : 2 * (R * y * (R * y)) + y * y * ((y + 1) * (y + 1) + 2 * R - R * R) =
      y * y * (R * R + 2 * R + (y + 1) * (y + 1)) := by
    have hgen : ∀ W : F, 2 * (R * y * (R * y)) + y * y * (W + 2 * R - R * R) =
        y * y * (R * R + 2 * R + W) := by
      intro W
      have hRR : 2 * (R * y * (R * y)) = (y * y) * (R * R) + (y * y) * (R * R) := by
        rw [h2, right_distrib', OrdField.one_mul]; congr 1 <;> ac_rfl
      rw [hRR]
      simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg']
      have k : y * y * (R * R) + -(y * y * (R * R)) = 0 := OrdField.add_neg_cancel _
      calc _ = y * y * (R * R) + y * y * (2 * R) + y * y * W +
                (y * y * (R * R) + -(y * y * (R * R))) := by ac_rfl
        _ = y * y * (R * R) + y * y * (2 * R) + y * y * W := by rw [k, add_zero']
        _ = _ := by ac_rfl
    exact hgen ((y + 1) * (y + 1))
  rw [hL_match, hR_match1, ← hR_match2]
  have h4Ru : 4 * R * y = 4 * (R * y) := OrdField.mul_assoc 4 R y
  rw [h4Ru]
  exact h1

/-- **Key 3-Case Sum-of-Squares Positivity**:
    For ALL `R > 0`, `X > 0`, and `y : F`,
    `6 X² - 2 y (2 R + y + 2) X + y² (R² + 2 R + (y + 1)²) > 0`! -/
theorem morin_mcdonald_3case_sos {R X : F} (hR : 0 < R) (hX : 0 < X) (y : F) :
    0 < 6 * (X * X) - 2 * y * (2 * R + y + 2) * X + y * y * (R * R + 2 * R + (y + 1) * (y + 1)) := by
  have h2pos : (0 : F) < 2 := pos_of_natCast_succ 1
  have h3pos : (0 : F) < 3 := pos_of_natCast_succ 2
  have h4pos : (0 : F) < 4 := pos_of_natCast_succ 3
  have h5pos : (0 : F) < 5 := pos_of_natCast_succ 4
  have h6pos : (0 : F) < 6 := pos_of_natCast_succ 5
  have h8pos : (0 : F) < 8 := pos_of_natCast_succ 7
  have h12pos : (0 : F) < 12 := pos_of_natCast_succ 11
  -- Case 1: -2R - 2 ≤ y ≤ 0  ⇒  -2 y (2R + y + 2) X ≥ 0, every term ≥ 0, and 6 X² > 0!
  by_cases hcase1 : y ≤ 0 ∧ 0 ≤ 2 * R + y + 2
  · have hneg_y : 0 ≤ -y := by
      rcases (OrdField.le_iff_lt_or_eq y 0).mp hcase1.1 with h | rfl
      · exact le_of_lt' (neg_pos_of_neg' h)
      · rw [neg_zero']; exact le_refl' 0
    have hmid : 0 ≤ -(2 * y * (2 * R + y + 2) * X) := by
      have heq : -(2 * y * (2 * R + y + 2) * X) = 2 * (-y) * (2 * R + y + 2) * X := by
        rw [mul_neg', neg_mul', neg_mul']
      rw [heq]
      exact mul_nonneg' (mul_nonneg' (mul_nonneg' (le_of_lt' h2pos) hneg_y) hcase1.2) (le_of_lt' hX)
    have ht3 : 0 ≤ y * y * (R * R + 2 * R + (y + 1) * (y + 1)) :=
      mul_nonneg' (sq_nonneg' y) (add_nonneg' (add_nonneg' (sq_nonneg' R) (le_of_lt' (OrdField.mul_pos h2pos hR))) (sq_nonneg' (y + 1)))
    rw [OrdField.sub_eq_add_neg]
    exact add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' (OrdField.mul_pos h6pos (OrdField.mul_pos hX hX)) hmid) ht3
  · -- Cases 2 & 3: either 0 < y OR 2*R + y + 2 < 0 (in both cases y ≠ 0!)
    have hcomp : 6 * (6 * (X * X) - 2 * y * (2 * R + y + 2) * X + y * y * (R * R + 2 * R + (y + 1) * (y + 1))) =
        (6 * X - y * (2 * R + y + 2)) * (6 * X - y * (2 * R + y + 2)) +
        (y * y) * (2 * (R * R) - 4 * R * y + 4 * R + 5 * (y * y) + 8 * y + 2) := by
      have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
      have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
      have h5 : (5 : F) = 4 + 1 := by change natCast (4 + 1) = natCast 4 + 1; rw [natCast_add, natCast_one]
      have h6 : (6 : F) = 4 + 2 := by change natCast (4 + 2) = natCast 4 + natCast 2; exact natCast_add 4 2
      have h8 : (8 : F) = 4 + 4 := by change natCast (4 + 4) = natCast 4 + natCast 4; exact natCast_add 4 4
      have h12 : (12 : F) = 6 + 6 := by change natCast (6 + 6) = natCast 6 + natCast 6; exact natCast_add 6 6
      have h36 : (36 : F) = 6 * 6 := by change natCast 36 = natCast 6 * natCast 6; rw [← natCast_mul]
      have hinner : 6 * (R * R + 2 * R + (y + 1) * (y + 1)) - (2 * R + y + 2) * (2 * R + y + 2) =
          2 * (R * R) - 4 * R * y + 4 * R + 5 * (y * y) + 8 * y + 2 := by
        have h6_51 : (6 : F) = 5 + 1 := by change natCast (5 + 1) = natCast 5 + 1; rw [natCast_add, natCast_one]
        have h12_84 : (12 : F) = 8 + 4 := by change natCast (8 + 4) = natCast 8 + natCast 4; exact natCast_add 8 4
        have h6_42 : (6 : F) = 4 + 2 := h6
        have h4_22 : (4 : F) = 2 + 2 := h4
        simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
          neg_add', OrdField.one_mul, mul_one']
        have h4m : (4 : F) = 2 * 2 := by change natCast 4 = natCast 2 * natCast 2; rw [← natCast_mul]
        have m1 : 2 * R * (2 * R) = 4 * (R * R) := by rw [h4m]; ac_rfl
        have m2 : 2 * R * 2 = 4 * R := by rw [h4m]; ac_rfl
        have m3 : 2 * (2 * R) = 4 * R := by rw [h4m]; ac_rfl
        have m4 : (2 : F) * 2 = 4 := by change natCast 2 * natCast 2 = natCast 4; rw [← natCast_mul]
        have m5 : 6 * (2 * R) = 12 * R := by change natCast 6 * (natCast 2 * R) = natCast 12 * R; rw [← OrdField.mul_assoc, ← natCast_mul]
        have m6 : 6 * (y + y) = 12 * y := by
          have : y + y = 2 * y := by rw [h2, right_distrib', OrdField.one_mul]
          rw [this]; change natCast 6 * (natCast 2 * y) = natCast 12 * y; rw [← OrdField.mul_assoc, ← natCast_mul]
        have m7 : 2 * R * y + y * (2 * R) = 4 * R * y := by
          rw [OrdField.mul_comm y (2 * R), h4, right_distrib', right_distrib']
        have m8 : y * 2 + 2 * y = 4 * y := by rw [OrdField.mul_comm y 2, h4, right_distrib']
        -- Expand (y+1)*(y+1) = y*y + (y + y) + 1
        have hy1 : (y + 1) * (y + 1) = y * y + (y + y) + 1 := by
          simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul, mul_one']; ac_rfl
        -- Direct cancellation using h6_42, h12_84, h6_51!
        rw [m1, m2, m3, m4, m5]
        have p1 : 6 * (R * R) + -(4 * (R * R)) = 2 * (R * R) := by
          rw [h6_42, right_distrib', OrdField.add_comm (4 * _), OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
        have p2 : 12 * R + -(4 * R) + -(4 * R) = 4 * R := by
          rw [h12_84, h8, right_distrib', right_distrib']
          have k : 4 * R + -(4 * R) = 0 := OrdField.add_neg_cancel _
          calc (4 * R + 4 * R + 4 * R) + -(4 * R) + -(4 * R)
              = 4 * R + ((4 * R + -(4 * R)) + (4 * R + -(4 * R))) := by ac_rfl
            _ = 4 * R := by rw [k, OrdField.zero_add, add_zero']
        have p3 : 6 * (y * y) + -(y * y) = 5 * (y * y) := by
          rw [h6_51, right_distrib', OrdField.one_mul, OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
        have p4 : 6 * y + 6 * y + -(y * 2) + -(2 * y) = 8 * y := by
          have : 6 * y + 6 * y = 12 * y := by rw [h12, right_distrib']
          rw [this, h12_84, h4, right_distrib', right_distrib', OrdField.mul_comm y 2]
          have k : 2 * y + -(2 * y) = 0 := OrdField.add_neg_cancel _
          calc (8 * y + (2 * y + 2 * y)) + -(2 * y) + -(2 * y)
              = 8 * y + ((2 * y + -(2 * y)) + (2 * y + -(2 * y))) := by ac_rfl
            _ = 8 * y := by rw [k, OrdField.zero_add, add_zero']
        have p5 : (6 : F) + -4 = 2 := by
          rw [h6_42, OrdField.add_comm (4 : F), OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
        have p6 : -(2 * R * y) + -(y * (2 * R)) = -(4 * R * y) := by
          rw [← neg_add', m7]
        calc _ = (6 * (R * R) + -(4 * (R * R))) +
                  (-(2 * R * y) + -(y * (2 * R))) +
                  (12 * R + -(4 * R) + -(4 * R)) +
                  (6 * (y * y) + -(y * y)) +
                  (6 * y + 6 * y + -(y * 2) + -(2 * y)) +
                  ((6 : F) + -4) := by ac_rfl
          _ = _ := by rw [p1, p2, p3, p4, p5, p6]
      rw [← hinner]
      have hgen_comp : ∀ S M : F,
          6 * (6 * (X * X) - 2 * y * S * X + y * y * M) =
          (6 * X - y * S) * (6 * X - y * S) + y * y * (6 * M - S * S) := by
        intro S M
        simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib', mul_neg', neg_mul']
        have kS : y * y * (S * S) + -(y * y * (S * S)) = 0 := OrdField.add_neg_cancel _
        have c1 : 6 * (6 * (X * X)) = 6 * X * (6 * X) := by ac_rfl
        have c2 : 6 * (2 * y * S * X) = 6 * X * (y * S) + y * S * (6 * X) := by
          rw [h2]; simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul]; congr 1 <;> ac_rfl
        have c3 : y * S * (y * S) = y * y * (S * S) := by ac_rfl
        have c4 : 6 * (y * y * M) = y * y * (6 * M) := by ac_rfl
        rw [c1, c2, c3, c4]; simp only [neg_add', neg_neg']
        have h6M : 6 * (y * y * M) = y * y * (6 * M) := c4
        calc _ = 6 * X * (6 * X) + -(6 * X * (y * S)) + -(y * S * (6 * X)) + y * y * (6 * M) +
                  (y * y * (S * S) + -(y * y * (S * S))) := by rw [kS, add_zero']; ac_rfl
          _ = _ := by ac_rfl
      exact hgen_comp (2 * R + y + 2) (R * R + 2 * R + (y + 1) * (y + 1))
    -- Show 0 < y * y * (2 R² - 4 R y + 4 R + 5 y² + 8 y + 2) in both Cases 2 and 3!
    have hbr_pos : 0 < y * y * (2 * (R * R) - 4 * R * y + 4 * R + 5 * (y * y) + 8 * y + 2) := by
      by_cases hypos : 0 < y
      · -- Case 2: y > 0 ⇒ bracket = 2(R - y)² + 3 y² + 4 R + 8 y + 2 > 0!
        have hid2 : 2 * (R * R) - 4 * R * y + 4 * R + 5 * (y * y) + 8 * y + 2 =
            2 * ((R - y) * (R - y)) + 3 * (y * y) + 4 * R + 8 * y + 2 := by
          have h5 : (5 : F) = 2 + 3 := by change natCast (2 + 3) = natCast 2 + natCast 3; exact natCast_add 2 3
          have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
          rw [h5, h4]
          simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, right_distrib',
            mul_neg', neg_mul', neg_neg', neg_add']
          have m : y * R = R * y := OrdField.mul_comm _ _
          rw [m]; ac_rfl
        rw [hid2]
        apply OrdField.mul_pos (OrdField.mul_pos hypos hypos)
        exact add_pos_of_nonneg_of_pos'
          (add_nonneg' (add_nonneg' (add_nonneg' (mul_nonneg' (le_of_lt' h2pos) (sq_nonneg' _))
            (le_of_lt' (OrdField.mul_pos h3pos (OrdField.mul_pos hypos hypos))))
            (le_of_lt' (OrdField.mul_pos h4pos hR))) (le_of_lt' (OrdField.mul_pos h8pos hypos))) h2pos
      · -- Case 3: y ≤ 0 AND 2R + y + 2 < 0 ⇒ y < -2R - 2 < -2 ⇒ -y - 2 > 0 and -y + 1 > 0!
        have hyle : y ≤ 0 := by
          rcases OrdField.lt_total y 0 with h | rfl | h
          · exact le_of_lt' h
          · exact le_refl' 0
          · exact absurd h hypos
        have h2R_neg : 2 * R + y + 2 < 0 := by
          rcases OrdField.lt_total (2 * R + y + 2) 0 with h | h | h
          · exact h
          · exact absurd ⟨hyle, by rw [h]; exact le_refl' 0⟩ hcase1
          · exact absurd ⟨hyle, le_of_lt' h⟩ hcase1
        have hy2_neg : y + 2 < 0 := by
          have h1 := add_lt_add_right' (neg_neg_of_pos' (OrdField.mul_pos h2pos hR)) (y + 2)
          have hlt : y + 2 < 2 * R + y + 2 := by
            have h0 := add_lt_add_right' (OrdField.mul_pos h2pos hR) (y + 2)
            rw [OrdField.zero_add] at h0
            calc y + 2 < 2 * R + (y + 2) := h0
              _ = 2 * R + y + 2 := (OrdField.add_assoc _ _ _).symm
          exact OrdField.lt_trans hlt h2R_neg
        have hmy2_pos : 0 < -(y + 2) := neg_pos_of_neg' hy2_neg
        have hy_neg : y < 0 := by
          have hlt : y < y + 2 := by
            have h := OrdField.add_lt_add_left h2pos y; rw [add_zero'] at h; exact h
          exact OrdField.lt_trans hlt hy2_neg
        have hid3 : 2 * (R * R) - 4 * R * y + 4 * R + 5 * (y * y) + 8 * y + 2 =
            2 * (R * R) + 4 * R * (-y + 1) + 5 * ((y + 2) * (y + 2)) + 12 * (-(y + 2)) + 6 := by
          have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
          have h4 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
          have h12 : (12 : F) = 8 + 4 := by change natCast (8 + 4) = natCast 8 + natCast 4; exact natCast_add 8 4
          have h20 : (20 : F) = 5 * 4 := by change natCast 20 = natCast 5 * natCast 4; rw [← natCast_mul]
          have h24 : (24 : F) = 12 * 2 := by change natCast 24 = natCast 12 * natCast 2; rw [← natCast_mul]
          have h26 : (26 : F) = 24 + 2 := by change natCast (24 + 2) = natCast 24 + natCast 2; exact natCast_add 24 2
          have h26' : (26 : F) = 20 + 6 := by change natCast (20 + 6) = natCast 20 + natCast 6; exact natCast_add 20 6
          have h20_812 : (20 : F) = 8 + 12 := by change natCast (8 + 12) = natCast 8 + natCast 12; exact natCast_add 8 12
          have h5_y2 : 5 * ((y + 2) * (y + 2)) = 5 * (y * y) + 20 * y + 20 := by
            simp only [OrdField.left_distrib, right_distrib']
            have m1 : (2 : F) * 2 = 4 := by change natCast 2 * natCast 2 = natCast 4; rw [← natCast_mul]
            have m2 : 5 * (y * 2) + 5 * (2 * y) = 20 * y := by
              rw [OrdField.mul_comm y 2, ← OrdField.left_distrib, ← right_distrib', ← h4, ← OrdField.mul_assoc, ← h20]
            rw [m1, ← h20]
            calc _ = 5 * (y * y) + (5 * (y * 2) + 5 * (2 * y)) + 20 := by ac_rfl
              _ = 5 * (y * y) + 20 * y + 20 := by rw [m2]
          -- done
          rw [h5_y2]
          simp only [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', neg_add', mul_one']
          have p1 : 20 * y + -(12 * y) = 8 * y := by
            rw [h20_812, right_distrib', OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
          have p2 : (20 : F) + -(12 * 2) + 6 = 2 := by
            rw [← h24]
            calc (20 : F) + -24 + 6 = (20 + 6) + -24 := by ac_rfl
              _ = (24 + 2) + -24 := by rw [← h26', h26]
              _ = 2 + (24 + -24) := by ac_rfl
              _ = 2 := by rw [OrdField.add_neg_cancel, add_zero']
          calc _ = 2 * (R * R) + -(4 * R * y) + 4 * R + 5 * (y * y) + (20 * y + -(12 * y)) +
                    ((20 : F) + -(12 * 2) + 6) := by rw [p1, p2]
            _ = _ := by ac_rfl
        rw [hid3]
        apply OrdField.mul_pos (mul_pos_of_neg_of_neg' hy_neg hy_neg)
        have hmy1 : 0 < -y + 1 := add_pos' (neg_pos_of_neg' hy_neg) OrdField.zero_lt_one
        exact add_pos_of_nonneg_of_pos'
          (add_nonneg' (add_nonneg' (add_nonneg' (mul_nonneg' (le_of_lt' h2pos) (sq_nonneg' R))
            (le_of_lt' (OrdField.mul_pos (OrdField.mul_pos h4pos hR) hmy1)))
            (mul_nonneg' (le_of_lt' h5pos) (sq_nonneg' _)))
            (le_of_lt' (OrdField.mul_pos h12pos hmy2_pos))) h6pos
    have h6prod : 0 < 6 * (6 * (X * X) - 2 * y * (2 * R + y + 2) * X + y * y * (R * R + 2 * R + (y + 1) * (y + 1))) := by
      rw [hcomp]
      exact add_pos_of_nonneg_of_pos' (sq_nonneg' _) hbr_pos
    have hinv6 := inv_pos' h6pos
    have hfin := OrdField.mul_pos hinv6 h6prod
    rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv 6), OrdField.mul_inv_cancel (ne_of_gt' h6pos),
        OrdField.one_mul] at hfin
    exact hfin

/-- **Key Sign Lemma 2**: At every root `r` of `p₃(r) = 0`, `P_MM_M5(r) = -D_MM(r) < 0`! -/
theorem P_MM_M5_neg_at_p3_root {a1 a2 b2 r : F} (hb2 : 0 < b2)
    (hr : evalPoly (p3_M5 a1 a2 b2) r = 0) :
    evalPoly (P_MM_M5 a1 a2 b2) r < 0 := by
  have h2D_pos : 0 < evalPoly (twoD_MM_M5 a1 a2 b2) r := by
    by_cases hr0 : r = 0
    · subst hr0
      have ha2 : a2 = 0 := by
        rw [eval_p3_M5, eval_p2_M5] at hr
        simp only [mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add, neg_zero', add_zero',
          neg_mul_neg', mul_one'] at hr
        exact hr
      unfold twoD_MM_M5
      simp only [evalPoly, ha2, mul_zero', zero_mul', OrdField.sub_eq_add_neg, neg_zero', add_zero']
      have h2p : (0 : F) < 2 := pos_of_natCast_succ 1
      exact add_pos_of_nonneg_of_pos' (add_nonneg' (sq_nonneg' a1) (le_of_lt' (OrdField.mul_pos h2p hb2))) h2p
    · have hR : 0 < r * r := sq_pos_of_ne_zero' hr0
      have hX : 0 < b2 * (r * r) := OrdField.mul_pos hb2 hR
      have hmul_pos : 0 < (r * r) * evalPoly (twoD_MM_M5 a1 a2 b2) r := by
        rw [twoD_MM_at_p3_root_formula hr]
        exact morin_mcdonald_3case_sos hR hX (evalPoly (p2_M5 a1) r)
      have hinvR := inv_pos' hR
      have hfin := OrdField.mul_pos hinvR hmul_pos
      rw [← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv _), OrdField.mul_inv_cancel (ne_of_gt' hR),
          OrdField.one_mul] at hfin
      exact hfin
  rw [eval_P_MM_M5, hr, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add]
  exact neg_neg_of_pos' (OrdField.mul_pos (div_pos' OrdField.zero_lt_one (pos_of_natCast_succ 1)) h2D_pos)

/-- Monic degree-6 decomposition of `P_MM_M5`. -/
theorem P_MM_M5_monic_decomp (a1 a2 b2 : F) :
    ∃ q : Poly F, q.length = 6 ∧ ∀ x : F, evalPoly (P_MM_M5 a1 a2 b2) x = powF x 6 + evalPoly q x := by
  let c0 := a2
  let c1 := a1 * a2 - 1 - b2
  let c2 := -(a1 + a2)
  let q3 : Poly F := [c0, c1, c2]
  have hp3 : ∀ x : F, evalPoly (p3_M5 a1 a2 b2) x = powF x 3 + evalPoly q3 x := by
    intro x; unfold p3_M5 q3 c0 c1 c2
    simp only [evalPoly, mul_zero', add_zero', mul_one', powF, OrdField.left_distrib]; ac_rfl
  let p_low : Poly F :=
    polySub (polyAdd (polyScale 2 (shiftX 3 q3)) (polyMul q3 q3))
      (polyScale (1 / 2) (twoD_MM_M5 a1 a2 b2))
  have hplen : p_low.length ≤ 6 := by
    unfold p_low
    have h1 := length_polySub_le (polyAdd (polyScale (2 : F) (shiftX 3 q3)) (polyMul q3 q3))
      (polyScale (1 / 2 : F) (twoD_MM_M5 a1 a2 b2))
    have h2 := length_polyAdd_le (polyScale (2 : F) (shiftX 3 q3)) (polyMul q3 q3)
    have h3 : (polyScale (2 : F) (shiftX 3 q3)).length = 6 := by
      rw [length_polyScale, length_shiftX]; rfl
    have h4 := length_polyMul_le q3 q3
    have h5 : (polyScale (1 / 2 : F) (twoD_MM_M5 a1 a2 b2)).length = 6 := by
      rw [length_polyScale]; rfl
    have hq3l : q3.length = 3 := rfl
    rw [hq3l] at h4; omega
  refine ⟨normalizeLen p_low 6, length_normalizeLen p_low 6 hplen, fun x => ?_⟩
  rw [evalPoly_normalizeLen, eval_P_MM_M5, hp3 x]
  unfold p_low
  rw [evalPoly_sub, evalPoly_add, evalPoly_scale, evalPoly_shiftX, evalPoly_mul, evalPoly_scale]
  have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
  have hsq : (powF x 3 + evalPoly q3 x) * (powF x 3 + evalPoly q3 x) =
      powF x 6 + (2 * (powF x 3 * evalPoly q3 x) + evalPoly q3 x * evalPoly q3 x) := by
    have h6 : powF x 6 = powF x 3 * powF x 3 := by rw [show (6 : Nat) = 3 + 3 by rfl, powF_add]
    rw [h6, h2]; simp only [OrdField.left_distrib, right_distrib', OrdField.one_mul]
    rw [OrdField.mul_comm (evalPoly q3 x) (powF x 3)]; ac_rfl
  rw [hsq, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.add_assoc]

-- ============================================================================
-- Theorem 1b: Exact η < 1 Rigidity on Symmetric Realizable Ray U(r)
-- ============================================================================

/-- Reduced cubic `Q_eta_ray η r μ` such that `P_{η,3}(λ) = Q_eta_ray η r (λ²)` on the
    explicit symmetric realizable ray `U(r) = (1, 0, 1, 0, 2 r³ + 1, 0)` (`H₂(U(r)) ≻ 0`). -/
def Q_eta_ray (eta r μ : F) : F :=
  let c0 := 2 * (1 - eta) * powF r 5 - 2 * eta * powF r 3 - 5 * (1 - eta) * powF r 2 - eta
  let c1 := (4 * eta + 4) * powF r 6 + (2 - 2 * eta) * powF r 5 + (6 * eta + 4) * powF r 3 +
            (10 - 10 * eta) * powF r 2 + 2 * eta + 1
  let c2 := (-4 * eta - 4) * powF r 3 + (5 * eta - 5) * powF r 2 - eta - 2
  powF μ 3 + c2 * (μ * μ) + c1 * μ + c0

/-- **Strict positive definiteness of `H₂` on the symmetric ray `U(r) = (1, 0, 1, 0, 2r³ + 1, 0)`**:
    `vᵀ H₂ v = (v₀ + v₂)² + v₁² + 2 r³ v₂² > 0` for all `v ≠ 0` and `r > 0`! -/
theorem H2_ray_posDef {r : F} (hr : 0 < r) (v0 v1 v2 : F) (hv : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) :
    0 < (v0 + v2) * (v0 + v2) + v1 * v1 + (2 * powF r 3) * (v2 * v2) := by
  have h2r3 : 0 < 2 * powF r 3 := OrdField.mul_pos (pos_of_natCast_succ 1) (powF_pos hr 3)
  by_cases hv2 : v2 ≠ 0
  · exact add_pos_of_nonneg_of_pos' (add_nonneg' (sq_nonneg' _) (sq_nonneg' _))
      (OrdField.mul_pos h2r3 (sq_pos_of_ne_zero' hv2))
  · have hv2_0 : v2 = 0 := by by_cases h : v2 = 0; exact h; exact absurd h hv2
    rw [hv2_0, add_zero', mul_zero', mul_zero', add_zero']
    rcases hv with hv0 | hv1 | hv2'
    · exact add_pos_of_pos_of_nonneg' (sq_pos_of_ne_zero' hv0) (sq_nonneg' _)
    · exact add_pos_of_nonneg_of_pos' (sq_nonneg' _) (sq_pos_of_ne_zero' hv1)
    · exact absurd hv2_0 hv2'

/-- **Theorem 1b (Sharp `η = 1` Rigidity at `M = 5`)**:
    For EVERY `η < 1`, there exists `r > 0` (explicitly `r = absMax 2 (2 / (1 - η)) + 1`) such that
    on the strictly realizable symmetric state `U(r) = (1, 0, 1, 0, 2 r³ + 1, 0)` (`H₂ ≻ 0`),
    `Q_eta_ray η r 0 > 0`, so `Q_eta_ray η r` CANNOT factor into 3 nonnegative `μ = λ²` roots
    (proving a purely imaginary eigenvalue pair and refuting global hyperbolicity for all `η < 1`). -/
theorem theorem1b_eta_lt_one_not_hyperbolic {eta : F} (heta : eta < 1) :
    ∃ r : F, 0 < r ∧
      (∀ v0 v1 v2 : F, (v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) →
        0 < (v0 + v2) * (v0 + v2) + v1 * v1 + (2 * powF r 3) * (v2 * v2)) ∧
      (∀ (mu : Fin 3 → F), (∀ i, 0 ≤ mu i) →
        ¬ (∀ x : F, Q_eta_ray eta r x = prodFin 3 (fun i => x - mu i))) := by
  have h1me : 0 < 1 - eta := sub_pos_of_lt' heta
  let r : F := absMax 2 (2 / (1 - eta)) + 2
  have h2pos : (0 : F) < 2 := pos_of_natCast_succ 1
  have hr_gt2 : 2 < r := by
    unfold r
    have h := OrdField.add_lt_add_left h2pos (absMax 2 (2 / (1 - eta)))
    rw [add_zero'] at h
    exact lt_of_le_of_lt' (le_absMax_left 2 _) h
  have hr_pos : 0 < r := OrdField.lt_trans h2pos hr_gt2
  have hr_gt1 : 1 < r := OrdField.lt_trans (by
    have h := OrdField.add_lt_add_left OrdField.zero_lt_one (1 : F)
    rw [add_zero'] at h; change (1 : F) < ((0 : F) + 1) + 1; rw [OrdField.zero_add]; exact h) hr_gt2
  have hr_gt_div : 2 / (1 - eta) < r := by
    unfold r
    have h := OrdField.add_lt_add_left h2pos (absMax 2 (2 / (1 - eta)))
    rw [add_zero'] at h
    exact lt_of_le_of_lt' (le_absMax_right 2 _) h
  -- Note: (1 - eta) * r > 2, and r > 2 ⇒ r^2 > 4, r^3 > 8!
  -- Q_eta_ray eta r 0 = 2(1 - eta) r^5 - 2 eta r^3 - 5(1 - eta) r^2 - eta
  -- Since eta < 1, -2 eta r^3 > -2 r^3 and -eta > -1!
  -- Actually: 2(1-eta)r^5 - 5(1-eta)r^2 = (1-eta) r^2 (2 r^3 - 5) > (1-eta) r^2 * r^3 = (1-eta) r^5 (since r^3 > 8 > 5)!
  -- And (1-eta) r^5 = ((1-eta) r) * r^4 > 2 * r^4 = 2 r * r^3 > 4 r^3 > 2 r^3 + 1 > 2 eta r^3 + eta!
  have hQ0_pos : 0 < Q_eta_ray eta r 0 := by
    unfold Q_eta_ray
    simp only [powF, mul_zero', zero_mul', OrdField.zero_add]
    have h1me_r : 2 < (1 - eta) * r := by
      have h := mul_lt_mul_of_pos_left' hr_gt_div h1me
      rw [mul_div_cancel' (ne_of_gt' h1me)] at h; exact h
    have hr2_gt4 : 4 < r * r := by
      have h22 : (4 : F) = 2 * 2 := by change natCast 4 = natCast 2 * natCast 2; rw [← natCast_mul]
      rw [h22]
      exact OrdField.lt_trans (mul_lt_mul_of_pos_left' hr_gt2 h2pos) (mul_lt_mul_of_pos_right' hr_gt2 hr_pos)
    have hr3_gt8 : 8 < r * (r * (r * 1)) := by
      rw [mul_one']
      have h42 : (8 : F) = 2 * 4 := by change natCast 8 = natCast 2 * natCast 4; rw [← natCast_mul]
      rw [h42]
      exact OrdField.lt_trans (mul_lt_mul_of_pos_left' hr2_gt4 h2pos)
        (mul_lt_mul_of_pos_right' hr_gt2 (OrdField.mul_pos hr_pos hr_pos))
    have h5_lt_r3 : 5 < r * (r * (r * 1)) := by
      have h58 : (5 : F) < 8 := by
        have h : (5 : F) + 3 = 8 := by change natCast 5 + natCast 3 = natCast (5 + 3); exact (natCast_add 5 3).symm
        rw [← h]; have hp := OrdField.add_lt_add_left (pos_of_natCast_succ 2) (5 : F); rw [add_zero'] at hp; exact hp
      exact OrdField.lt_trans h58 hr3_gt8
    -- Step A: (1-eta) * r^5 > 5 * (1-eta) * r^2
    have hA : 5 * (1 - eta) * (r * (r * 1)) < (1 - eta) * (r * (r * (r * (r * (r * 1))))) := by
      have hL : 5 * (1 - eta) * (r * (r * 1)) = ((1 - eta) * (r * (r * 1))) * 5 := by ac_rfl
      have hR : (1 - eta) * (r * (r * (r * (r * (r * 1))))) = ((1 - eta) * (r * (r * 1))) * (r * (r * (r * 1))) := by
        simp only [mul_one']; ac_rfl
      rw [hL, hR]
      exact mul_lt_mul_of_pos_left' h5_lt_r3 (OrdField.mul_pos h1me (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos OrdField.zero_lt_one)))
    -- Step B: (1-eta) * r^5 > 2 * r^3 + 1 > 2 * eta * r^3 + eta
    have hB1 : 2 * (r * (r * (r * 1))) + 1 < (1 - eta) * (r * (r * (r * (r * (r * 1))))) := by
      have h4r3 : 4 * (r * (r * (r * 1))) < (1 - eta) * (r * (r * (r * (r * (r * 1))))) := by
        have h1 : 4 < (1 - eta) * r * r := by
          have h22 : (4 : F) = 2 * 2 := by change natCast 4 = natCast 2 * natCast 2; rw [← natCast_mul]
          rw [h22]
          exact OrdField.lt_trans (mul_lt_mul_of_pos_left' hr_gt2 h2pos)
            (mul_lt_mul_of_pos_right' h1me_r hr_pos)
        have hR : (1 - eta) * (r * (r * (r * (r * (r * 1))))) = ((1 - eta) * r * r) * (r * (r * (r * 1))) := by ac_rfl
        rw [hR]
        exact mul_lt_mul_of_pos_right' h1 (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos OrdField.zero_lt_one)))
      have h21 : 2 * (r * (r * (r * 1))) + 1 < 4 * (r * (r * (r * 1))) := by
        have h4_22 : (4 : F) = 2 + 2 := by change natCast (2 + 2) = natCast 2 + natCast 2; exact natCast_add 2 2
        rw [h4_22, right_distrib' (2 : F) 2 (r * (r * (r * 1)))]
        refine OrdField.add_lt_add_left ?_ (2 * (r * (r * (r * 1))))
        have h1_lt_8 : (1 : F) < 8 := by
          have h : (1 : F) + 7 = 8 := by rw [← natCast_one (F := F)]; exact (natCast_add 1 7).symm
          rw [← h]; have hp := OrdField.add_lt_add_left (pos_of_natCast_succ 6) (1 : F); rw [add_zero'] at hp; exact hp
        have hlt := OrdField.lt_trans h1_lt_8 hr3_gt8
        have h2gt1 : 1 * (r * (r * (r * 1))) < 2 * (r * (r * (r * 1))) :=
          mul_lt_mul_of_pos_right' (by
            have h := OrdField.add_lt_add_left OrdField.zero_lt_one (1 : F); rw [add_zero'] at h
            change (1 : F) < ((0 : F) + 1) + 1; rw [OrdField.zero_add]; exact h)
            (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos OrdField.zero_lt_one)))
        rw [OrdField.one_mul] at h2gt1
        exact OrdField.lt_trans hlt h2gt1
      exact OrdField.lt_trans h21 h4r3
    have hB2 : 2 * eta * (r * (r * (r * 1))) + eta < 2 * (r * (r * (r * 1))) + 1 := by
      have h1 : 2 * eta * (r * (r * (r * 1))) < 2 * (r * (r * (r * 1))) := by
        have h2r3 : 0 < 2 * (r * (r * (r * 1))) :=
          OrdField.mul_pos h2pos (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos (OrdField.mul_pos hr_pos OrdField.zero_lt_one)))
        have h := mul_lt_mul_of_pos_right' heta h2r3
        rw [OrdField.one_mul] at h
        have hL : eta * (2 * (r * (r * (r * 1)))) = 2 * eta * (r * (r * (r * 1))) := by ac_rfl
        rw [← hL]; exact h
      exact lt_of_lt_of_le' (add_lt_add_right' h1 eta) (le_of_lt' (OrdField.add_lt_add_left heta _))
    have hB := OrdField.lt_trans hB2 hB1
    -- Combine: 2*(1-eta)*r^5 - 2*eta*r^3 - 5*(1-eta)*r^2 - eta = ((1-eta)*r^5 - 5*(1-eta)*r^2) + ((1-eta)*r^5 - (2*eta*r^3 + eta)) > 0!
    have hsplit : 2 * (1 - eta) * (r * (r * (r * (r * (r * 1))))) - 2 * eta * (r * (r * (r * 1))) -
        5 * (1 - eta) * (r * (r * 1)) - eta =
        ((1 - eta) * (r * (r * (r * (r * (r * 1))))) - 5 * (1 - eta) * (r * (r * 1))) +
        ((1 - eta) * (r * (r * (r * (r * (r * 1))))) - (2 * eta * (r * (r * (r * 1))) + eta)) := by
      have h2 : (2 : F) = 1 + 1 := by change ((0 : F) + 1) + 1 = 1 + 1; rw [OrdField.zero_add]
      rw [h2]; simp only [OrdField.sub_eq_add_neg, right_distrib', OrdField.one_mul, neg_add']; ac_rfl
    rw [hsplit]
    exact add_pos' (sub_pos_of_lt' hA) (sub_pos_of_lt' hB)
  refine ⟨r, hr_pos, fun v0 v1 v2 hv => H2_ray_posDef hr_pos v0 v1 v2 hv, ?_⟩
  intro mu hmu
  exact odd_deg_pos_const_no_nonneg_factorization (n := 3) (by decide) (Q_eta_ray eta r) hQ0_pos mu hmu

end M5Algebra

section M5IVT

variable {F : Type} [IVTOrdField F]

/-- **Theorem 1a (Global Strict Hyperbolicity of Morin–McDonald at `M = 5`)**:
    For EVERY `a1, a2 : F` and EVERY `b2 > 0` (covering every realizable `M = 5` moment vector
    `U ∈ F⁶` with `H₂(U) ≻ 0` via exact affine covariance), the Morin–McDonald characteristic
    polynomial `P_MM_M5 a1 a2 b2` has **6 strictly ordered, pairwise distinct real roots**! -/
theorem theorem1a_morin_mcdonald_M5_globally_strictly_hyperbolic
    (a1 a2 b2 : F) (hb2 : 0 < b2) :
    HasStrictRealRoots (P_MM_M5 a1 a2 b2) 6 := by
  -- Step 1: Find the 2 strictly ordered roots s0 < 0 < s1 of p2(x) = x² - a1 x - 1
  have hp2_0 : evalPoly (p2_M5 a1) 0 < 0 := by
    rw [eval_p2_M5, mul_zero', mul_zero', OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
        neg_zero', OrdField.zero_add, OrdField.zero_add]
    exact neg_neg_of_pos' OrdField.zero_lt_one
  rcases monic_asymptotic_pos (F := F) [-1, -a1] 2 rfl 0 with ⟨M2, hM2_pos, _, hM2_ev, hNM2_ev, _⟩
  have hp2_ev : ∀ x : F, evalPoly (p2_M5 a1) x = powF x 2 + evalPoly [-1, -a1] x := by
    intro x; rw [eval_p2_M5, powF_two]; simp only [evalPoly, mul_zero', add_zero', OrdField.sub_eq_add_neg, mul_neg']; ac_rfl
  have hs0_ex := IVTOrdField.poly_ivt (p2_M5 a1) (-M2) 0 (neg_neg_of_pos' hM2_pos)
    (mul_neg_of_pos_of_neg' (by rw [hp2_ev]; exact hNM2_ev rfl) hp2_0)
  have hs1_ex := IVTOrdField.poly_ivt (p2_M5 a1) 0 M2 hM2_pos
    (mul_neg_of_neg_of_pos' hp2_0 (by rw [hp2_ev]; exact hM2_ev))
  rcases hs0_ex with ⟨s0, _, hs0_lt0, hs0_zero⟩
  rcases hs1_ex with ⟨s1, hs1_gt0, _, hs1_zero⟩
  -- Step 2: Find the 3 strictly ordered roots r0 < s0 < r1 < s1 < r2 of p3(x) = (x - a2)p2(x) - b2 x
  have hp3_s0 : 0 < evalPoly (p3_M5 a1 a2 b2) s0 := by
    rw [eval_p3_M5, hs0_zero, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add]
    exact neg_pos_of_neg' (mul_neg_of_pos_of_neg' hb2 hs0_lt0)
  have hp3_s1 : evalPoly (p3_M5 a1 a2 b2) s1 < 0 := by
    rw [eval_p3_M5, hs1_zero, mul_zero', OrdField.sub_eq_add_neg, OrdField.zero_add]
    exact neg_neg_of_pos' (OrdField.mul_pos hb2 hs1_gt0)
  let bd3 : F := absMax (absF s0) (absF s1)
  rcases monic_asymptotic_pos (F := F) [a2, a1 * a2 - 1 - b2, -(a1 + a2)] 3 rfl bd3 with
    ⟨M3, hM3_gt, _, hM3_ev, _, hNM3_ev⟩
  have hp3_ev : ∀ x : F, evalPoly (p3_M5 a1 a2 b2) x = powF x 3 + evalPoly [a2, a1 * a2 - 1 - b2, -(a1 + a2)] x := by
    intro x; unfold p3_M5; simp only [evalPoly, mul_zero', add_zero', mul_one', powF, OrdField.left_distrib]; ac_rfl
  have hNM3_lt_s0 : -M3 < s0 :=
    lt_of_lt_of_le' (neg_lt_neg' (lt_of_le_of_lt' (le_absMax_left _ _) hM3_gt)) (neg_absF_le s0)
  have hs1_lt_M3 : s1 < M3 :=
    lt_of_le_of_lt' (le_absF s1) (lt_of_le_of_lt' (le_absMax_right _ _) hM3_gt)
  rcases IVTOrdField.poly_ivt (p3_M5 a1 a2 b2) (-M3) s0 hNM3_lt_s0
    (mul_neg_of_neg_of_pos' (by rw [hp3_ev]; exact hNM3_ev rfl) hp3_s0) with ⟨r0, _, hr0_lt_s0, hr0_zero⟩
  rcases IVTOrdField.poly_ivt (p3_M5 a1 a2 b2) s0 s1 (OrdField.lt_trans hs0_lt0 hs1_gt0)
    (mul_neg_of_pos_of_neg' hp3_s0 hp3_s1) with ⟨r1, hs0_lt_r1, hr1_lt_s1, hr1_zero⟩
  rcases IVTOrdField.poly_ivt (p3_M5 a1 a2 b2) s1 M3 hs1_lt_M3
    (mul_neg_of_neg_of_pos' hp3_s1 (by rw [hp3_ev]; exact hM3_ev)) with ⟨r2, hs1_lt_r2, _, hr2_zero⟩
  -- Step 3: Interleave [r0, s0, r1, s1, r2] and apply roots_from_alternating_signs (n = 3)!
  let pts : Fin (2 * 3 - 1) → F := fun i =>
    match i.val with
    | 0 => r0
    | 1 => s0
    | 2 => r1
    | 3 => s1
    | _ => r2
  have hpts_inc : ∀ i j : Fin (2 * 3 - 1), i.val < j.val → pts i < pts j := by
    have h01 : r0 < s0 := hr0_lt_s0
    have h12 : s0 < r1 := hs0_lt_r1
    have h23 : r1 < s1 := hr1_lt_s1
    have h34 : s1 < r2 := hs1_lt_r2
    have h02 := OrdField.lt_trans h01 h12
    have h03 := OrdField.lt_trans h02 h23
    have h04 := OrdField.lt_trans h03 h34
    have h13 := OrdField.lt_trans h12 h23
    have h14 := OrdField.lt_trans h13 h34
    have h24 := OrdField.lt_trans h23 h34
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;>
      first | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | omega
  rcases P_MM_M5_monic_decomp a1 a2 b2 with ⟨q6, hq6_len, hq6_ev⟩
  let bd6 : F := absMax (absF r0) (absF r2)
  rcases monic_asymptotic_pos q6 6 hq6_len bd6 with ⟨M6, hM6_gt, _, hM6_ev, hNM6_ev, _⟩
  have hNM6_lt_r0 : -M6 < pts ⟨0, by omega⟩ :=
    lt_of_lt_of_le' (neg_lt_neg' (lt_of_le_of_lt' (le_absMax_left _ _) hM6_gt)) (neg_absF_le r0)
  have hr2_lt_M6 : pts ⟨2 * 3 - 2, by omega⟩ < M6 :=
    lt_of_le_of_lt' (le_absF r2) (lt_of_le_of_lt' (le_absMax_right _ _) hM6_gt)
  have hn3 : 1 ≤ 3 := by omega
  exact roots_from_alternating_signs (P_MM_M5 a1 a2 b2) 3 hn3 (-M6) M6 pts
    hNM6_lt_r0 hr2_lt_M6 hpts_inc (by rw [hq6_ev (-M6)]; exact hNM6_ev rfl) (by rw [hq6_ev M6]; exact hM6_ev) (by
    intro ⟨i, hi⟩
    match i with
    | 0 => exact ⟨fun _ => P_MM_M5_neg_at_p3_root hb2 hr0_zero, fun h => by dsimp only at h; omega⟩
    | 1 => exact ⟨fun h => by dsimp only at h; omega, fun _ => P_MM_M5_pos_at_p2_root hb2 hs0_zero⟩
    | 2 => exact ⟨fun _ => P_MM_M5_neg_at_p3_root hb2 hr1_zero, fun h => by dsimp only at h; omega⟩
    | 3 => exact ⟨fun h => by dsimp only at h; omega, fun _ => P_MM_M5_pos_at_p2_root hb2 hs1_zero⟩
    | 4 => exact ⟨fun _ => P_MM_M5_neg_at_p3_root hb2 hr2_zero, fun h => by dsimp only at h; omega⟩)

end M5IVT

end OddMoments
