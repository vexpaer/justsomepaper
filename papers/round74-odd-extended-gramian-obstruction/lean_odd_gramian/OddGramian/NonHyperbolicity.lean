import OddGramian.RawClosure

namespace OddGramian

namespace NonHyperbolicity

open Poly Hermite RawClosure

section Theorems

variable {K : Type} [LinOrderedField K]

private theorem lt_of_lt_of_le' {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have h1 := (LinOrderedField.lt_iff_le_not_le a b).mp hab
  refine (LinOrderedField.lt_iff_le_not_le a c).mpr ⟨LinOrderedField.le_trans a b c h1.1 hbc, fun hca => ?_⟩
  exact h1.2 (LinOrderedField.le_trans b c a hbc hca)

private theorem sq_pos_of_ne_zero {x : K} (hx : x ≠ 0) : 0 < x * x := by
  rcases LinOrderedField.le_total 0 x with h | h
  · have hpos : 0 < x := (LinOrderedField.lt_iff_le_not_le 0 x).mpr ⟨h, fun h0 => hx (LinOrderedField.le_antisymm 0 x h h0).symm⟩
    exact mul_pos hpos hpos
  · have hn : 0 < -x := by
      have h1 : (-x) + x ≤ (-x) + 0 := LinOrderedField.add_le_add_left _ _ (-x) h
      rw [neg_add_cancel, add_zero] at h1
      exact (LinOrderedField.lt_iff_le_not_le 0 (-x)).mpr ⟨h1, fun h0 =>
        hx (by have h2 := congrArg (- ·) (LinOrderedField.le_antisymm 0 (-x) h1 h0); rw [neg_zero, neg_neg] at h2; exact h2.symm)⟩
    have hp := mul_pos hn hn
    rwa [neg_mul_neg] at hp

private theorem sq_nonneg' (x : K) : 0 ≤ x * x := by
  by_cases hx : x = 0
  · rw [hx, mul_zero]; exact LinOrderedField.le_refl 0
  · exact ((LinOrderedField.lt_iff_le_not_le 0 (x * x)).mp (sq_pos_of_ne_zero hx)).1

private theorem neg_lt_zero_mul_pos' {a b : K} (ha : a * b < 0) (hb : 0 < b) : a < 0 := by
  rcases LinOrderedField.le_total 0 a with h | h
  · have hnonneg := LinOrderedField.mul_nonneg a b h ((LinOrderedField.lt_iff_le_not_le 0 b).mp hb).1
    exact absurd ha (fun hlt => ((LinOrderedField.lt_iff_le_not_le _ _).mp hlt).2 hnonneg)
  · by_cases ha0 : a = 0
    · rw [ha0, zero_mul] at ha
      exact absurd ha (fun hlt => ((LinOrderedField.lt_iff_le_not_le 0 0).mp hlt).2 (LinOrderedField.le_refl 0))
    · exact (LinOrderedField.lt_iff_le_not_le a 0).mpr ⟨h, fun h0 => ha0 (LinOrderedField.le_antisymm a 0 h h0)⟩

-- ============================================================
-- THEOREM 1: Universal Equilibrium Non-Hyperbolicity (n >= 3)
-- and M=3 Quadruple Root at 0
-- ============================================================

/-- Theorem 1a: For M=3 (n=2), at Gaussian equilibrium the characteristic polynomial is z^4
    for all chi in K, so any splitting forces a quadruple root at 0. -/
theorem m3_equilibrium_quadruple_zero (χ : K) (r : Fin 4 → K)
    (hEq : charPolyM3Skew (0 : K) χ = prodLinear r) :
    ∀ i : Fin 4, r i = 0 := by
  rw [charPolyM3Eq_eq_Xpow4] at hEq
  have hc1 : (Xpow 4 : Poly K).coeff 3 = 0 := by simp [Xpow_coeff]
  have hc2 : (Xpow 4 : Poly K).coeff 2 = 0 := by simp [Xpow_coeff]
  have hr1 : finSum r = 0 := by
    have h := prodLinear_coeff_sub1 r (by decide : 1 ≤ 4)
    rw [← hEq, hc1] at h
    have h' := congrArg (- ·) h.symm
    change -(-finSum r) = -(0 : K) at h'
    rwa [neg_zero, neg_neg] at h'
  have hr2 : finSum (fun i => r i * r i) = 0 := by
    have h := prodLinear_coeff_sub2 r (by decide : 2 ≤ 4)
    rw [← hEq, hc2, hr1, mul_zero, zero_mul, sub_eq_add_neg, zero_add] at h
    have h' := congrArg (- ·) h.symm
    change -(-finSum (fun i => r i * r i)) = -(0 : K) at h'
    rwa [neg_zero, neg_neg] at h'
  exact (finSum_sq_eq_zero_iff r).mp hr2

/-- Theorem 1b: For all odd M = 2n - 1 >= 5 (n >= 3) and all chi in K,
    the equilibrium factor ptilde_{n+1} cannot split into linear factors over K. -/
theorem general_odd_equilibrium_nonhyperbolic (n : Nat) (hn : 3 ≤ n) :
    ∀ r : Fin (n + 1) → K, (ptilde n : Poly K) ≠ prodLinear r := by
  apply not_prodLinear_of_vanishing_top2 (by omega : 2 ≤ n + 1) (ptilde n)
  · rw [show n + 1 - 1 = n from by omega]
    exact ptilde_coeff_sub1 n (by omega)
  · rw [show n + 1 - 2 = n - 1 from by omega]
    exact ptilde_coeff_sub2 n (by omega)
  · refine ⟨n - 3, by omega, ?_⟩
    exact ptilde_coeff_sub4_ne_zero n hn

/-- Theorem 1c (M=5 explicit case): ptilde_4(z) = z^4 - 3 cannot split over K. -/
theorem m5_equilibrium_nonhyperbolic :
    ∀ r : Fin 4 → K, (sub (Xpow 4) (C 3) : Poly K) ≠ prodLinear r := by
  rw [← ptilde3_eq_Xpow4_sub_3]
  exact general_odd_equilibrium_nonhyperbolic 3 (by decide)

-- ============================================================
-- THEOREM 2: Full (rho, v, theta) Gauge-Orbit Realizability Deficit
-- ============================================================

/-- Theorem 2: On the entire (rho, v, theta) Maxwellian gauge orbit (rho > 0, theta > 0),
    sigma_{n,n}^(clos) < 0 for all n >= 2, violating Hamburger realizability. -/
theorem gauge_orbit_realizability_deficit (n : Nat) (hn : 2 ≤ n)
    {ρ θ : K} (hρ : 0 < ρ) (hθ : 0 < θ) :
    sigmaClos n ρ θ < 0 :=
  sigmaClos_neg n hn hρ hθ

-- ============================================================
-- THEOREM 3: Exact M=3 Skewness Dichotomy Away from Equilibrium
-- ============================================================

private def disc34Lhs : RingNorm.RExpr :=
  let s := RingNorm.RExpr.var 0
  let B := RingNorm.RExpr.mul (.neg (.const 3)) s
  let C := RingNorm.RExpr.mul (.const 3) (.mul s s)
  let D := s
  .add (.sub (.sub (.sub
    (.mul (.mul B B) (.mul C C))
    (.mul (.const 4) (.mul (.mul C C) C)))
    (.mul (.mul (.const 16) (.mul (.mul B B) B)) D))
    (.mul (.const 432) (.mul D D)))
    (.mul (.mul (.mul (.const 72) B) C) D)

private def disc34Rhs : RingNorm.RExpr :=
  let s := RingNorm.RExpr.var 0
  let s2p4 := RingNorm.RExpr.add (.mul s s) (.const 4)
  .mul (.neg (.const 27)) (.mul (.mul s s) (.mul s2p4 s2p4))

private theorem disc34_norm_eq : RingNorm.normR disc34Lhs = RingNorm.normR disc34Rhs := rfl

private def disc64ScaleLhs : RingNorm.RExpr :=
  let e0 := RingNorm.RExpr.var 0
  let e1 := RingNorm.RExpr.var 1
  let e2 := RingNorm.RExpr.var 2
  .mul (.const 64)
    (.add (.sub (.sub (.sub
      (.mul (.mul (.mul e0 e0) e1) e1)
      (.mul (.mul (.mul (.const 4) e1) e1) e1))
      (.mul (.mul (.mul (.mul (.const 4) e0) e0) e0) e2))
      (.mul (.mul (.const 27) e2) e2))
      (.mul (.mul (.mul (.const 18) e0) e1) e2))

private def disc64ScaleRhs : RingNorm.RExpr :=
  let B := RingNorm.RExpr.mul (.const 2) (.var 0)
  let C := RingNorm.RExpr.mul (.const 4) (.var 1)
  let D := RingNorm.RExpr.mul (.const 2) (.var 2)
  .add (.sub (.sub (.sub
    (.mul (.mul B B) (.mul C C))
    (.mul (.const 4) (.mul (.mul C C) C)))
    (.mul (.mul (.const 16) (.mul (.mul B B) B)) D))
    (.mul (.const 432) (.mul D D)))
    (.mul (.mul (.mul (.const 72) B) C) D)

private theorem disc64Scale_norm_eq : RingNorm.normR disc64ScaleLhs = RingNorm.normR disc64ScaleRhs := rfl

/-- Theorem 3a (chi = 3/4, unique gauge-invariant M=3 closure):
    For every s != 0, Q_3(z; s, 3/4) has strictly negative cubic discriminant
    64 * Delta_3 = -27 * s^2 * (s^2 + 4)^2 < 0, hence cannot split over K. -/
theorem m3_skew_gauge_invariant_nonhyperbolic (s : K) (hs : s ≠ 0) :
    ∀ r : Fin 3 → K, cubicFactorM3Skew s (3 * LinOrderedField.inv 4) ≠ prodLinear r := by
  apply not_prodLinear_three_of_cubicDisc_neg
  have hinv4 : (4 : K) * LinOrderedField.inv 4 = 1 :=
    LinOrderedField.mul_inv_cancel 4 four_ne_zero
  let χ : K := 3 * LinOrderedField.inv 4
  have h2b : (2 : K) * (cubicFactorM3Skew s χ).coeff 2 = (-3 : K) * s := by
    change (2 : K) * -(2 * (3 * LinOrderedField.inv 4) * s) = (-3 : K) * s
    rw [mul_neg, ← mul_assoc (2 : K) (2 * (3 * LinOrderedField.inv 4)) s]
    have h4 : (2 : K) * (2 * (3 * LinOrderedField.inv 4)) = (3 : K) := by
      have h22 : (2 : K) * 2 = 4 := by
        change (natCast 2 : K) * natCast 2 = natCast 4; rw [← natCast_mul]
      rw [← mul_assoc, h22, mul_comm 4 (3 * LinOrderedField.inv 4),
          mul_assoc 3 (LinOrderedField.inv 4) 4, mul_comm (LinOrderedField.inv 4) 4, hinv4, mul_one]
    rw [h4, neg_mul]
  have h4c : (4 : K) * (cubicFactorM3Skew s χ).coeff 1 = 3 * (s * s) := by
    change (4 : K) * (3 * LinOrderedField.inv 4 * s * s) = 3 * (s * s)
    rw [mul_assoc (3 * LinOrderedField.inv 4) s s,
        ← mul_assoc (4 : K) (3 * LinOrderedField.inv 4) (s * s),
        mul_comm 4 (3 * LinOrderedField.inv 4), mul_assoc 3 (LinOrderedField.inv 4) 4,
        mul_comm (LinOrderedField.inv 4) 4, hinv4, mul_one]
  have h2d : (2 : K) * (cubicFactorM3Skew s χ).coeff 0 = s := by
    change (2 : K) * ((2 * (3 * LinOrderedField.inv 4) - 1) * s) = s
    rw [← mul_assoc (2 : K) (2 * (3 * LinOrderedField.inv 4) - 1) s]
    have h1 : (2 : K) * (2 * (3 * LinOrderedField.inv 4) - 1) = 1 := by
      rw [mul_sub, mul_one, ← mul_assoc]
      have h22 : (2 : K) * 2 = 4 := by
        change (natCast 2 : K) * natCast 2 = natCast 4; rw [← natCast_mul]
      rw [h22, mul_comm 4 (3 * LinOrderedField.inv 4), mul_assoc 3 (LinOrderedField.inv 4) 4,
          mul_comm (LinOrderedField.inv 4) 4, hinv4, mul_one]
      let env0 : Nat → K := fun _ => 0
      change intCast 3 - intCast 2 = intCast 1
      exact RingNorm.eq_of_normR env0 (.sub (.const 3) (.const 2)) (.const 1) rfl
    rw [h1, one_mul]
  let b := (cubicFactorM3Skew s χ).coeff 2
  let c := (cubicFactorM3Skew s χ).coeff 1
  let d := (cubicFactorM3Skew s χ).coeff 0
  have h64 : (64 : K) * cubicDisc b c d =
      ((2 * b) * (2 * b)) * ((4 * c) * (4 * c)) -
      4 * ((4 * c) * (4 * c) * (4 * c)) -
      16 * ((2 * b) * (2 * b) * (2 * b)) * (2 * d) -
      432 * ((2 * d) * (2 * d)) +
      72 * (2 * b) * (4 * c) * (2 * d) := by
    let env3 : Nat → K := fun n => match n with | 0 => b | 1 => c | _ => d
    have h2 : (2 : K) = intCast 2 := rfl
    have h4 : (4 : K) = intCast 4 := rfl
    have h16 : (16 : K) = intCast 16 := rfl
    have h18 : (18 : K) = intCast 18 := rfl
    have h27 : (27 : K) = intCast 27 := rfl
    have h64c : (64 : K) = intCast 64 := rfl
    have h72 : (72 : K) = intCast 72 := rfl
    have h432 : (432 : K) = intCast 432 := rfl
    unfold cubicDisc
    rw [h2, h4, h16, h18, h27, h64c, h72, h432]
    exact RingNorm.eq_of_normR env3 disc64ScaleLhs disc64ScaleRhs disc64Scale_norm_eq
  have hrw : ((-3 * s) * (-3 * s)) * ((3 * (s * s)) * (3 * (s * s))) -
      4 * ((3 * (s * s)) * (3 * (s * s)) * (3 * (s * s))) -
      16 * ((-3 * s) * (-3 * s) * (-3 * s)) * s -
      432 * (s * s) +
      72 * (-3 * s) * (3 * (s * s)) * s =
      (-(27 : K)) * ((s * s) * ((s * s + 4) * (s * s + 4))) := by
    let env1 : Nat → K := fun _ => s
    change ((-(intCast 3) * s) * (-(intCast 3) * s)) * ((intCast 3 * (s * s)) * (intCast 3 * (s * s))) -
      intCast 4 * ((intCast 3 * (s * s)) * (intCast 3 * (s * s)) * (intCast 3 * (s * s))) -
      intCast 16 * ((-(intCast 3) * s) * (-(intCast 3) * s) * (-(intCast 3) * s)) * s -
      intCast 432 * (s * s) +
      intCast 72 * (-(intCast 3) * s) * (intCast 3 * (s * s)) * s =
      (-(intCast 27)) * ((s * s) * ((s * s + intCast 4) * (s * s + intCast 4)))
    exact RingNorm.eq_of_normR env1 disc34Lhs disc34Rhs disc34_norm_eq
  have hneg64 : cubicDisc b c d * (64 : K) < 0 := by
    rw [mul_comm, h64, h2b, h4c, h2d, hrw]
    have hs2 : 0 < s * s := sq_pos_of_ne_zero hs
    have hs4 : s * s + 4 ≠ 0 := by
      have hpos : 0 < s * s + 4 := by
        have h4pos : (0 : K) < 4 := natCast_pos (by decide : 0 < 4)
        have hle : (4 : K) ≤ s * s + 4 := by
          have h1 : (4 : K) + 0 ≤ (4 : K) + s * s := LinOrderedField.add_le_add_left _ _ (4 : K) (sq_nonneg' s)
          rwa [add_zero, add_comm (4 : K) _] at h1
        exact lt_of_lt_of_le' h4pos hle
      intro h0; rw [h0] at hpos
      exact ((LinOrderedField.lt_iff_le_not_le (0 : K) 0).mp hpos).2 (LinOrderedField.le_refl 0)
    have hsq4 : 0 < (s * s + 4) * (s * s + 4) := sq_pos_of_ne_zero hs4
    have hpos : 0 < (s * s) * ((s * s + 4) * (s * s + 4)) := mul_pos hs2 hsq4
    have hprod : (-(27 : K)) * ((s * s) * ((s * s + 4) * (s * s + 4))) =
        -((27 : K) * ((s * s) * ((s * s + 4) * (s * s + 4)))) := by
      rw [neg_mul]
    rw [hprod]
    exact neg_lt_zero_of_pos (mul_pos (natCast_pos (by decide : 0 < 27)) hpos)
  exact neg_lt_zero_mul_pos' hneg64 (natCast_pos (by decide : 0 < 64))

/-- Theorem 3b (chi = 1/2): For every s != 0, Q_3(z; s, 1/2) = z * (z^2 - s*z + s^2/2),
    and the quadratic factor has NO root in K (since r^2 - s*r + s^2/2 = (r - s/2)^2 + s^2/4 > 0). -/
theorem m3_skew_chi_half_no_nonzero_root (s : K) (hs : s ≠ 0) (r : K) :
    r * r - s * r + half * (s * s) ≠ 0 := by
  have hsq : r * r - s * r + half * (s * s) =
      (r - half * s) * (r - half * s) + (half * s) * (half * s) := by
    let env : Nat → K := fun n => match n with | 0 => r | _ => half * s
    have hs_eq : s = 2 * (half * s) := by
      rw [← mul_assoc, two_mul_half, one_mul]
    have hhalf_eq : half * (s * s) = 2 * ((half * s) * (half * s)) := by
      symm
      rw [← mul_assoc (2 : K) (half * s) (half * s), ← mul_assoc (2 : K) half s,
          two_mul_half, one_mul, mul_comm s (half * s), mul_assoc half s s]
    have hsr : s * r = (2 * (half * s)) * r := congrArg (· * r) hs_eq
    rw [hhalf_eq, hsr]
    have h2 : (2 : K) = intCast 2 := rfl
    rw [h2]
    exact RingNorm.eq_of_normR env
      (.add (.sub (.mul (.var 0) (.var 0)) (.mul (.mul (.const 2) (.var 1)) (.var 0)))
            (.mul (.const 2) (.mul (.var 1) (.var 1))))
      (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
            (.mul (.var 1) (.var 1))) rfl
  rw [hsq]
  have h1 : 0 ≤ (r - half * s) * (r - half * s) := sq_nonneg' _
  have hhs : half * s ≠ 0 := by
    intro h0
    have := congrArg (2 * ·) h0
    rw [← mul_assoc, two_mul_half, one_mul, mul_zero] at this
    exact hs this
  have h2 : 0 < (half * s) * (half * s) := sq_pos_of_ne_zero hhs
  have hsum : 0 < (r - half * s) * (r - half * s) + (half * s) * (half * s) := by
    have hle : (half * s) * (half * s) ≤ (r - half * s) * (r - half * s) + (half * s) * (half * s) := by
      have h1' : (half * s) * (half * s) + 0 ≤ (half * s) * (half * s) + (r - half * s) * (r - half * s) :=
        LinOrderedField.add_le_add_left _ _ ((half * s) * (half * s)) h1
      rwa [add_zero, add_comm ((half * s) * (half * s)) _] at h1'
    exact lt_of_lt_of_le' h2 hle
  intro h0
  rw [h0] at hsum
  exact ((LinOrderedField.lt_iff_le_not_le (0 : K) 0).mp hsum).2 (LinOrderedField.le_refl 0)

/-- General-chi inner polynomial q4(s, chi) in Delta_3 = s^2 * (q4(s, chi) - 27*(2*chi - 1)^2). -/
def q4Skew (s χ : K) : K :=
  (4 * χ * χ * χ * χ - 4 * χ * χ * χ) * (s * s * s * s) +
  (64 * χ * χ * χ * χ - 104 * χ * χ * χ + 36 * χ * χ) * (s * s)

private def genChiLhs : RingNorm.RExpr :=
  let s := RingNorm.RExpr.var 0
  let x := RingNorm.RExpr.var 1
  let eb := RingNorm.RExpr.neg (.mul (.mul (.const 2) x) s)
  let ec := RingNorm.RExpr.mul (.mul x s) s
  let ed := RingNorm.RExpr.mul (.sub (.mul (.const 2) x) (.const 1)) s
  .add (.sub (.sub (.sub
    (.mul (.mul (.mul eb eb) ec) ec)
    (.mul (.mul (.mul (.const 4) ec) ec) ec))
    (.mul (.mul (.mul (.mul (.const 4) eb) eb) eb) ed))
    (.mul (.mul (.const 27) ed) ed))
    (.mul (.mul (.mul (.const 18) eb) ec) ed)

private def genChiRhs : RingNorm.RExpr :=
  let s := RingNorm.RExpr.var 0
  let x := RingNorm.RExpr.var 1
  let s2 := RingNorm.RExpr.mul s s
  let mul4 (c : Int) := RingNorm.RExpr.mul (.mul (.mul (.mul (.const c) x) x) x) x
  let mul3 (c : Int) := RingNorm.RExpr.mul (.mul (.mul (.const c) x) x) x
  let mul2 (c : Int) := RingNorm.RExpr.mul (.mul (.const c) x) x
  let s4L := RingNorm.RExpr.mul (.mul (.mul s s) s) s
  let q4 := RingNorm.RExpr.add
    (.mul (.sub (mul4 4) (mul3 4)) s4L)
    (.mul (.add (.sub (mul4 64) (mul3 104)) (mul2 36)) s2)
  let twoXm1 := RingNorm.RExpr.sub (.mul (.const 2) x) (.const 1)
  .mul s2 (.sub q4 (.mul (.const 27) (.mul twoXm1 twoXm1)))

private theorem genChi_norm_eq : RingNorm.normR genChiLhs = RingNorm.normR genChiRhs := rfl

theorem cubicDisc_M3Skew_formula (s χ : K) :
    cubicDisc ((cubicFactorM3Skew s χ).coeff 2)
              ((cubicFactorM3Skew s χ).coeff 1)
              ((cubicFactorM3Skew s χ).coeff 0) =
      (s * s) * (q4Skew s χ - 27 * ((2 * χ - 1) * (2 * χ - 1))) := by
  let env : Nat → K := fun n => match n with | 0 => s | _ => χ
  have h1 : (1 : K) = intCast 1 := rfl
  have h2 : (2 : K) = intCast 2 := rfl
  have h4 : (4 : K) = intCast 4 := rfl
  have h18 : (18 : K) = intCast 18 := rfl
  have h27 : (27 : K) = intCast 27 := rfl
  have h36 : (36 : K) = intCast 36 := rfl
  have h64 : (64 : K) = intCast 64 := rfl
  have h104 : (104 : K) = intCast 104 := rfl
  change cubicDisc (-(2 * χ * s)) (χ * s * s) ((2 * χ - 1) * s) =
    (s * s) * ((4 * χ * χ * χ * χ - 4 * χ * χ * χ) * (s * s * s * s) +
      (64 * χ * χ * χ * χ - 104 * χ * χ * χ + 36 * χ * χ) * (s * s) -
      27 * ((2 * χ - 1) * (2 * χ - 1)))
  unfold cubicDisc
  rw [h1, h2, h4, h18, h27, h36, h64, h104]
  exact RingNorm.eq_of_normR env genChiLhs genChiRhs genChi_norm_eq

/-- Theorem 3c (General chi != 1/2): For any s != 0 with q4Skew s chi < 27*(2*chi - 1)^2,
    Q_3(z; s, chi) has strictly negative discriminant and cannot split over K. -/
theorem m3_skew_general_chi_local_nonhyperbolic (s χ : K) (hs : s ≠ 0)
    (hsmall : q4Skew s χ < 27 * ((2 * χ - 1) * (2 * χ - 1))) :
    ∀ r : Fin 3 → K, cubicFactorM3Skew s χ ≠ prodLinear r := by
  apply not_prodLinear_three_of_cubicDisc_neg
  rw [cubicDisc_M3Skew_formula]
  have hs2 : 0 < s * s := sq_pos_of_ne_zero hs
  let D := 27 * ((2 * χ - 1) * (2 * χ - 1))
  have hneg : q4Skew s χ - D < 0 := by
    have hlt := (LinOrderedField.lt_iff_le_not_le _ _).mp hsmall
    have hle : q4Skew s χ - D ≤ 0 := by
      have h1 : (-D) + q4Skew s χ ≤ (-D) + D := LinOrderedField.add_le_add_left _ _ (-D) hlt.1
      rwa [add_comm (-D) (q4Skew s χ), neg_add_cancel] at h1
    refine (LinOrderedField.lt_iff_le_not_le _ _).mpr ⟨hle, fun h0 => ?_⟩
    have h1 : D + 0 ≤ D + (q4Skew s χ - D) := LinOrderedField.add_le_add_left _ _ D h0
    rw [add_zero, add_comm D _, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact hlt.2 h1
  have hpos : 0 < -(q4Skew s χ - D) := by
    have hlt := (LinOrderedField.lt_iff_le_not_le _ _).mp hneg
    have hle : 0 ≤ -(q4Skew s χ - D) := by
      have h1 : (-(q4Skew s χ - D)) + (q4Skew s χ - D) ≤ (-(q4Skew s χ - D)) + 0 :=
        LinOrderedField.add_le_add_left _ _ (-(q4Skew s χ - D)) hlt.1
      rwa [neg_add_cancel, add_zero] at h1
    refine (LinOrderedField.lt_iff_le_not_le _ _).mpr ⟨hle, fun h0 => ?_⟩
    have h1 : (q4Skew s χ - D) + (-(q4Skew s χ - D)) ≤ (q4Skew s χ - D) + 0 :=
      LinOrderedField.add_le_add_left _ _ (q4Skew s χ - D) h0
    rw [add_zero, add_neg_cancel] at h1
    exact hlt.2 h1
  have hprod : (s * s) * (q4Skew s χ - D) = -((s * s) * -(q4Skew s χ - D)) := by
    rw [mul_neg, neg_neg]
  change (s * s) * (q4Skew s χ - D) < 0
  rw [hprod]
  exact neg_lt_zero_of_pos (mul_pos hs2 hpos)

-- ============================================================
-- THEOREM 4: Exact Diagnosis of the M <= 13 Numerical Claim
-- ============================================================

/-- Theorem 4a: Replacing u_{2n}^(clos) with true equilibrium u_{2n}^(eq) replaces ptilde_{n+1}
    with He_{n+1}. By the three-term recurrence, He_{n-1} and He_{n+1} have no nonzero common root. -/
theorem diagnosis_no_common_nonzero_root (n : Nat) (hn : 1 ≤ n) (r : K) (hr : r ≠ 0)
    (h1 : eval (He (n - 1) : Poly K) (n - 1) r = 0)
    (h2 : eval (He (n + 1) : Poly K) (n + 1) r = 0) : False :=
  he_no_common_nonzero_root n hn r hr h1 h2

/-- Theorem 4b: At z = 0, He_{n-1}(0) = He_{n+1}(0) = 0 when n is even, and both are nonzero when n is odd. -/
theorem diagnosis_zero_root_parity (n : Nat) (hn : 1 ≤ n) :
    (n % 2 = 0 → eval (He (n - 1) : Poly K) (n - 1) 0 = 0 ∧ eval (He (n + 1) : Poly K) (n + 1) 0 = 0) ∧
    (n % 2 = 1 → eval (He (n - 1) : Poly K) (n - 1) 0 ≠ 0 ∧ eval (He (n + 1) : Poly K) (n + 1) 0 ≠ 0) := by
  constructor
  · intro hev
    exact ⟨(He_eval_zero_parity (n - 1)).2 (by omega), (He_eval_zero_parity (n + 1)).2 (by omega)⟩
  · intro hodd
    exact ⟨(He_eval_zero_parity (n - 1)).1 (by omega), (He_eval_zero_parity (n + 1)).1 (by omega)⟩

end Theorems

end NonHyperbolicity

end OddGramian
