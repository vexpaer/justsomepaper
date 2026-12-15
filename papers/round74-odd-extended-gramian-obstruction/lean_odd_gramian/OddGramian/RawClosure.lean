import OddGramian.Hermite

namespace OddGramian

namespace RawClosure

open Poly Hermite

section FieldHelpers

variable {K : Type} [LinOrderedField K]

theorem two_ne_zero : (2 : K) ≠ 0 := natCast_ne_zero (by decide)
theorem four_ne_zero : (4 : K) ≠ 0 := natCast_ne_zero (by decide)
theorem eight_ne_zero : (8 : K) ≠ 0 := natCast_ne_zero (by decide)

def half : K := LinOrderedField.inv 2

theorem two_mul_half : (2 : K) * half = 1 :=
  LinOrderedField.mul_inv_cancel 2 two_ne_zero

theorem half_mul_two : half * (2 : K) = 1 := by
  rw [mul_comm, two_mul_half]

private theorem pow_pos' {x : K} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

private theorem neg_lt_zero_mul_pos {a b : K} (ha : a * b < 0) (hb : 0 < b) : a < 0 := by
  rcases LinOrderedField.le_total 0 a with h | h
  · have hnonneg := LinOrderedField.mul_nonneg a b h ((LinOrderedField.lt_iff_le_not_le 0 b).mp hb).1
    exact absurd ha (fun hlt => ((LinOrderedField.lt_iff_le_not_le _ _).mp hlt).2 hnonneg)
  · rcases (by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exact Or.inr ha0 : a = 0 ∨ a ≠ 0) with ha0 | hne
    · rw [ha0, zero_mul] at ha
      exact absurd ha (fun hlt => ((LinOrderedField.lt_iff_le_not_le 0 0).mp hlt).2 (LinOrderedField.le_refl 0))
    · exact (LinOrderedField.lt_iff_le_not_le a 0).mpr ⟨h, fun h0 => hne (LinOrderedField.le_antisymm a 0 h h0)⟩

/-- Raw M=3 (n=2) Extended Gramian closure u_4^(ext)(u_0, u_1, u_2, u_3; chi) from Eq. (78). -/
def closureM3 (χ u0 u1 u2 u3 : K) : K :=
  u3 * u1 * LinOrderedField.inv u0 +
  χ * ((u3 - u2 * u1 * LinOrderedField.inv u0) * (u3 - u2 * u1 * LinOrderedField.inv u0)) *
    LinOrderedField.inv (u2 - u1 * u1 * LinOrderedField.inv u0)

/-- At Gaussian equilibrium (1, 0, 1, 0), u_4^(ext) = 0 for all chi. -/
theorem closureM3_eq_zero (χ : K) : closureM3 χ 1 0 1 0 = 0 := by
  unfold closureM3
  simp only [mul_zero, zero_mul, sub_eq_add_neg, neg_zero, add_zero]

/-- At skewed state (1, 0, 1, s), u_4^(ext) = chi * s^2. -/
theorem closureM3_skew (χ s : K) : closureM3 χ 1 0 1 s = χ * (s * s) := by
  unfold closureM3
  have hinv1 : LinOrderedField.inv (1 : K) = 1 := by
    have h := LinOrderedField.mul_inv_cancel (1 : K) (fun h => LinOrderedField.zero_ne_one h.symm)
    change (1 : K) * LinOrderedField.inv 1 = 1 at h
    rwa [one_mul] at h
  simp only [mul_zero, sub_eq_add_neg, neg_zero, add_zero, zero_add, hinv1, mul_one]

/-- Exact Jacobian partials of closureM3 at (1, 0, 1, s) derived from Eq. (78):
    d_u0 = 0, d_u1 = (1 - 2*chi)*s, d_u2 = -chi*s^2, d_u3 = 2*chi*s. -/
def jacM3Skew (s χ : K) : Fin 4 → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (1 - 2 * χ) * s
  | ⟨2, _⟩ => -(χ * s * s)
  | ⟨3, _⟩ => 2 * χ * s

/-- Characteristic polynomial P_4^(ext)(z) = z^4 - sum_{j=0}^3 (d_{u_j} u_4) z^j at (1, 0, 1, s). -/
def charPolyM3Skew (s χ : K) : Poly K :=
  ⟨fun k => match k with
    | 0 => -(jacM3Skew s χ ⟨0, by decide⟩)
    | 1 => -(jacM3Skew s χ ⟨1, by decide⟩)
    | 2 => -(jacM3Skew s χ ⟨2, by decide⟩)
    | 3 => -(jacM3Skew s χ ⟨3, by decide⟩)
    | 4 => 1
    | _ => 0⟩

/-- Cubic factor Q_3(z; s, chi) = z^3 - 2*chi*s*z^2 + chi*s^2*z + (2*chi - 1)*s. -/
def cubicFactorM3Skew (s χ : K) : Poly K :=
  ⟨fun k => match k with
    | 0 => (2 * χ - 1) * s
    | 1 => χ * s * s
    | 2 => -(2 * χ * s)
    | 3 => 1
    | _ => 0⟩

theorem charPolyM3Skew_eq_mulX_cubic (s χ : K) :
    charPolyM3Skew s χ = mulX (cubicFactorM3Skew s χ) := by
  ext k
  cases k with
  | zero => simp [charPolyM3Skew, jacM3Skew, mulX_coeff_zero, neg_zero]
  | succ k1 =>
    cases k1 with
    | zero =>
      simp [charPolyM3Skew, jacM3Skew, cubicFactorM3Skew, mulX_coeff_succ]
      let env : Nat → K := fun n => match n with | 0 => χ | _ => s
      have h2 : (2 : K) = intCast 2 := rfl
      rw [h2]
      exact RingNorm.eq_of_normR env
        (.neg (.mul (.sub (.const 1) (.mul (.const 2) (.var 0))) (.var 1)))
        (.mul (.sub (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)) rfl
    | succ k2 =>
      cases k2 with
      | zero => simp [charPolyM3Skew, jacM3Skew, cubicFactorM3Skew, mulX_coeff_succ, neg_neg]
      | succ k3 =>
        cases k3 with
        | zero => rfl
        | succ k4 =>
          cases k4 with
          | zero => rfl
          | succ k5 => rfl

/-- At Gaussian equilibrium s = 0, P_4^(ext)(z) = z^4 for all chi in K. -/
theorem charPolyM3Eq_eq_Xpow4 (χ : K) : charPolyM3Skew (0 : K) χ = Xpow 4 := by
  ext k
  cases k with
  | zero => simp [charPolyM3Skew, jacM3Skew, neg_zero, Xpow_coeff]
  | succ k1 =>
    cases k1 with
    | zero => simp [charPolyM3Skew, jacM3Skew, mul_zero, neg_zero, Xpow_coeff]
    | succ k2 =>
      cases k2 with
      | zero => simp [charPolyM3Skew, jacM3Skew, mul_zero, neg_zero, Xpow_coeff]
      | succ k3 =>
        cases k3 with
        | zero => simp [charPolyM3Skew, jacM3Skew, mul_zero, neg_zero, Xpow_coeff]
        | succ k4 =>
          cases k4 with
          | zero => rfl
          | succ k5 => rfl

/-- Exact equilibrium factor ptilde_{n+1}(z) = He_{n+1}(z) + (n*(n+1)/2) * He_{n-1}(z)
    from Theorem 7.1 (Eq. 81-82) at Gaussian equilibrium (where sigma_{n-1,n} = 0). -/
def ptilde (n : Nat) : Poly K :=
  add (He (n + 1)) (smul (natCast (n * (n + 1)) * half) (He (n - 1)))

theorem ptilde_coeff_gt (n j : Nat) (hj : n + 1 < j) :
    (ptilde n : Poly K).coeff j = 0 := by
  unfold ptilde
  rw [add_coeff, smul_coeff, He_coeff_gt (n + 1) j hj, He_coeff_gt (n - 1) j (by omega),
      mul_zero, add_zero]

theorem ptilde_coeff_top (n : Nat) :
    (ptilde n : Poly K).coeff (n + 1) = 1 := by
  unfold ptilde
  rw [add_coeff, smul_coeff, He_coeff_top (n + 1), He_coeff_gt (n - 1) (n + 1) (by omega),
      mul_zero, add_zero]

theorem ptilde_coeff_sub1 (n : Nat) (hn : 1 ≤ n) :
    (ptilde n : Poly K).coeff n = 0 := by
  unfold ptilde
  rw [add_coeff, smul_coeff]
  have h1 : (He (n + 1) : Poly K).coeff n = 0 := by
    have := He_coeff_sub1 (K := K) (n + 1) (by omega)
    rwa [Nat.succ_sub_one] at this
  have h2 : (He (n - 1) : Poly K).coeff n = 0 := He_coeff_gt (n - 1) n (by omega)
  rw [h1, h2, mul_zero, add_zero]

theorem ptilde_coeff_sub2 (n : Nat) (hn : 1 ≤ n) :
    (ptilde n : Poly K).coeff (n - 1) = 0 := by
  have h2 : (2 : K) * (ptilde n : Poly K).coeff (n - 1) = 0 := by
    unfold ptilde
    rw [add_coeff, smul_coeff, left_distrib]
    have hHe := He_coeff_sub2_mul_two (K := K) (n + 1) (Nat.succ_le_succ hn)
    rw [show n + 1 - 2 = n - 1 from by omega] at hHe
    have htop : (He (n - 1) : Poly K).coeff (n - 1) = 1 := He_coeff_top (n - 1)
    rw [hHe, htop, mul_one]
    rw [← mul_assoc (2 : K) (natCast (n * (n + 1))) half,
        mul_comm (2 : K) (natCast (n * (n + 1))),
        mul_assoc (natCast (n * (n + 1))) 2 half,
        two_mul_half, mul_one]
    rw [show n + 1 - 1 = n from by omega, Nat.mul_comm (n + 1) n, neg_add_cancel]
  have h1 := congrArg (half * ·) h2
  rw [← mul_assoc, half_mul_two, one_mul, mul_zero] at h1
  exact h1

theorem ptilde_coeff_sub3 (n : Nat) (hn : 2 ≤ n) :
    (ptilde n : Poly K).coeff (n - 2) = 0 := by
  unfold ptilde
  rw [add_coeff, smul_coeff]
  have h1 : (He (n + 1) : Poly K).coeff (n - 2) = 0 := by
    have := He_coeff_sub3 (K := K) (n + 1) (by omega)
    rwa [show n + 1 - 3 = n - 2 from by omega] at this
  have h2 : (He (n - 1) : Poly K).coeff (n - 2) = 0 := by
    have := He_coeff_sub1 (K := K) (n - 1) (by omega)
    rwa [show n - 1 - 1 = n - 2 from by omega] at this
  rw [h1, h2, mul_zero, add_zero]

theorem ptilde_coeff_sub4_mul_eight (n : Nat) (hn : 3 ≤ n) :
    (8 : K) * (ptilde n : Poly K).coeff (n - 3) =
      -(natCast ((n + 1) * n * (n - 1) * (n - 2))) := by
  unfold ptilde
  rw [add_coeff, smul_coeff, left_distrib]
  have hHe4 := He_coeff_sub4_mul_eight (K := K) (n + 1) (by omega)
  rw [show n + 1 - 4 = n - 3 from by omega,
      show n + 1 - 1 = n from by omega,
      show n + 1 - 2 = n - 1 from by omega,
      show n + 1 - 3 = n - 2 from by omega] at hHe4
  have hHe2 := He_coeff_sub2_mul_two (K := K) (n - 1) (by omega)
  rw [show n - 1 - 2 = n - 3 from by omega] at hHe2
  rw [hHe4]
  have h8 : (8 : K) = 2 * 2 * 2 := by
    change (natCast 8 : K) = natCast 2 * natCast 2 * natCast 2
    rw [← natCast_mul, ← natCast_mul]
  rw [h8, mul_assoc (2 * 2 : K) 2 (natCast (n * (n + 1)) * half * (He (n - 1) : Poly K).coeff (n - 3))]
  rw [mul_comm (2 : K) (natCast (n * (n + 1)) * half * (He (n - 1) : Poly K).coeff (n - 3))]
  rw [mul_assoc (natCast (n * (n + 1)) * half) ((He (n - 1) : Poly K).coeff (n - 3)) 2]
  rw [mul_comm ((He (n - 1) : Poly K).coeff (n - 3)) 2, hHe2]
  rw [mul_assoc (2 : K) 2 _, mul_comm (2 : K) (natCast (n * (n + 1)) * half * -natCast ((n - 1) * (n - 1 - 1)))]
  rw [mul_assoc (natCast (n * (n + 1)) * half) (-natCast ((n - 1) * (n - 1 - 1))) 2]
  rw [mul_comm (-natCast ((n - 1) * (n - 1 - 1))) 2]
  rw [← mul_assoc (natCast (n * (n + 1)) * half) 2 (-natCast ((n - 1) * (n - 1 - 1)))]
  rw [mul_assoc (natCast (n * (n + 1))) half 2, half_mul_two, mul_one]
  rw [mul_neg, mul_neg, show n - 1 - 1 = n - 2 from by omega]
  rw [← natCast_mul]
  have hN : n * (n + 1) * ((n - 1) * (n - 2)) = (n + 1) * n * (n - 1) * (n - 2) := by
    rw [Nat.mul_comm n (n + 1), Nat.mul_assoc ((n + 1) * n) (n - 1) (n - 2)]
  rw [hN]

  let N : K := natCast ((n + 1) * n * (n - 1) * (n - 2))
  change N + -((1 + 1) * N) = -N
  rw [right_distrib, one_mul, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem ptilde_coeff_sub4_neg (n : Nat) (hn : 3 ≤ n) :
    (ptilde n : Poly K).coeff (n - 3) < 0 := by
  have h8 := ptilde_coeff_sub4_mul_eight (K := K) n hn
  have hpos : 0 < ((n + 1) * n * (n - 1) * (n - 2) : Nat) := by
    have a1 : 0 < n + 1 := by omega
    have a2 : 0 < n := by omega
    have a3 : 0 < n - 1 := by omega
    have a4 : 0 < n - 2 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a1 a2) a3) a4
  have hnat : (0 : K) < natCast ((n + 1) * n * (n - 1) * (n - 2)) := natCast_pos hpos
  have hneg : (ptilde n : Poly K).coeff (n - 3) * (8 : K) < 0 := by
    rw [mul_comm, h8]
    exact neg_lt_zero_of_pos hnat
  exact neg_lt_zero_mul_pos hneg (natCast_pos (by decide : 0 < 8))

theorem ptilde_coeff_sub4_ne_zero (n : Nat) (hn : 3 ≤ n) :
    (ptilde n : Poly K).coeff (n - 3) ≠ 0 := by
  have hlt := ptilde_coeff_sub4_neg (K := K) n hn
  intro h0
  rw [h0] at hlt
  exact ((LinOrderedField.lt_iff_le_not_le (0 : K) 0).mp hlt).2 (LinOrderedField.le_refl 0)

/-- Exact M=5 (n=3) equilibrium factor ptilde_4(z) = z^4 - 3. -/
theorem ptilde3_eq_Xpow4_sub_3 :
    (ptilde 3 : Poly K) = sub (Xpow 4) (C 3) := by
  ext k
  cases k with
  | zero =>
    have h8 := ptilde_coeff_sub4_mul_eight (K := K) 3 (by decide)
    rw [show (3 - 3 : Nat) = 0 from rfl,
        show (3 + 1) * 3 * (3 - 1) * (3 - 2) = 24 from rfl] at h8
    change (8 : K) * (ptilde 3 : Poly K).coeff 0 = -(natCast (8 * 3)) at h8
    rw [natCast_mul] at h8
    have hinv8 : (8 : K) * LinOrderedField.inv 8 = 1 :=
      LinOrderedField.mul_inv_cancel 8 eight_ne_zero
    have h1 := congrArg (LinOrderedField.inv (8 : K) * ·) h8
    rw [← mul_assoc, mul_comm (LinOrderedField.inv 8) 8, hinv8, one_mul] at h1
    rw [mul_neg, ← mul_assoc, mul_comm (LinOrderedField.inv 8) (natCast 8),
        show (natCast 8 : K) = 8 from rfl, hinv8, one_mul] at h1
    rw [h1]
    simp [sub_coeff, Xpow_coeff, C_coeff_zero, sub_eq_add_neg, zero_add]; rfl
  | succ k1 =>
    cases k1 with
    | zero =>
      have h := ptilde_coeff_sub3 (K := K) 3 (by decide)
      rw [show (3 - 2 : Nat) = 1 from rfl] at h
      rw [h]; simp [sub_coeff, Xpow_coeff, C_coeff_succ, sub_self]
    | succ k2 =>
      cases k2 with
      | zero =>
        have h := ptilde_coeff_sub2 (K := K) 3 (by decide)
        rw [show (3 - 1 : Nat) = 2 from rfl] at h
        rw [h]; simp [sub_coeff, Xpow_coeff, C_coeff_succ, sub_self]
      | succ k3 =>
        cases k3 with
        | zero =>
          have h := ptilde_coeff_sub1 (K := K) 3 (by decide)
          rw [h]; simp [sub_coeff, Xpow_coeff, C_coeff_succ, sub_self]
        | succ k4 =>
          cases k4 with
          | zero =>
            have h := ptilde_coeff_top (K := K) 3
            rw [h]; simp [sub_coeff, Xpow_coeff, C_coeff_succ, sub_eq_add_neg, neg_zero, add_zero]
          | succ k5 =>
            have h := ptilde_coeff_gt (K := K) 3 (k5 + 5) (by omega)
            rw [h]; simp [sub_coeff, Xpow_coeff, C_coeff_succ, sub_self]

/-- Factorial for the gauge-orbit realizability deficit sigma_{n,n}^(clos). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Closed-moment Hankel determinant ratio / realizability deficit on the full (rho, v, theta)
    Maxwellian orbit: sigma_{n,n}^(clos) = -(n! * (n-1) / 2) * rho * theta^n < 0 for n >= 2. -/
def sigmaClos (n : Nat) (ρ θ : K) : K :=
  -(natCast (fact n * (n - 1)) * half * ρ * (θ ^ n))

theorem sigmaClos_neg (n : Nat) (hn : 2 ≤ n) {ρ θ : K} (hρ : 0 < ρ) (hθ : 0 < θ) :
    sigmaClos n ρ θ < 0 := by
  unfold sigmaClos
  have hfn : 0 < fact n * (n - 1) := Nat.mul_pos (fact_pos n) (by omega)
  have hc : (0 : K) < natCast (fact n * (n - 1)) := natCast_pos hfn
  have hhalf : (0 : K) < half := inv_pos (natCast_pos (by decide : 0 < 2))
  have hpow : (0 : K) < θ ^ n := pow_pos' hθ n
  have h1 : (0 : K) < natCast (fact n * (n - 1)) * half * ρ * (θ ^ n) :=
    mul_pos (mul_pos (mul_pos hc hhalf) hρ) hpow
  exact neg_lt_zero_of_pos h1

end FieldHelpers

end RawClosure

end OddGramian
