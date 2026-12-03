import F19.TwoLevelHighOrder

/-! Radial off-diagonal Wigner profiles and the exact vacuum cross integral. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace F19

/-- Generalized Laguerre polynomial `L_m^(α)(v)` for `m, α : ℕ`. -/
def genLaguerre (m α : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ j) * (Nat.choose (m + α) (m - j) : ℝ) * (v ^ j) / (Nat.factorial j : ℝ)

/-- Radial off-diagonal Wigner profile `g_{m,n}(u)` for `m ≤ n`. -/
def crossWignerRadial (m n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) * Real.sqrt ((Nat.factorial m : ℝ) / (Nat.factorial n : ℝ)) *
    ((2 * u) ^ (((n - m : ℕ) : ℝ) / 2)) * genLaguerre m (n - m) (2 * u)

/-- Radial off-diagonal Wigner L¹ integral `I_{m,n} = ∫_0^∞ |g_{m,n}(u)| du`. -/
def crossWignerL1 (m n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), |crossWignerRadial m n u|

/-- The vacuum cross term has an exact radial integral. -/
theorem crossWignerL1_vacuum (n : ℕ) : crossWignerL1 0 n = Real.sqrt (B_n n) := by
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hγ : 0 < Real.Gamma ((n : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  let C : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (n.factorial : ℝ)
  have hI : crossWignerL1 0 n = C * Real.Gamma ((n : ℝ) / 2 + 1) := by
    unfold crossWignerL1
    calc
      _ = ∫ u in Set.Ioi (0 : ℝ), C * (Real.exp (-u) * u ^ ((n : ℝ) / 2)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        simp only [crossWignerRadial, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero,
          genLaguerre, zero_add, Finset.sum_range_one, pow_zero, Nat.choose_zero_right,
          one_mul, div_one]
        rw [abs_of_nonneg (by positivity), Real.mul_rpow (by norm_num) hu0, Real.sqrt_div (by norm_num)]
        simp only [Real.sqrt_one]
        unfold C
        ring
      _ = _ := by rw [integral_const_mul, husimi_gamma_integral]
  rw [hI]
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.2 hfac)
  have hpow : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hsq : (C * Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 = B_n n := by
    unfold C B_n
    rw [mul_pow, div_pow, Real.sq_sqrt hfac.le, hpow]
    ring
  rw [← hsq, Real.sqrt_sq (mul_nonneg hC.le hγ.le)]

/-- The general strict cross bound holds when the smaller Fock index is zero. -/
theorem crossWignerL1_vacuum_lt (n : ℕ) :
    crossWignerL1 0 n < Real.sqrt 2 * Real.sqrt (B_n 0 * B_n n) := by
  rw [crossWignerL1_vacuum, B_n_zero, one_mul]
  have h : (1 : ℝ) < Real.sqrt 2 := by norm_num [Real.lt_sqrt]
  simpa only [one_mul] using mul_lt_mul_of_pos_right h (Real.sqrt_pos.2 (B_n_pos n))

end F19
