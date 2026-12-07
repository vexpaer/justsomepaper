import Mathlib

namespace QutritWH

/-- Polynomial certificate for the scalar endpoint of the cubic estimate. -/
theorem quarticCertificate (t : ℝ) (ht : 0 ≤ t) (hT : t ≤ 53/20) :
    0 ≤ -41*t^4 - 252*t^3 + 1164*t^2 - 840*t + 960 := by
  by_cases h1 : t ≤ 1
  · have hy : 0 ≤ 1-t := by linarith
    calc
      0 ≤ 960*(1-t)^4 + 4*750*t*(1-t)^3 +
          6*734*t^2*(1-t)^2 + 4*849*t^3*(1-t) + 991*t^4 := by positivity
      _ = _ := by ring
  · by_cases h2 : t ≤ 2
    · have hx : 0 ≤ t-1 := by linarith
      have hy : 0 ≤ 2-t := by linarith
      calc
        0 ≤ 991*(2-t)^4 + 4*1133*(t-1)*(2-t)^3 +
            6*1302*(t-1)^2*(2-t)^2 + 4*1394*(t-1)^3*(2-t) +
            1264*(t-1)^4 := by positivity
        _ = _ := by ring
    · have hx0 : 0 ≤ t-2 := by linarith
      have hx : 0 ≤ (t-2)/(13/20) := by positivity
      have hy : 0 ≤ 1-(t-2)/(13/20) := by linarith
      calc
        0 ≤ 1264*(1-(t-2)/(13/20))^4 +
            4*(2359/2)*((t-2)/(13/20))*(1-(t-2)/(13/20))^3 +
            6*(200241/200)*((t-2)/(13/20))^2*(1-(t-2)/(13/20))^2 +
            4*(1102871/1600)*((t-2)/(13/20))^3*(1-(t-2)/(13/20)) +
            (31460599/160000)*((t-2)/(13/20))^4 := by positivity
        _ = _ := by ring

/-- A rational certificate stronger than the required cubic endpoint inequality. -/
theorem cubicEndpointSquared (t : ℝ) (ht : 0 ≤ t) (h7 : t^2 ≤ 7) :
    (1 + (3/10)*t^2 + (21/20)*t^3)^2 ≤ (1+t^2)^3 := by
  have hT : t ≤ 53/20 := by
    by_contra! h
    have hp : 0 < (t-53/20)*(t+53/20) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hq := quarticCertificate t ht hT
  have hp := mul_nonneg (sq_nonneg t) hq
  nlinarith only [hp]

theorem cubicCoefficient : (4 : ℝ)/Real.sqrt 15 ≤ 21/20 := by
  have hs : 0 < Real.sqrt (15 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  apply (div_le_iff₀ hs).2
  by_contra! h
  have hp : 0 < (80/21-Real.sqrt 15)*(80/21+Real.sqrt 15) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

/-- The paper's squared rational-parameter scalar moment estimate. -/
theorem cubicMomentScalar (t : ℝ) (ht : 0 ≤ t) (h7 : t^2 ≤ 7) :
    (1 + (3/10)*t^2 + (4/Real.sqrt 15)*t^3)^2 ≤ (1+t^2)^3 := by
  have hc := cubicCoefficient
  have ht3 : 0 ≤ t^3 := by positivity
  have hle : 1 + (3/10)*t^2 + (4/Real.sqrt 15)*t^3 ≤
      1 + (3/10)*t^2 + (21/20)*t^3 := by
    linarith [mul_le_mul_of_nonneg_right hc ht3]
  have hn : 0 ≤ 1 + (3/10)*t^2 + (4/Real.sqrt 15)*t^3 := by positivity
  have hp := mul_nonneg (sub_nonneg.mpr hle)
    (show 0 ≤ (1 + (3/10)*t^2 + (21/20)*t^3) +
       (1 + (3/10)*t^2 + (4/Real.sqrt 15)*t^3) by linarith)
  exact le_trans (by nlinarith only [hp]) (cubicEndpointSquared t ht h7)

/-- Scalar form of the separable variance bound, given the two trace estimates. -/
theorem varianceBound (a b : ℝ) (ha : a ≤ 3) (hb : 3 ≤ b) :
    (a-b/3)/8 ≤ 1/4 := by linarith

/-- Integrated calibrated moment bound excludes a gain when variance ≤ 1/4. -/
theorem noGain (R v : ℝ) (hR : 1 ≤ R) (hv : 0 ≤ v) (hv4 : v ≤ 1/4)
    (hgate : R^2*(1+4*v) ≤ 1+3*v+2*v*Real.sqrt v) : R = 1 := by
  have hs : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hv
  have hs4 : Real.sqrt v ≤ 1/2 := by
    by_contra! h
    have hp : 0 < (Real.sqrt v-1/2)*(Real.sqrt v+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hu := mul_le_mul_of_nonneg_left hs4 (show 0 ≤ 2*v by positivity)
  have hprod : R^2*(1+4*v) ≤ 1+4*v := by nlinarith only [hgate, hu]
  have hden : 0 < 1+4*v := by linarith
  have hr2 : R^2 ≤ 1 := by
    apply (mul_le_mul_right₀ hden).mp
    simpa using hprod
  nlinarith

/-- Abstract finite-power upgrade: a nonnegative superadditive sequence
    with sublinear growth vanishes at every index. Applied to log a_m. -/
theorem superadditiveSublinearZero (b : ℕ → ℝ)
    (h0 : b 0 = 0) (hn : ∀ n, 0 ≤ b n)
    (hadd : ∀ m n, b m + b n ≤ b (m+n))
    (hsub : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n ≥ N, b n ≤ e*(n:ℝ)) :
    ∀ k, b k = 0 := by
  intro k
  by_cases hk0 : k = 0
  · simpa [hk0] using h0
  · have hk : 1 ≤ k := by omega
    have hkR : 0 < (k:ℝ) := by
      have hkpos : 0 < k := by omega
      exact_mod_cast hkpos
    apply le_antisymm _ (hn k)
    by_contra! hb
    let e : ℝ := b k / (2*(k:ℝ))
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨N,hN⟩ := hsub e he
    have hm : ∀ j : ℕ, (j:ℝ)*b k ≤ b (j*k) := by
      intro j
      induction j with
      | zero => simpa using hn 0
      | succ j ih =>
        rw [Nat.succ_mul, Nat.cast_succ]
        linarith [hadd (j*k) k]
    let j : ℕ := N+1
    have hj : N ≤ j*k := by
      calc
        N ≤ j := by dsimp [j]; omega
        _ = j*1 := by simp
        _ ≤ j*k := Nat.mul_le_mul_left j hk
    have hjR : 0 < (j:ℝ) := by
      have : 0 < j := by dsimp [j]; omega
      exact_mod_cast this
    have hup := hN (j*k) hj
    push_cast at hup
    have heq : e*((j:ℝ)*(k:ℝ)) = (j:ℝ)*b k/2 := by
      dsimp [e]
      field_simp [ne_of_gt hkR] <;> ring
    rw [heq] at hup
    have hp := mul_pos hjR hb
    linarith [hm j]

end QutritWH
