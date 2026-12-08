import Mathlib

/-! Scalar analytic core of the repaired Theorem 53.
    This file deliberately does not claim the asymptotic Borcea theorem. -/
namespace BorceaP1

noncomputable def potential (y : ℝ) : ℝ := Real.log y - (y^2 - 1)/2

theorem potential_nonpos {y : ℝ} (hy : 0 < y) : potential y ≤ 0 := by
  unfold potential
  have h := Real.log_le_sub_one_of_pos hy
  nlinarith [sq_nonneg (y - 1)]

theorem potential_increasing {y z : ℝ} (hy : 0 < y)
    (hyz : y ≤ z) (hz1 : z ≤ 1) : potential y ≤ potential z := by
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hz)] at hlog
  have hq : y / z ≤ y - z + 1 := by
    apply (div_le_iff₀ hz).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hz1)]
  have hsq : y - z ≤ (y^2-z^2)/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (show 0 ≤ 2-y-z by linarith)]
  unfold potential
  linarith

theorem potential_decreasing {y z : ℝ} (hz1 : 1 ≤ z)
    (hzy : z ≤ y) : potential y ≤ potential z := by
  have hz : 0 < z := by linarith
  have hy : 0 < y := lt_of_lt_of_le hz hzy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hz)
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hz)] at hlog
  have hq : y / z ≤ y-z+1 := by
    apply (div_le_iff₀ hz).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hzy) (sub_nonneg.mpr hz1)]
  have hsq : y-z ≤ (y^2-z^2)/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hzy) (show 0 ≤ y+z-2 by linarith)]
  unfold potential
  linarith

/-- Rigorous treatment of the interior stationary point missed in the original proof. -/
theorem central_bound {r d y : ℝ} (hr : 0 ≤ r) (hy : 0 < y)
    (hl : 1-r ≤ d) (hu : d ≤ 1+r) :
    ( (d-1)^2 + r^2 )/2 + potential y ≤ r^2 := by
  have hs : (d-1)^2 ≤ r^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-(d-1) by linarith)
      (show 0 ≤ r+(d-1) by linarith)]
  linarith [potential_nonpos hy]

/-- The low-radius endpoint is bounded by a logarithmic tangent. -/
theorem lower_endpoint {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    Real.log (d+r) - (1+r)*d + 1 ≤
      r*(1+r) - Real.log (1+r) := by
  have h1 : 0 < 1+r := by linarith
  have h2 : 0 < d+r := by linarith
  have h := Real.log_le_sub_one_of_pos (mul_pos h1 h2)
  rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)] at h
  nlinarith

/-- The high-radius endpoint is bounded by a logarithmic tangent. -/
theorem upper_endpoint {r d : ℝ} (hr : r < 1) (hd : r < d) :
    Real.log (d-r) - (1-r)*d + 1 ≤
      -Real.log (1-r) - r*(1-r) := by
  have h1 : 0 < 1-r := by linarith
  have h2 : 0 < d-r := by linarith
  have h := Real.log_le_sub_one_of_pos (mul_pos h1 h2)
  rw [Real.log_mul (ne_of_gt h1) (ne_of_gt h2)] at h
  nlinarith

/-- Scalar inequality in all three regimes; triangle bounds are explicit.
    The final comparison of the three constants is not assumed here. -/
theorem scalar_log_bound {r d y x : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : 0 ≤ d) (hy : 0 < y) (hlo : d-r ≤ y) (hhi : y ≤ d+r)
    (hgeom : 2*r*x = d^2+r^2-y^2) :
    Real.log y - (d-1) + r*x ≤
      max (r^2) (max (r*(1+r)-Real.log (1+r))
        (-Real.log (1-r)-r*(1-r))) := by
  have heq : Real.log y - (d-1) + r*x =
      ((d-1)^2+r^2)/2 + potential y := by
    unfold potential
    nlinarith
  rw [heq]
  by_cases hl : d < 1-r
  · have hp := potential_increasing hy hhi (show d+r ≤ 1 by linarith)
    have ht := lower_endpoint hr hd
    have hb : ((d-1)^2+r^2)/2 + potential y ≤
        r*(1+r)-Real.log (1+r) := by
      unfold potential at hp
      nlinarith
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases hu : 1+r < d
    · have hp := potential_decreasing (show 1 ≤ d-r by linarith) hlo
      have ht := upper_endpoint hr1 (show r < d by linarith)
      have hb : ((d-1)^2+r^2)/2 + potential y ≤
          -Real.log (1-r)-r*(1-r) := by
        unfold potential at hp
        nlinarith
      exact hb.trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (central_bound hr.le hy (le_of_not_gt hl) (le_of_not_gt hu)).trans
        (le_max_left _ _)

/-- The corrected large-offset scaling is r*s, not r^2*s. -/
theorem large_offset_scaling {r s : ℝ} (hr : 0 < r)
    (hs : s ≤ (r+2)/r^2) : r*s ≤ 1+2/r := by
  have h := (le_div_iff₀ (show 0 < r^2 by positivity)).1 hs
  have he : r * (1 + 2/r) = r+2 := by
    field_simp [ne_of_gt hr] <;> ring
  by_contra! hn
  have hh := mul_lt_mul_of_pos_left hn hr
  rw [he] at hh
  nlinarith

#print axioms scalar_log_bound
#print axioms large_offset_scaling

end BorceaP1
