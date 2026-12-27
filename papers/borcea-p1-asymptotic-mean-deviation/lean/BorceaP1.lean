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
theorem central_bound {r d y : ℝ} (_hr : 0 ≤ r) (hy : 0 < y)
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
    field_simp [ne_of_gt hr]
  by_contra! hn
  have hh := mul_lt_mul_of_pos_left hn hr
  rw [he] at hh
  nlinarith

#print axioms scalar_log_bound
#print axioms large_offset_scaling


/-- Comparison of the two endpoint constants in Theorem 53. -/
theorem endpoint_comparison {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    r*(1+r)-Real.log (1+r) ≤ -Real.log (1-r)-r*(1-r) := by
  have hp : 0 < 1+r := by linarith
  have hm : 0 < 1-r := by linarith
  have h := Real.sum_range_le_log_div hr hr1 1
  simp at h
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hm)] at h
  nlinarith

/-- The exact constant in the repaired scalar part of Theorem 53. -/
theorem scalar_log_bound_exact {r d y x : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hd : 0 ≤ d) (hy : 0 < y) (hlo : d-r ≤ y) (hhi : y ≤ d+r)
    (hgeom : 2*r*x = d^2+r^2-y^2) :
    Real.log y - (d-1) + r*x ≤ -Real.log (1-r)-r*(1-r) := by
  have h := scalar_log_bound hr hr1 hd hy hlo hhi hgeom
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1-r by linarith)
  have hcentral : r^2 ≤ -Real.log (1-r)-r*(1-r) := by nlinarith
  exact h.trans (max_le hcentral (max_le (endpoint_comparison hr.le hr1) le_rfl))

/-- The weighted squared-norm interpolation gap dominates the smaller
    of the two coefficients; no sampling or asymptotic remainder. -/
theorem interpolation_gap {r d e t : ℝ} (_ht : 0 ≤ t) (_ht1 : t ≤ 1)
    (hde : (d-e)^2 ≤ r^2) :
    r^2 * min (t^2) (t*(1-t)) ≤
      t^2*(d-e)^2 + t*(1-t)*(r^2-(d-e)^2) := by
  have h1 := mul_le_mul_of_nonneg_right
    (min_le_left (t^2) (t*(1-t))) (sq_nonneg (d-e))
  have h2 := mul_le_mul_of_nonneg_right
    (min_le_right (t^2) (t*(1-t))) (sub_nonneg.mpr hde)
  nlinarith

theorem small_radius_coefficient {r d : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1/2000) (hd : 1 ≤ d)
    (hdu : d ≤ 1+r) :
    (49/100 : ℝ) ≤ 1/(2*(d+r)^2) := by
  have hdpos : 0 < d := by linarith
  have hp : 0 < 2*(d+r)^2 := by positivity
  apply (le_div_iff₀ hp).2
  have hsq : (d+r)^2 ≤ (1001/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1001/1000-(d+r) by linarith)
      (show 0 ≤ 1001/1000+(d+r) by linarith)]
  nlinarith

/-- Pointwise large-offset estimate used in the geometric feasibility lemma. -/
theorem reciprocal_radius_bound {r d e : ℝ} (hr : 1 < r)
    (hd : 1 ≤ d) (he : 0 ≤ e) (htriangle : r-d ≤ e) :
    r^2/d^2 ≤ 1+(r+1)*e := by
  have hrpos : 0 < r := by linarith
  have hdpos : 0 < d := by linarith
  apply (div_le_iff₀ (show 0 < d^2 by positivity)).2
  by_cases hrd : r ≤ d
  · have hh : r^2 ≤ d^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrd) (show 0 ≤ d+r by linarith)]
    have hx : 0 ≤ (r+1)*e*d^2 := by positivity
    nlinarith
  · have hfac : r+d ≤ (r+1)*d^2 := by
      nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith)
        (show 0 ≤ (r+1)*d+r by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hfac (show 0 ≤ r-d by linarith)
    have h2 := mul_le_mul_of_nonneg_right htriangle
      (show 0 ≤ (r+1)*d^2 by positivity)
    nlinarith

#print axioms scalar_log_bound_exact
#print axioms interpolation_gap
#print axioms reciprocal_radius_bound


/-- Two rational bounds for log on [1,infinity), from the first term of
    the atanh expansion and its rigorously bounded remainder. -/
theorem log_rational_bounds {y : ℝ} (hy : 1 ≤ y) :
    2*(y-1)/(y+1) ≤ Real.log y ∧ Real.log y ≤ (y^2-1)/(2*y) := by
  have hyp : 0 < y := by linarith
  have hplus : 0 < y+1 := by linarith
  let x : ℝ := (y-1)/(y+1)
  have hx : 0 ≤ x := div_nonneg (by linarith) hplus.le
  have hx1 : x < 1 := (div_lt_iff₀ hplus).2 (by linarith)
  have hxm : 1-x ≠ 0 := by linarith
  have hden : 1-x^2 ≠ 0 := by
    have hh := mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)
    nlinarith
  have heq : (1+x)/(1-x) = y := by
    apply (div_eq_iff hxm).2
    dsimp [x]
    field_simp [ne_of_gt hplus]; ring
  have hrat : x/(1-x^2) = (y^2-1)/(4*y) := by
    apply (div_eq_div_iff hden (show 4*y ≠ 0 by positivity)).2
    dsimp [x]
    field_simp [ne_of_gt hplus]; ring
  have hlow := Real.sum_range_le_log_div hx hx1 1
  norm_num at hlow
  rw [heq] at hlow
  have hupp := Real.log_div_le_sum_range_add hx hx1 0
  norm_num at hupp
  rw [heq, hrat] at hupp
  constructor
  · have hx' : 2*(y-1)/(y+1) = 2*x := by
      dsimp [x]
      ring
    rw [hx']
    linarith
  · have hrat2 : (y^2-1)/(2*y) = 2*((y^2-1)/(4*y)) := by
      field_simp [ne_of_gt hyp]; ring
    rw [hrat2]
    linarith

/-- Entropy penalty on the upper side of the arithmetic mean. -/
theorem entropy_above {y : ℝ} (hy : 1 ≤ y) :
    (y-1)^2/(2*y) ≤ y-1-Real.log y := by
  have hyp : 0 < y := by linarith
  have h := (log_rational_bounds hy).2
  have he : (y^2-1)/(2*y) + (y-1)^2/(2*y) = y-1 := by
    field_simp [ne_of_gt hyp]; ring
  linarith

/-- Entropy penalty below the arithmetic mean. -/
theorem entropy_below {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    (1-y)^2/2 ≤ y-1-Real.log y := by
  have h : 1 ≤ 1/y := (le_div_iff₀ hy).2 (by linarith)
  have hh := (log_rational_bounds h).1
  rw [Real.log_div one_ne_zero (ne_of_gt hy), Real.log_one, zero_sub] at hh
  have he : 2*(1/y-1)/(1/y+1) = 2*(1-y)/(1+y) := by
    apply (div_eq_div_iff (show 1/y+1 ≠ 0 by positivity)
      (show 1+y ≠ 0 by positivity)).2
    field_simp [ne_of_gt hy]
  rw [he] at hh
  have hb : (1-y)+(1-y)^2/2 ≤ 2*(1-y)/(1+y) := by
    apply (le_div_iff₀ (show 0 < 1+y by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 1-y by linarith)]
  linarith

#print axioms entropy_above
#print axioms entropy_below


/-- Uniform logarithmic tangent estimate with a common upper bound on both lengths. -/
theorem log_div_tangent_gap {d X M : ℝ} (hd : 0 < d) (hX : 0 < X)
    (hdM : d ≤ M) (hXM : X ≤ M) :
    Real.log (X/d) ≤ (X-d)/d - (X-d)^2/(2*M^2) := by
  have hM : 0 < M := lt_of_lt_of_le hd hdM
  have hu : 0 < X/d := div_pos hX hd
  have hsq : 0 ≤ (X-d)^2 := sq_nonneg _
  have hdiff : X/d-1 = (X-d)/d := by field_simp [ne_of_gt hd]
  by_cases h : d ≤ X
  · have hu1 : 1 ≤ X/d := (le_div_iff₀ hd).2 (by simpa using h)
    have hh := entropy_above hu1
    have he : (X/d-1)^2/(2*(X/d)) = (X-d)^2/(2*d*X) := by
      field_simp [ne_of_gt hd, ne_of_gt hX]
    rw [he, hdiff] at hh
    have hdX : d*X ≤ M^2 := by
      calc
        d*X ≤ M*X := mul_le_mul_of_nonneg_right hdM hX.le
        _ ≤ M*M := mul_le_mul_of_nonneg_left hXM hM.le
        _ = M^2 := by ring
    have hpen : (X-d)^2/(2*M^2) ≤ (X-d)^2/(2*d*X) :=
      div_le_div_of_nonneg_left hsq (by positivity) (by nlinarith)
    linarith
  · have hu1 : X/d ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    have hh := entropy_below hu hu1
    have he : (1-X/d)^2/2 = (X-d)^2/(2*d^2) := by
      field_simp [ne_of_gt hd]; ring
    rw [he, hdiff] at hh
    have hd2 : d^2 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hdM) (show 0 ≤ M+d by positivity)]
    have hpen : (X-d)^2/(2*M^2) ≤ (X-d)^2/(2*d^2) :=
      div_le_div_of_nonneg_left hsq (by positivity) (by nlinarith)
    linarith

/-- Quantitative norm interpolation: the logarithm of the chord length
    is bounded by the tangent minus the full squared interpolation defect. -/
theorem log_chord_gap {d X Q M : ℝ} (hd : 0 < d) (hX : 0 < X)
    (hQ : 0 < Q) (hQX : Q ≤ X) (hdM : d ≤ M) (hXM : X ≤ M) :
    Real.log (Q/d) ≤ (X-d)/d - ((X-d)^2+(X^2-Q^2))/(2*M^2) := by
  have hM : 0 < M := lt_of_lt_of_le hd hdM
  have h := log_div_tangent_gap hd hX hdM hXM
  have hp := potential_nonpos (div_pos hQ hX)
  unfold potential at hp
  have he : ((Q/X)^2-1)/2 = -(X^2-Q^2)/(2*X^2) := by
    field_simp [ne_of_gt hX]; ring
  rw [he, neg_div] at hp
  have hdiff : 0 ≤ X^2-Q^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hQX) (show 0 ≤ X+Q by positivity)]
  have hX2 : X^2 ≤ M^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hXM) (show 0 ≤ M+X by positivity)]
  have hpen : (X^2-Q^2)/(2*M^2) ≤ (X^2-Q^2)/(2*X^2) :=
    div_le_div_of_nonneg_left hdiff (by positivity) (by nlinarith)
  have hlog : Real.log (Q/d) = Real.log (Q/X) + Real.log (X/d) := by
    rw [Real.log_div (ne_of_gt hQ) (ne_of_gt hd),
      Real.log_div (ne_of_gt hQ) (ne_of_gt hX),
      Real.log_div (ne_of_gt hX) (ne_of_gt hd)]
    ring
  rw [hlog]
  rw [add_div]
  linarith

/-- Pointwise Theorem 21g, expressed in lengths satisfying the exact
    squared Euclidean chord identity. No numerical approximation. -/
theorem small_offset_log_chord {r d e Q t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2000)
    (hd : 1 < d) (_he : 0 ≤ e) (hQ : 0 < Q) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hlo : d-r ≤ e) (hhi : e ≤ d+r)
    (hgeom : Q^2 = (1-t)*d^2+t*e^2-t*(1-t)*r^2) :
    Real.log (Q/d) ≤ t*(e-1)-(49/100)*r^2*min (t^2) (t*(1-t)) := by
  have hdpos : 0 < d := by linarith
  have hepos : 0 < e := by linarith
  let X := (1-t)*d+t*e
  have hX : 0 < X := by
    dsimp [X]
    by_cases hz : t = 0
    · simp [hz, hdpos]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hdpos.le) (mul_pos htpos hepos)
  have hXupper : X ≤ d+r := by
    dsimp [X]
    nlinarith [mul_nonneg ht (show 0 ≤ d+r-e by linarith),
      mul_nonneg (show 0 ≤ 1-t by linarith) hr.le]
  have hde : (d-e)^2 ≤ r^2 := by
    nlinarith [mul_nonneg (show 0 ≤ r-(d-e) by linarith)
      (show 0 ≤ r+(d-e) by linarith)]
  have hD : X^2-Q^2 = t*(1-t)*(r^2-(d-e)^2) := by
    dsimp [X]
    rw [hgeom]
    ring
  have hDpos : 0 ≤ X^2-Q^2 := by
    rw [hD]
    positivity
  have hQX : Q ≤ X := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < Q+X by positivity)]
  have hgap := log_chord_gap hdpos hX hQ hQX (show d ≤ d+r by linarith) hXupper
  have hnum : (X-d)^2+(X^2-Q^2) =
      t^2*(d-e)^2+t*(1-t)*(r^2-(d-e)^2) := by
    rw [hD]
    dsimp [X]
    ring
  rw [hnum] at hgap
  have hlin : (X-d)/d = t*(e-1)-t*e*(d-1)/d := by
    dsimp [X]
    field_simp [ne_of_gt hdpos]; ring
  rw [hlin] at hgap
  have hmin : 0 ≤ min (t^2) (t*(1-t)) := le_min (sq_nonneg _) (mul_nonneg ht (by linarith))
  have hminle : min (t^2) (t*(1-t)) ≤ t :=
    (min_le_left _ _).trans (by nlinarith [mul_nonneg ht (show 0 ≤ 1-t by linarith)])
  have hnumlo := interpolation_gap ht ht1 hde
  have hnumpos : 0 ≤ t^2*(d-e)^2+t*(1-t)*(r^2-(d-e)^2) :=
    (mul_nonneg (sq_nonneg _) hmin).trans hnumlo
  have hden : 0 < 2*(d+r)^2 := by positivity
  have hlinpos : 0 ≤ t*e*(d-1)/d := by positivity
  by_cases hnear : d ≤ 1+r
  · have hc := small_radius_coefficient hr.le hr1 hd.le hnear
    have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg r) hmin)
    have h2 := div_le_div_of_nonneg_right hnumlo hden.le
    have heq : 1/(2*(d+r)^2)*(r^2*min (t^2) (t*(1-t))) =
        r^2*min (t^2) (t*(1-t))/(2*(d+r)^2) := by ring
    rw [heq] at h1
    linarith
  · have hed : 1-r ≤ e/d := by
      apply (le_div_iff₀ hdpos).2
      nlinarith [mul_nonneg hr.le (show 0 ≤ d-1 by linarith)]
    have hrr : (49/100)*r^2 ≤ r*(1-r) := by
      nlinarith [mul_nonneg hr.le (show 0 ≤ 1-(149/100 : ℝ)*r by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hed (show 0 ≤ d-1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show r ≤ d-1 by linarith) (show 0 ≤ 1-r by linarith)
    have h3 : r*(1-r) ≤ (e/d)*(d-1) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 ht
    have h5 := mul_le_mul_of_nonneg_left hminle (show 0 ≤ (49/100)*r^2 by positivity)
    have h6 := mul_le_mul_of_nonneg_right hrr ht
    have hEq : t*(e/d*(d-1)) = t*e*(d-1)/d := by ring
    rw [hEq] at h4
    have hpen : 0 ≤ (t^2*(d-e)^2+t*(1-t)*(r^2-(d-e)^2))/(2*(d+r)^2) :=
      div_nonneg hnumpos hden.le
    linarith

#print axioms log_div_tangent_gap
#print axioms log_chord_gap
#print axioms small_offset_log_chord


open scoped BigOperators

/-- Weighted Cauchy–Schwarz with a finite entropy budget.
    This is the finite-sum step of the sharpened AM–GM argument. -/
theorem entropy_budget {ι : Type*} (S : Finset ι) (v w H : ι → ℝ)
    {n ρ : ℝ} (hn : 0 < n) (hρ : 0 ≤ ρ)
    (hv : n*ρ/2 ≤ ∑ j ∈ S, v j)
    (hw : ∑ j ∈ S, w j ≤ n)
    (hw0 : ∀ j ∈ S, 0 ≤ w j)
    (hH : ∀ j ∈ S, 0 ≤ H j)
    (hpoint : ∀ j ∈ S, (v j)^2 ≤ w j*(2*H j)) :
    n*ρ^2/8 ≤ ∑ j ∈ S, H j := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw0
    (fun j hj => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hH j hj)) hpoint
  rw [← Finset.mul_sum] at hcs
  have hS : 0 ≤ ∑ j ∈ S, H j := Finset.sum_nonneg hH
  have hv0 : 0 ≤ ∑ j ∈ S, v j := (by positivity : 0 ≤ n*ρ/2).trans hv
  have hvsq : (n*ρ/2)^2 ≤ (∑ j ∈ S, v j)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ (∑ j ∈ S, v j)+n*ρ/2 by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2*(∑ j ∈ S, H j) by positivity)
  by_contra! hh
  have hbad := mul_pos hn (sub_pos.mpr hh)
  nlinarith

noncomputable def entropy (d : ℝ) : ℝ := d-1-Real.log d

theorem entropy_nonneg {d : ℝ} (hd : 0 < d) : 0 ≤ entropy d := by
  unfold entropy
  linarith [Real.log_le_sub_one_of_pos hd]

theorem neg_deviation_sq {d : ℝ} (hd : 0 < d) :
    (max (1-d) 0)^2 ≤ 1*(2*entropy d) := by
  by_cases h : d ≤ 1
  · rw [max_eq_left (by linarith : 0 ≤ 1-d)]
    have hh := entropy_below hd h
    unfold entropy
    linarith
  · rw [max_eq_right (by linarith : 1-d ≤ 0)]
    nlinarith [entropy_nonneg hd]

theorem pos_deviation_sq {d : ℝ} (hd : 0 < d) :
    (max (d-1) 0)^2 ≤ d*(2*entropy d) := by
  by_cases h : 1 ≤ d
  · rw [max_eq_left (by linarith : 0 ≤ d-1)]
    have hh := (div_le_iff₀ (show 0 < 2*d by positivity)).1 (entropy_above h)
    unfold entropy
    nlinarith
  · rw [max_eq_right (by linarith : d-1 ≤ 0)]
    have hh := mul_nonneg hd.le (entropy_nonneg hd)
    nlinarith

/-- Positive and negative deviations balance at a normalized mean of one. -/
theorem deviation_balance {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    (hsum : ∑ j ∈ S, d j = (S.card : ℝ)) :
    (∑ j ∈ S, max (d j-1) 0) = (∑ j ∈ S, |d j-1|)/2 ∧
    (∑ j ∈ S, max (1-d j) 0) = (∑ j ∈ S, |d j-1|)/2 := by
  have hdiff : (∑ j ∈ S, max (d j-1) 0) -
      (∑ j ∈ S, max (1-d j) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ j ∈ S, (max (d j-1) 0-max (1-d j) 0)) =
          ∑ j ∈ S, (d j-1) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : 1 ≤ d j
        · rw [max_eq_left (by linarith : 0 ≤ d j-1),
              max_eq_right (by linarith : 1-d j ≤ 0)]
          ring
        · rw [max_eq_right (by linarith : d j-1 ≤ 0),
              max_eq_left (by linarith : 0 ≤ 1-d j)]
          ring
      _ = 0 := by simp [Finset.sum_sub_distrib, hsum]
  have habs : (∑ j ∈ S, max (d j-1) 0) +
      (∑ j ∈ S, max (1-d j) 0) = ∑ j ∈ S, |d j-1| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 1 ≤ d j
    · rw [max_eq_left (by linarith : 0 ≤ d j-1),
          max_eq_right (by linarith : 1-d j ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ d j-1)]
      ring
    · rw [max_eq_right (by linarith : d j-1 ≤ 0),
          max_eq_left (by linarith : 0 ≤ 1-d j),
          abs_of_nonpos (by linarith : d j-1 ≤ 0)]
      ring
  constructor <;> linarith

/-- The improved deletion AM–GM bound, with the root-median geometric
    lower bound on total deviation made explicit. -/
theorem deletion_entropy_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (d : ι → ℝ) {i : ι} (hi : i ∈ S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ j ∈ S, 0 ≤ d j)
    (hsum : ∑ j ∈ S, d j = (S.card : ℝ))
    (hdev : (S.card : ℝ)*ρ ≤ ∑ j ∈ S, |d j-1|)
    (hpos : ∀ j ∈ S.erase i, 0 < d j) :
    (S.card : ℝ)*ρ^2/8 ≤ ∑ j ∈ S.erase i, entropy (d j) := by
  have hn : (0:ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hd_i := hd i hi
  have hH : ∀ j ∈ S.erase i, 0 ≤ entropy (d j) :=
    fun j hj => entropy_nonneg (hpos j hj)
  have hbal := deviation_balance S d hsum
  by_cases h : 1 ≤ d i
  · let v : ι → ℝ := fun j => max (1-d j) 0
    have hzero : v i = 0 := max_eq_right (by linarith)
    have hvsum : ∑ j ∈ S.erase i, v j = ∑ j ∈ S, v j := by
      have hh := Finset.sum_erase_add S v hi
      rw [hzero, add_zero] at hh
      exact hh
    have hv : (S.card : ℝ)*ρ/2 ≤ ∑ j ∈ S.erase i, v j := by
      rw [hvsum]
      change (S.card : ℝ)*ρ/2 ≤ ∑ j ∈ S, max (1-d j) 0
      rw [hbal.2]
      linarith
    have hw : ∑ j ∈ S.erase i, (1:ℝ) ≤ (S.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (Finset.erase_subset i S)
    exact entropy_budget (S.erase i) v (fun _ => 1) (fun j => entropy (d j))
      hn hρ hv hw (fun _ _ => zero_le_one) hH
      (fun j hj => neg_deviation_sq (hpos j hj))
  · let v : ι → ℝ := fun j => max (d j-1) 0
    have hzero : v i = 0 := max_eq_right (by linarith)
    have hvsum : ∑ j ∈ S.erase i, v j = ∑ j ∈ S, v j := by
      have hh := Finset.sum_erase_add S v hi
      rw [hzero, add_zero] at hh
      exact hh
    have hv : (S.card : ℝ)*ρ/2 ≤ ∑ j ∈ S.erase i, v j := by
      rw [hvsum]
      change (S.card : ℝ)*ρ/2 ≤ ∑ j ∈ S, max (d j-1) 0
      rw [hbal.1]
      linarith
    have hw : ∑ j ∈ S.erase i, d j ≤ (S.card : ℝ) := by
      have hh := Finset.sum_erase_add S d hi
      linarith
    exact entropy_budget (S.erase i) v d (fun j => entropy (d j))
      hn hρ hv hw (fun j hj => (hpos j hj).le) hH
      (fun j hj => pos_deviation_sq (hpos j hj))

theorem deletion_product_bound {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (d : ι → ℝ) {i : ι} (hi : i ∈ S) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ j ∈ S, 0 ≤ d j)
    (hsum : ∑ j ∈ S, d j = (S.card : ℝ))
    (hdev : (S.card : ℝ)*ρ ≤ ∑ j ∈ S, |d j-1|) :
    (∏ j ∈ S.erase i, d j) ≤ Real.exp (1-d i-(S.card : ℝ)*ρ^2/8) := by
  by_cases hpos : ∀ j ∈ S.erase i, 0 < d j
  · have hp := deletion_entropy_bound S d hi hρ hd hsum hdev hpos
    have hsumdiff : ∑ j ∈ S.erase i, (d j-1) = 1-d i := by
      have htotal : ∑ j ∈ S, (d j-1) = 0 := by
        simp [Finset.sum_sub_distrib, hsum]
      have hh := Finset.sum_erase_add S (fun j => d j-1) hi
      linarith
    unfold entropy at hp
    rw [Finset.sum_sub_distrib, hsumdiff] at hp
    have hlog := Real.log_prod (s := S.erase i) (f := d)
      (fun j hj => ne_of_gt (hpos j hj))
    have hprod : 0 < ∏ j ∈ S.erase i, d j := Finset.prod_pos hpos
    have hh : Real.log (∏ j ∈ S.erase i, d j) ≤
        1-d i-(S.card : ℝ)*ρ^2/8 := by
      rw [hlog]
      linarith
    have h := Real.exp_le_exp.mpr hh
    rwa [Real.exp_log hprod] at h
  · push Not at hpos
    obtain ⟨j, hj, hj0⟩ := hpos
    have hz : d j = 0 := le_antisymm hj0 (hd j (Finset.mem_of_mem_erase hj))
    rw [Finset.prod_eq_zero hj hz]
    exact (Real.exp_pos _).le

#print axioms entropy_budget
#print axioms deletion_entropy_bound
#print axioms deletion_product_bound


/-- Exact complex squared-chord identity, used in the uniform envelope. -/
theorem complex_chord_sq (v : ℂ) (t : ℝ) :
    ‖(1 : ℂ)-(t : ℂ)*v‖^2 =
      (1-t)+t*‖(1 : ℂ)-v‖^2-t*(1-t)*‖v‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- The quadratic gap in the unit disk. -/
theorem complex_unit_disk_gap {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖(1 : ℂ)-v‖^2/2 ≤ 1-v.re := by
  have hs : ‖v‖^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv)
      (show 0 ≤ 1+‖v‖ by positivity)]
  rw [Complex.sq_norm] at hs
  simp only [Complex.normSq_apply] at hs
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith

/-- The two nontrivial coefficient gaps used in the finite-cluster estimate. -/
theorem cluster_two_three_gap (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖(1 : ℂ)-v‖^2 ≤ 2*(‖(1 : ℂ)-v^2‖^2+‖(1 : ℂ)-v^3‖^2) := by
  have he : (1 : ℂ)-v = (1-v^3)-v*(1-v^2) := by ring
  have hnorm : ‖(1 : ℂ)-v‖ ≤ ‖(1 : ℂ)-v^3‖+‖(1 : ℂ)-v^2‖ := by
    calc
      ‖(1 : ℂ)-v‖ = ‖(1-v^3)-v*(1-v^2)‖ := congrArg norm he
      _ ≤ ‖(1 : ℂ)-v^3‖+‖v*(1-v^2)‖ := norm_sub_le _ _
      _ ≤ ‖(1 : ℂ)-v^3‖+‖(1 : ℂ)-v^2‖ := by
        rw [norm_mul]
        nlinarith [mul_nonneg (sub_nonneg.mpr hv)
          (norm_nonneg ((1 : ℂ)-v^2))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hnorm)
    (show 0 ≤ ‖(1 : ℂ)-v‖+‖(1 : ℂ)-v^3‖+‖(1 : ℂ)-v^2‖ by positivity),
    sq_nonneg (‖(1 : ℂ)-v^3‖-‖(1 : ℂ)-v^2‖)]

/-- A scalar squared-chord envelope without a small-radius restriction.
The hypotheses are exact Euclidean chord geometry. -/
theorem uniform_chord_envelope {r e Q S t : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (heupper : e ≤ 1+r)
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hS : (e-1)^2 ≤ S)
    (hgeom : Q^2 = (1-t)+t*e^2-t*(1-t)*S) :
    Q ≤ Real.exp (t*(e-1) -
      (t^2*(e-1)^2+t*(1-t)*(S-(e-1)^2))/(2*(1+r)^2)) := by
  by_cases hz : Q = 0
  · rw [hz]
    exact (Real.exp_pos _).le
  have hQpos : 0 < Q := lt_of_le_of_ne hQ (Ne.symm hz)
  let X := (1-t)+t*e
  have hX0 : 0 ≤ X := by
    dsimp [X]
    positivity
  have hD : X^2-Q^2 = t*(1-t)*(S-(e-1)^2) := by
    dsimp [X]
    rw [hgeom]
    ring
  have hD0 : 0 ≤ X^2-Q^2 := by
    rw [hD]
    positivity
  have hQX : Q ≤ X := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < Q+X by linarith)]
  have hX : 0 < X := lt_of_lt_of_le hQpos hQX
  have hXupper : X ≤ 1+r := by
    dsimp [X]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr heupper),
      mul_nonneg (show 0 ≤ 1-t by linarith) hr]
  have hgap := log_chord_gap (show (0 : ℝ) < 1 by norm_num)
    hX hQpos hQX (show 1 ≤ 1+r by linarith) hXupper
  have hnum : (X-1)^2+(X^2-Q^2) =
      t^2*(e-1)^2+t*(1-t)*(S-(e-1)^2) := by
    rw [hD]
    dsimp [X]
    ring
  rw [hnum] at hgap
  have hlin : (X-1)/1 = t*(e-1) := by dsimp [X]; ring
  rw [hlin, div_one] at hgap
  have hh := Real.exp_le_exp.mpr hgap
  rwa [Real.exp_log hQpos] at hh

#print axioms complex_chord_sq
#print axioms complex_unit_disk_gap
#print axioms cluster_two_three_gap
#print axioms uniform_chord_envelope


/-- The geometric median subgradient certificate gives the required total
    radial deviation, using the actual complex root vectors. -/
theorem root_deviation_bound {ι : Type*} (S : Finset ι)
    (z u : ι → ℂ) (b : ℂ) (d : ι → ℝ)
    (hz : ∑ j ∈ S, z j = 0) (hu : ∑ j ∈ S, u j = 0)
    (hvec : ∀ j ∈ S, z j-b = (d j : ℂ)*u j)
    (hun : ∀ j ∈ S, ‖u j‖ ≤ 1) :
    (S.card : ℝ)*‖b‖ ≤ ∑ j ∈ S, |d j-1| := by
  have hsum : ∑ j ∈ S, (z j-b-u j) = -(S.card : ℂ)*b := by
    simp [Finset.sum_sub_distrib, hz, hu, nsmul_eq_mul]
  have hvec' : ∀ j ∈ S, z j-b-u j = ((d j-1 : ℝ) : ℂ)*u j := by
    intro j hj
    rw [hvec j hj]
    push_cast
    ring
  have h := norm_sum_le S (fun j => z j-b-u j)
  rw [hsum, norm_mul, norm_neg, Complex.norm_natCast] at h
  refine h.trans (Finset.sum_le_sum fun j hj => ?_)
  rw [hvec' j hj, norm_mul, Complex.norm_real]
  simpa using mul_le_mul_of_nonneg_left (hun j hj) (abs_nonneg (d j-1))

/-- The finite-product envelope, including zero factors and endpoint t=1. -/
theorem product_chord_envelope {ι : Type*} (S : Finset ι)
    (v : ι → ℂ) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : ∀ j ∈ S, ‖v j‖ ≤ r) :
    ‖∏ j ∈ S, ((1 : ℂ)-(t : ℂ)*v j)‖ ≤
      Real.exp (∑ j ∈ S,
        (t*(‖(1 : ℂ)-v j‖-1) -
          (t^2*(‖(1 : ℂ)-v j‖-1)^2 +
            t*(1-t)*(‖v j‖^2-(‖(1 : ℂ)-v j‖-1)^2))/(2*(1+r)^2))) := by
  rw [Complex.norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j _
    exact norm_nonneg _
  · intro j hj
    have he : ‖(1 : ℂ)-v j‖ ≤ 1+r := by
      calc
        ‖(1 : ℂ)-v j‖ ≤ ‖(1 : ℂ)‖+‖v j‖ := norm_sub_le _ _
        _ ≤ 1+r := by simpa using add_le_add_left (hv j hj) 1
    have h1 : ‖(1 : ℂ)-v j‖-1 ≤ ‖v j‖ := by
      have hh := norm_sub_le (1:ℂ) (v j)
      rw [norm_one] at hh
      linarith
    have h2 : 1-‖(1 : ℂ)-v j‖ ≤ ‖v j‖ := by
      have hh := norm_add_le ((1:ℂ)-v j) (v j)
      rw [sub_add_cancel, norm_one] at hh
      linarith
    have hsq : (‖(1 : ℂ)-v j‖-1)^2 ≤ ‖v j‖^2 := by
      nlinarith [mul_nonneg (show 0 ≤ ‖v j‖-(‖(1 : ℂ)-v j‖-1) by linarith)
        (show 0 ≤ ‖v j‖+(‖(1 : ℂ)-v j‖-1) by linarith)]
    exact uniform_chord_envelope hr (norm_nonneg _) he (norm_nonneg _) ht ht1 hsq
      (complex_chord_sq (v j) t)

/-- Polynomial-root statement to be discharged by the completed proof.
    This is a proposition definition, not an assertion of the conjecture. -/
def BorceaTarget : Prop :=
  ∀ (P : Polynomial ℂ), 10^3500 ≤ P.natDegree →
    ∀ a : ℂ, P.eval a = 0 →
      ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧
        ∀ b : ℂ, ‖a-ζ‖ ≤
          ((P.roots.map (fun z => ‖z-b‖)).sum)/(P.natDegree : ℝ)

/-- A direct bridge from the root factorization to the product formula
    for the value of a monic polynomial with enumerated roots. -/
theorem eval_root_product {ι : Type*} (S : Finset ι) (z : ι → ℂ) (b : ℂ) :
    (∏ j ∈ S, (Polynomial.X-Polynomial.C (z j))).eval b =
      ∏ j ∈ S, (b-z j) := by
  classical
  simp [Polynomial.eval_prod]

/-- The derivative at any point is a sum of root-deletion products. -/
theorem eval_derivative_root_product {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι → ℂ) (b : ℂ) :
    (∏ j ∈ S, (Polynomial.X-Polynomial.C (z j))).derivative.eval b =
      ∑ i ∈ S, ∏ j ∈ S.erase i, (b-z j) := by
  rw [Polynomial.derivative_prod_finset]
  change Polynomial.evalRingHom b _ = _
  simp [map_sum, map_prod, map_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.evalRingHom]

/-- Transfer the verified deletion bound to the derivative of a polynomial
    from its enumerated roots, under the geometric-median certificate. -/
theorem derivative_entropy_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z u : ι → ℂ) (b : ℂ)
    (hz : ∑ j ∈ S, z j = 0) (hu : ∑ j ∈ S, u j = 0)
    (hvec : ∀ j ∈ S, z j-b = (‖z j-b‖ : ℂ)*u j)
    (hun : ∀ j ∈ S, ‖u j‖ ≤ 1)
    (hsum : ∑ j ∈ S, ‖z j-b‖ = (S.card : ℝ)) :
    ‖(∏ j ∈ S, (Polynomial.X-Polynomial.C (z j))).derivative.eval b‖ ≤
      (S.card : ℝ)*Real.exp (1-(S.card : ℝ)*‖b‖^2/8) := by
  have hdev := root_deviation_bound S z u b (fun j => ‖z j-b‖) hz hu hvec hun
  rw [eval_derivative_root_product]
  refine (norm_sum_le S _).trans ?_
  calc
    (∑ i ∈ S, ‖∏ j ∈ S.erase i, (b-z j)‖) ≤
        ∑ _i ∈ S, Real.exp (1-(S.card : ℝ)*‖b‖^2/8) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Complex.norm_prod]
      have hp := deletion_product_bound S (fun j => ‖z j-b‖) hi (norm_nonneg b)
        (fun j _ => norm_nonneg _) hsum hdev
      simp_rw [norm_sub_rev b] -- rewrites the root distances
      exact hp.trans (Real.exp_le_exp.mpr (by linarith [norm_nonneg (z i-b)]))
    _ = _ := by simp [nsmul_eq_mul]

#print axioms root_deviation_bound
#print axioms product_chord_envelope
#print axioms eval_derivative_root_product
#print axioms derivative_entropy_bound


/-- The norm square of a sum is bounded by the number of summands
    times the sum of squared norms. -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (q : ι → ℂ) :
    ‖∑ j ∈ S, q j‖^2 ≤ (S.card : ℝ)*∑ j ∈ S, ‖q j‖^2 := by
  have ht := norm_sum_le S q
  have hs : ‖∑ j ∈ S, q j‖^2 ≤ (∑ j ∈ S, ‖q j‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ (∑ j ∈ S, ‖q j‖)+‖∑ j ∈ S, q j‖ by
        exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun j => ‖q j‖) (fun _ => (1:ℝ))
  simp [nsmul_eq_mul, mul_comm] at hc
  exact hs.trans hc

/-- Algebraic form of inversion of a circular disk. -/
theorem inverse_disk_quadratic (W q : ℂ) (R : ℝ)
    (h : ‖1-W*q‖ ≤ R*‖q‖) :
    (‖W‖^2-R^2)*‖q‖^2 - 2*(W*q).re + 1 ≤ 0 := by
  have hs : ‖1-W*q‖^2 ≤ (R*‖q‖)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ R*‖q‖+‖1-W*q‖ by linarith [norm_nonneg ((1:ℂ)-W*q)])]
  have he : ‖(1 : ℂ)-W*q‖^2 = 1-2*(W*q).re+‖W*q‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [he, norm_mul] at hs
  nlinarith

/-- A finite average of inverse-disk points stays in the same disk.
    This is the quadratic convexity step in the separated Walsh proof. -/
theorem inverse_disk_average {ι : Type*} (S : Finset ι) (q : ι → ℂ)
    (W : ℂ) (R : ℝ) (hS : S.Nonempty) (hR : 0 ≤ R)
    (hW : R < ‖W‖)
    (h : ∀ j ∈ S, ‖1-W*q j‖ ≤ R*‖q j‖) :
    ‖1-W*((∑ j ∈ S, q j)/(S.card : ℂ))‖ ≤
      R*‖(∑ j ∈ S, q j)/(S.card : ℂ)‖ := by
  let m : ℝ := S.card
  let Q : ℂ := ∑ j ∈ S, q j
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Finset.card_pos.mpr hS
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hquad : 0 ≤ ‖W‖^2-R^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hW.le)
      (show 0 ≤ ‖W‖+R by positivity)]
  have hs := Finset.sum_nonpos (fun j hj => inverse_disk_quadratic W (q j) R (h j hj))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  have hre : ∑ j ∈ S, (W*q j).re = (W*Q).re := by
    dsimp [Q]
    rw [Finset.mul_sum]
    simp
  rw [hre] at hs
  have hs' : (‖W‖^2-R^2)*(∑ j ∈ S, ‖q j‖^2) - 2*(W*Q).re + m ≤ 0 := hs
  have hcs : ‖Q‖^2 ≤ m*∑ j ∈ S, ‖q j‖^2 := norm_sum_sq_le_card_mul_sum_sq S q
  have hmul := mul_le_mul_of_nonneg_left hcs hquad
  have hsum := mul_le_mul_of_nonneg_left hs' hm.le
  have hb : (‖W‖^2-R^2)*‖Q‖^2 - 2*m*(W*Q).re + m^2 ≤ 0 := by
    nlinarith
  have he : ‖(m : ℂ)-W*Q‖^2 =
      m^2-2*m*(W*Q).re+‖W*Q‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [norm_mul] at he
  have hsq : ‖(m : ℂ)-W*Q‖^2 ≤ (R*‖Q‖)^2 := by
    nlinarith
  have hn : ‖(m : ℂ)-W*Q‖ ≤ R*‖Q‖ := by
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc)
      (show 0 < ‖(m : ℂ)-W*Q‖+R*‖Q‖ by
        have hh : 0 ≤ R*‖Q‖ := by positivity
        linarith)]
  have hf : (1 : ℂ)-W*(Q/(m : ℂ)) = ((m : ℂ)-W*Q)/(m : ℂ) := by
    field_simp [hmc]
  change ‖(1 : ℂ)-W*(Q/(m : ℂ))‖ ≤ R*‖Q/(m : ℂ)‖
  rw [hf, norm_div, norm_div, Complex.norm_of_nonneg hm.le]
  calc
    ‖(m : ℂ)-W*Q‖/m ≤ (R*‖Q‖)/m := div_le_div_of_nonneg_right hn hm.le
    _ = R*(‖Q‖/m) := by ring

/-- Direct disk inclusion for a critical point outside the disk of all
    other roots, from the logarithmic-derivative relation.
    The separate root-counting argument is not encoded in this theorem. -/
theorem walsh_disk_inclusion {ι : Type*} (S : Finset ι) (q : ι → ℂ)
    (a b z : ℂ) (R : ℝ) (hS : S.Nonempty) (hR : 0 ≤ R)
    (hW : R < ‖z-b‖) (hza : z ≠ a)
    (h : ∀ j ∈ S, ‖1-(z-b)*q j‖ ≤ R*‖q j‖)
    (hcrit : ∑ j ∈ S, q j = -1/(z-a)) :
    ‖((S.card : ℂ)+1)*z-(S.card : ℂ)*a-b‖ ≤ R := by
  have hm : (S.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hS).ne'
  have hz : z-a ≠ 0 := sub_ne_zero.mpr hza
  have hden : (S.card : ℂ)*(z-a) ≠ 0 := mul_ne_zero hm hz
  have havg := inverse_disk_average S q (z-b) R hS hR hW h
  rw [hcrit] at havg
  have he1 : (1 : ℂ)-(z-b)*((-1/(z-a))/(S.card : ℂ)) =
      (((S.card : ℂ)+1)*z-(S.card : ℂ)*a-b)/((S.card : ℂ)*(z-a)) := by
    field_simp [hm,hz]; ring
  have he2 : ((-1:ℂ)/(z-a))/(S.card : ℂ) = -1/((S.card : ℂ)*(z-a)) := by
    field_simp [hm,hz]
  rw [he1, he2, norm_div, norm_div, norm_neg, norm_one] at havg
  have hn := norm_pos_iff.mpr hden
  have hright : R*(1/‖(S.card : ℂ)*(z-a)‖) =
      R/‖(S.card : ℂ)*(z-a)‖ := by ring
  rw [hright] at havg
  exact le_of_not_gt (fun hh => (not_lt_of_ge havg) (div_lt_div_of_pos_right hh hn))

#print axioms inverse_disk_average
#print axioms walsh_disk_inclusion


/-- Pointwise second-moment inequality, with no Taylor remainder. -/
theorem complex_im_sq_bound {v : ℂ} {r : ℝ} (_hr : 0 ≤ r) (hv : ‖v‖ ≤ r) :
    v.im^2 ≤ 2*(1+r)*(‖(1 : ℂ)-v‖-1+v.re) := by
  have hx : |v.re| ≤ r := (Complex.abs_re_le_norm v).trans hv
  have hL : ‖(1:ℂ)-v‖ ≤ 1+r := by
    have h := norm_sub_le (1:ℂ) v
    rw [norm_one] at h
    linarith
  have hRe : 1-v.re ≤ ‖(1:ℂ)-v‖ := by
    have h := Complex.abs_re_le_norm ((1:ℂ)-v)
    rw [Complex.sub_re, Complex.one_re] at h
    exact (le_abs_self _).trans h
  have hsq : ‖(1:ℂ)-v‖^2 = (1-v.re)^2+v.im^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  have hfactor : 0 ≤ ‖(1:ℂ)-v‖-1+v.re := by linarith
  have hfactor2 : ‖(1:ℂ)-v‖+1-v.re ≤ 2*(1+r) := by
    linarith [(abs_le.mp hx).1]
  have hp := mul_le_mul_of_nonneg_left hfactor2 hfactor
  nlinarith

/-- Global exponential bound on each linear factor, valid even when it vanishes. -/
theorem complex_linear_exp_bound (v : ℂ) (t : ℝ) :
    ‖(1:ℂ)-(t:ℂ)*v‖ ≤ Real.exp (-t*v.re+t^2*‖v‖^2/2) := by
  let d := ‖(1:ℂ)-(t:ℂ)*v‖
  by_cases hz : d = 0
  · change d ≤ _
    rw [hz]
    exact (Real.exp_pos _).le
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hsq : d^2 = 1-2*t*v.re+t^2*‖v‖^2 := by
    dsimp [d]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have h := potential_nonpos hd
  unfold potential at h
  rw [hsq] at h
  have hh : Real.log d ≤ -t*v.re+t^2*‖v‖^2/2 := by linarith
  have hExp := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hd] at hExp
  exact hExp

theorem product_linear_exp_bound {ι : Type*} (S : Finset ι)
    (v : ι → ℂ) (t : ℝ) :
    ‖∏ j ∈ S, ((1:ℂ)-(t:ℂ)*v j)‖ ≤
      Real.exp (∑ j ∈ S, (-t*(v j).re+t^2*‖v j‖^2/2)) := by
  rw [Complex.norm_prod, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun _ _ => norm_nonneg _
  · exact fun j _ => complex_linear_exp_bound (v j) t

#print axioms complex_im_sq_bound
#print axioms product_linear_exp_bound


/-- Rectangular compression weights imply normalized critical-point
    mean-deviation majorization. The Schur basis construction remains
    a separate obligation. -/
theorem weighted_deviation_bound {ι κ : Type*}
    (S : Finset ι) (T : Finset κ) (z : ι → ℂ) (ζ : κ → ℂ)
    (A : κ → ι → ℝ) (b : ℂ) (c : ℝ)
    (hA : ∀ k ∈ T, ∀ j ∈ S, 0 ≤ A k j)
    (hrow : ∀ k ∈ T, ∑ j ∈ S, A k j = 1)
    (hcol : ∀ j ∈ S, ∑ k ∈ T, A k j = c)
    (hz : ∀ k ∈ T, ζ k = ∑ j ∈ S, (A k j : ℂ)*z j) :
    (∑ k ∈ T, ‖ζ k-b‖) ≤ c*∑ j ∈ S, ‖z j-b‖ := by
  have hpoint : ∀ k ∈ T, ‖ζ k-b‖ ≤ ∑ j ∈ S, A k j*‖z j-b‖ := by
    intro k hk
    have hc : ∑ j ∈ S, (A k j : ℂ) = 1 := by
      exact_mod_cast hrow k hk
    have he : ζ k-b = ∑ j ∈ S, (A k j : ℂ)*(z j-b) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul, ← hz k hk]
    rw [he]
    refine (norm_sum_le S _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul, Complex.norm_of_nonneg (hA k hk j hj)]
  calc
    (∑ k ∈ T, ‖ζ k-b‖) ≤ ∑ k ∈ T, ∑ j ∈ S, A k j*‖z j-b‖ :=
      Finset.sum_le_sum hpoint
    _ = c*∑ j ∈ S, ‖z j-b‖ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcol j hj]

#print axioms weighted_deviation_bound


/-- Real-parameter derivative along the complex line segment a-c*t. -/
theorem polynomial_segment_hasDerivAt (P : Polynomial ℂ) (a c : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval (a-c*(x:ℂ)))
      (-c*P.derivative.eval (a-c*(t:ℂ))) t := by
  have hlin : HasDerivAt (fun z : ℂ => a-c*z) (-c) (t:ℂ) := by
    convert (hasDerivAt_const (t:ℂ) a).sub ((hasDerivAt_id (t:ℂ)).const_mul c) using 1
    · rfl
    · ring
  have h := (P.hasDerivAt (a-c*(t:ℂ))).comp (t:ℂ) hlin
  have hh := h.comp_ofReal (z := t)
  simpa [Function.comp_def, mul_comm] using hh

/-- Fundamental theorem of calculus along the actual polynomial segment. -/
theorem polynomial_segment_integral (P : Polynomial ℂ) (a c : ℂ) :
    c*(∫ t : ℝ in (0:ℝ)..1, P.derivative.eval (a-c*(t:ℂ))) =
      P.eval a-P.eval (a-c) := by
  have hcont : Continuous (fun t : ℝ => -c*P.derivative.eval (a-c*(t:ℂ))) := by
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := (1:ℝ))
    (fun t _ => polynomial_segment_hasDerivAt P a c t)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_zero] at h
  linear_combination -h

/-- Identity E7 for a polynomial with an actual root at a, assuming
    only the necessary nonzero normalizing factors. -/
theorem normalized_derivative_integral (P : Polynomial ℂ) (a c : ℂ)
    (ha : P.eval a = 0) (hc : c ≠ 0) (hd : P.derivative.eval a ≠ 0) :
    (∫ t : ℝ in (0:ℝ)..1,
      P.derivative.eval (a-c*(t:ℂ))/P.derivative.eval a) =
      -P.eval (a-c)/(c*P.derivative.eval a) := by
  have h := polynomial_segment_integral P a c
  rw [ha, zero_sub] at h
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  field_simp
  linear_combination h

/-- The ratio of evaluations of a root-factor polynomial is the finite
    product of the normalized linear factors used in the manuscript. -/
theorem normalized_root_product {ι : Type*} (S : Finset ι) (ζ : ι → ℂ)
    (a c : ℂ) (t : ℝ) (h : ∀ j ∈ S, a-ζ j ≠ 0) :
    (∏ j ∈ S, (a-c*(t:ℂ)-ζ j))/(∏ j ∈ S, (a-ζ j)) =
      ∏ j ∈ S, ((1:ℂ)-(t:ℂ)*(c/(a-ζ j))) := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  field_simp [h j hj]; ring

#print axioms polynomial_segment_integral
#print axioms normalized_derivative_integral
#print axioms normalized_root_product


/-- Exact E7 with the finite critical-point product as integrand.
The factorization of P' is explicit, including its leading coefficient. -/
theorem critical_product_integral {ι : Type*} (S : Finset ι) (ζ : ι → ℂ)
    (P : Polynomial ℂ) (a c L : ℂ)
    (ha : P.eval a = 0) (hc : c ≠ 0) (hd : P.derivative.eval a ≠ 0)
    (hL : L ≠ 0)
    (hfac : P.derivative = Polynomial.C L *
      ∏ j ∈ S, (Polynomial.X-Polynomial.C (ζ j)))
    (h : ∀ j ∈ S, a-ζ j ≠ 0) :
    (∫ t : ℝ in (0:ℝ)..1, ∏ j ∈ S, ((1:ℂ)-(t:ℂ)*(c/(a-ζ j)))) =
      -P.eval (a-c)/(c*P.derivative.eval a) := by
  have heval : ∀ x : ℂ, P.derivative.eval x = L*∏ j ∈ S, (x-ζ j) := by
    intro x
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product]
  have hprod : (∏ j ∈ S, (a-ζ j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  calc
    (∫ t : ℝ in (0:ℝ)..1, ∏ j ∈ S, ((1:ℂ)-(t:ℂ)*(c/(a-ζ j)))) =
        ∫ t : ℝ in (0:ℝ)..1, P.derivative.eval (a-c*(t:ℂ))/P.derivative.eval a := by
      apply intervalIntegral.integral_congr
      intro t _
      change (∏ j ∈ S, ((1:ℂ)-(t:ℂ)*(c/(a-ζ j)))) =
        P.derivative.eval (a-c*(t:ℂ))/P.derivative.eval a
      rw [heval (a-c*(t:ℂ)), heval a, ← normalized_root_product S ζ a c t h]
      field_simp [hL,hprod]
    _ = _ := normalized_derivative_integral P a c ha hc hd

#print axioms critical_product_integral


/-- An exact quadratic upper tangent to a complex distance, avoiding
    differentiability at a zero distance. -/
theorem distance_upper_tangent (x v : ℂ) (t : ℝ) (hx : x ≠ 0) :
    ‖x-(t:ℂ)*v‖ ≤ ‖x‖ -
      t*(x.re*v.re+x.im*v.im)/‖x‖ +
      t^2*‖v‖^2/(2*‖x‖) := by
  have hd : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he : ‖x-(t:ℂ)*v‖^2 =
      ‖x‖^2 - 2*t*(x.re*v.re+x.im*v.im)+t^2*‖v‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hh : 2*‖x‖*‖x-(t:ℂ)*v‖ ≤
      ‖x‖^2+‖x-(t:ℂ)*v‖^2 := by
    nlinarith [sq_nonneg (‖x‖-‖x-(t:ℂ)*v‖)]
  rw [he] at hh
  have heq : (‖x‖ - t*(x.re*v.re+x.im*v.im)/‖x‖ +
      t^2*‖v‖^2/(2*‖x‖))*(2*‖x‖) =
      2*‖x‖^2-2*t*(x.re*v.re+x.im*v.im)+t^2*‖v‖^2 := by
    field_simp [ne_of_gt hd]
  apply le_of_mul_le_mul_right _ (show 0 < 2*‖x‖ by positivity)
  rw [heq]
  nlinarith

/-- Nonnegative quadratic increments at every positive step size force
    the linear coefficient to be nonnegative. -/
theorem linear_coefficient_nonneg {L C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ t*L+t^2*C) : 0 ≤ L := by
  by_contra! hn
  have hL : 0 < -L := neg_pos.mpr hn
  let t := -L/(2*(C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htC : t*C < -L := by
    dsimp [t]
    have hd : 0 < 2*(C+1) := by positivity
    have he : (-L/(2*(C+1)))*C = (-L*C)/(2*(C+1)) := by ring
    rw [he]
    apply (div_lt_iff₀ hd).2
    nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) hC]
  have hbad := mul_neg_of_pos_of_neg ht (show L+t*C < 0 by linarith)
  nlinarith [h t ht]

/-- Directional optimality inequality for a genuine geometric median
    of a finite multiset represented by indexed roots. -/
theorem median_directional_bound {ι : Type*} (S : Finset ι)
    (z : ι → ℂ) (b v : ℂ)
    (hopt : ∀ a : ℂ, (∑ j ∈ S, ‖z j-b‖) ≤ ∑ j ∈ S, ‖z j-a‖) :
    (∑ j ∈ S, if z j=b then 0 else
      ((z j-b).re*v.re+(z j-b).im*v.im)/‖z j-b‖) ≤
      ∑ j ∈ S, if z j=b then ‖v‖ else 0 := by
  classical
  let L : ι → ℝ := fun j => if z j=b then ‖v‖ else
    -(((z j-b).re*v.re+(z j-b).im*v.im)/‖z j-b‖)
  let C : ι → ℝ := fun j => if z j=b then 0 else ‖v‖^2/(2*‖z j-b‖)
  have hC : 0 ≤ ∑ j ∈ S, C j := by
    apply Finset.sum_nonneg
    intro j hj
    dsimp [C]
    split_ifs <;> positivity
  have hinc : ∀ t : ℝ, 0 < t → 0 ≤ t*(∑ j ∈ S, L j)+t^2*(∑ j ∈ S, C j) := by
    intro t ht
    have hpt : ∀ j ∈ S, ‖z j-(b+(t:ℂ)*v)‖ ≤
        ‖z j-b‖+t*L j+t^2*C j := by
      intro j hj
      by_cases hz : z j=b
      · have he : z j-(b+(t:ℂ)*v) = -((t:ℂ)*v) := by rw [hz]; ring
        rw [he, norm_neg, norm_mul, Complex.norm_of_nonneg ht.le]
        simp [L, C, hz]
      · have hx := distance_upper_tangent (z j-b) v t (sub_ne_zero.mpr hz)
        have he : z j-(b+(t:ℂ)*v) = (z j-b)-(t:ℂ)*v := by ring
        rw [he]
        simp only [L, C, hz, ↓reduceIte]
        convert hx using 1; ring
    have hh := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    linarith [hopt (b+(t:ℂ)*v)]
  have hl := linear_coefficient_nonneg hC hinc
  have he : (∑ j ∈ S, L j) =
      (∑ j ∈ S, if z j=b then ‖v‖ else 0) -
      (∑ j ∈ S, if z j=b then 0 else
        ((z j-b).re*v.re+(z j-b).im*v.im)/‖z j-b‖) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz : z j=b <;> simp [L,hz]
  rw [he] at hl
  linarith

#print axioms distance_upper_tangent
#print axioms median_directional_bound


/-- Construct the root-median subgradient certificate from actual global
    minimizing optimality, including coincident roots. -/
theorem median_subgradient_certificate {ι : Type*} (S : Finset ι)
    (z : ι → ℂ) (b : ℂ)
    (hopt : ∀ a : ℂ, (∑ j ∈ S, ‖z j-b‖) ≤ ∑ j ∈ S, ‖z j-a‖) :
    ∃ u : ι → ℂ, (∑ j ∈ S, u j = 0) ∧
      (∀ j ∈ S, z j-b = (‖z j-b‖:ℂ)*u j) ∧
      (∀ j ∈ S, ‖u j‖ ≤ 1) := by
  classical
  let d : ι → ℝ := fun j => ‖z j-b‖
  let q : ι → ℂ := fun j => (((d j)⁻¹:ℝ):ℂ)* (z j-b)
  let I : ι → ℝ := fun j => if z j=b then 1 else 0
  let k := ∑ j ∈ S, I j
  let U := ∑ j ∈ S, q j
  have hk : 0 ≤ k := by
    apply Finset.sum_nonneg
    intro j hj
    dsimp [I]
    split_ifs <;> norm_num
  have hq0 : ∀ j, z j=b → q j=0 := by
    intro j hj
    simp [q,hj]
  have hdir := median_directional_bound S z b U hopt
  have hp : ∀ j, (if z j=b then 0 else
      ((z j-b).re*U.re+(z j-b).im*U.im)/‖z j-b‖) =
      (q j).re*U.re+(q j).im*U.im := by
    intro j
    by_cases hj : z j=b
    · simp [hj,hq0 j hj]
    · simp only [hj, ↓reduceIte, q, d, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
  simp_rw [hp] at hdir
  have hleft : (∑ j ∈ S, ((q j).re*U.re+(q j).im*U.im)) = ‖U‖^2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have hre : (∑ j ∈ S, (q j).re) = U.re := by
      dsimp [U]
      simp
    have him : (∑ j ∈ S, (q j).im) = U.im := by
      dsimp [U]
      simp
    rw [hre,him,Complex.sq_norm,Complex.normSq_apply]
  have hright : (∑ j ∈ S, if z j=b then ‖U‖ else 0) = k*‖U‖ := by
    dsimp [k]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : z j=b <;> simp [I,hj]
  rw [hleft,hright] at hdir
  have hUk : ‖U‖ ≤ k := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < ‖U‖ by linarith)
    nlinarith
  let u : ι → ℂ := fun j => q j-(I j:ℂ)*(U/(k:ℂ))
  have hsumI : (∑ j ∈ S, (I j:ℂ)) = (k:ℂ) := by
    dsimp [k]
    push_cast
    rfl
  have hsum : ∑ j ∈ S, u j = 0 := by
    simp only [u,Finset.sum_sub_distrib,← Finset.sum_mul,hsumI]
    change U-(k:ℂ)*(U/(k:ℂ))=0
    by_cases h : k=0
    · have hU : U=0 := norm_eq_zero.mp (le_antisymm (by simpa [h] using hUk) (norm_nonneg U))
      simp [h,hU]
    · have hc : (k:ℂ) ≠ 0 := by exact_mod_cast h
      field_simp [hc]
      ring
  refine ⟨u,hsum,?_,?_⟩
  · intro j hj
    by_cases h : z j=b
    · simp [h]
    · have hd : 0 < d j := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hdc : (d j:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      simp only [u,I,h,↓reduceIte,Complex.ofReal_zero,zero_mul,sub_zero]
      change z j-b = (d j:ℂ)*((((d j)⁻¹:ℝ):ℂ)*(z j-b))
      push_cast
      field_simp [hdc]
  · intro j hj
    by_cases h : z j=b
    · simp only [u,I,h,↓reduceIte,Complex.ofReal_one,one_mul,hq0 j h,zero_sub,norm_neg,norm_div]
      rw [Complex.norm_of_nonneg hk]
      by_cases hz : k=0
      · simp [hz]
      · exact (div_le_iff₀ (lt_of_le_of_ne hk (Ne.symm hz))).2 (by simpa using hUk)
    · simp only [u,I,h,↓reduceIte,Complex.ofReal_zero,zero_mul,sub_zero]
      have hd : 0 < d j := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      change ‖(((d j)⁻¹:ℝ):ℂ)*(z j-b)‖ ≤ 1
      rw [norm_mul,Complex.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      change (d j)⁻¹*d j ≤ 1
      simp [ne_of_gt hd]

/-- The entropy-bound geometric premise follows from the genuine
    geometric median property, rather than being an extra hypothesis. -/
theorem median_root_deviation_bound {ι : Type*} (S : Finset ι)
    (z : ι → ℂ) (b : ℂ) (hz : ∑ j ∈ S, z j = 0)
    (hopt : ∀ a : ℂ, (∑ j ∈ S, ‖z j-b‖) ≤ ∑ j ∈ S, ‖z j-a‖) :
    (S.card : ℝ)*‖b‖ ≤ ∑ j ∈ S, |‖z j-b‖-1| := by
  obtain ⟨u,hu,hvec,hun⟩ := median_subgradient_certificate S z b hopt
  exact root_deviation_bound S z u b (fun j => ‖z j-b‖) hz hu hvec hun

#print axioms median_subgradient_certificate
#print axioms median_root_deviation_bound


/-- Lemma 2.1(c): Exact mean reciprocal identity and bound `‖μ - a‖ ≤ 2 * ‖a - b‖`
    for real `a` (`starRingEnd ℂ a = a`) and critical points satisfying `‖a - ζ k‖ > 1`
    and Malamud–Pereira majorization `∑ ‖ζ k - b‖ ≤ m`. -/
theorem mean_reciprocal_bound {ι : Type*} (S : Finset ι) (ζ : ι → ℂ) (a b : ℂ)
    (hS : S.Nonempty) (ha : starRingEnd ℂ a = a)
    (hw : ∀ k ∈ S, 1 < ‖a - ζ k‖)
    (havg : (∑ k ∈ S, (a - ζ k)) / (S.card : ℂ) = a)
    (hmaj : (∑ k ∈ S, ‖ζ k - b‖) ≤ (S.card : ℝ)) :
    ‖(∑ k ∈ S, (a - ζ k)⁻¹) / (S.card : ℂ) - a‖ ≤ 2 * ‖a - b‖ := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hmc : (S.card : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hconj_avg : (∑ k ∈ S, starRingEnd ℂ (a - ζ k)) / (S.card : ℂ) = a := by
    have h := congrArg (starRingEnd ℂ) havg
    rw [map_div₀, map_sum, map_natCast, ha] at h
    exact h
  have hdiff : (∑ k ∈ S, (a - ζ k)⁻¹) / (S.card : ℂ) - a =
      (∑ k ∈ S, ((a - ζ k)⁻¹ - starRingEnd ℂ (a - ζ k))) / (S.card : ℂ) := by
    calc
      (∑ k ∈ S, (a - ζ k)⁻¹) / (S.card : ℂ) - a =
          (∑ k ∈ S, (a - ζ k)⁻¹) / (S.card : ℂ) -
            (∑ k ∈ S, starRingEnd ℂ (a - ζ k)) / (S.card : ℂ) := by rw [hconj_avg]
      _ = (∑ k ∈ S, ((a - ζ k)⁻¹ - starRingEnd ℂ (a - ζ k))) / (S.card : ℂ) := by
          rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hm).2
  have hterm : ∀ k ∈ S, ‖(a - ζ k)⁻¹ - starRingEnd ℂ (a - ζ k)‖ ≤
      2 * (‖a - b‖ + ‖ζ k - b‖ - 1) := by
    intro k hk
    set w : ℂ := a - ζ k
    have h1 : 1 < ‖w‖ := hw k hk
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnorm0 : (‖w‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hmul : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.sq_norm]
    have hinv : w⁻¹ = (((‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ w := by
      apply mul_left_cancel₀ hw0
      rw [mul_inv_cancel₀ hw0, ← mul_assoc, mul_comm w, mul_assoc, hmul]
      have hnc : (((‖w‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hnorm0
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hnc]
    have hsub : w⁻¹ - starRingEnd ℂ w =
        ((((‖w‖ ^ 2)⁻¹ - 1 : ℝ) : ℂ)) * starRingEnd ℂ w := by
      rw [hinv]
      push_cast
      ring
    have hn : ‖w⁻¹ - starRingEnd ℂ w‖ = ‖w‖ - ‖w‖⁻¹ := by
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_conj]
      have hle : (‖w‖ ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        nlinarith
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hwpos : 0 < ‖w‖ := by linarith
      field_simp [ne_of_gt hwpos]
      ring
    have htri : ‖w‖ ≤ ‖a - b‖ + ‖ζ k - b‖ := by
      have he : w = (a - b) - (ζ k - b) := by ring
      rw [he]
      exact norm_sub_le (a - b) (ζ k - b)
    have h2 : ‖w‖ - ‖w‖⁻¹ ≤ 2 * (‖w‖ - 1) := by
      have hwpos : 0 < ‖w‖ := by linarith
      have hinv_le : 1 ≤ ‖w‖ + 1 := by linarith
      have hprod : (‖w‖ - ‖w‖⁻¹) * ‖w‖ ≤ 2 * (‖w‖ - 1) * ‖w‖ := by
        have he1 : (‖w‖ - ‖w‖⁻¹) * ‖w‖ = ‖w‖ ^ 2 - 1 := by
          field_simp [ne_of_gt hwpos]
        rw [he1]
        nlinarith
      exact le_of_mul_le_mul_right hprod hwpos
    rw [hn]
    linarith
  calc
    ‖∑ k ∈ S, ((a - ζ k)⁻¹ - starRingEnd ℂ (a - ζ k))‖ ≤
        ∑ k ∈ S, ‖(a - ζ k)⁻¹ - starRingEnd ℂ (a - ζ k)‖ := norm_sum_le S _
    _ ≤ ∑ k ∈ S, 2 * (‖a - b‖ + ‖ζ k - b‖ - 1) := Finset.sum_le_sum hterm
    _ = 2 * ((S.card : ℝ) * ‖a - b‖ + (∑ k ∈ S, ‖ζ k - b‖) - (S.card : ℝ)) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
    _ ≤ 2 * ‖a - b‖ * (S.card : ℝ) := by linarith

/-- Elementary algebraic tangent for `u ↦ u⁻²` on `(0, ∞)`, proving Jensen's
    inequality for inverse squares without external convexity machinery. -/
theorem inv_sq_tangent {u M : ℝ} (hu : 0 < u) (hM : 0 < M) :
    M⁻¹ ^ 2 - 2 * M⁻¹ ^ 3 * (u - M) ≤ u⁻¹ ^ 2 := by
  have hden : 0 < u ^ 2 * M ^ 3 := by positivity
  have hdiff : u⁻¹ ^ 2 - (M⁻¹ ^ 2 - 2 * M⁻¹ ^ 3 * (u - M)) =
      (u - M) ^ 2 * (2 * u + M) / (u ^ 2 * M ^ 3) := by
    field_simp [ne_of_gt hu, ne_of_gt hM]
    ring
  have hnn : 0 ≤ (u - M) ^ 2 * (2 * u + M) / (u ^ 2 * M ^ 3) := by positivity
  linarith

/-- Lemma 2.1(d), lower bound: `((‖a - b‖ + 1) ^ 2)⁻¹ ≤ s`. -/
theorem geometric_feasibility_lower {ι : Type*} (S : Finset ι) (ζ : ι → ℂ) (a b : ℂ)
    (hS : S.Nonempty) (hw : ∀ k ∈ S, 0 < ‖a - ζ k‖)
    (hmaj : (∑ k ∈ S, ‖ζ k - b‖) ≤ (S.card : ℝ)) :
    ((‖a - b‖ + 1) ^ 2)⁻¹ ≤ (∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2) / (S.card : ℝ) := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  let M : ℝ := (∑ k ∈ S, ‖a - ζ k‖) / (S.card : ℝ)
  have hMpos : 0 < M := div_pos (Finset.sum_pos hw hS) hm
  have hMle : M ≤ ‖a - b‖ + 1 := by
    dsimp [M]
    apply (div_le_iff₀ hm).2
    have htri : ∑ k ∈ S, ‖a - ζ k‖ ≤ ∑ k ∈ S, (‖a - b‖ + ‖ζ k - b‖) := by
      apply Finset.sum_le_sum
      intro k _
      have he : a - ζ k = (a - b) - (ζ k - b) := by ring
      rw [he]
      exact norm_sub_le (a - b) (ζ k - b)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htri
    linarith
  have hsum : ∑ k ∈ S, (M⁻¹ ^ 2 - 2 * M⁻¹ ^ 3 * (‖a - ζ k‖ - M)) ≤
      ∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2 :=
    Finset.sum_le_sum fun k hk => inv_sq_tangent (hw k hk) hMpos
  have hzero : ∑ k ∈ S, (‖a - ζ k‖ - M) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [M]
    field_simp [ne_of_gt hm]
    ring
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hMj : M⁻¹ ^ 2 ≤ (∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2) / (S.card : ℝ) := by
    apply (le_div_iff₀ hm).2
    linarith
  have hmono : ((‖a - b‖ + 1) ^ 2)⁻¹ ≤ M⁻¹ ^ 2 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (by nlinarith)
  exact hmono.trans hMj

/-- Lemma 2.1(d), large-offset upper bound: for `r = ‖a - b‖ > 1`, `s ≤ (r + 2) / r^2`. -/
theorem geometric_feasibility_upper {ι : Type*} (S : Finset ι) (ζ : ι → ℂ) (a b : ℂ)
    (hS : S.Nonempty) (hr : 1 < ‖a - b‖)
    (hw : ∀ k ∈ S, 1 ≤ ‖a - ζ k‖)
    (hmaj : (∑ k ∈ S, ‖ζ k - b‖) ≤ (S.card : ℝ)) :
    (∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2) / (S.card : ℝ) ≤ (‖a - b‖ + 2) / ‖a - b‖ ^ 2 := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hrpos : 0 < ‖a - b‖ := by linarith
  have hterm : ∀ k ∈ S, ‖a - b‖ ^ 2 / ‖a - ζ k‖ ^ 2 ≤ 1 + (‖a - b‖ + 1) * ‖ζ k - b‖ := by
    intro k hk
    have htri : ‖a - b‖ - ‖a - ζ k‖ ≤ ‖ζ k - b‖ := by
      have he : a - b = (a - ζ k) + (ζ k - b) := by ring
      have hh := norm_add_le (a - ζ k) (ζ k - b)
      rw [← he] at hh
      linarith
    exact reciprocal_radius_bound hr (hw k hk) (norm_nonneg _) htri
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum
  have hr2 : 0 < ‖a - b‖ ^ 2 := by positivity
  have hrew : ∑ k ∈ S, ‖a - b‖ ^ 2 / ‖a - ζ k‖ ^ 2 =
      ‖a - b‖ ^ 2 * ∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [inv_pow, div_eq_mul_inv]
  rw [hrew] at hsum
  have hbound : ‖a - b‖ ^ 2 * ∑ k ∈ S, ‖a - ζ k‖⁻¹ ^ 2 ≤ (S.card : ℝ) * (‖a - b‖ + 2) := by
    nlinarith
  rw [div_le_div_iff₀ hm hr2]
  linarith

/-- Lemma 2.1(d) (Theorems 29 & 16b): for `0 < r < 1` and rotated coordinates
    `u k = c_hat⁻¹ * (ζ k - a)` with `‖u k‖ > 1` and `∑ ‖u k + r‖ ≤ m`,
    we have `r * α ≥ (1 - r) * (∑ (‖u k‖ - 1)) / m > 0` and `1 - s ≤ 2 * r * α / (1 - r)`. -/
theorem geometric_feasibility_small {ι : Type*} (S : Finset ι) (u : ι → ℂ) (r : ℝ)
    (hS : S.Nonempty) (hr : 0 < r) (hr1 : r < 1)
    (hu : ∀ k ∈ S, 1 < ‖u k‖)
    (hmaj : (∑ k ∈ S, ‖u k + (r : ℂ)‖) ≤ (S.card : ℝ)) :
    let α := -(∑ k ∈ S, (u k).re) / (S.card : ℝ)
    0 < α ∧
      (1 - r) * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) ≤ r * α ∧
      1 - (∑ k ∈ S, ‖u k‖⁻¹ ^ 2) / (S.card : ℝ) ≤ 2 * r * α / (1 - r) := by
  dsimp only
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hpt : ∀ k ∈ S, (1 - r) * (‖u k‖ - 1) ≤ ‖u k + (r : ℂ)‖ - (1 + r * (u k).re) := by
    intro k hk
    set d : ℝ := ‖u k‖
    set e : ℝ := ‖u k + (r : ℂ)‖
    have hd : 1 < d := hu k hk
    have hesq : e ^ 2 = d ^ 2 + 2 * r * (u k).re + r ^ 2 := by
      dsimp [e, d]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hgap : e ^ 2 - (1 + r * (u k).re) ^ 2 =
        (d ^ 2 - 1) * (1 - r ^ 2) + r ^ 2 * (u k).im ^ 2 := by
      have hd2 : d ^ 2 = (u k).re ^ 2 + (u k).im ^ 2 := by
        dsimp [d]
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      nlinarith
    have hpos_diff : 0 < e ^ 2 - (1 + r * (u k).re) ^ 2 := by
      rw [hgap]
      have h1 : 0 < (d ^ 2 - 1) * (1 - r ^ 2) := mul_pos (by nlinarith) (by nlinarith)
      nlinarith [sq_nonneg (r * (u k).im)]
    have he_pos : 0 < e + (1 + r * (u k).re) := by
      by_contra! hle
      have h1 : e ≤ -(1 + r * (u k).re) := by linarith
      have hnn : 0 ≤ e := norm_nonneg _
      nlinarith
    have hre_le : (u k).re ≤ d := (le_abs_self _).trans (Complex.abs_re_le_norm (u k))
    have he_le : e ≤ d + r := by
      dsimp [e, d]
      have h := norm_add_le (u k) (r : ℂ)
      rw [Complex.norm_of_nonneg hr.le] at h
      exact h
    have hden_le : e + (1 + r * (u k).re) ≤ (1 + r) * (d + 1) := by nlinarith
    have hmul : (1 - r) * (d - 1) * (e + (1 + r * (u k).re)) ≤
        (e - (1 + r * (u k).re)) * (e + (1 + r * (u k).re)) := by
      have hlhs : (1 - r) * (d - 1) * (e + (1 + r * (u k).re)) ≤
          (1 - r) * (d - 1) * ((1 + r) * (d + 1)) :=
        mul_le_mul_of_nonneg_left hden_le (by nlinarith)
      have hmid : (1 - r) * (d - 1) * ((1 + r) * (d + 1)) = (d ^ 2 - 1) * (1 - r ^ 2) := by ring
      have hrhs : (e - (1 + r * (u k).re)) * (e + (1 + r * (u k).re)) =
          e ^ 2 - (1 + r * (u k).re) ^ 2 := by ring
      rw [hrhs, hgap]
      nlinarith [sq_nonneg (r * (u k).im)]
    exact le_of_mul_le_mul_right hmul he_pos
  have hsum := Finset.sum_le_sum hpt
  have hsum_eq : ∑ k ∈ S, (‖u k‖ - 1) = (∑ k ∈ S, ‖u k‖) - (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hsum
  have hstep : (1 - r) * (∑ k ∈ S, (‖u k‖ - 1)) ≤ r * -(∑ k ∈ S, (u k).re) := by
    rw [hsum_eq]
    linarith
  have hdiv : (1 - r) * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) ≤
      r * (-(∑ k ∈ S, (u k).re) / (S.card : ℝ)) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hstep hm.le
  have hsum_pos : 0 < ∑ k ∈ S, (‖u k‖ - 1) :=
    Finset.sum_pos (fun k hk => sub_pos.mpr (hu k hk)) hS
  have hα_pos : 0 < -(∑ k ∈ S, (u k).re) / (S.card : ℝ) := by
    have hlhs_pos : 0 < (1 - r) * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) := by
      exact div_pos (mul_pos (sub_pos.mpr hr1) hsum_pos) hm
    have hmul_pos : 0 < r * (-(∑ k ∈ S, (u k).re) / (S.card : ℝ)) := lt_of_lt_of_le hlhs_pos hdiv
    exact pos_of_mul_pos_right hmul_pos hr.le
  refine ⟨hα_pos, hdiv, ?_⟩
  have h1s : 1 - (∑ k ∈ S, ‖u k‖⁻¹ ^ 2) / (S.card : ℝ) ≤
      2 * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) := by
    have hpt2 : ∀ k ∈ S, 1 - ‖u k‖⁻¹ ^ 2 ≤ 2 * (‖u k‖ - 1) := by
      intro k hk
      have hd : 1 < ‖u k‖ := hu k hk
      have hd2 : 0 < ‖u k‖ ^ 2 := by positivity
      have hmul : (1 - ‖u k‖⁻¹ ^ 2) * ‖u k‖ ^ 2 ≤ 2 * (‖u k‖ - 1) * ‖u k‖ ^ 2 := by
        have he1 : (1 - ‖u k‖⁻¹ ^ 2) * ‖u k‖ ^ 2 = ‖u k‖ ^ 2 - 1 := by
          field_simp [ne_of_gt (show 0 < ‖u k‖ by linarith)]
        rw [he1]
        nlinarith [sq_nonneg (‖u k‖ - 1)]
      exact le_of_mul_le_mul_right hmul hd2
    have hs2 := Finset.sum_le_sum hpt2
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at hs2
    have hdiv2 := div_le_div_of_nonneg_right hs2 hm.le
    rw [sub_div, div_self (ne_of_gt hm), ← hsum_eq] at hdiv2
    exact hdiv2
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 2 * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) ≤
      2 * r * (-(∑ k ∈ S, (u k).re) / (S.card : ℝ)) / (1 - r) := by
    rw [le_div_iff₀ h1r]
    have hscale := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 by norm_num)
    have he1 : 2 * (((1 - r) * ∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ)) =
        2 * (∑ k ∈ S, (‖u k‖ - 1)) / (S.card : ℝ) * (1 - r) := by ring
    have he2 : 2 * (r * (-(∑ k ∈ S, (u k).re) / (S.card : ℝ))) =
        2 * r * (-(∑ k ∈ S, (u k).re) / (S.card : ℝ)) := by ring
    linarith
  exact h1s.trans h2

/-- Lemma 3.1 (Strengthened Theorem 52): L¹ second-moment and Re(c² μ₂) bounds. -/
theorem l1_second_moment_bound {ι : Type*} (S : Finset ι) (w q : ι → ℂ) (c : ℂ) (r : ℝ)
    (hS : S.Nonempty) (hr : 0 ≤ r) (hc : ‖c‖ = r)
    (hq : ∀ k ∈ S, w k * q k = 1) (hw : ∀ k ∈ S, 1 ≤ ‖w k‖)
    (hmaj : (∑ k ∈ S, ‖w k - c‖) ≤ (S.card : ℝ)) :
    let μ := (∑ k ∈ S, q k) / (S.card : ℂ)
    let s := (∑ k ∈ S, ‖q k‖ ^ 2) / (S.card : ℝ)
    let μ2 := (∑ k ∈ S, q k ^ 2) / (S.card : ℂ)
    (∑ k ∈ S, (c * q k).im ^ 2) / (S.card : ℝ) ≤ 2 * (1 + r) * (c * μ).re ∧
      r ^ 2 * s - 4 * (1 + r) * (c * μ).re ≤ (c ^ 2 * μ2).re := by
  dsimp only
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hpt : ∀ k ∈ S, (c * q k).im ^ 2 ≤ 2 * (1 + r) * (‖w k - c‖ - 1 + (c * q k).re) := by
    intro k hk
    have h1 : 1 ≤ ‖w k‖ := hw k hk
    have hq_le : ‖q k‖ ≤ 1 := by
      have hmul : ‖w k‖ * ‖q k‖ = 1 := by
        rw [← norm_mul, hq k hk, norm_one]
      nlinarith [norm_nonneg (q k)]
    have hv : ‖c * q k‖ ≤ r := by
      rw [norm_mul, hc]
      nlinarith
    have hL : ‖(1 : ℂ) - c * q k‖ ≤ ‖w k - c‖ := by
      have he : w k - c = w k * ((1 : ℂ) - c * q k) := by
        calc
          w k - c = w k - c * (w k * q k) := by rw [hq k hk, mul_one]
          _ = w k * ((1 : ℂ) - c * q k) := by ring
      rw [he, norm_mul]
      nlinarith [norm_nonneg ((1 : ℂ) - c * q k)]
    have hb := complex_im_sq_bound hr hv
    nlinarith
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hsum
  have hre_mu : (c * ((∑ k ∈ S, q k) / (S.card : ℂ))).re =
      (∑ k ∈ S, (c * q k).re) / (S.card : ℝ) := by
    rw [mul_div_assoc', Finset.mul_sum]
    let invm : ℝ := (S.card : ℝ)⁻¹
    have h1 : (∑ k ∈ S, c * q k) / (S.card : ℂ) = (invm : ℂ) * (∑ k ∈ S, c * q k) := by
      dsimp [invm]
      rw [div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, div_eq_inv_mul]
  have him_bound : (∑ k ∈ S, (c * q k).im ^ 2) / (S.card : ℝ) ≤
      2 * (1 + r) * (c * ((∑ k ∈ S, q k) / (S.card : ℂ))).re := by
    rw [hre_mu, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    nlinarith
  refine ⟨him_bound, ?_⟩
  have hre_mu2 : (c ^ 2 * ((∑ k ∈ S, q k ^ 2) / (S.card : ℂ))).re =
      (∑ k ∈ S, (c * q k).re ^ 2 - ∑ k ∈ S, (c * q k).im ^ 2) / (S.card : ℝ) := by
    rw [mul_div_assoc', Finset.mul_sum]
    let invm : ℝ := (S.card : ℝ)⁻¹
    have h1 : (∑ k ∈ S, c ^ 2 * q k ^ 2) / (S.card : ℂ) =
        (invm : ℂ) * (∑ k ∈ S, (c * q k) ^ 2) := by
      dsimp [invm]
      rw [div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, div_eq_inv_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_two, Complex.mul_re]
    ring
  have hsq_sum : r ^ 2 * (∑ k ∈ S, ‖q k‖ ^ 2) =
      (∑ k ∈ S, (c * q k).re ^ 2) + (∑ k ∈ S, (c * q k).im ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hnorm : ‖c * q k‖ ^ 2 = r ^ 2 * ‖q k‖ ^ 2 := by
      rw [norm_mul, hc, mul_pow]
    rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hre_mu2]
  have hident : r ^ 2 * ((∑ k ∈ S, ‖q k‖ ^ 2) / (S.card : ℝ)) -
      2 * ((∑ k ∈ S, (c * q k).im ^ 2) / (S.card : ℝ)) =
      (∑ k ∈ S, (c * q k).re ^ 2 - ∑ k ∈ S, (c * q k).im ^ 2) / (S.card : ℝ) := by
    rw [mul_div_assoc', ← mul_div_assoc, ← sub_div, hsq_sum]
    ring
  linarith

/-- Lemma 3.2 (logarithmic upper bound): for `‖v‖ < 1`,
    `Real.log ‖(1 : ℂ) - v‖ ≤ -v.re + ‖v‖ ^ 2 / 2`. -/
theorem complex_log_one_sub_le {v : ℂ} (hv : ‖v‖ < 1) :
    Real.log ‖(1 : ℂ) - v‖ ≤ -v.re + ‖v‖ ^ 2 / 2 := by
  have hne : (1 : ℂ) - v ≠ 0 := by
    intro h
    have hv1 : v = 1 := (sub_eq_zero.mp h).symm
    rw [hv1, norm_one] at hv
    linarith
  have hpos : 0 < ‖(1 : ℂ) - v‖ := norm_pos_iff.mpr hne
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ‖(1 : ℂ) - v‖ ^ 2 by positivity)
  rw [Real.log_pow] at hlog
  have hsq : ‖(1 : ℂ) - v‖ ^ 2 = 1 - 2 * v.re + ‖v‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [hsq] at hlog
  push_cast at hlog
  linarith

#print axioms mean_reciprocal_bound
#print axioms geometric_feasibility_lower
#print axioms geometric_feasibility_upper
#print axioms geometric_feasibility_small
#print axioms l1_second_moment_bound
#print axioms complex_log_one_sub_le

/-- Elementary quadratic-tangent upper bound for `Real.log`:
    for `1 ≤ M` and `0 < x ≤ M`, `Real.log x ≤ (x - 1) - (x - 1) ^ 2 / (2 * M ^ 2)`. -/
theorem log_le_sub_sq_of_le {x M : ℝ} (hM : 1 ≤ M) (hx : 0 < x) (hxM : x ≤ M) :
    Real.log x ≤ (x - 1) - (x - 1) ^ 2 / (2 * M ^ 2) := by
  let f : ℝ → ℝ := fun t => Real.log t - (t - 1) + (t - 1) ^ 2 / (2 * M ^ 2)
  let f' : ℝ → ℝ := fun t => t⁻¹ - 1 + (t - 1) / M ^ 2
  have hMpos : 0 < M := by linarith
  have hM2 : 0 < M ^ 2 := by positivity
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t := by
    intro t ht
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
    have h2 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h3 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / (2 * M ^ 2)) ((t - 1) / M ^ 2) t := by
      have hsq := h2.pow 2
      have hdiv := hsq.div_const (2 * M ^ 2)
      convert hdiv using 1
      field_simp [hMpos.ne']
      ring
    exact (h1.sub h2).add h3
  have hf1 : f 1 = 0 := by simp [f]
  have hgoal : f x ≤ 0 := by
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn f (Set.Icc x 1) := by
        intro t ht
        exact (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo x 1, HasDerivAt f (f' t) t := by
        intro t ht
        exact hderiv t (lt_trans hx ht.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
      have hc0 : 0 < c := lt_trans hx hc.1
      have hc1 : c < 1 := hc.2
      have hcM2 : c < M ^ 2 := by nlinarith
      have hfc : 0 ≤ f' c := by
        dsimp [f']
        have hident : c⁻¹ - 1 + (c - 1) / M ^ 2 = (1 - c) * (M ^ 2 - c) / (c * M ^ 2) := by
          field_simp [hc0.ne', hMpos.ne']
          ring
        rw [hident]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      rw [hslope, hf1, zero_sub] at hfc
      have hdenom : 0 < 1 - x := by linarith
      have hneg : 0 ≤ -f x := by
        have h := mul_nonneg hfc hdenom.le
        rwa [div_mul_cancel₀ _ hdenom.ne'] at h
      linarith
    · simp [f]
    · have hcont : ContinuousOn f (Set.Icc 1 x) := by
        intro t ht
        exact (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 1 x, HasDerivAt f (f' t) t := by
        intro t ht
        exact hderiv t (by linarith [ht.1])
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont hdiff
      have hc0 : 0 < c := by linarith [hc.1]
      have hcM2 : c ≤ M ^ 2 := by nlinarith [hc.2]
      have hfc : f' c ≤ 0 := by
        dsimp [f']
        have hident : c⁻¹ - 1 + (c - 1) / M ^ 2 = -((c - 1) * (M ^ 2 - c) / (c * M ^ 2)) := by
          field_simp [hc0.ne', hMpos.ne']
          ring
        rw [hident]
        have hnn : 0 ≤ (c - 1) * (M ^ 2 - c) / (c * M ^ 2) :=
          div_nonneg (mul_nonneg (by linarith [hc.1]) (by linarith)) (by positivity)
        linarith
      rw [hslope, hf1, sub_zero] at hfc
      have hdenom : 0 < x - 1 := by linarith
      have h := mul_nonpos_of_nonpos_of_nonneg hfc hdenom.le
      rwa [div_mul_cancel₀ _ hdenom.ne'] at h
  dsimp [f] at hgoal
  linarith

/-- Pointwise factor estimate for Lemma 4.1 (`lem:chord-all`, uniform chord envelope). -/
theorem chord_pointwise_bound {v : ℂ} {r t : ℝ} (hr : 0 ≤ r) (hv : ‖v‖ ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 : ℂ) - (t : ℂ) * v‖ ≤
      Real.exp (t * (‖(1 : ℂ) - v‖ - 1) -
        (t ^ 2 * (‖(1 : ℂ) - v‖ - 1) ^ 2 +
          t * (1 - t) * (‖v‖ ^ 2 - (‖(1 : ℂ) - v‖ - 1) ^ 2)) / (2 * (1 + r) ^ 2)) := by
  set L : ℝ := ‖(1 : ℂ) - v‖
  set Q : ℝ := ‖(1 : ℂ) - (t : ℂ) * v‖
  set X : ℝ := (1 - t) + t * L
  by_cases hQ : Q = 0
  · rw [hQ]
    exact (Real.exp_pos _).le
  have hQpos : 0 < Q := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQ)
  have hL_le : L ≤ 1 + r := by
    have h1 : ‖(1 : ℂ) - v‖ ≤ ‖(1 : ℂ)‖ + ‖v‖ := norm_sub_le 1 v
    rw [norm_one] at h1
    linarith
  have hL_ge : 1 - ‖v‖ ≤ L := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - v‖ + ‖v‖ := by
      simpa using norm_le_norm_sub_add (1 : ℂ) v
    rw [norm_one] at h1
    linarith
  have hL_le_v : L ≤ 1 + ‖v‖ := by
    have h1 : ‖(1 : ℂ) - v‖ ≤ ‖(1 : ℂ)‖ + ‖v‖ := norm_sub_le 1 v
    rw [norm_one] at h1
    exact h1
  have hL_sub_sq : (L - 1) ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
  have hQ2 : Q ^ 2 = 1 - 2 * t * v.re + t ^ 2 * ‖v‖ ^ 2 := by
    dsimp [Q]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hL2 : L ^ 2 = 1 - 2 * v.re + ‖v‖ ^ 2 := by
    dsimp [L]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hX2_sub_Q2 : X ^ 2 - Q ^ 2 = t * (1 - t) * (‖v‖ ^ 2 - (L - 1) ^ 2) := by
    dsimp [X]
    nlinarith [hQ2, hL2]
  have hgap_nn : 0 ≤ X ^ 2 - Q ^ 2 := by
    rw [hX2_sub_Q2]
    exact mul_nonneg (mul_nonneg ht0 (by linarith)) (by linarith)
  have hX_nn : 0 ≤ X := by
    dsimp [X]
    exact add_nonneg (by linarith) (mul_nonneg ht0 (norm_nonneg _))
  have hXpos : 0 < X := by nlinarith
  have hX_le : X ≤ 1 + r := by
    dsimp [X]
    nlinarith
  have hlogX := log_le_sub_sq_of_le (show (1 : ℝ) ≤ 1 + r by linarith) hXpos hX_le
  have hX_sub : X - 1 = t * (L - 1) := by dsimp [X]; ring
  rw [hX_sub] at hlogX
  have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hQpos) (sq_pos_of_pos hXpos))
  rw [Real.log_div (sq_pos_of_pos hQpos).ne' (sq_pos_of_pos hXpos).ne',
    Real.log_pow, Real.log_pow] at hlog_ratio
  push_cast at hlog_ratio
  have hratio_le : Q ^ 2 / X ^ 2 - 1 ≤ -(X ^ 2 - Q ^ 2) / (1 + r) ^ 2 := by
    have h1 : Q ^ 2 / X ^ 2 - 1 = -(X ^ 2 - Q ^ 2) / X ^ 2 := by
      field_simp [hXpos.ne']
      ring
    rw [h1]
    have h2 : (X ^ 2 - Q ^ 2) / (1 + r) ^ 2 ≤ (X ^ 2 - Q ^ 2) / X ^ 2 :=
      div_le_div_of_nonneg_left hgap_nn (sq_pos_of_pos hXpos) (by nlinarith)
    simp only [neg_div]
    linarith
  have hlogQ : Real.log Q ≤
      t * (L - 1) - (t ^ 2 * (L - 1) ^ 2 + (X ^ 2 - Q ^ 2)) / (2 * (1 + r) ^ 2) := by
    have h1 : (t * (L - 1)) ^ 2 = t ^ 2 * (L - 1) ^ 2 := by ring
    have h2 : (t ^ 2 * (L - 1) ^ 2 + (X ^ 2 - Q ^ 2)) / (2 * (1 + r) ^ 2) =
        (t * (L - 1)) ^ 2 / (2 * (1 + r) ^ 2) + (X ^ 2 - Q ^ 2) / (2 * (1 + r) ^ 2) := by
      rw [h1, add_div]
    rw [h2]
    have h3 : (X ^ 2 - Q ^ 2) / (2 * (1 + r) ^ 2) = ((X ^ 2 - Q ^ 2) / (1 + r) ^ 2) / 2 := by
      rw [div_div, mul_comm]
    rw [neg_div] at hratio_le
    linarith
  rw [hX2_sub_Q2] at hlogQ
  calc
    Q = Real.exp (Real.log Q) := (Real.exp_log hQpos).symm
    _ ≤ Real.exp _ := Real.exp_le_exp.mpr hlogQ

/-- Lemma 4.1 (`lem:chord-all`): full uniform chord envelope for the product
    `F(t) = ∏ k ∈ S, (1 - t * v k)` on `0 ≤ t ≤ 1`, together with the identities
    `D ≤ A` and `V = S_2 - 2 A + 2 D`. -/
theorem uniform_chord_envelope_full {ι : Type*} (S : Finset ι) (v : ι → ℂ) (r t : ℝ)
    (hS : S.Nonempty) (hr : 0 ≤ r) (hv : ∀ k ∈ S, ‖v k‖ ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let m : ℝ := (S.card : ℝ)
    let A : ℝ := (∑ k ∈ S, (v k).re) / m
    let S2 : ℝ := (∑ k ∈ S, ‖v k‖ ^ 2) / m
    let D : ℝ := 1 - (∑ k ∈ S, ‖(1 : ℂ) - v k‖) / m
    let V : ℝ := (∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / m
    D ≤ A ∧ V = S2 - 2 * A + 2 * D ∧ 0 ≤ V ∧ V ≤ S2 ∧
      ‖∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
        Real.exp (-m * D * t - m / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S2 - V))) := by
  dsimp only
  have hm : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hD_le_A : 1 - (∑ k ∈ S, ‖(1 : ℂ) - v k‖) / (S.card : ℝ) ≤
      (∑ k ∈ S, (v k).re) / (S.card : ℝ) := by
    have hpt : ∀ k ∈ S, 1 - (v k).re ≤ ‖(1 : ℂ) - v k‖ := by
      intro k _
      have h := Complex.re_le_norm ((1 : ℂ) - v k)
      simp only [Complex.sub_re, Complex.one_re] at h
      exact h
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hm.le
    rw [sub_div, div_self hm.ne'] at hdiv
    linarith
  have hV_eq : (∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (S.card : ℝ) =
      (∑ k ∈ S, ‖v k‖ ^ 2) / (S.card : ℝ) - 2 * ((∑ k ∈ S, (v k).re) / (S.card : ℝ)) +
        2 * (1 - (∑ k ∈ S, ‖(1 : ℂ) - v k‖) / (S.card : ℝ)) := by
    have hpt : ∀ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2 =
        ‖v k‖ ^ 2 - 2 * (v k).re + 2 * (1 - ‖(1 : ℂ) - v k‖) := by
      intro k _
      have hL2 : ‖(1 : ℂ) - v k‖ ^ 2 = 1 - 2 * (v k).re + ‖v k‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        ring
      nlinarith
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [hm.ne']
  have hV_nn : 0 ≤ (∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (S.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hm.le
  have hV_le_S2 : (∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (S.card : ℝ) ≤
      (∑ k ∈ S, ‖v k‖ ^ 2) / (S.card : ℝ) := by
    apply div_le_div_of_nonneg_right _ hm.le
    apply Finset.sum_le_sum
    intro k _
    have h1 : ‖(1 : ℂ) - v k‖ ≤ 1 + ‖v k‖ := by
      simpa [norm_one] using norm_sub_le (1 : ℂ) (v k)
    have h2 : 1 - ‖v k‖ ≤ ‖(1 : ℂ) - v k‖ := by
      have h := norm_le_norm_sub_add (1 : ℂ) (v k)
      rw [norm_one] at h
      linarith
    nlinarith
  refine ⟨hD_le_A, hV_eq, hV_nn, hV_le_S2, ?_⟩
  rw [norm_prod]
  calc
    ∏ k ∈ S, ‖(1 : ℂ) - (t : ℂ) * v k‖
      ≤ ∏ k ∈ S, Real.exp (t * (‖(1 : ℂ) - v k‖ - 1) -
          (t ^ 2 * (‖(1 : ℂ) - v k‖ - 1) ^ 2 +
            t * (1 - t) * (‖v k‖ ^ 2 - (‖(1 : ℂ) - v k‖ - 1) ^ 2)) / (2 * (1 + r) ^ 2)) := by
        gcongr with k hk
        exact chord_pointwise_bound hr (hv k hk) ht0 ht1
    _ = Real.exp (∑ k ∈ S, (t * (‖(1 : ℂ) - v k‖ - 1) -
          (t ^ 2 * (‖(1 : ℂ) - v k‖ - 1) ^ 2 +
            t * (1 - t) * (‖v k‖ ^ 2 - (‖(1 : ℂ) - v k‖ - 1) ^ 2)) / (2 * (1 + r) ^ 2))) := by
        rw [Real.exp_sum]
    _ = Real.exp (-(S.card : ℝ) * (1 - (∑ k ∈ S, ‖(1 : ℂ) - v k‖) / (S.card : ℝ)) * t -
          (S.card : ℝ) / (2 * (1 + r) ^ 2) *
            (t ^ 2 * ((∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (S.card : ℝ)) +
              t * (1 - t) * ((∑ k ∈ S, ‖v k‖ ^ 2) / (S.card : ℝ) -
                (∑ k ∈ S, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (S.card : ℝ)))) := by
        congr 1
        simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        field_simp [hm.ne']
        ring

/-- Equation `eq:linear-all`: elementary global exponential envelope
    `‖∏ k ∈ S, (1 - t * v k)‖ ≤ exp (-t ∑ Re(v k) + (t² / 2) ∑ ‖v k‖²)`,
    valid unconditionally for all `t : ℝ` and all `v : ι → ℂ` (including zero factors). -/
theorem linear_log_envelope {ι : Type*} (S : Finset ι) (v : ι → ℂ) (t : ℝ) :
    ‖∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
      Real.exp (-t * (∑ k ∈ S, (v k).re) + t ^ 2 / 2 * (∑ k ∈ S, ‖v k‖ ^ 2)) := by
  have hpt : ∀ k ∈ S, ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤
      Real.exp (-t * (v k).re + t ^ 2 / 2 * ‖v k‖ ^ 2) := by
    intro k _
    have hsq : ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 =
        1 + (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    have hexp := Real.add_one_le_exp (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2)
    have hsq_exp : Real.exp (-t * (v k).re + t ^ 2 / 2 * ‖v k‖ ^ 2) ^ 2 =
        Real.exp (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    nlinarith [norm_nonneg ((1 : ℂ) - (t : ℂ) * v k),
      Real.exp_pos (-t * (v k).re + t ^ 2 / 2 * ‖v k‖ ^ 2)]
  rw [norm_prod]
  calc
    ∏ k ∈ S, ‖(1 : ℂ) - (t : ℂ) * v k‖
      ≤ ∏ k ∈ S, Real.exp (-t * (v k).re + t ^ 2 / 2 * ‖v k‖ ^ 2) := by
        gcongr with k hk
        exact hpt k hk
    _ = Real.exp (∑ k ∈ S, (-t * (v k).re + t ^ 2 / 2 * ‖v k‖ ^ 2)) := by
        rw [Real.exp_sum]
    _ = Real.exp (-t * (∑ k ∈ S, (v k).re) + t ^ 2 / 2 * (∑ k ∈ S, ‖v k‖ ^ 2)) := by
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Equation `eq:ibpone`: exact one-step integration-by-parts identity
    `B * ∫ p..q, F = F p - F q + ∫ p..q, (B - W) * F` whenever `F' = -W * F`. -/
theorem ibp_one_step {F W : ℝ → ℂ} {p q : ℝ} (B : ℂ)
    (hderiv : ∀ t ∈ Set.uIcc p q, HasDerivAt F (-W t * F t) t)
    (hFcont : ContinuousOn F (Set.uIcc p q))
    (hWcont : ContinuousOn W (Set.uIcc p q)) :
    B * (∫ t in p..q, F t) = F p - F q + ∫ t in p..q, (B - W t) * F t := by
  have hF_int : IntervalIntegrable F MeasureTheory.volume p q := hFcont.intervalIntegrable
  have hWF_int : IntervalIntegrable (fun t => W t * F t) MeasureTheory.volume p q :=
    (hWcont.mul hFcont).intervalIntegrable
  have hneg_int : IntervalIntegrable (fun t => -W t * F t) MeasureTheory.volume p q := by
    have heq : (fun t => -W t * F t) = fun t => -(W t * F t) := by ext t; ring
    rw [heq]
    exact hWF_int.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hneg_int
  have hWF_eq : ∫ t in p..q, W t * F t = F p - F q := by
    have heq : (fun t => -W t * F t) = fun t => -(W t * F t) := by ext t; ring
    rw [heq, intervalIntegral.integral_neg] at hftc
    calc
      ∫ t in p..q, W t * F t = -(F q - F p) := by
        have h := congrArg Neg.neg hftc
        simpa using h
      _ = F p - F q := by ring
  have hsplit : ∫ t in p..q, (B - W t) * F t =
      B * (∫ t in p..q, F t) - ∫ t in p..q, W t * F t := by
    have heq : (fun t => (B - W t) * F t) = fun t => B * F t - W t * F t := by ext t; ring
    rw [heq, intervalIntegral.integral_sub (hF_int.const_mul B) hWF_int,
      intervalIntegral.integral_const_mul]
  rw [hsplit, hWF_eq]
  ring

/-- Equation `eq:W-compact`: derivative and modulus bounds for the rational logarithmic
    derivative `W(t) = ∑ k ∈ S, v k / (1 - t * v k)` whenever `r * t ≤ 1 / 2`. -/
theorem rational_log_deriv_bounds {ι : Type*} (S : Finset ι) (v : ι → ℂ) (r t : ℝ)
    (_hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t ≤ 1 / 2) (hv : ∀ k ∈ S, ‖v k‖ ≤ r) :
    let W : ℝ → ℂ := fun u => ∑ k ∈ S, v k / ((1 : ℂ) - (u : ℂ) * v k)
    let W' : ℝ → ℂ := fun u => ∑ k ∈ S, v k ^ 2 / ((1 : ℂ) - (u : ℂ) * v k) ^ 2
    let Z : ℂ := ∑ k ∈ S, v k
    let R2 : ℝ := ∑ k ∈ S, ‖v k‖ ^ 2
    HasDerivAt W (W' t) t ∧ ‖W t - Z‖ ≤ 2 * R2 * t ∧ ‖W' t‖ ≤ 4 * R2 := by
  dsimp only
  have hden_ge : ∀ k ∈ S, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ := by
    intro k hk
    have htv : ‖(t : ℂ) * v k‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      nlinarith [hv k hk]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ := by
      simpa using norm_le_norm_sub_add (1 : ℂ) ((t : ℂ) * v k)
    rw [norm_one] at htri
    linarith
  have hden_ne : ∀ k ∈ S, (1 : ℂ) - (t : ℂ) * v k ≠ 0 := by
    intro k hk h0
    have h := hden_ge k hk
    rw [h0, norm_zero] at h
    linarith
  have hderiv : HasDerivAt (fun u : ℝ => ∑ k ∈ S, v k / ((1 : ℂ) - (u : ℂ) * v k))
      (∑ k ∈ S, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2) t := by
    have hterm : ∀ k ∈ S, HasDerivAt (fun u : ℝ => v k / ((1 : ℂ) - (u : ℂ) * v k))
        (v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2) t := by
      intro k hk
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
        change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
        exact Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * v k) (-v k) t := by
        have hmul : HasDerivAt (fun u : ℝ => (u : ℂ) * v k) (1 * v k) t := h1.mul_const (v k)
        have hsub : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ) * v k) (0 - 1 * v k) t :=
          (hasDerivAt_const t (1 : ℂ)).fun_sub hmul
        convert hsub using 1
        ring
      have h3 := (hasDerivAt_const t (v k)).fun_div h2 (hden_ne k hk)
      convert h3 using 1
      ring
    have hsum := HasDerivAt.sum (u := S) hterm
    convert hsum using 1
    ext u
    simp [Finset.sum_apply]
  have hW_sub : ‖(∑ k ∈ S, v k / ((1 : ℂ) - (t : ℂ) * v k)) - (∑ k ∈ S, v k)‖ ≤
      2 * (∑ k ∈ S, ‖v k‖ ^ 2) * t := by
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ k ∈ S, (v k / ((1 : ℂ) - (t : ℂ) * v k) - v k)‖
        ≤ ∑ k ∈ S, ‖v k / ((1 : ℂ) - (t : ℂ) * v k) - v k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S, 2 * ‖v k‖ ^ 2 * t := by
          apply Finset.sum_le_sum
          intro k hk
          have heq : v k / ((1 : ℂ) - (t : ℂ) * v k) - v k =
              (t : ℂ) * v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) := by
            rw [eq_div_iff (hden_ne k hk), sub_mul, div_mul_cancel₀ _ (hden_ne k hk)]
            ring
          rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, norm_pow]
          have hden := hden_ge k hk
          have hden_pos : 0 < ‖(1 : ℂ) - (t : ℂ) * v k‖ := by linarith
          rw [div_le_iff₀ hden_pos]
          nlinarith [mul_nonneg ht (sq_nonneg ‖v k‖)]
      _ = 2 * (∑ k ∈ S, ‖v k‖ ^ 2) * t := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW'_bound : ‖∑ k ∈ S, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2‖ ≤
      4 * (∑ k ∈ S, ‖v k‖ ^ 2) := by
    calc
      ‖∑ k ∈ S, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2‖
        ≤ ∑ k ∈ S, ‖v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S, 4 * ‖v k‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_div, norm_pow, norm_pow]
          have hden := hden_ge k hk
          have hden2 : (1 / 4 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 := by nlinarith
          have hden_pos : 0 < ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 := by linarith
          rw [div_le_iff₀ hden_pos]
          nlinarith [sq_nonneg ‖v k‖]
      _ = 4 * (∑ k ∈ S, ‖v k‖ ^ 2) := by
          rw [← Finset.mul_sum]
  exact ⟨hderiv, hW_sub, hW'_bound⟩

/-- Falling-factorial normalized coefficients `a_j = k(k-1)⋯(k-j+1) / k^j` of the
    finite-cluster diagonal polynomial `T_k(w) = ∑_{j=0}^k a_j w^j` (Section 5.2). -/
noncomputable def clusterCoeff (k j : ℕ) : ℝ :=
  if j ≤ k then (∏ i ∈ Finset.range j, ((k - i : ℕ) : ℝ)) / (k : ℝ) ^ j else 0

/-- Finite-cluster diagonal polynomial `T_k(w) = K(-w/k, …, -w/k)` (Section 5.2). -/
noncomputable def clusterDiagPoly (k : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), (clusterCoeff k j : ℂ) * w ^ j

theorem clusterCoeff_nonneg (k j : ℕ) : 0 ≤ clusterCoeff k j := by
  unfold clusterCoeff
  split_ifs
  · exact div_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
  · exact le_rfl

theorem clusterCoeff_succ (k j : ℕ) (hk : 0 < k) :
    clusterCoeff k (j + 1) = clusterCoeff k j * ((k - j : ℕ) : ℝ) / (k : ℝ) := by
  unfold clusterCoeff
  by_cases h : j + 1 ≤ k
  · have hj : j ≤ k := by omega
    simp only [h, hj, ↓reduceIte, Finset.prod_range_succ, pow_succ]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk0]
  · simp only [h, ↓reduceIte]
    by_cases hj : j ≤ k
    · have hjk : j = k := by omega
      subst hjk
      simp
    · simp [hj]

theorem clusterCoeff_antitone_step (k j : ℕ) (hk : 0 < k) :
    clusterCoeff k (j + 1) ≤ clusterCoeff k j := by
  rw [clusterCoeff_succ k j hk]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hkpos]
  have hle : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j
  exact mul_le_mul_of_nonneg_left hle (clusterCoeff_nonneg k j)

/-- Section 5.2 (finite-cluster diagonal polynomial lower bound):
    for every `k ≥ 2` and `‖w‖ ≤ 1`, `1 / (16 * k ^ 2) ≤ ‖clusterDiagPoly k w‖`. -/
theorem diagonal_poly_unit_disk_lower_bound {k : ℕ} {w : ℂ} (hk : 2 ≤ k) (hw : ‖w‖ ≤ 1) :
    1 / (16 * (k : ℝ) ^ 2) ≤ ‖clusterDiagPoly k w‖ := by
  have hkpos_nat : 0 < k := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos_nat
  have ha0 : clusterCoeff k 0 = 1 := by simp [clusterCoeff]
  have ha1 : clusterCoeff k 1 = 1 := by
    rw [clusterCoeff_succ k 0 hkpos_nat, ha0, Nat.sub_zero, one_mul, div_self hkpos.ne']
  have ha2 : clusterCoeff k 2 = ((k : ℝ) - 1) / (k : ℝ) := by
    rw [clusterCoeff_succ k 1 hkpos_nat, ha1, one_mul]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hsub]
  have ha3 : clusterCoeff k 3 = ((k : ℝ) - 1) * ((k : ℝ) - 2) / (k : ℝ) ^ 2 := by
    rw [clusterCoeff_succ k 2 hkpos_nat, ha2]
    have hsub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk, Nat.cast_ofNat]
    rw [hsub]
    field_simp [hkpos.ne']
  have hak1 : clusterCoeff k (k + 1) = 0 := by simp [clusterCoeff]
  by_cases hfar : 1 / (4 * (k : ℝ)) ≤ ‖(1 : ℂ) - w‖
  · let b : ℕ → ℝ := fun j => clusterCoeff k j - clusterCoeff k (j + 1)
    have hb_nn : ∀ j, 0 ≤ b j := fun j => sub_nonneg.mpr (clusterCoeff_antitone_step k j hkpos_nat)
    have hb_sum : ∑ j ∈ Finset.range (k + 1), b j = 1 := by
      have htel' := Finset.sum_range_sub' (fun j => clusterCoeff k j) (k + 1)
      rw [ha0, hak1, sub_zero] at htel'
      exact htel'
    have hmul_eq : ((1 : ℂ) - w) * clusterDiagPoly k w =
        (1 : ℂ) - ∑ j ∈ Finset.range (k + 1), (b j : ℂ) * w ^ (j + 1) := by
      unfold clusterDiagPoly
      rw [sub_mul, one_mul, Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range (k + 1), (clusterCoeff k j : ℂ) * w ^ j =
          (1 : ℂ) + ∑ j ∈ Finset.range k, (clusterCoeff k (j + 1) : ℂ) * w ^ (j + 1) := by
        rw [Finset.sum_range_succ', ha0, Complex.ofReal_one, pow_zero, mul_one, add_comm]
      have h2 : ∑ j ∈ Finset.range (k + 1), w * ((clusterCoeff k j : ℂ) * w ^ j) =
          ∑ j ∈ Finset.range (k + 1), (clusterCoeff k j : ℂ) * w ^ (j + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      have h3 : ∑ j ∈ Finset.range (k + 1), (clusterCoeff k (j + 1) : ℂ) * w ^ (j + 1) =
          ∑ j ∈ Finset.range k, (clusterCoeff k (j + 1) : ℂ) * w ^ (j + 1) := by
        rw [Finset.sum_range_succ, hak1, Complex.ofReal_zero, zero_mul, add_zero]
      rw [h1, h2, ← h3]
      have h4 : ∑ j ∈ Finset.range (k + 1), (b j : ℂ) * w ^ (j + 1) =
          (∑ j ∈ Finset.range (k + 1), (clusterCoeff k j : ℂ) * w ^ (j + 1)) -
            (∑ j ∈ Finset.range (k + 1), (clusterCoeff k (j + 1) : ℂ) * w ^ (j + 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [b, Complex.ofReal_sub]
        ring
      rw [h4]
      ring
    have hre_eq : (((1 : ℂ) - w) * clusterDiagPoly k w).re =
        ∑ j ∈ Finset.range (k + 1), b j * (1 - (w ^ (j + 1)).re) := by
      rw [hmul_eq, Complex.sub_re, Complex.one_re, Complex.re_sum]
      have h1 : (1 : ℝ) = ∑ j ∈ Finset.range (k + 1), b j := hb_sum.symm
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hterm_ge : ∀ j, (1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ (j + 1)‖ ^ 2 ≤ 1 - (w ^ (j + 1)).re := by
      intro j
      have hwn : ‖w ^ (j + 1)‖ ^ 2 ≤ 1 := by
        rw [norm_pow]
        have hpow : ‖w‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
        nlinarith [pow_nonneg (norm_nonneg w) (j + 1)]
      have hsq : ‖(1 : ℂ) - w ^ (j + 1)‖ ^ 2 =
          1 - 2 * (w ^ (j + 1)).re + ‖w ^ (j + 1)‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        ring
      linarith
    have hmem1 : 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hmem2 : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsub_pair : ({1, 2} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem1
      · exact hmem2
    have hre_ge_pair :
        b 1 * (1 - (w ^ 2).re) + b 2 * (1 - (w ^ 3).re) ≤
          (((1 : ℂ) - w) * clusterDiagPoly k w).re := by
      rw [hre_eq]
      have hpair : ∑ j ∈ ({1, 2} : Finset ℕ), b j * (1 - (w ^ (j + 1)).re) =
          b 1 * (1 - (w ^ 2).re) + b 2 * (1 - (w ^ 3).re) := by
        simp
      rw [← hpair]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub_pair
      intro j _ _
      exact mul_nonneg (hb_nn j) (by linarith [hterm_ge j, sq_nonneg ‖(1 : ℂ) - w ^ (j + 1)‖])
    have hb1 : b 1 = 1 / (k : ℝ) := by
      dsimp [b]
      rw [ha1, ha2]
      field_simp [hkpos.ne']
      ring
    have hb2 : 1 / (k : ℝ) ≤ b 2 := by
      dsimp [b]
      rw [ha2, ha3]
      have hident : ((k : ℝ) - 1) / (k : ℝ) - ((k : ℝ) - 1) * ((k : ℝ) - 2) / (k : ℝ) ^ 2 =
          2 * ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
        field_simp [hkpos.ne']
        ring
      rw [hident]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_div_iff₀ hkpos (sq_pos_of_pos hkpos)]
      nlinarith
    have hre_ge_sq :
        (‖(1 : ℂ) - w ^ 2‖ ^ 2 + ‖(1 : ℂ) - w ^ 3‖ ^ 2) / (2 * (k : ℝ)) ≤
          (((1 : ℂ) - w) * clusterDiagPoly k w).re := by
      have h1 : (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 2‖ ^ 2) ≤
          b 1 * (1 - (w ^ 2).re) := by
        rw [hb1]
        exact mul_le_mul_of_nonneg_left (hterm_ge 1) (by positivity)
      have h2 : (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 3‖ ^ 2) ≤
          b 2 * (1 - (w ^ 3).re) := by
        calc
          (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 3‖ ^ 2)
            ≤ b 2 * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 3‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hb2 (by positivity)
          _ ≤ b 2 * (1 - (w ^ 3).re) :=
              mul_le_mul_of_nonneg_left (hterm_ge 2) (hb_nn 2)
      have hcomb : (‖(1 : ℂ) - w ^ 2‖ ^ 2 + ‖(1 : ℂ) - w ^ 3‖ ^ 2) / (2 * (k : ℝ)) =
          (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 2‖ ^ 2) +
            (1 / (k : ℝ)) * ((1 / 2 : ℝ) * ‖(1 : ℂ) - w ^ 3‖ ^ 2) := by
        field_simp [hkpos.ne']
      linarith
    have hcs : ‖(1 : ℂ) - w‖ ^ 2 ≤ 2 * (‖(1 : ℂ) - w ^ 2‖ ^ 2 + ‖(1 : ℂ) - w ^ 3‖ ^ 2) := by
      have hsplit : (1 : ℂ) - w = ((1 : ℂ) - w ^ 3) - w * ((1 : ℂ) - w ^ 2) := by ring
      have htri : ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ) - w ^ 3‖ + ‖(1 : ℂ) - w ^ 2‖ := by
        calc
          ‖(1 : ℂ) - w‖ = ‖((1 : ℂ) - w ^ 3) - w * ((1 : ℂ) - w ^ 2)‖ := by rw [hsplit]
          _ ≤ ‖(1 : ℂ) - w ^ 3‖ + ‖w * ((1 : ℂ) - w ^ 2)‖ := norm_sub_le _ _
          _ = ‖(1 : ℂ) - w ^ 3‖ + ‖w‖ * ‖(1 : ℂ) - w ^ 2‖ := by rw [norm_mul]
          _ ≤ ‖(1 : ℂ) - w ^ 3‖ + 1 * ‖(1 : ℂ) - w ^ 2‖ := by
              nlinarith [norm_nonneg ((1 : ℂ) - w ^ 2)]
          _ = ‖(1 : ℂ) - w ^ 3‖ + ‖(1 : ℂ) - w ^ 2‖ := by ring
      nlinarith [sq_nonneg (‖(1 : ℂ) - w ^ 3‖ - ‖(1 : ℂ) - w ^ 2‖),
        norm_nonneg ((1 : ℂ) - w), norm_nonneg ((1 : ℂ) - w ^ 2), norm_nonneg ((1 : ℂ) - w ^ 3)]
    have hre_ge_main : ‖(1 : ℂ) - w‖ ^ 2 / (4 * (k : ℝ)) ≤
        ‖(1 : ℂ) - w‖ * ‖clusterDiagPoly k w‖ := by
      have hnorm_ge : (((1 : ℂ) - w) * clusterDiagPoly k w).re ≤
          ‖((1 : ℂ) - w) * clusterDiagPoly k w‖ := Complex.re_le_norm _
      rw [norm_mul] at hnorm_ge
      have h1 : ‖(1 : ℂ) - w‖ ^ 2 / (4 * (k : ℝ)) ≤
          (‖(1 : ℂ) - w ^ 2‖ ^ 2 + ‖(1 : ℂ) - w ^ 3‖ ^ 2) / (2 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have h1w_pos : 0 < ‖(1 : ℂ) - w‖ := lt_of_lt_of_le (by positivity) hfar
    have hT_ge : ‖(1 : ℂ) - w‖ / (4 * (k : ℝ)) ≤ ‖clusterDiagPoly k w‖ := by
      have hmul : ‖(1 : ℂ) - w‖ * (‖(1 : ℂ) - w‖ / (4 * (k : ℝ))) ≤
          ‖(1 : ℂ) - w‖ * ‖clusterDiagPoly k w‖ := by
        have heq : ‖(1 : ℂ) - w‖ * (‖(1 : ℂ) - w‖ / (4 * (k : ℝ))) =
            ‖(1 : ℂ) - w‖ ^ 2 / (4 * (k : ℝ)) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul h1w_pos
    calc
      1 / (16 * (k : ℝ) ^ 2) = (1 / (4 * (k : ℝ))) / (4 * (k : ℝ)) := by
        field_simp [hkpos.ne']
        ring
      _ ≤ ‖(1 : ℂ) - w‖ / (4 * (k : ℝ)) := div_le_div_of_nonneg_right hfar (by positivity)
      _ ≤ ‖clusterDiagPoly k w‖ := hT_ge
  · have hfar' : ‖(1 : ℂ) - w‖ < 1 / (4 * (k : ℝ)) := lt_of_not_ge hfar
    have hpow_diff : ∀ j : ℕ, ‖w ^ j - 1‖ ≤ (j : ℝ) * ‖(1 : ℂ) - w‖ := by
      intro j
      induction j with
      | zero => simp
      | succ m ih =>
        have hsplit : w ^ (m + 1) - 1 = w * (w ^ m - 1) - ((1 : ℂ) - w) := by
          rw [pow_succ']
          ring
        calc
          ‖w ^ (m + 1) - 1‖ = ‖w * (w ^ m - 1) - ((1 : ℂ) - w)‖ := by rw [hsplit]
          _ ≤ ‖w * (w ^ m - 1)‖ + ‖(1 : ℂ) - w‖ := norm_sub_le _ _
          _ = ‖w‖ * ‖w ^ m - 1‖ + ‖(1 : ℂ) - w‖ := by rw [norm_mul]
          _ ≤ 1 * ((m : ℝ) * ‖(1 : ℂ) - w‖) + ‖(1 : ℂ) - w‖ := by
              nlinarith [norm_nonneg (w ^ m - 1), norm_nonneg w]
          _ = ((m + 1 : ℕ) : ℝ) * ‖(1 : ℂ) - w‖ := by push_cast; ring
    have hre_pos : ∀ j ∈ Finset.range (k + 1), 0 ≤ clusterCoeff k j * (w ^ j).re := by
      intro j hj
      have hjle : (j : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdiff : ‖w ^ j - 1‖ ≤ 1 / 4 := by
        calc
          ‖w ^ j - 1‖ ≤ (j : ℝ) * ‖(1 : ℂ) - w‖ := hpow_diff j
          _ ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) := by
              nlinarith [norm_nonneg ((1 : ℂ) - w), hfar']
          _ = 1 / 4 := by field_simp [hkpos.ne']
      have hre_ge : 3 / 4 ≤ (w ^ j).re := by
        have h := Complex.re_le_norm ((1 : ℂ) - w ^ j)
        rw [norm_sub_rev] at h
        simp only [Complex.sub_re, Complex.one_re] at h
        linarith
      exact mul_nonneg (clusterCoeff_nonneg k j) (by linarith)
    have hre_T : 1 ≤ (clusterDiagPoly k w).re := by
      unfold clusterDiagPoly
      rw [Complex.re_sum]
      have hsum_eq : ∑ j ∈ Finset.range (k + 1), ((clusterCoeff k j : ℂ) * w ^ j).re =
          ∑ j ∈ Finset.range (k + 1), clusterCoeff k j * (w ^ j).re := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsum_eq]
      have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum hre_pos h0
      simp only [ha0, pow_zero, Complex.one_re, mul_one] at hle
      exact hle
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hsmall : 1 / (16 * (k : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact hsmall.trans (hre_T.trans (Complex.re_le_norm _))

/-- Section 5.2 (elementary disk polarization step):
    if `r i` (`i ∈ roots`) all lie strictly outside the closed disk `‖z‖ ≤ β` and
    `roots.card ≤ k` (`1 ≤ k`), then the averaged logarithmic derivative
    `u = (∑ i ∈ roots, (z - r i)⁻¹) / k` satisfies `(β² - ‖z‖²) ‖u‖² + 2 Re(z u) < 1`;
    consequently any `a` solving `1 + (a - z) * u = 0` satisfies `β < ‖a‖`. -/
theorem disk_polarization_step {ι : Type*} {β : ℝ} {z a : ℂ} {k : ℕ}
    (roots : Finset ι) (r : ι → ℂ)
    (hβ : 0 < β) (hz : ‖z‖ ≤ β) (hk : 1 ≤ k) (hcard : roots.card ≤ k)
    (hr : ∀ i ∈ roots, β < ‖r i‖) :
    let u : ℂ := (∑ i ∈ roots, (z - r i)⁻¹) / (k : ℂ)
    (β ^ 2 - ‖z‖ ^ 2) * ‖u‖ ^ 2 + 2 * (z * u).re < 1 ∧
      (1 + (a - z) * u = 0 → β < ‖a‖) := by
  dsimp only
  set u : ℂ := (∑ i ∈ roots, (z - r i)⁻¹) / (k : ℂ)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hβz : 0 ≤ β ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hterm : ∀ i ∈ roots,
      (β ^ 2 - ‖z‖ ^ 2) * ‖(z - r i)⁻¹‖ ^ 2 + 2 * (z * (z - r i)⁻¹).re < 1 := by
    intro i hi
    have hri := hr i hi
    have hne : z - r i ≠ 0 := by
      intro h0
      have hzr : z = r i := sub_eq_zero.mp h0
      rw [hzr] at hz
      linarith
    have hnorm_pos : 0 < ‖z - r i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hre_inv : (z * (z - r i)⁻¹).re =
        (‖z‖ ^ 2 - (z.re * (r i).re + z.im * (r i).im)) / ‖z - r i‖ ^ 2 := by
      have hinv : (z - r i)⁻¹ = starRingEnd ℂ (z - r i) / ((‖z - r i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.inv_def, Complex.sq_norm, div_eq_mul_inv, Complex.ofReal_inv]
      rw [hinv, mul_div_assoc']
      let invd : ℝ := (‖z - r i‖ ^ 2)⁻¹
      have h1 : z * starRingEnd ℂ (z - r i) / ((‖z - r i‖ ^ 2 : ℝ) : ℂ) =
          (invd : ℂ) * (z * starRingEnd ℂ (z - r i)) := by
        dsimp [invd]
        rw [div_eq_inv_mul, Complex.ofReal_inv]
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        div_eq_inv_mul]
      congr 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hdiff : ‖z - r i‖ ^ 2 =
        ‖z‖ ^ 2 - 2 * (z.re * (r i).re + z.im * (r i).im) + ‖r i‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hnorm_inv : ‖(z - r i)⁻¹‖ ^ 2 = 1 / ‖z - r i‖ ^ 2 := by
      rw [norm_inv, inv_pow, one_div]
    rw [hnorm_inv, hre_inv]
    have hident : (β ^ 2 - ‖z‖ ^ 2) * (1 / ‖z - r i‖ ^ 2) +
        2 * ((‖z‖ ^ 2 - (z.re * (r i).re + z.im * (r i).im)) / ‖z - r i‖ ^ 2) =
        1 - (‖r i‖ ^ 2 - β ^ 2) / ‖z - r i‖ ^ 2 := by
      field_simp [hnorm_pos.ne']
      linarith [hdiff]
    rw [hident]
    have hpos_gap : 0 < (‖r i‖ ^ 2 - β ^ 2) / ‖z - r i‖ ^ 2 :=
      div_pos (by nlinarith) hnorm_pos
    linarith
  have hu_bound : (β ^ 2 - ‖z‖ ^ 2) * ‖u‖ ^ 2 + 2 * (z * u).re < 1 := by
    by_cases hempty : roots.Nonempty
    · have hnorm_u : ‖u‖ ^ 2 ≤ (∑ i ∈ roots, ‖(z - r i)⁻¹‖ ^ 2) / (k : ℝ) := by
        dsimp [u]
        rw [norm_div, Complex.norm_natCast, div_pow]
        have htri : ‖∑ i ∈ roots, (z - r i)⁻¹‖ ≤ ∑ i ∈ roots, ‖(z - r i)⁻¹‖ := norm_sum_le _ _
        have hcs := sq_sum_le_card_mul_sum_sq (s := roots) (f := fun i => ‖(z - r i)⁻¹‖)
        have hsq : ‖∑ i ∈ roots, (z - r i)⁻¹‖ ^ 2 ≤
            (roots.card : ℝ) * ∑ i ∈ roots, ‖(z - r i)⁻¹‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
        have hck : (roots.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
        have hsum_nn : 0 ≤ ∑ i ∈ roots, ‖(z - r i)⁻¹‖ ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have hsq' : ‖∑ i ∈ roots, (z - r i)⁻¹‖ ^ 2 ≤
            (k : ℝ) * ∑ i ∈ roots, ‖(z - r i)⁻¹‖ ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hkpos) hkpos]
        nlinarith
      have hre_u : (z * u).re = (∑ i ∈ roots, (z * (z - r i)⁻¹).re) / (k : ℝ) := by
        dsimp [u]
        rw [mul_div_assoc', Finset.mul_sum]
        let invk : ℝ := (k : ℝ)⁻¹
        have h1 : (∑ i ∈ roots, z * (z - r i)⁻¹) / (k : ℂ) =
            (invk : ℂ) * (∑ i ∈ roots, z * (z - r i)⁻¹) := by
          dsimp [invk]
          rw [div_eq_inv_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.re_sum, div_eq_inv_mul]
      have hsum_lt : ∑ i ∈ roots, ((β ^ 2 - ‖z‖ ^ 2) * ‖(z - r i)⁻¹‖ ^ 2 +
          2 * (z * (z - r i)⁻¹).re) < (roots.card : ℝ) := by
        calc
          ∑ i ∈ roots, ((β ^ 2 - ‖z‖ ^ 2) * ‖(z - r i)⁻¹‖ ^ 2 +
              2 * (z * (z - r i)⁻¹).re)
            < ∑ _i ∈ roots, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hempty hterm
          _ = (roots.card : ℝ) := by simp
      have hsum_lhs : (β ^ 2 - ‖z‖ ^ 2) * ((∑ i ∈ roots, ‖(z - r i)⁻¹‖ ^ 2) / (k : ℝ)) +
          2 * ((∑ i ∈ roots, (z * (z - r i)⁻¹).re) / (k : ℝ)) =
          (∑ i ∈ roots, ((β ^ 2 - ‖z‖ ^ 2) * ‖(z - r i)⁻¹‖ ^ 2 +
            2 * (z * (z - r i)⁻¹).re)) / (k : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      have hck : (roots.card : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hkpos]
        exact_mod_cast hcard
      have hdiv_lt : (∑ i ∈ roots, ((β ^ 2 - ‖z‖ ^ 2) * ‖(z - r i)⁻¹‖ ^ 2 +
          2 * (z * (z - r i)⁻¹).re)) / (k : ℝ) < (roots.card : ℝ) / (k : ℝ) :=
        div_lt_div_of_pos_right hsum_lt hkpos
      rw [hre_u]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hu0 : u = 0 := by simp [u, hempty]
      rw [hu0]
      simp
  refine ⟨hu_bound, ?_⟩
  intro hzero
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero, add_zero] at hzero
    exact one_ne_zero hzero
  have ha_eq : a * u = z * u - 1 := by linear_combination hzero
  have hnorm_au : ‖a‖ ^ 2 * ‖u‖ ^ 2 = ‖z * u - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, ha_eq]
  have hzu : ‖z * u - 1‖ ^ 2 = ‖z‖ ^ 2 * ‖u‖ ^ 2 - 2 * (z * u).re + 1 := by
    have h1 : ‖z * u - 1‖ ^ 2 = ‖z * u‖ ^ 2 - 2 * (z * u).re + 1 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [h1, norm_mul, mul_pow]
  have hpos_u2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have ha2_gt : β ^ 2 * ‖u‖ ^ 2 < ‖a‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [hnorm_au, hzu]
    linarith
  have ha2 : β ^ 2 < ‖a‖ ^ 2 := lt_of_mul_lt_mul_right ha2_gt hpos_u2.le
  nlinarith [norm_nonneg a]

#print axioms log_le_sub_sq_of_le
#print axioms chord_pointwise_bound
#print axioms uniform_chord_envelope_full
#print axioms linear_log_envelope
#print axioms ibp_one_step
#print axioms rational_log_deriv_bounds
#print axioms diagonal_poly_unit_disk_lower_bound
#print axioms disk_polarization_step

/-! ## Section 3.3 (`lem:gaussian`): Analytic compact Gaussian certificate foundation -/

/-- Real half-line Gaussian Laplace transform `H(x) = ∫₀^∞ exp(-t²/2 - x t) dt`. -/
noncomputable def H_real (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - x * t)

/-- Complex half-line Gaussian Laplace transform `H(w) = ∫₀^∞ exp(-t²/2 - w t) dt`. -/
noncomputable def H_complex (w : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))

theorem integrable_exp_neg_half_sq_sub (x : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) := by
  have hbase : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hshift : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t + x) ^ 2)) :=
    hbase.comp_add_right x
  have hmul := hshift.const_mul (Real.exp (x ^ 2 / 2))
  convert hmul using 1
  ext t
  rw [← Real.exp_add]
  congr 1
  ring

theorem H_real_integrable (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) (Set.Ioi 0) :=
  (integrable_exp_neg_half_sq_sub x).integrableOn

theorem H_real_mul_t_integrable (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2 - x * t)) (Set.Ioi 0) := by
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2 - (x - 1) * t))
      (Set.Ioi 0) := H_real_integrable (x - 1)
  refine hdom.mono' ?_ ?_
  · exact (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_pow 2).neg.div_const 2 |>.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le)]
    have htle : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc
      t * Real.exp (-t ^ 2 / 2 - x * t)
        ≤ Real.exp t * Real.exp (-t ^ 2 / 2 - x * t) :=
          mul_le_mul_of_nonneg_right htle (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / 2 - (x - 1) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring

theorem H_real_mul_t_sq_integrable (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t)) (Set.Ioi 0) := by
  have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2 - (x - 2) * t))
      (Set.Ioi 0) := H_real_integrable (x - 2)
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow 2).mul (Real.continuous_exp.comp
      ((continuous_pow 2).neg.div_const 2 |>.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    have htle : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have ht2 : t ^ 2 ≤ Real.exp (2 * t) := by
      have hsq : t ^ 2 ≤ (Real.exp t) ^ 2 := by nlinarith
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
    calc
      t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t)
        ≤ Real.exp (2 * t) * Real.exp (-t ^ 2 / 2 - x * t) :=
          mul_le_mul_of_nonneg_right ht2 (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / 2 - (x - 2) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring

theorem tendsto_exp_neg_half_sq_sub_zero (x : ℝ) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ Filter.tendsto_neg_atTop_atBot
  filter_upwards [Filter.eventually_ge_atTop (2 * |x| + 2)] with t ht
  have hx : -x * t ≤ |x| * t := by
    have ht0 : 0 ≤ t := by linarith [abs_nonneg x]
    nlinarith [neg_le_abs x]
  nlinarith [abs_nonneg x]

/-- Lemma `lem:gaussian` (first moment identity):
    `∫₀^∞ t exp(-t²/2 - x t) dt = 1 - x H_real(x)`. -/
theorem H_real_first_moment (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - x * t) = 1 - x * H_real x := by
  let F : ℝ → ℝ := fun t => -Real.exp (-t ^ 2 / 2 - x * t)
  let f : ℝ → ℝ := fun t => (t + x) * Real.exp (-t ^ 2 / 2 - x * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => -s ^ 2 / 2 - x * s) (-t - x) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
        have hsq := ((hasDerivAt_pow 2 t).neg).div_const 2
        convert hsq using 1
        norm_num
        ring
      have h2 : HasDerivAt (fun s : ℝ => x * s) x t := by
        simpa using (hasDerivAt_id t).const_mul x
      exact h1.sub h2
    have hexp := (harg.exp).neg
    convert hexp using 1
    dsimp [f]
    ring
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have heq : f = fun t => t * Real.exp (-t ^ 2 / 2 - x * t) +
        x * Real.exp (-t ^ 2 / 2 - x * t) := by ext t; dsimp [f]; ring
    rw [heq]
    exact (H_real_mul_t_integrable x).add ((H_real_integrable x).const_mul x)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    simpa [F] using (tendsto_exp_neg_half_sq_sub_zero x).neg
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htop
  have hF0 : F 0 = -1 := by simp [F]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - x * t)) + x * H_real x := by
    have heq : f = fun t => t * Real.exp (-t ^ 2 / 2 - x * t) +
        x * Real.exp (-t ^ 2 / 2 - x * t) := by ext t; dsimp [f]; ring
    rw [heq, MeasureTheory.integral_add (H_real_mul_t_integrable x)
      ((H_real_integrable x).const_mul x), MeasureTheory.integral_const_mul]
    rfl
  linarith

/-- Lemma `lem:gaussian` (second moment identity):
    `∫₀^∞ t² exp(-t²/2 - x t) dt = (1 + x²) H_real(x) - x`. -/
theorem H_real_second_moment (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) =
      (1 + x ^ 2) * H_real x - x := by
  let F : ℝ → ℝ := fun t => -t * Real.exp (-t ^ 2 / 2 - x * t)
  let f : ℝ → ℝ := fun t => (t ^ 2 + x * t - 1) * Real.exp (-t ^ 2 / 2 - x * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => -s ^ 2 / 2 - x * s) (-t - x) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
        have hsq := ((hasDerivAt_pow 2 t).neg).div_const 2
        convert hsq using 1
        norm_num
        ring
      have h2 : HasDerivAt (fun s : ℝ => x * s) x t := by
        simpa using (hasDerivAt_id t).const_mul x
      exact h1.sub h2
    have hmul := ((hasDerivAt_id t).neg).mul harg.exp
    refine hmul.congr_deriv ?_
    dsimp [f]
    ring
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have heq : f = fun t => (t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) +
        x * (t * Real.exp (-t ^ 2 / 2 - x * t))) - Real.exp (-t ^ 2 / 2 - x * t) := by
      ext t; dsimp [f]; ring
    rw [heq]
    exact ((H_real_mul_t_sq_integrable x).add
      ((H_real_mul_t_integrable x).const_mul x)).sub (H_real_integrable x)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hdom := tendsto_exp_neg_half_sq_sub_zero (x - 1)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
    have htle : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc
      t * Real.exp (-t ^ 2 / 2 - x * t)
        ≤ Real.exp t * Real.exp (-t ^ 2 / 2 - x * t) :=
          mul_le_mul_of_nonneg_right htle (Real.exp_pos _).le
      _ = Real.exp (-t ^ 2 / 2 - (x - 1) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t)) +
        x * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - x * t)) - H_real x := by
    have heq : f = fun t => (t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) +
        x * (t * Real.exp (-t ^ 2 / 2 - x * t))) - Real.exp (-t ^ 2 / 2 - x * t) := by
      ext t; dsimp [f]; ring
    rw [heq]
    have hint_sum : MeasureTheory.IntegrableOn
        (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) +
          x * (t * Real.exp (-t ^ 2 / 2 - x * t))) (Set.Ioi 0) :=
      (H_real_mul_t_sq_integrable x).add ((H_real_mul_t_integrable x).const_mul x)
    rw [MeasureTheory.integral_sub hint_sum (H_real_integrable x),
      MeasureTheory.integral_add (H_real_mul_t_sq_integrable x)
        ((H_real_mul_t_integrable x).const_mul x),
      MeasureTheory.integral_const_mul]
    rfl
  have hm1 := H_real_first_moment x
  rw [hftc, hm1] at hsplit
  linarith

theorem H_real_pos (x : ℝ) : 0 < H_real x := by
  unfold H_real
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < Real.exp (-t ^ 2 / 2 - x * t) :=
    fun t _ => Real.exp_pos _
  have hsub : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t))
      (Set.Ioo (0 : ℝ) 1) := (H_real_integrable x).mono_set Set.Ioo_subset_Ioi_self
  have h1 : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-t ^ 2 / 2 - x * t) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) = Set.univ := by
        ext t
        simp [(Real.exp_pos _).ne']
      rw [hsupp, Set.univ_inter, Real.volume_Ioo]
      norm_num
    · exact Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)
    · exact hsub
  have h2 : ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (-t ^ 2 / 2 - x * t) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - x * t) :=
    MeasureTheory.setIntegral_mono_set (H_real_integrable x)
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self)
  linarith

/-- Lemma `lem:gaussian` (real Mills lower bound via Cauchy–Schwarz):
    `H_real(x)² + x H_real(x) - 1 ≥ 0` and `2 / (x + √(x² + 4)) ≤ H_real(x)` for all `x : ℝ`. -/
theorem H_real_mills_lower (x : ℝ) :
    0 ≤ H_real x ^ 2 + x * H_real x - 1 ∧
      2 / (x + Real.sqrt (x ^ 2 + 4)) ≤ H_real x := by
  have hHpos : 0 < H_real x := H_real_pos x
  let c : ℝ := (1 - x * H_real x) / H_real x
  have hquad_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), (t - c) ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun t _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (t - c) ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) =
      (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t)) -
        2 * c * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - x * t)) +
        c ^ 2 * H_real x := by
    have heq : (fun t : ℝ => (t - c) ^ 2 * Real.exp (-t ^ 2 / 2 - x * t)) =
        fun t => (t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) -
          (2 * c) * (t * Real.exp (-t ^ 2 / 2 - x * t))) +
          c ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) := by ext t; ring
    have hint_diff : MeasureTheory.IntegrableOn
        (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2 - x * t) -
          2 * c * (t * Real.exp (-t ^ 2 / 2 - x * t))) (Set.Ioi 0) :=
      (H_real_mul_t_sq_integrable x).sub ((H_real_mul_t_integrable x).const_mul (2 * c))
    rw [heq,
      MeasureTheory.integral_add hint_diff ((H_real_integrable x).const_mul (c ^ 2)),
      MeasureTheory.integral_sub (H_real_mul_t_sq_integrable x)
        ((H_real_mul_t_integrable x).const_mul (2 * c)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  rw [hsplit, H_real_second_moment x, H_real_first_moment x] at hquad_nn
  have hcs : 0 ≤ H_real x ^ 2 + x * H_real x - 1 := by
    have hmul : 0 ≤ H_real x * ((1 + x ^ 2) * H_real x - x - 2 * c * (1 - x * H_real x) +
        c ^ 2 * H_real x) := mul_nonneg hHpos.le hquad_nn
    have hident : H_real x * ((1 + x ^ 2) * H_real x - x - 2 * c * (1 - x * H_real x) +
        c ^ 2 * H_real x) = H_real x ^ 2 + x * H_real x - 1 := by
      dsimp [c]
      field_simp [hHpos.ne']
      ring
    linarith
  refine ⟨hcs, ?_⟩
  have hsqrt_sq : Real.sqrt (x ^ 2 + 4) ^ 2 = x ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hdenom_pos : 0 < x + Real.sqrt (x ^ 2 + 4) := by
    have hx_lt : |x| < Real.sqrt (x ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith [neg_abs_le x]
  have h2H : Real.sqrt (x ^ 2 + 4) ≤ 2 * H_real x + x := by
    have hpos_rhs : 0 < 2 * H_real x + x := by
      nlinarith [hcs, hHpos]
    nlinarith [hsqrt_sq]
  rw [div_le_iff₀ hdenom_pos]
  nlinarith [hsqrt_sq]

/-- Lemma `lem:gaussian` (Gaussian reflection identity on the real line):
    `H_real(x) + H_real(-x) = √(2π) * exp(x²/2)`. -/
theorem H_real_reflection (x : ℝ) :
    H_real x + H_real (-x) = Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
  have hint := integrable_exp_neg_half_sq_sub x
  have hneg : H_real (-x) = ∫ t in Set.Iio (0 : ℝ), Real.exp (-t ^ 2 / 2 - x * t) := by
    unfold H_real
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1
    ext t
    simp [Set.indicator]
  have hsum : H_real x + H_real (-x) = ∫ t : ℝ, Real.exp (-t ^ 2 / 2 - x * t) := by
    rw [hneg, add_comm]
    unfold H_real
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint.integrableOn hint.integrableOn]
    rw [Set.Iio_union_Ici, MeasureTheory.setIntegral_univ]
  rw [hsum]
  have hfact : (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) =
      fun t => Real.exp (x ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (t + x) ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfact, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) x,
    integral_gaussian]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv, mul_comm]

/-- Lemma `lem:gaussian` (complex IBP lower bound):
    for `w : ℂ` with `0 ≤ w.re`, `w.re * H_real(w.re) ≤ ‖w * H_complex w‖`. -/
theorem H_complex_ibp_lower {w : ℂ} (hw : 0 ≤ w.re) :
    w.re * H_real w.re ≤ ‖w * H_complex w‖ := by
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))‖ =
      Real.exp (-t ^ 2 / 2 - w.re * t) := by
    intro t
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
  have hH_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_integrable w.re).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by rw [hnorm_exp])
  have ht_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_mul_t_integrable w.re).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hnorm_exp]
  let F : ℝ → ℂ := fun t => -Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))
  let f : ℝ → ℂ := fun t => ((t : ℂ) + w) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t _
    have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
      exact Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt (fun s : ℝ => -(s : ℂ) ^ 2 / 2 - w * (s : ℂ)) (-(t : ℂ) - w) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(s : ℂ) ^ 2 / 2) (-(t : ℂ)) t := by
        have hsq := ((hof.pow 2).neg).div_const (2 : ℂ)
        convert hsq using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ => w * (s : ℂ)) w t := by
        simpa using hof.const_mul w
      exact h1.fun_sub h2
    have hexp := (harg.cexp).neg
    convert hexp using 1
    dsimp [f]
    ring
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have heq : f = fun t : ℝ => (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) +
        w * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) := by ext t; dsimp [f]; ring
    rw [heq]
    exact ht_int.add (hH_int.const_mul w)
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm ?_ (tendsto_exp_neg_half_sq_sub_zero w.re)
    intro t
    dsimp [F]
    rw [norm_neg, hnorm_exp]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htop
  have hF0 : F 0 = -1 := by simp [F]
  rw [hF0, sub_neg_eq_add, zero_add] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) +
        w * H_complex w := by
    have heq : f = fun t : ℝ => (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) +
        w * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) := by ext t; dsimp [f]; ring
    rw [heq, MeasureTheory.integral_add ht_int (hH_int.const_mul w),
      MeasureTheory.integral_const_mul]
    rfl
  have hwH : w * H_complex w =
      1 - ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) := by
    linear_combination hsplit.symm.trans hftc
  have hI_le : ‖∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))‖ ≤ 1 - w.re * H_real w.re := by
    calc
      ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - w.re * t) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
          intro t ht
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hnorm_exp]
      _ = 1 - w.re * H_real w.re := H_real_first_moment w.re
  have htri : ‖(1 : ℂ)‖ ≤ ‖w * H_complex w‖ +
      ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))‖ := by
    rw [hwH]
    simpa using norm_le_norm_sub_add (1 : ℂ)
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)))
  rw [norm_one] at htri
  have _ := hw
  linarith

/-- Lemma `lem:gaussian` (Gaussian tail bound on `[T, ∞)`):
    for `Re(z) ≥ 0`, `Re(γ) ≥ c > 0`, and `T > 0`,
    `‖∫_T^∞ exp(-z u - γ u² / 2) du‖ ≤ exp(-c T² / 2) / (c T)`. -/
theorem H_complex_tail_bound {z γ : ℂ} {c T : ℝ}
    (hz : 0 ≤ z.re) (hc : 0 < c) (hγ : c ≤ γ.re) (hT : 0 < T) :
    ‖∫ u in Set.Ioi T, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ ≤
      Real.exp (-c * T ^ 2 / 2) / (c * T) := by
  have hnorm : ∀ u : ℝ, ‖Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ =
      Real.exp (-z.re * u - γ.re * u ^ 2 / 2) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hdom_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => (u / T) * Real.exp (-c * u ^ 2 / 2)) (Set.Ioi T) := by
    have hshift : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(c / 4) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by linarith)
    have hdom2 : MeasureTheory.IntegrableOn
        (fun u : ℝ => ((1 + 4 / c) / T) * Real.exp (-(c / 4) * u ^ 2)) (Set.Ioi T) :=
      (hshift.const_mul ((1 + 4 / c) / T)).integrableOn
    refine hdom2.mono' ?_ ?_
    · exact ((continuous_id.div_const T).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).div_const 2))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans hT hu
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hu0.le hT.le) (Real.exp_pos _).le)]
      have h1_le : 1 ≤ Real.exp ((c / 4) * u ^ 2) := Real.one_le_exp (by positivity)
      have hexp_le : (c / 4) * u ^ 2 ≤ Real.exp ((c / 4) * u ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 4) * u ^ 2)]
      have hu2_le : u ^ 2 ≤ (4 / c) * Real.exp ((c / 4) * u ^ 2) := by
        calc
          u ^ 2 = (4 / c) * ((c / 4) * u ^ 2) := by field_simp [hc.ne']
          _ ≤ (4 / c) * Real.exp ((c / 4) * u ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hu_le : u ≤ (1 + 4 / c) * Real.exp ((c / 4) * u ^ 2) := by
        nlinarith [sq_nonneg (u - 1)]
      calc
        (u / T) * Real.exp (-c * u ^ 2 / 2)
          ≤ (((1 + 4 / c) * Real.exp ((c / 4) * u ^ 2)) / T) * Real.exp (-c * u ^ 2 / 2) := by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu_le hT.le)
              (Real.exp_pos _).le
        _ = ((1 + 4 / c) / T) * Real.exp (-(c / 4) * u ^ 2) := by
            rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]
            congr 1
            congr 1
            ring
  have hnorm_le : ∀ u ∈ Set.Ioi T,
      ‖Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ ≤
        (u / T) * Real.exp (-c * u ^ 2 / 2) := by
    intro u hu
    have huT : T < u := hu
    rw [hnorm u]
    have h1 : Real.exp (-z.re * u - γ.re * u ^ 2 / 2) ≤ Real.exp (-c * u ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      have hu0 : 0 ≤ u := (lt_trans hT huT).le
      nlinarith [sq_nonneg u]
    have h2 : 1 ≤ u / T := (one_le_div hT).mpr huT.le
    nlinarith [Real.exp_pos (-c * u ^ 2 / 2)]
  have hftc_eq : ∫ u in Set.Ioi T, (u / T) * Real.exp (-c * u ^ 2 / 2) =
      Real.exp (-c * T ^ 2 / 2) / (c * T) := by
    let F : ℝ → ℝ := fun u => -Real.exp (-c * u ^ 2 / 2) / (c * T)
    have hderiv : ∀ u ∈ Set.Ici T, HasDerivAt F ((u / T) * Real.exp (-c * u ^ 2 / 2)) u := by
      intro u _
      have harg : HasDerivAt (fun s : ℝ => -c * s ^ 2 / 2) (-c * u) u := by
        have h1 := (((hasDerivAt_pow 2 u).const_mul (-c)).div_const 2)
        convert h1 using 1
        norm_num
        ring
      have h2 := ((harg.exp).neg).div_const (c * T)
      convert h2 using 1
      field_simp [hc.ne', hT.ne']
    have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u ^ 2 / 2)) Filter.atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine Filter.tendsto_atBot_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0) Filter.tendsto_id)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have hcu : c * u ≤ c * u ^ 2 := mul_le_mul_of_nonneg_left hu2 hc.le
        change -c * u ^ 2 / 2 ≤ -(c / 2) * u
        linarith
      simpa [F] using (hexp0.neg).div_const (c * T)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom_int htop
    rw [hftc]
    dsimp [F]
    ring
  have hint_norm : MeasureTheory.IntegrableOn
      (fun u : ℝ => ‖Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖) (Set.Ioi T) := by
    refine hdom_int.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).sub
          ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))).norm.aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hnorm_le u hu
  calc
    ‖∫ u in Set.Ioi T, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖
      ≤ ∫ u in Set.Ioi T, ‖Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi T, (u / T) * Real.exp (-c * u ^ 2 / 2) :=
        MeasureTheory.setIntegral_mono_on hint_norm hdom_int measurableSet_Ioi hnorm_le
    _ = Real.exp (-c * T ^ 2 / 2) / (c * T) := hftc_eq

/-- Lemma `lem:gaussian` (near-origin perturbation):
    for `0 ≤ w.re`, `‖H_complex w - H_complex 0‖ ≤ ‖w‖`. -/
theorem H_complex_near_zero_bound {w : ℂ} (hw : 0 ≤ w.re) :
    ‖H_complex w - H_complex 0‖ ≤ ‖w‖ := by
  have hpt_exp : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (-w * (t : ℂ)) - 1‖ ≤ ‖w‖ * t := by
    intro t ht
    let G : ℝ → ℂ := fun s => Complex.exp (-w * (s : ℂ))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (-w * Complex.exp (-w * (s : ℂ))) s := by
      intro s _
      have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
        change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
        exact Complex.ofRealCLM.hasDerivAt
      have harg : HasDerivAt (fun u : ℝ => -w * (u : ℂ)) (-w) s := by
        simpa using hof.const_mul (-w)
      have hexp := harg.cexp
      convert hexp using 1
      ring
    have hcont : ContinuousOn (fun s : ℝ => -w * Complex.exp (-w * (s : ℂ))) (Set.uIcc 0 t) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hG0 : G 0 = 1 := by simp [G]
    rw [hG0] at hftc
    rw [← hftc]
    have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖-w * Complex.exp (-w * (s : ℂ))‖ ≤ ‖w‖ := by
      intro s hs
      rw [norm_mul, norm_neg, Complex.norm_exp]
      have hre : (-w * (s : ℂ)).re = -w.re * s := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre]
      have hle1 : Real.exp (-w.re * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      nlinarith [norm_nonneg w]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := ‖w‖) (fun s hs => hbd s (by rwa [Set.uIoc_of_le ht] at hs))
    simpa [abs_of_nonneg ht, mul_comm] using hnorm_int
  have hnorm_exp : ∀ (w' : ℂ) (t : ℝ), ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w' * (t : ℂ))‖ =
      Real.exp (-t ^ 2 / 2 - w'.re * t) := by
    intro w' t
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
  have hHw_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_integrable w.re).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by rw [hnorm_exp])
  have hH0_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_integrable 0).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by rw [hnorm_exp]; simp)
  unfold H_complex
  rw [← MeasureTheory.integral_sub hHw_int hH0_int]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
        Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))‖ ≤
        ‖w‖ * (t * Real.exp (-t ^ 2 / 2 - 0 * t)) := by
    intro t ht
    have hfact : Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
        Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ)) =
        Complex.exp (-(t : ℂ) ^ 2 / 2) * (Complex.exp (-w * (t : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      simp [sub_eq_add_neg]
    rw [hfact, norm_mul]
    have h0 : ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-t ^ 2 / 2 - 0 * t) := by
      simpa using hnorm_exp 0 t
    rw [h0]
    have hle := hpt_exp t ht.le
    nlinarith [Real.exp_pos (-t ^ 2 / 2 - 0 * t)]
  have hint_norm : MeasureTheory.IntegrableOn
      (fun t : ℝ => ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
        Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))‖) (Set.Ioi 0) :=
    (hHw_int.sub hH0_int).norm
  calc
    ‖∫ t in Set.Ioi (0 : ℝ), (Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
        Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ)))‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
          Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖w‖ * (t * Real.exp (-t ^ 2 / 2 - 0 * t)) :=
        MeasureTheory.setIntegral_mono_on hint_norm
          ((H_real_mul_t_integrable 0).const_mul ‖w‖) measurableSet_Ioi hpt
    _ = ‖w‖ * (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - 0 * t)) :=
        MeasureTheory.integral_const_mul _ _
    _ = ‖w‖ := by rw [H_real_first_moment 0]; ring

#print axioms H_real_first_moment
#print axioms H_real_second_moment
#print axioms H_real_mills_lower
#print axioms H_real_reflection
#print axioms H_complex_ibp_lower
#print axioms H_complex_tail_bound
#print axioms H_complex_near_zero_bound

/-! ## Unconditional Two-Step Integration by Parts, Explicit Gaussian/Exponential Moments,
and Right Half-Plane Analytic Gaussian Certificate (`lem:gaussian`, `thm:t54`, Section 5.1) -/

/-- Exact two-step integration by parts identity on `[a, b]` when `F' = -W * F`:
    `Z * ∫_a^b F = F(a) - F(b) + ((Z - W(a)) F(a) - (Z - W(b)) F(b) + ∫_a^b (-W' + (Z - W)²) F) / Z`. -/
theorem ibp_two_step {F W W' : ℝ → ℂ} {a b : ℝ} {Z : ℂ} (hZ : Z ≠ 0)
    (hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (-W t * F t) t)
    (hW : ∀ t ∈ Set.uIcc a b, HasDerivAt W (W' t) t)
    (hF_int : IntervalIntegrable F MeasureTheory.volume a b)
    (hWF_int : IntervalIntegrable (fun t => W t * F t) MeasureTheory.volume a b)
    (hR_int : IntervalIntegrable (fun t => (-W' t + (Z - W t) ^ 2) * F t)
      MeasureTheory.volume a b) :
    Z * (∫ t in a..b, F t) - F a =
      -F b + ((Z - W a) * F a - (Z - W b) * F b +
        ∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t) / Z := by
  have h1 : Z * (∫ t in a..b, F t) - F a = -F b + ∫ t in a..b, (Z - W t) * F t := by
    have hnegWF_int : IntervalIntegrable (fun t => -W t * F t) MeasureTheory.volume a b := by
      have heq : (fun t => -W t * F t) = fun t => (-1 : ℂ) * (W t * F t) := by ext t; ring
      rw [heq]
      exact hWF_int.const_mul (-1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hnegWF_int
    have hmul : ∫ t in a..b, (Z - W t) * F t =
        Z * (∫ t in a..b, F t) + ∫ t in a..b, (-W t * F t) := by
      have heq : (fun t => (Z - W t) * F t) = fun t => Z * F t + (-W t * F t) := by
        ext t; ring
      rw [heq, intervalIntegral.integral_add (hF_int.const_mul Z) hnegWF_int,
        intervalIntegral.integral_const_mul]
    rw [hftc] at hmul
    linear_combination -hmul
  have hZW_int : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume a b := by
    have heq : (fun t => (Z - W t) * F t) = fun t => Z * F t - W t * F t := by
      ext t; ring
    rw [heq]
    exact (hF_int.const_mul Z).sub hWF_int
  have hderiv2 : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => (Z - W s) * F s)
        ((-W' t + (Z - W t) ^ 2) * F t - Z * ((Z - W t) * F t)) t := by
    intro t ht
    have hsub : HasDerivAt (fun s => Z - W s) (-W' t) t :=
      (hW t ht).const_sub Z
    have hmul := hsub.mul (hF t ht)
    refine hmul.congr_deriv ?_
    ring
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2
    (hR_int.sub (hZW_int.const_mul Z))
  rw [intervalIntegral.integral_sub hR_int (hZW_int.const_mul Z),
    intervalIntegral.integral_const_mul] at hftc2
  have hstep2 : ∫ t in a..b, (Z - W t) * F t =
      ((Z - W a) * F a - (Z - W b) * F b +
        ∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t) / Z := by
    rw [eq_div_iff hZ]
    linear_combination -hftc2
  rw [h1, hstep2]

/-- Norm bound from `ibp_two_step` when `F(a) = 1` and `W(a) = Z` (`thm:t54` Case 2). -/
theorem ibp_two_step_norm_bound {F W W' : ℝ → ℂ} {a b : ℝ} {Z : ℂ}
    (hab : a ≤ b) (hZ : Z ≠ 0) (hFa : F a = 1) (hWa : W a = Z)
    (hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (-W t * F t) t)
    (hW : ∀ t ∈ Set.uIcc a b, HasDerivAt W (W' t) t)
    (hF_int : IntervalIntegrable F MeasureTheory.volume a b)
    (hWF_int : IntervalIntegrable (fun t => W t * F t) MeasureTheory.volume a b)
    (hR_int : IntervalIntegrable (fun t => (-W' t + (Z - W t) ^ 2) * F t)
      MeasureTheory.volume a b)
    (hR_norm_int : IntervalIntegrable (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      MeasureTheory.volume a b) :
    ‖Z * (∫ t in a..b, F t) - 1‖ ≤
      ‖F b‖ + (‖Z - W b‖ * ‖F b‖ +
        ∫ t in a..b, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖) / ‖Z‖ := by
  have hid := ibp_two_step hZ hF hW hF_int hWF_int hR_int
  rw [hFa, hWa, sub_self, zero_mul, zero_sub] at hid
  rw [hid]
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hint_le : ‖∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t‖ ≤
      ∫ t in a..b, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ := by
    calc
      ‖∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t‖
        ≤ ∫ t in a..b, ‖(-W' t + (Z - W t) ^ 2) * F t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ := by
          refine intervalIntegral.integral_mono_on hab hR_int.norm hR_norm_int ?_
          intro t _
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc
            ‖-W' t + (Z - W t) ^ 2‖ ≤ ‖-W' t‖ + ‖(Z - W t) ^ 2‖ := norm_add_le _ _
            _ = ‖W' t‖ + ‖Z - W t‖ ^ 2 := by rw [norm_neg, norm_pow]
  calc
    ‖-F b + (-((Z - W b) * F b) + ∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t) / Z‖
      ≤ ‖-F b‖ + ‖(-((Z - W b) * F b) + ∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t) / Z‖ :=
        norm_add_le _ _
    _ = ‖F b‖ + ‖-((Z - W b) * F b) + ∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t‖ / ‖Z‖ := by
        rw [norm_neg, norm_div]
    _ ≤ ‖F b‖ + (‖-((Z - W b) * F b)‖ + ‖∫ t in a..b, (-W' t + (Z - W t) ^ 2) * F t‖) / ‖Z‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖F b‖ + (‖Z - W b‖ * ‖F b‖ +
          ∫ t in a..b, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖) / ‖Z‖ := by
        rw [norm_neg, norm_mul]
        gcongr

/-- Explicit exponential integral: for `a > 0`, `∫₀^∞ exp(-a u) du = 1 / a`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) = 1 / a := by
  let F : ℝ → ℝ := fun u => -Real.exp (-a * u) / a
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have h2 := ((h1.exp).neg).div_const a
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-a * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -a < 0) Filter.tendsto_id)
    simpa [F] using (h0.neg).div_const a
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp [F]
  simp
  ring

/-- Explicit linear-exponential moment: for `a > 0`, `∫₀^∞ u exp(-a u) du = 1 / a²`. -/
theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-a * u) = 1 / a ^ 2 := by
  let F : ℝ → ℝ := fun u => -(u / a + 1 / a ^ 2) * Real.exp (-a * u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ => -(s / a + 1 / a ^ 2)) (-1 / a) u := by
      have h1 := (((hasDerivAt_id u).div_const a).add_const (1 / a ^ 2)).neg
      refine h1.congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (Real.exp (-a * u) * (-a)) u := by
      have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) u := by
        simpa using (hasDerivAt_id u).const_mul (-a)
      exact h1.exp
    have hmul := hlin.mul hexp
    refine hmul.congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 / a)
    refine hdom.mono' ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
      have hle : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by
        linarith [Real.add_one_le_exp ((a / 2) * u)]
      have hule : u ≤ (2 / a) * Real.exp ((a / 2) * u) := by
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / a)
        have hlhs : (2 / a) * ((a / 2) * u) = u := by field_simp [ha.ne']
        linarith
      calc
        u * Real.exp (-a * u)
          ≤ ((2 / a) * Real.exp ((a / 2) * u)) * Real.exp (-a * u) :=
            mul_le_mul_of_nonneg_right hule (Real.exp_pos _).le
        _ = (2 / a) * Real.exp (-(a / 2) * u) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hdom0 : Filter.Tendsto (fun u : ℝ => (2 / a ^ 2 + 1 / a ^ 2) * Real.exp (-(a / 2) * u))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(a / 2) * u)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0) Filter.tendsto_id)
      have hmul := h0.const_mul (2 / a ^ 2 + 1 / a ^ 2)
      rw [mul_zero] at hmul
      exact hmul
    refine squeeze_zero_norm' ?_ hdom0
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hle : (a / 2) * u ≤ Real.exp ((a / 2) * u) := by
      linarith [Real.add_one_le_exp ((a / 2) * u)]
    have h1 : u / a ≤ (2 / a ^ 2) * Real.exp ((a / 2) * u) := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / a ^ 2)
      have hlhs : (2 / a ^ 2) * ((a / 2) * u) = u / a := by field_simp [ha.ne']
      linarith
    have h2 : 1 / a ^ 2 ≤ (1 / a ^ 2) * Real.exp ((a / 2) * u) := by
      have hexp1 : 1 ≤ Real.exp ((a / 2) * u) := Real.one_le_exp (by positivity)
      nlinarith [show (0 : ℝ) ≤ 1 / a ^ 2 by positivity]
    calc
      (u / a + 1 / a ^ 2) * Real.exp (-a * u)
        ≤ ((2 / a ^ 2 + 1 / a ^ 2) * Real.exp ((a / 2) * u)) * Real.exp (-a * u) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith
      _ = (2 / a ^ 2 + 1 / a ^ 2) * Real.exp (-(a / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp [F]
  simp

/-- Explicit half-line Gaussian integral: for `a > 0`, `∫₀^∞ exp(-a u²) du = √(π / a) / 2`. -/
theorem integral_Ioi_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2) = Real.sqrt (Real.pi / a) / 2 := by
  have hint : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have hneg : ∫ u in Set.Iio (0 : ℝ), Real.exp (-a * u ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    congr 1
    ext u
    simp [Set.indicator]
  have hsum : (∫ u in Set.Iio (0 : ℝ), Real.exp (-a * u ^ 2)) +
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u ^ 2)) =
      ∫ u : ℝ, Real.exp (-a * u ^ 2) := by
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hint.integrableOn hint.integrableOn]
    rw [Set.Iio_union_Ici, MeasureTheory.setIntegral_univ]
  rw [hneg, integral_gaussian] at hsum
  linarith

/-- Explicit first Gaussian moment: for `a > 0`, `∫₀^∞ u exp(-a u²) du = 1 / (2 a)`. -/
theorem integral_Ioi_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-a * u ^ 2) = 1 / (2 * a) := by
  let F : ℝ → ℝ := fun u => -Real.exp (-a * u ^ 2) / (2 * a)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u * Real.exp (-a * u ^ 2)) u := by
    intro u _
    have harg : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * u) u := by
      have h1 := (hasDerivAt_pow 2 u).const_mul (-a)
      refine h1.congr_deriv ?_
      ring
    have h2 := ((harg.exp).neg).div_const (2 * a)
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => u * Real.exp (-a * u ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).integrableOn.const_mul (1 + 2 / a)
    refine hdom.mono' ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
      have hu_le : u ≤ (1 + 2 / a) * Real.exp ((a / 2) * u ^ 2) := by
        have h1 : 1 + (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
          linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
        have h2 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
        have h3 : 1 + u ^ 2 ≤ (1 + 2 / a) * (1 + (a / 2) * u ^ 2) := by
          have : (1 + 2 / a) * (1 + (a / 2) * u ^ 2) - (1 + u ^ 2) =
              2 / a + (a / 2) * u ^ 2 := by field_simp [ha.ne']; ring
          nlinarith [show (0 : ℝ) < 2 / a by positivity, sq_nonneg u]
        nlinarith [show (0 : ℝ) ≤ 1 + 2 / a by positivity]
      calc
        u * Real.exp (-a * u ^ 2)
          ≤ ((1 + 2 / a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
            mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
        _ = (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-a * u ^ 2)) Filter.atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Filter.tendsto_atBot_mono' Filter.atTop ?_
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -a < 0) Filter.tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hu2 : u ≤ u ^ 2 := by nlinarith
      have hau : a * u ≤ a * u ^ 2 := mul_le_mul_of_nonneg_left hu2 ha.le
      change -a * u ^ 2 ≤ -a * u
      linarith
    simpa [F] using (hexp0.neg).div_const (2 * a)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp [F]
  simp
  ring

/-- Explicit second Gaussian moment (`thm:t54` Case 2):
    for `a > 0`, `∫₀^∞ u² exp(-a u²) du = √(π / a) / (4 a)`. -/
theorem integral_Ioi_sq_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-a * u ^ 2) = Real.sqrt (Real.pi / a) / (4 * a) := by
  let F : ℝ → ℝ := fun u => -u * Real.exp (-a * u ^ 2)
  let f : ℝ → ℝ := fun u => (2 * a * u ^ 2 - 1) * Real.exp (-a * u ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (f u) u := by
    intro u _
    have harg : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * u) u := by
      have h1 := (hasDerivAt_pow 2 u).const_mul (-a)
      refine h1.congr_deriv ?_
      ring
    have hmul := ((hasDerivAt_id u).neg).mul harg.exp
    refine hmul.congr_deriv ?_
    dsimp [f]
    ring
  have hint_sq : MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).integrableOn.const_mul (2 / a)
    refine hdom.mono' ?_ ?_
    · exact ((continuous_id.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
      have hle : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
        linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
      have hu2 : u ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * u ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / a)
        have hlhs : (2 / a) * ((a / 2) * u ^ 2) = u ^ 2 := by field_simp [ha.ne']
        linarith
      calc
        u ^ 2 * Real.exp (-a * u ^ 2)
          ≤ ((2 / a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
            mul_le_mul_of_nonneg_right hu2 (Real.exp_pos _).le
        _ = (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have hint0 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-a * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have heq : f = fun u => (2 * a) * (u ^ 2 * Real.exp (-a * u ^ 2)) - Real.exp (-a * u ^ 2) := by
      ext u; dsimp [f]; ring
    rw [heq]
    exact (hint_sq.const_mul (2 * a)).sub hint0
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hdom0 : Filter.Tendsto (fun u : ℝ => (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2))
        Filter.atTop (nhds 0) := by
      have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(a / 2) * u ^ 2))
          Filter.atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine Filter.tendsto_atBot_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0) Filter.tendsto_id)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have hau : a * u ≤ a * u ^ 2 := mul_le_mul_of_nonneg_left hu2 ha.le
        change -(a / 2) * u ^ 2 ≤ -(a / 2) * u
        linarith
      simpa using hexp0.const_mul (1 + 2 / a)
    refine squeeze_zero_norm' ?_ hdom0
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg hu, abs_of_pos (Real.exp_pos _)]
    have hu_le : u ≤ (1 + 2 / a) * Real.exp ((a / 2) * u ^ 2) := by
      have h1 : 1 + (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
        linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
      have h2 : u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
      have h3 : 1 + u ^ 2 ≤ (1 + 2 / a) * (1 + (a / 2) * u ^ 2) := by
        have : (1 + 2 / a) * (1 + (a / 2) * u ^ 2) - (1 + u ^ 2) =
            2 / a + (a / 2) * u ^ 2 := by field_simp [ha.ne']; ring
        nlinarith [show (0 : ℝ) < 2 / a by positivity, sq_nonneg u]
      nlinarith [show (0 : ℝ) ≤ 1 + 2 / a by positivity]
    calc
      u * Real.exp (-a * u ^ 2)
        ≤ ((1 + 2 / a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
          mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
      _ = (1 + 2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf_int htop
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have heq : f = fun u => (2 * a) * (u ^ 2 * Real.exp (-a * u ^ 2)) - Real.exp (-a * u ^ 2) := by
    ext u; dsimp [f]; ring
  rw [heq, MeasureTheory.integral_sub (hint_sq.const_mul (2 * a)) hint0,
    MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul_sq ha] at hftc
  have hmul : (2 * a) * (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-a * u ^ 2)) =
      Real.sqrt (Real.pi / a) / 2 := by linarith
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  calc
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-a * u ^ 2)
      = (Real.sqrt (Real.pi / a) / 2) / (2 * a) := (eq_div_iff_mul_eq h2a).mpr (by linarith)
    _ = Real.sqrt (Real.pi / a) / (4 * a) := by ring

/-- Explicit third Gaussian moment (`thm:t54` Case 2):
    for `a > 0`, `∫₀^∞ u³ exp(-a u²) du = 1 / (2 a²)`. -/
theorem integral_Ioi_cube_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 3 * Real.exp (-a * u ^ 2) = 1 / (2 * a ^ 2) := by
  let F : ℝ → ℝ := fun u => -(u ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * u ^ 2)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u ^ 3 * Real.exp (-a * u ^ 2)) u := by
    intro u _
    have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2 / (2 * a) + 1 / (2 * a ^ 2))) (-u / a) u := by
      have h1 := (((hasDerivAt_pow 2 u).div_const (2 * a)).add_const (1 / (2 * a ^ 2))).neg
      refine h1.congr_deriv ?_
      field_simp [ha.ne']
      ring
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s ^ 2))
        (Real.exp (-a * u ^ 2) * (-2 * a * u)) u := by
      have harg : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * u) u := by
        have h1 := (hasDerivAt_pow 2 u).const_mul (-a)
        refine h1.congr_deriv ?_
        ring
      exact harg.exp
    have hmul := hpoly.mul hexp
    refine hmul.congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hint : MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ 3 * Real.exp (-a * u ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (1 + 8 / a ^ 2) * Real.exp (-(a / 2) * u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).integrableOn.const_mul (1 + 8 / a ^ 2)
    refine hdom.mono' ?_ ?_
    · exact ((continuous_id.pow 3).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0 3) (Real.exp_pos _).le)]
      have hu3 : u ^ 3 ≤ 1 + u ^ 4 := by
        nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg (u - 1)]
      have hquad : 1 + ((a / 2) * u ^ 2) ^ 2 / 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
        have ht : 0 ≤ (a / 2) * u ^ 2 := by positivity
        have h := Real.sum_le_exp_of_nonneg ht 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hscale : 1 + u ^ 4 ≤ (1 + 8 / a ^ 2) * (1 + ((a / 2) * u ^ 2) ^ 2 / 2) := by
        have hdiff : (1 + 8 / a ^ 2) * (1 + ((a / 2) * u ^ 2) ^ 2 / 2) - (1 + u ^ 4) =
            8 / a ^ 2 + (a ^ 2 / 8) * u ^ 4 := by
          field_simp [ha.ne']; ring
        have hnn : 0 ≤ 8 / a ^ 2 + (a ^ 2 / 8) * u ^ 4 := by positivity
        linarith
      have hu_le : u ^ 3 ≤ (1 + 8 / a ^ 2) * Real.exp ((a / 2) * u ^ 2) := by
        nlinarith [show (0 : ℝ) ≤ 1 + 8 / a ^ 2 by positivity]
      calc
        u ^ 3 * Real.exp (-a * u ^ 2)
          ≤ ((1 + 8 / a ^ 2) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
            mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
        _ = (1 + 8 / a ^ 2) * Real.exp (-(a / 2) * u ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hdom0 : Filter.Tendsto
        (fun u : ℝ => (1 / a ^ 2 + 1 / (2 * a ^ 2)) * Real.exp (-(a / 2) * u ^ 2))
        Filter.atTop (nhds 0) := by
      have hexp0 : Filter.Tendsto (fun u : ℝ => Real.exp (-(a / 2) * u ^ 2))
          Filter.atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine Filter.tendsto_atBot_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -(a / 2) < 0) Filter.tendsto_id)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        have hu2 : u ≤ u ^ 2 := by nlinarith
        have hau : a * u ≤ a * u ^ 2 := mul_le_mul_of_nonneg_left hu2 ha.le
        change -(a / 2) * u ^ 2 ≤ -(a / 2) * u
        linarith
      have hmul := hexp0.const_mul (1 / a ^ 2 + 1 / (2 * a ^ 2))
      rw [mul_zero] at hmul
      exact hmul
    refine squeeze_zero_norm' ?_ hdom0
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u _
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    have hle : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
    have h1 : u ^ 2 / (2 * a) ≤ (1 / a ^ 2) * Real.exp ((a / 2) * u ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / a ^ 2)
      have hlhs : (1 / a ^ 2) * ((a / 2) * u ^ 2) = u ^ 2 / (2 * a) := by
        field_simp [ha.ne']
      linarith
    have h2 : 1 / (2 * a ^ 2) ≤ (1 / (2 * a ^ 2)) * Real.exp ((a / 2) * u ^ 2) := by
      have hexp1 : 1 ≤ Real.exp ((a / 2) * u ^ 2) := Real.one_le_exp (by positivity)
      nlinarith [show (0 : ℝ) ≤ 1 / (2 * a ^ 2) by positivity]
    calc
      (u ^ 2 / (2 * a) + 1 / (2 * a ^ 2)) * Real.exp (-a * u ^ 2)
        ≤ ((1 / a ^ 2 + 1 / (2 * a ^ 2)) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith
      _ = (1 / a ^ 2 + 1 / (2 * a ^ 2)) * Real.exp (-(a / 2) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp [F]
  simp

/-- Conjugation symmetry of the complex Mills integral:
    `H_complex (conj w) = conj (H_complex w)`. -/
theorem H_complex_conj (w : ℂ) :
    H_complex (starRingEnd ℂ w) = starRingEnd ℂ (H_complex w) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_integrable w.re).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      rw [Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)).re = -t ^ 2 / 2 - w.re * t := by
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
      rw [hre]
  unfold H_complex
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  symm
  change (Complex.conjCLE.toContinuousLinearMap)
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) = _
  rw [← hcomm]
  congr 1
  ext t
  change (starRingEnd ℂ) (Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp [map_sub, map_div₀, map_neg, map_pow, map_mul, map_ofNat]

private theorem sin_ge_half_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.sin u := by
  let g : ℝ → ℝ := fun s => Real.sin s - s / 2
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
    · intro s _
      exact ((Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).div_const 2)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt g (Real.cos s - 1 / 2) s := by
        have h1 := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).div_const 2)
        refine h1.congr_deriv ?_
        ring
      rw [hd.deriv]
      have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos s :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨hs.1.le, by linarith [hs.2, Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
          (by linarith [hs.2])
      rw [Real.cos_pi_div_three] at hcos
      linarith
  have h01 := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  dsimp [g] at h01
  simp only [Real.sin_zero, zero_div, sub_self] at h01
  linarith

/-- Lemma `lem:gaussian` (sine-transform half-period pairing lower bound):
    for `x ≥ 0`, `0.1 ≤ y ≤ 13`, and `x * min 1 (1 / y) ≤ 0.501`,
    `(H_complex ⟨x, -y⟩).im > 1.9e-4`. -/
theorem H_complex_sine_lower_bound {x y : ℝ} (hx : 0 ≤ x) (hy1 : (1 / 10 : ℝ) ≤ y)
    (hy2 : y ≤ 13) (hxy : x * min 1 (1 / y) ≤ 501 / 1000) :
    (19 / 100000 : ℝ) < (H_complex ⟨x, -y⟩).im := by
  have hypos : 0 < y := by linarith
  let f : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / 2 - x * t)
  let g : ℝ → ℝ := fun t => Real.sin (y * t) * f t
  have hH_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ))) (Set.Ioi 0) := by
    refine (H_real_integrable x).mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun t => ?_)
      rw [Complex.norm_exp]
      have hre : (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ)).re = -t ^ 2 / 2 - x * t := by
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
      rw [hre]
  have him_eq : (H_complex ⟨x, -y⟩).im = ∫ t in Set.Ioi (0 : ℝ), g t := by
    unfold H_complex
    have hcomm := Complex.imCLM.integral_comp_comm hH_int
    change Complex.imCLM (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ))) = _
    rw [← hcomm]
    congr 1
    ext t
    change (Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ))).im = g t
    rw [Complex.exp_im]
    have hre : (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ)).re = -t ^ 2 / 2 - x * t := by
      simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
    have him : (-(t : ℂ) ^ 2 / 2 - (⟨x, -y⟩ : ℂ) * (t : ℂ)).im = y * t := by
      simp only [pow_two, Complex.sub_im, Complex.div_ofNat_im, Complex.neg_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, him]
    dsimp [g, f]
    ring
  have hg_cont : Continuous g :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).sub
        (continuous_const.mul continuous_id)))
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
    refine (H_real_integrable x).mono' hg_cont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun t => ?_)
    dsimp [g, f]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (y * t)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [Real.exp_pos (-t ^ 2 / 2 - x * t)]
  have hpair : ∀ k : ℕ,
      ∫ t in ((2 * k : ℝ) * Real.pi / y)..((2 * (k + 1) : ℝ) * Real.pi / y), g t =
        ∫ s in (0 : ℝ)..(Real.pi / y),
          Real.sin (y * s) * (f ((2 * k : ℝ) * Real.pi / y + s) -
            f ((2 * k + 1 : ℝ) * Real.pi / y + s)) := by
    intro k
    let a : ℝ := (2 * k : ℝ) * Real.pi / y
    let m : ℝ := (2 * k + 1 : ℝ) * Real.pi / y
    let b : ℝ := (2 * (k + 1) : ℝ) * Real.pi / y
    have hsplit : ∫ t in a..b, g t = (∫ t in a..m, g t) + (∫ t in m..b, g t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable a m) (hg_cont.intervalIntegrable m b)).symm
    have h1 : ∫ t in a..m, g t =
        ∫ s in (0 : ℝ)..(Real.pi / y), Real.sin (y * s) * f (a + s) := by
      have hshift := intervalIntegral.integral_comp_add_left g a (a := (0 : ℝ)) (b := Real.pi / y)
      have ha0 : a + 0 = a := add_zero a
      have ham : a + Real.pi / y = m := by dsimp [a, m]; ring
      rw [ha0, ham] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      dsimp [g]
      have hsin : Real.sin (y * (a + s)) = Real.sin (y * s) := by
        have harg : y * (a + s) = y * s + (k : ℕ) * (2 * Real.pi) := by
          dsimp [a]; field_simp [hypos.ne']; ring
        rw [harg, Real.sin_add_nat_mul_two_pi]
      rw [hsin]
    have h2 : ∫ t in m..b, g t =
        ∫ s in (0 : ℝ)..(Real.pi / y), -(Real.sin (y * s) * f (m + s)) := by
      have hshift := intervalIntegral.integral_comp_add_left g m (a := (0 : ℝ)) (b := Real.pi / y)
      have hm0 : m + 0 = m := add_zero m
      have hmb : m + Real.pi / y = b := by dsimp [m, b]; ring
      rw [hm0, hmb] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      dsimp [g]
      have hsin : Real.sin (y * (m + s)) = -Real.sin (y * s) := by
        have harg : y * (m + s) = (y * s + Real.pi) + (k : ℕ) * (2 * Real.pi) := by
          dsimp [m]; field_simp [hypos.ne']; ring
        rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
      rw [hsin]
      ring
    rw [hsplit, h1, h2]
    have hint1 : IntervalIntegrable (fun s => Real.sin (y * s) * f (a + s))
        MeasureTheory.volume 0 (Real.pi / y) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (((continuous_const.add continuous_id).pow 2).neg.div_const 2 |>.sub
          (continuous_const.mul (continuous_const.add continuous_id))))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s => -(Real.sin (y * s) * f (m + s)))
        MeasureTheory.volume 0 (Real.pi / y) :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (((continuous_const.add continuous_id).pow 2).neg.div_const 2 |>.sub
          (continuous_const.mul (continuous_const.add continuous_id))))).neg).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    ring
  have hpair_nn : ∀ k : ℕ,
      0 ≤ ∫ t in ((2 * k : ℝ) * Real.pi / y)..((2 * (k + 1) : ℝ) * Real.pi / y), g t := by
    intro k
    rw [hpair k]
    refine intervalIntegral.integral_nonneg (div_nonneg Real.pi_pos.le hypos.le) ?_
    intro s hs
    have hsin_nn : 0 ≤ Real.sin (y * s) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hypos.le hs.1) ?_
      have := mul_le_mul_of_nonneg_left hs.2 hypos.le
      have hy_cancel : y * (Real.pi / y) = Real.pi := mul_div_cancel₀ Real.pi hypos.ne'
      linarith
    have hf_ge : f ((2 * k + 1 : ℝ) * Real.pi / y + s) ≤ f ((2 * k : ℝ) * Real.pi / y + s) := by
      dsimp [f]
      refine Real.exp_le_exp.mpr ?_
      have hs0 : 0 ≤ s := hs.1
      have ha_nn : 0 ≤ (2 * k : ℝ) * Real.pi / y + s := by positivity
      have hstep : 0 ≤ Real.pi / y := by positivity
      have hm_eq : (2 * k + 1 : ℝ) * Real.pi / y + s =
          ((2 * k : ℝ) * Real.pi / y + s) + Real.pi / y := by ring
      rw [hm_eq]
      nlinarith
    exact mul_nonneg hsin_nn (sub_nonneg.mpr hf_ge)
  have hN_ge : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..(2 * Real.pi / y), g t ≤
        ∫ t in (0 : ℝ)..((2 * (N + 1 : ℕ) : ℝ) * Real.pi / y), g t := by
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      have hsplit : ∫ t in (0 : ℝ)..((2 * (N + 2 : ℕ) : ℝ) * Real.pi / y), g t =
          (∫ t in (0 : ℝ)..((2 * (N + 1 : ℕ) : ℝ) * Real.pi / y), g t) +
            (∫ t in ((2 * (N + 1 : ℕ) : ℝ) * Real.pi / y)..((2 * (N + 2 : ℕ) : ℝ) * Real.pi / y), g t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
      rw [hsplit]
      have hnn := hpair_nn (N + 1)
      have heq1 : ((2 * ((N + 1 : ℕ) : ℝ)) * Real.pi / y) =
          ((2 * (N + 1 : ℕ) : ℝ) * Real.pi / y) := by push_cast; ring
      have heq2 : ((2 * (((N + 1 : ℕ) : ℝ) + 1)) * Real.pi / y) =
          ((2 * (N + 2 : ℕ) : ℝ) * Real.pi / y) := by push_cast; ring
      rw [heq1, heq2] at hnn
      linarith
  have hlim_ge : ∫ t in (0 : ℝ)..(2 * Real.pi / y), g t ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
    have hb_top : Filter.Tendsto (fun N : ℕ => (2 * (N + 1 : ℕ) : ℝ) * Real.pi / y)
        Filter.atTop Filter.atTop := by
      have hnat : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
      have hc : 0 < 2 * Real.pi / y := by positivity
      have hmul := Filter.Tendsto.const_mul_atTop hc hnat
      refine hmul.congr (fun N => ?_)
      ring
    have htend := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_int hb_top
    exact ge_of_tendsto htend (Filter.Eventually.of_forall hN_ge)
  -- Lower bound the first period integral `∫₀^{2π/y} g = ∫₀^{π/y} sin(ys)(f(s) - f(s+π/y)) ds`
  let T : ℝ := min 1 (1 / y)
  have hTpos : 0 < T := lt_min zero_lt_one (one_div_pos.mpr hypos)
  have hTle1 : T ≤ 1 := min_le_left _ _
  have hTle_inv : T ≤ 1 / y := min_le_right _ _
  have hTle_pi : T ≤ Real.pi / y := by
    have h1 : 1 / y ≤ Real.pi / y :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hypos.le
    linarith
  have hfirst_eq : ∫ t in (0 : ℝ)..(2 * Real.pi / y), g t =
      ∫ s in (0 : ℝ)..(Real.pi / y), Real.sin (y * s) * (f s - f (Real.pi / y + s)) := by
    simpa using hpair 0
  have hpt_nn : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / y),
      0 ≤ Real.sin (y * s) * (f s - f (Real.pi / y + s)) := by
    intro s hs
    have hsin_nn : 0 ≤ Real.sin (y * s) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hypos.le hs.1) ?_
      have := mul_le_mul_of_nonneg_left hs.2 hypos.le
      have hy_cancel : y * (Real.pi / y) = Real.pi := mul_div_cancel₀ Real.pi hypos.ne'
      linarith
    have hf_ge : f (Real.pi / y + s) ≤ f s := by
      dsimp [f]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hs.1, show 0 < Real.pi / y by positivity]
    exact mul_nonneg hsin_nn (sub_nonneg.mpr hf_ge)
  have hfirst_ge_T :
      ∫ s in (0 : ℝ)..T, Real.sin (y * s) * (f s - f (Real.pi / y + s)) ≤
        ∫ s in (0 : ℝ)..(Real.pi / y), Real.sin (y * s) * (f s - f (Real.pi / y + s)) := by
    have hcont : Continuous (fun s : ℝ => Real.sin (y * s) * (f s - f (Real.pi / y + s))) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        ((Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).sub
          (continuous_const.mul continuous_id))).sub
          (Real.continuous_exp.comp ((((continuous_const.add continuous_id).pow 2).neg.div_const 2).sub
            (continuous_const.mul (continuous_const.add continuous_id)))))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 T) (hcont.intervalIntegrable T (Real.pi / y))]
    have htail_nn : 0 ≤ ∫ s in T..(Real.pi / y),
        Real.sin (y * s) * (f s - f (Real.pi / y + s)) :=
      intervalIntegral.integral_nonneg hTle_pi (fun s hs => hpt_nn s ⟨le_trans hTpos.le hs.1, hs.2⟩)
    linarith
  -- Pointwise lower bound on [0, T]
  let C : ℝ := (9 / 25 : ℝ) * (1 - Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)))
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have h1 : Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.pi ^ 2 / (2 * y ^ 2) := by positivity
        rw [neg_div]
        linarith)
    linarith
  have hpt_T : ∀ s ∈ Set.Icc (0 : ℝ) T,
      C * (y * s / 2) ≤ Real.sin (y * s) * (f s - f (Real.pi / y + s)) := by
    intro s hs
    have hys1 : y * s ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (le_trans hs.2 hTle_inv) hypos.le
      rwa [mul_one_div_cancel hypos.ne'] at this
    have hsin_ge : y * s / 2 ≤ Real.sin (y * s) :=
      sin_ge_half_of_mem_Icc (mul_nonneg hypos.le hs.1) hys1
    have hf_ge : (9 / 25 : ℝ) ≤ f s := by
      dsimp [f]
      have hexp_arg : -(1001 / 1000 : ℝ) ≤ -s ^ 2 / 2 - x * s := by
        have hs1 : s ≤ 1 := le_trans hs.2 hTle1
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1]
        have hxs : x * s ≤ 501 / 1000 := by
          have := mul_le_mul_of_nonneg_left hs.2 hx
          linarith
        linarith
      have he1 : Real.exp (1001 / 1000 : ℝ) ≤ 25 / 9 := by
        have hsplit_e : Real.exp (1001 / 1000 : ℝ) = Real.exp 1 * Real.exp (1 / 1000 : ℝ) := by
          rw [← Real.exp_add]; congr 1; norm_num
        have h1 : Real.exp 1 < 27182818286 / 10000000000 := by
          linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp (1 / 1000 : ℝ) ≤ 1000 / 999 := by
          have hneg := Real.add_one_le_exp (-(1 / 1000 : ℝ))
          rw [Real.exp_neg] at hneg
          have hpos := Real.exp_pos (1 / 1000 : ℝ)
          have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at hmul
          linarith
        rw [hsplit_e]
        nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 1000 : ℝ)]
      have hinv : (9 / 25 : ℝ) ≤ Real.exp (-(1001 / 1000 : ℝ)) := by
        rw [Real.exp_neg]
        have hpos := Real.exp_pos (1001 / 1000 : ℝ)
        rw [le_inv_comm₀ (by norm_num) hpos]
        linarith
      exact le_trans hinv (Real.exp_le_exp.mpr hexp_arg)
    have hdiff_ge : f s * (1 - Real.exp (-Real.pi ^ 2 / (2 * y ^ 2))) ≤
        f s - f (Real.pi / y + s) := by
      have hratio : f (Real.pi / y + s) ≤ f s * Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) := by
        dsimp [f]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hident : -((Real.pi / y + s) ^ 2) / 2 - x * (Real.pi / y + s) -
            ((-s ^ 2 / 2 - x * s) + -Real.pi ^ 2 / (2 * y ^ 2)) =
            -(Real.pi / y) * (s + x) := by
          field_simp [hypos.ne']; ring
        have hnn : 0 ≤ (Real.pi / y) * (s + x) := by
          have : 0 ≤ s + x := add_nonneg hs.1 hx
          positivity
        linarith
      linarith
    have hC_le : C ≤ f s - f (Real.pi / y + s) := by
      dsimp [C]
      have hfac_nn : 0 ≤ 1 - Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) := by
        have : Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ Real.pi ^ 2 / (2 * y ^ 2) := by positivity
            rw [neg_div]
            linarith)
        linarith
      nlinarith
    have hs0 : 0 ≤ s := hs.1
    have hys_nn : 0 ≤ y * s / 2 := by positivity
    exact mul_le_mul hsin_ge hC_le hC_nn (le_trans hys_nn hsin_ge) |>.trans_eq (mul_comm _ _) |> fun h => by
      nlinarith [hsin_ge, hC_le, hC_nn, hys_nn]
  have hint_T : C * (y * T ^ 2 / 4) ≤
      ∫ s in (0 : ℝ)..T, Real.sin (y * s) * (f s - f (Real.pi / y + s)) := by
    have hlin : ∫ s in (0 : ℝ)..T, C * (y * s / 2) = C * (y * T ^ 2 / 4) := by
      have heq : (fun s : ℝ => C * (y * s / 2)) = fun s => (C * y / 2) * s := by
        ext s; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [← hlin]
    refine intervalIntegral.integral_mono_on hTpos.le
      ((continuous_const.mul ((continuous_const.mul continuous_id).div_const 2)).intervalIntegrable 0 T)
      ?_ (fun s hs => hpt_T s hs)
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).sub
        (continuous_const.mul continuous_id))).sub
        (Real.continuous_exp.comp ((((continuous_const.add continuous_id).pow 2).neg.div_const 2).sub
          (continuous_const.mul (continuous_const.add continuous_id)))))).intervalIntegrable 0 T
  -- Numerical lower bound `19/100000 < C * (y * T^2 / 4)`
  have hnum : (19 / 100000 : ℝ) < C * (y * T ^ 2 / 4) := by
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpi2 : (98596 / 10000 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hexp_bound : ∀ u : ℝ, 0 ≤ u → u / (1 + u) ≤ 1 - Real.exp (-u) := by
      intro u hu
      have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hpos : 0 < 1 + u := by linarith
      rw [Real.exp_neg]
      have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hpos h1
      have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      linarith
    by_cases hy_le1 : y ≤ 1
    · have hT1 : T = 1 := min_eq_left (one_le_one_div hypos hy_le1)
      have hu : (4 : ℝ) ≤ Real.pi ^ 2 / (2 * y ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h1sub : (4 / 5 : ℝ) ≤ 1 - Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) := by
        have hmon : Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) ≤ Real.exp (-4) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        have h4 := hexp_bound 4 (by norm_num)
        linarith
      rw [hT1]
      dsimp [C]
      nlinarith
    · push Not at hy_le1
      have hTinv : T = 1 / y := min_eq_right ((one_div_le hypos zero_lt_one).mpr (by linarith))
      have hu : (2917 / 100000 : ℝ) ≤ Real.pi ^ 2 / (2 * y ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h1sub : (283 / 10000 : ℝ) ≤ 1 - Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) := by
        have hmon : Real.exp (-Real.pi ^ 2 / (2 * y ^ 2)) ≤ Real.exp (-(2917 / 100000 : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        have hbd := hexp_bound (2917 / 100000 : ℝ) (by norm_num)
        linarith
      rw [hTinv]
      have hyT2 : y * (1 / y) ^ 2 / 4 = 1 / (4 * y) := by field_simp [hypos.ne']
      rw [hyT2]
      have hinv_y : (1 / 52 : ℝ) ≤ 1 / (4 * y) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp [C]
      nlinarith
  linarith [him_eq, hlim_ge, hfirst_eq, hfirst_ge_T, hint_T, hnum]

/-- Lemma `lem:gaussian` (complete right half-plane certificate):
    for all `w : ℂ` with `0 ≤ w.re` and `‖w‖ ≤ 13`, `1.9e-4 < ‖H_complex w‖`. -/
theorem H_complex_right_half_plane_lower {w : ℂ} (hw : 0 ≤ w.re) (hnorm : ‖w‖ ≤ 13) :
    (19 / 100000 : ℝ) < ‖H_complex w‖ := by
  by_cases hre : (1 / 10 : ℝ) ≤ w.re
  · -- Case 1: Re w ≥ 0.1, use `H_complex_ibp_lower` + `H_real_mills_lower`
    have hibp := H_complex_ibp_lower hw
    rw [norm_mul] at hibp
    have hmills := (H_real_mills_lower w.re).2
    have hsqrt_le : Real.sqrt (w.re ^ 2 + 4) ≤ 21 * w.re := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hdenom_pos : 0 < w.re + Real.sqrt (w.re ^ 2 + 4) := by
      have : 0 < Real.sqrt (w.re ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hxH : (1 / 11 : ℝ) ≤ w.re * H_real w.re := by
      have h1 : 2 * w.re / (w.re + Real.sqrt (w.re ^ 2 + 4)) ≤ w.re * H_real w.re := by
        have := mul_le_mul_of_nonneg_left hmills hw
        linarith [show w.re * (2 / (w.re + Real.sqrt (w.re ^ 2 + 4))) =
          2 * w.re / (w.re + Real.sqrt (w.re ^ 2 + 4)) by ring]
      have h2 : (1 / 11 : ℝ) ≤ 2 * w.re / (w.re + Real.sqrt (w.re ^ 2 + 4)) := by
        rw [le_div_iff₀ hdenom_pos]
        linarith
      linarith
    have hw_pos : 0 < ‖w‖ := by
      have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
      linarith
    nlinarith
  · push Not at hre
    by_cases him : |w.im| < (1 / 10 : ℝ)
    · -- Case 2: 0 ≤ Re w < 0.1 and |Im w| < 0.1, use `H_complex_near_zero_bound`
      have hnear := H_complex_near_zero_bound hw
      have hw_lt : ‖w‖ < 1 / 5 := by
        have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have him2 : w.im ^ 2 < (1 / 10 : ℝ) ^ 2 := by
          have ⟨h1, h2⟩ := abs_lt.mp him
          nlinarith
        have hsq_lt : ‖w‖ ^ 2 < (1 / 5 : ℝ) ^ 2 := by nlinarith
        nlinarith [norm_nonneg w]
      have hH0 : (5 / 4 : ℝ) < ‖H_complex 0‖ := by
        have h0_eq : H_complex 0 = (H_real 0 : ℂ) := by
          unfold H_complex H_real
          have hcomm := Complex.ofRealCLM.integral_comp_comm (H_real_integrable 0)
          symm
          change Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - 0 * t)) = _
          rw [← hcomm]
          congr 1
          ext t
          change ((Real.exp (-t ^ 2 / 2 - 0 * t) : ℝ) : ℂ) = _
          rw [Complex.ofReal_exp]
          congr 1
          simp
        rw [h0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H_real_pos 0)]
        have href := H_real_reflection 0
        simp at href
        rw [← Real.sqrt_mul (by norm_num)] at href
        have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        have hsqrt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith
        linarith
      have htri : ‖H_complex 0‖ - ‖H_complex w - H_complex 0‖ ≤ ‖H_complex w‖ := by
        have h := norm_add_le (H_complex w) (H_complex 0 - H_complex w)
        have hsub : H_complex w + (H_complex 0 - H_complex w) = H_complex 0 := by ring
        rw [hsub, norm_sub_rev] at h
        linarith
      linarith
    · -- Case 3: 0 ≤ Re w < 0.1 and 0.1 ≤ |Im w| ≤ 13, use `H_complex_sine_lower_bound`
      push Not at him
      have him_le13 : |w.im| ≤ 13 := le_trans (Complex.abs_im_le_norm w) hnorm
      have hxy : w.re * min 1 (1 / |w.im|) ≤ 501 / 1000 := by
        have hmin1 : min 1 (1 / |w.im|) ≤ 1 := min_le_left _ _
        nlinarith
      have hsine := H_complex_sine_lower_bound hw him him_le13 hxy
      have him_le_norm : ∀ z : ℂ, z.im ≤ ‖z‖ := fun z =>
        le_trans (le_abs_self z.im) (Complex.abs_im_le_norm z)
      by_cases hneg : w.im ≤ 0
      · have hw_eq : (⟨w.re, -|w.im|⟩ : ℂ) = w := by
          apply Complex.ext
          · rfl
          · simp [abs_of_nonpos hneg]
        rw [hw_eq] at hsine
        exact lt_of_lt_of_le hsine (him_le_norm (H_complex w))
      · push Not at hneg
        have hw_eq : (⟨w.re, -|w.im|⟩ : ℂ) = starRingEnd ℂ w := by
          apply Complex.ext
          · simp
          · simp [abs_of_pos hneg]
        rw [hw_eq, H_complex_conj] at hsine
        have hle := him_le_norm (starRingEnd ℂ (H_complex w))
        rw [Complex.norm_conj] at hle
        exact lt_of_lt_of_le hsine hle

#print axioms ibp_two_step
#print axioms ibp_two_step_norm_bound
#print axioms integral_Ioi_exp_neg_mul
#print axioms integral_Ioi_mul_exp_neg_mul
#print axioms integral_Ioi_exp_neg_mul_sq
#print axioms integral_Ioi_mul_exp_neg_mul_sq
#print axioms integral_Ioi_sq_exp_neg_mul_sq
#print axioms integral_Ioi_cube_exp_neg_mul_sq
#print axioms H_complex_conj
#print axioms H_complex_sine_lower_bound
#print axioms H_complex_right_half_plane_lower

/-! ### Complete unconditional `lem:gaussian` (complex reflection, left half-plane, contour rotation, and `[0, 6]` truncation) -/

private theorem integrable_poly_exp_neg_mul_sq {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    MeasureTheory.Integrable (fun t : ℝ => |t| ^ k * Real.exp (-a * t ^ 2 + b * t)) := by
  have hquad : ∀ t : ℝ, -a * t ^ 2 + b * t ≤ -(a / 2) * t ^ 2 + b ^ 2 / (2 * a) := by
    intro t
    have hsq : 0 ≤ (Real.sqrt (a / 2) * t - b / (2 * Real.sqrt (a / 2))) ^ 2 := sq_nonneg _
    have hs : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
    have hpos : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
    have hexp : (Real.sqrt (a / 2) * t - b / (2 * Real.sqrt (a / 2))) ^ 2 =
        (a / 2) * t ^ 2 - b * t + b ^ 2 / (2 * a) := by
      have hne : Real.sqrt (a / 2) ≠ 0 := hpos.ne'
      rw [sub_sq, mul_pow, div_pow, mul_pow, hs]
      field_simp [hne, ha.ne']
    linarith
  -- Dominate `|t|^k * exp(-(a/4) * t^2)` by a constant using `(a/4 * t^2)^k / k! ≤ exp((a/4) * t^2)`
  let C : ℝ := Real.exp (b ^ 2 / (2 * a)) * (1 + (k.factorial : ℝ) * (4 / a) ^ k)
  have hdom : MeasureTheory.Integrable (fun t : ℝ => C * Real.exp (-(a / 4) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 4)).const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((continuous_abs.pow k).mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le)]
    have h1 : Real.exp (-a * t ^ 2 + b * t) ≤
        Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hquad t])
    have h2 : |t| ^ k ≤ (1 + (k.factorial : ℝ) * (4 / a) ^ k) * Real.exp ((a / 4) * t ^ 2) := by
      have ht2 : 0 ≤ (a / 4) * t ^ 2 := by positivity
      have hpow : ((a / 4) * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((a / 4) * t ^ 2) :=
        Real.pow_div_factorial_le_exp _ ht2 k
      have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have ht2k : (t ^ 2) ^ k ≤ (k.factorial : ℝ) * (4 / a) ^ k * Real.exp ((a / 4) * t ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (k.factorial : ℝ) * (4 / a) ^ k by positivity)
        have hlhs : (k.factorial : ℝ) * (4 / a) ^ k * (((a / 4) * t ^ 2) ^ k / (k.factorial : ℝ)) =
            (t ^ 2) ^ k := by
          rw [mul_pow]
          have hcancel : (4 / a) ^ k * (a / 4) ^ k = 1 := by
            rw [← mul_pow]
            have : (4 / a) * (a / 4) = 1 := by field_simp [ha.ne']
            rw [this, one_pow]
          field_simp [hfact_pos.ne']
          linear_combination (t ^ 2) ^ k * hcancel
        linarith
      have htk_le : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
        by_cases hle1 : |t| ≤ 1
        · have : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) hle1
          linarith [pow_nonneg (sq_nonneg t) k]
        · push Not at hle1
          have : |t| ^ k ≤ (|t| ^ 2) ^ k := by
            gcongr
            nlinarith
          rw [sq_abs] at this
          linarith
      have hexp1 : 1 ≤ Real.exp ((a / 4) * t ^ 2) := Real.one_le_exp ht2
      nlinarith
    have hsplit : Real.exp ((a / 4) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) =
        Real.exp (-(a / 4) * t ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      |t| ^ k * Real.exp (-a * t ^ 2 + b * t)
        ≤ |t| ^ k * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg t) k)
      _ ≤ ((1 + (k.factorial : ℝ) * (4 / a) ^ k) * Real.exp ((a / 4) * t ^ 2)) *
            (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * t ^ 2)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C * Real.exp (-(a / 4) * t ^ 2) := by
          dsimp [C]
          linear_combination Real.exp (b ^ 2 / (2 * a)) * (1 + (k.factorial : ℝ) * (4 / a) ^ k) * hsplit

private theorem const_of_hasDerivAt_zero_Icc {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hre : (f b).re = (f a).re := by
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (f s).re) 0 t := by
      intro t ht
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf t ht)
      have hre0 := (Complex.continuous_re.tendsto 0).comp h0
      rw [Complex.zero_re] at hre0
      refine hre0.congr fun h => ?_
      simp [Function.comp, smul_eq_mul, Complex.real_smul]
    have hcont : ContinuousOn (fun s => (f s).re) (Set.Icc a b) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun s => (f s).re) (interior (Set.Icc a b)) :=
      fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => (f s).re) (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff
        (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
    have hanti : AntitoneOn (fun s => (f s).re) (Set.Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff
        (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  have him : (f b).im = (f a).im := by
    have hd : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => (f s).im) 0 t := by
      intro t ht
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf t ht)
      have him0 := (Complex.continuous_im.tendsto 0).comp h0
      rw [Complex.zero_im] at him0
      refine him0.congr fun h => ?_
      simp [Function.comp, smul_eq_mul, Complex.real_smul]
    have hcont : ContinuousOn (fun s => (f s).im) (Set.Icc a b) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun s => (f s).im) (interior (Set.Icc a b)) :=
      fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun s => (f s).im) (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff
        (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
    have hanti : AntitoneOn (fun s => (f s).im) (Set.Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff
        (fun t ht => by rw [(hd t (interior_subset ht)).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  exact Complex.ext hre him

/-- Lemma `lem:gaussian` (complex reflection identity):\n    for all `w : ℂ`, `H_complex w + H_complex (-w) = √(2 π) * exp(w² / 2)`. -/
theorem H_complex_reflection (w : ℂ) :
    H_complex w + H_complex (-w) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2) := by
  let x : ℝ := w.re
  let I : ℝ → ℂ := fun s =>
    ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))
  have hnorm_e : ∀ (s t : ℝ),
      ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))‖ =
        Real.exp (-t ^ 2 / 2 - x * t) := by
    intro s t
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
  have hI_int : ∀ s : ℝ, MeasureTheory.Integrable
      (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))) := by
    intro s
    have hdom : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) := by
      have h := integrable_poly_exp_neg_mul_sq (a := 1 / 2) (b := -x) (by norm_num) 0
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      simp; congr 1; ring
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => by rw [hnorm_e])
    exact (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hI_split : ∀ s : ℝ, H_complex ⟨x, s⟩ + H_complex (-⟨x, s⟩) = I s := by
    intro s
    have hint := hI_int s
    have hneg : ∫ t in Set.Iio (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ)) =
        H_complex (-⟨x, s⟩) := by
      unfold H_complex
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self]
      congr 1
      ext t
      by_cases ht : 0 < t
      · have hnt : -t < 0 := by linarith
        simp [Set.indicator, ht, hnt]
      · have hnt : ¬ (-t < 0) := by linarith
        simp [Set.indicator, ht, hnt]
    have hsum : (∫ t in Set.Iio (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))) +
        (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))) = I s := by
      rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
      rw [← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
        hint.integrableOn hint.integrableOn]
      rw [Set.Iio_union_Ici, MeasureTheory.setIntegral_univ]
    unfold H_complex at hneg ⊢
    rw [hneg] at hsum
    rw [add_comm] at hsum
    exact hsum
  -- Derivative of I(s) is `i * (x + i s) * I(s)`
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (Complex.I * (⟨x, s⟩ : ℂ) * I s) s := by
    intro s₀
    let F : ℝ → ℝ → ℂ := fun s t =>
      Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))
    let F' : ℝ → ℝ → ℂ := fun s t =>
      (-Complex.I * (t : ℂ)) * Complex.exp (-(t : ℂ) ^ 2 / 2 - (⟨x, s⟩ : ℂ) * (t : ℂ))
    let bound : ℝ → ℝ := fun t => |t| * Real.exp (-t ^ 2 / 2 - x * t)
    have hbound_int : MeasureTheory.Integrable bound := by
      have h := integrable_poly_exp_neg_mul_sq (a := 1 / 2) (b := -x) (by norm_num) 1
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp [bound]; rw [pow_one]; congr 1; congr 1; ring
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := s₀) (s := Set.univ) (bound := bound)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (hI_int s).aestronglyMeasurable)
      (hI_int s₀)
      (by
        exact ((continuous_const.mul Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
              (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t s _ => by
        dsimp [F', bound]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_e])
      hbound_int
      (Filter.Eventually.of_forall fun t s _ => by
        dsimp [F, F']
        have hcs : HasDerivAt (fun u : ℝ => (⟨x, u⟩ : ℂ)) Complex.I s := by
          have heq : (fun u : ℝ => (⟨x, u⟩ : ℂ)) = fun u : ℝ => (x : ℂ) + Complex.I * (u : ℂ) := by
            ext u; apply Complex.ext <;> simp
          rw [heq]
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
            change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
            exact Complex.ofRealCLM.hasDerivAt
          have h1 := (hof.const_mul Complex.I).const_add (x : ℂ)
          refine h1.congr_deriv ?_; ring
        have harg : HasDerivAt (fun u : ℝ => -(t : ℂ) ^ 2 / 2 - (⟨x, u⟩ : ℂ) * (t : ℂ))
            (-Complex.I * (t : ℂ)) s := by
          have h1 := (hcs.mul_const (t : ℂ)).const_sub (-(t : ℂ) ^ 2 / 2)
          refine h1.congr_deriv ?_; ring
        have hexp := harg.cexp
        refine hexp.congr_deriv ?_; ring)
    -- Show `∫ t, F' s₀ t = Complex.I * ⟨x, s₀⟩ * I s₀` by FTC on Ioi 0 and Iio 0
    have hftc_zero : ∫ t : ℝ, (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t = 0 := by
      have hint_deriv : MeasureTheory.Integrable (fun t : ℝ => (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t) := by
        have hdom : MeasureTheory.Integrable (fun t : ℝ => (|t| + ‖(⟨x, s₀⟩ : ℂ)‖) * Real.exp (-t ^ 2 / 2 - x * t)) := by
          have h0 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2 - x * t)) := by
            have h := integrable_poly_exp_neg_mul_sq (a := 1 / 2) (b := -x) (by norm_num) 0
            refine h.congr (Filter.Eventually.of_forall fun t => ?_); simp; congr 1; ring
          have heq : (fun t : ℝ => (|t| + ‖(⟨x, s₀⟩ : ℂ)‖) * Real.exp (-t ^ 2 / 2 - x * t)) =
              fun t => bound t + ‖(⟨x, s₀⟩ : ℂ)‖ * Real.exp (-t ^ 2 / 2 - x * t) := by
            ext t; dsimp [bound]; ring
          rw [heq]
          exact hbound_int.add (h0.const_mul _)
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
        · exact ((Complex.continuous_ofReal.neg.sub continuous_const).mul
            (Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
                (continuous_const.mul Complex.continuous_ofReal)))).aestronglyMeasurable
        · rw [norm_mul, hnorm_e]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc
            ‖-(t : ℂ) - (⟨x, s₀⟩ : ℂ)‖ ≤ ‖-(t : ℂ)‖ + ‖(⟨x, s₀⟩ : ℂ)‖ := norm_sub_le _ _
            _ = |t| + ‖(⟨x, s₀⟩ : ℂ)‖ := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have htend_pos : ∀ z₀ : ℂ, Filter.Tendsto
          (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - z₀ * (t : ℂ))) Filter.atTop (nhds 0) := by
        intro z₀
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have heq : (fun t : ℝ => ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - z₀ * (t : ℂ))‖) =
            fun t => Real.exp (-t ^ 2 / 2 - z₀.re * t) := by
          ext t; rw [Complex.norm_exp]; congr 1
          simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
        rw [heq]
        refine Real.tendsto_exp_atBot.comp ?_
        refine Filter.tendsto_atBot_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 / 4 : ℝ) < 0) Filter.tendsto_id)
        filter_upwards [Filter.eventually_ge_atTop (4 * |z₀.re| + 1)] with t ht
        have h1 : -z₀.re * t ≤ |z₀.re| * t := by
          have ht0 : 0 ≤ t := by linarith [abs_nonneg z₀.re]
          nlinarith [neg_le_abs z₀.re]
        change -t ^ 2 / 2 - z₀.re * t ≤ -1 / 4 * t
        nlinarith [abs_nonneg z₀.re]
      have hpos_int : ∫ t in Set.Ioi (0 : ℝ), (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t = -1 := by
        have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (F s₀) ((-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t) t := by
          intro t _
          dsimp [F]
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
            change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
            exact Complex.ofRealCLM.hasDerivAt
          have harg : HasDerivAt (fun u : ℝ => -(u : ℂ) ^ 2 / 2 - (⟨x, s₀⟩ : ℂ) * (u : ℂ))
              (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) t := by
            have h1 := (((hof.pow 2).neg).div_const 2).sub (hof.const_mul (⟨x, s₀⟩ : ℂ))
            refine h1.congr_deriv ?_; ring
          refine harg.cexp.congr_deriv ?_; ring
        have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
          hderiv hint_deriv.integrableOn (htend_pos ⟨x, s₀⟩)
        rw [hftc]; dsimp [F]; simp
      have hneg_int : ∫ t in Set.Iio (0 : ℝ), (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t = 1 := by
        have hsub : ∫ t in Set.Iio (0 : ℝ), (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t =
            ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) - (⟨x, s₀⟩ : ℂ)) *
              Complex.exp (-(t : ℂ) ^ 2 / 2 - (-(⟨x, s₀⟩ : ℂ)) * (t : ℂ)) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Iio,
            ← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_neg_eq_self]
          congr 1; ext t
          by_cases ht : 0 < t
          · have hnt : -t < 0 := by linarith
            simp [Set.indicator, ht, hnt, F]
          · have hnt : ¬ (-t < 0) := by linarith
            simp [Set.indicator, ht, hnt]
        rw [hsub]
        have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivAt (fun u : ℝ => -Complex.exp (-(u : ℂ) ^ 2 / 2 - (-(⟨x, s₀⟩ : ℂ)) * (u : ℂ)))
              (((t : ℂ) - (⟨x, s₀⟩ : ℂ)) *
                Complex.exp (-(t : ℂ) ^ 2 / 2 - (-(⟨x, s₀⟩ : ℂ)) * (t : ℂ))) t := by
          intro t _
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
            change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
            exact Complex.ofRealCLM.hasDerivAt
          have harg : HasDerivAt (fun u : ℝ => -(u : ℂ) ^ 2 / 2 - (-(⟨x, s₀⟩ : ℂ)) * (u : ℂ))
              (-(t : ℂ) + (⟨x, s₀⟩ : ℂ)) t := by
            have h1 := (((hof.pow 2).neg).div_const 2).sub (hof.const_mul (-(⟨x, s₀⟩ : ℂ)))
            refine h1.congr_deriv ?_; ring
          refine (harg.cexp.neg).congr_deriv ?_; ring
        have hint2 : MeasureTheory.IntegrableOn
            (fun t : ℝ => ((t : ℂ) - (⟨x, s₀⟩ : ℂ)) *
              Complex.exp (-(t : ℂ) ^ 2 / 2 - (-(⟨x, s₀⟩ : ℂ)) * (t : ℂ))) (Set.Ioi 0) := by
          have hcomp : MeasureTheory.Integrable
              (fun t : ℝ => (-( (-t : ℝ) : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ (-t)) :=
            hint_deriv.comp_neg
          refine hcomp.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
          dsimp [F]; simp
        have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
          hderiv hint2 (by simpa using (htend_pos (-⟨x, s₀⟩)).neg)
        rw [hftc]; simp
      have hsum : (∫ t in Set.Iio (0 : ℝ), (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t) +
          (∫ t in Set.Ioi (0 : ℝ), (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t) =
          ∫ t : ℝ, (-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t := by
        rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]
        rw [← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
          hint_deriv.integrableOn hint_deriv.integrableOn]
        rw [Set.Iio_union_Ici, MeasureTheory.setIntegral_univ]
      rw [hneg_int, hpos_int] at hsum
      linear_combination -hsum
    have hval : ∫ t : ℝ, F' s₀ t = Complex.I * (⟨x, s₀⟩ : ℂ) * I s₀ := by
      have heq : (fun t : ℝ => F' s₀ t) =
          fun t : ℝ => Complex.I * ((-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t) +
            (Complex.I * (⟨x, s₀⟩ : ℂ)) * F s₀ t := by
        ext t; dsimp [F', F]; ring
      have hint1 : MeasureTheory.Integrable
          (fun t : ℝ => Complex.I * ((-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t)) := by
        have : (fun t : ℝ => Complex.I * ((-(t : ℂ) - (⟨x, s₀⟩ : ℂ)) * F s₀ t)) =
            fun t : ℝ => F' s₀ t - (Complex.I * (⟨x, s₀⟩ : ℂ)) * F s₀ t := by
          ext t; dsimp [F', F]; ring
        rw [this]
        exact hleib.1.sub ((hI_int s₀).const_mul _)
      rw [heq, MeasureTheory.integral_add hint1 ((hI_int s₀).const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hftc_zero]
      dsimp [I, F]
      ring
    rw [hval] at hleib
    exact hleib.2
  -- Integrating factor `G(s) = exp(-(x + i s)² / 2) * I(s)` has derivative 0 everywhere
  let G : ℝ → ℂ := fun s => Complex.exp (-((⟨x, s⟩ : ℂ) ^ 2) / 2) * I s
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hcs : HasDerivAt (fun u : ℝ => (⟨x, u⟩ : ℂ)) Complex.I s := by
      have heq : (fun u : ℝ => (⟨x, u⟩ : ℂ)) = fun u : ℝ => (x : ℂ) + Complex.I * (u : ℂ) := by
        ext u; apply Complex.ext <;> simp
      rw [heq]
      have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
        change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
        exact Complex.ofRealCLM.hasDerivAt
      refine ((hof.const_mul Complex.I).const_add (x : ℂ)).congr_deriv ?_; ring
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (-((⟨x, u⟩ : ℂ) ^ 2) / 2))
        ((-Complex.I * (⟨x, s⟩ : ℂ)) * Complex.exp (-((⟨x, s⟩ : ℂ) ^ 2) / 2)) s := by
      have harg : HasDerivAt (fun u : ℝ => -((⟨x, u⟩ : ℂ) ^ 2) / 2)
          (-Complex.I * (⟨x, s⟩ : ℂ)) s := by
        refine (((hcs.pow 2).neg).div_const 2).congr_deriv ?_; ring
      refine harg.cexp.congr_deriv ?_; ring
    refine (hexp.mul (hI_deriv s)).congr_deriv ?_; ring
  have hG_eq : G w.im = G 0 := by
    by_cases h0 : 0 ≤ w.im
    · exact const_of_hasDerivAt_zero_Icc h0 (fun t _ => hG_deriv t)
    · push Not at h0
      exact (const_of_hasDerivAt_zero_Icc h0.le (fun t _ => hG_deriv t)).symm
  -- Evaluate G 0 via `H_real_reflection x`
  have hG0 : G 0 = (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hI0 : I 0 = ((H_real x + H_real (-x) : ℝ) : ℂ) := by
      rw [← hI_split 0]
      have hreal_eq : ∀ r : ℝ, H_complex ⟨r, 0⟩ = (H_real r : ℂ) := by
        intro r
        unfold H_complex H_real
        have hcomm := Complex.ofRealCLM.integral_comp_comm (H_real_integrable r)
        symm
        change Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - r * t)) = _
        rw [← hcomm]
        congr 1; ext t
        change ((Real.exp (-t ^ 2 / 2 - r * t) : ℝ) : ℂ) = _
        rw [Complex.ofReal_exp]; congr 1
        have hr : (⟨r, 0⟩ : ℂ) = (r : ℂ) := by apply Complex.ext <;> simp
        rw [hr]; push_cast; ring
      have hneg0 : (-⟨x, 0⟩ : ℂ) = ⟨-x, 0⟩ := by apply Complex.ext <;> simp
      rw [hneg0, hreal_eq x, hreal_eq (-x)]
      push_cast; rfl
    dsimp [G]
    rw [hI0, H_real_reflection x]
    have hx0 : (⟨x, 0⟩ : ℂ) = (x : ℂ) := by apply Complex.ext <;> simp
    rw [hx0]
    push_cast
    have hcancel : Complex.exp (-(x : ℂ) ^ 2 / 2) * Complex.exp ((x : ℂ) ^ 2 / 2) = 1 := by
      rw [← Complex.exp_add]
      have : -(x : ℂ) ^ 2 / 2 + (x : ℂ) ^ 2 / 2 = 0 := by ring
      rw [this, Complex.exp_zero]
    linear_combination (Real.sqrt (2 * Real.pi) : ℂ) * hcancel
  have hw_eta : (⟨x, w.im⟩ : ℂ) = w := Complex.ext rfl rfl
  have hIw : H_complex w + H_complex (-w) = I w.im := by
    rw [← hw_eta]; exact hI_split w.im
  rw [hIw]
  rw [hG0] at hG_eq
  dsimp [G] at hG_eq
  rw [hw_eta] at hG_eq
  have hmul := congrArg (fun z => Complex.exp (w ^ 2 / 2) * z) hG_eq
  have hcancel : Complex.exp (w ^ 2 / 2) * Complex.exp (-w ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add]
    have : w ^ 2 / 2 + -w ^ 2 / 2 = 0 := by ring
    rw [this, Complex.exp_zero]
  linear_combination hmul - I w.im * hcancel

set_option maxHeartbeats 800000 in
/-- Lemma `lem:gaussian` (left half-plane lower bound):\n    for `w = -x + i y` with `x, y ≥ 0`, `‖w‖ ≤ 13`, and `x ≤ 0.501 y`,\n    `1.7e-4 < ‖H_complex w‖`. -/
theorem H_complex_left_half_plane_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hnorm : ‖(⟨-x, y⟩ : ℂ)‖ ≤ 13) (hslope : x ≤ (501 / 1000 : ℝ) * y) :
    (17 / 100000 : ℝ) < ‖H_complex ⟨-x, y⟩‖ := by
  let w : ℂ := ⟨-x, y⟩
  have hnegw : -w = ⟨x, -y⟩ := by apply Complex.ext <;> simp [w]
  by_cases hy_small : y < (1 / 10 : ℝ)
  · -- Case A: y < 0.1, so ‖w‖ < 0.12 and H(w) is close to H(0) > 5/4
    have hx_small : x < 6 / 100 := by linarith
    have hw_lt : ‖w‖ < 12 / 100 := by
      have hsq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w]; ring
      nlinarith [norm_nonneg w]
    -- Bound ‖H_complex w - H_complex 0‖ ≤ ‖w‖ * ∫₀^∞ t exp(-t²/2 + 0.12 t) dt ≤ 0.25
    have hpt_exp : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (-w * (t : ℂ)) - 1‖ ≤
        ‖w‖ * t * Real.exp ((12 / 100 : ℝ) * t) := by
      intro t ht
      let G : ℝ → ℂ := fun s => Complex.exp (-w * (s : ℂ))
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (-w * Complex.exp (-w * (s : ℂ))) s := by
        intro s _
        have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
          change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
          exact Complex.ofRealCLM.hasDerivAt
        have harg : HasDerivAt (fun u : ℝ => -w * (u : ℂ)) (-w) s := by
          simpa using hof.const_mul (-w)
        refine harg.cexp.congr_deriv ?_; ring
      have hcont : ContinuousOn (fun s : ℝ => -w * Complex.exp (-w * (s : ℂ))) (Set.uIcc 0 t) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hG0 : G 0 = 1 := by simp [G]
      rw [hG0] at hftc
      rw [← hftc]
      have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖-w * Complex.exp (-w * (s : ℂ))‖ ≤ ‖w‖ * Real.exp ((12 / 100 : ℝ) * t) := by
        intro s hs
        rw [norm_mul, norm_neg, Complex.norm_exp]
        have hre : (-w * (s : ℂ)).re = x * s := by
          simp [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre]
        have hle : Real.exp (x * s) ≤ Real.exp ((12 / 100 : ℝ) * t) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg w)
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := ‖w‖ * Real.exp ((12 / 100 : ℝ) * t))
        (fun s hs => hbd s (by rwa [Set.uIoc_of_le ht] at hs))
      have heq : ‖w‖ * Real.exp ((12 / 100 : ℝ) * t) * |t - 0| =
          ‖w‖ * t * Real.exp ((12 / 100 : ℝ) * t) := by
        rw [sub_zero, abs_of_nonneg ht]; ring
      linarith
    have hHw_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ))) (Set.Ioi 0) := by
      refine (H_real_integrable (-x)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
            (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      · rw [Complex.norm_exp]; apply le_of_eq; congr 1
        simp only [w, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
    have hH0_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))) (Set.Ioi 0) := by
      refine (H_real_integrable 0).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.pow 2).neg.div_const 2).sub
            (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
      · rw [Complex.norm_exp]; apply le_of_eq; congr 1
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero, pow_two]
    have hdom_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => (‖w‖ * Real.exp (144 / 10000 : ℝ)) * (t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)))
        (Set.Ioi 0) := by
      have h1 := (integrable_poly_exp_neg_mul_sq (a := 1 / 4) (b := 0) (by norm_num) 1).integrableOn (s := Set.Ioi 0)
      have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) (Set.Ioi 0) := by
        refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
        simp [abs_of_pos (Set.mem_Ioi.mp ht)]
      exact h2.const_mul _
    have hdiff_le : ‖H_complex w - H_complex 0‖ ≤ ‖w‖ * Real.exp (144 / 10000 : ℝ) * 2 := by
      unfold H_complex
      rw [← MeasureTheory.integral_sub hHw_int hH0_int]
      have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
            Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))‖ ≤
            (‖w‖ * Real.exp (144 / 10000 : ℝ)) * (t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
        intro t ht
        have hfact : Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
            Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ)) =
            Complex.exp (-(t : ℂ) ^ 2 / 2) * (Complex.exp (-w * (t : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          simp [sub_eq_add_neg]
        rw [hfact, norm_mul, Complex.norm_exp]
        have hre0 : (-(t : ℂ) ^ 2 / 2).re = -t ^ 2 / 2 := by
          simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pow_two]
        rw [hre0]
        have h1 := hpt_exp t (le_of_lt ht)
        have h2 : Real.exp (-t ^ 2 / 2) * Real.exp ((12 / 100 : ℝ) * t) ≤
            Real.exp (144 / 10000 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg (t / 2 - 12 / 100)]
        calc
          Real.exp (-t ^ 2 / 2) * ‖Complex.exp (-w * (t : ℂ)) - 1‖
            ≤ Real.exp (-t ^ 2 / 2) * (‖w‖ * t * Real.exp ((12 / 100 : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = (‖w‖ * t) * (Real.exp (-t ^ 2 / 2) * Real.exp ((12 / 100 : ℝ) * t)) := by ring
          _ ≤ (‖w‖ * t) * (Real.exp (144 / 10000 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg w) (le_of_lt ht))
          _ = (‖w‖ * Real.exp (144 / 10000 : ℝ)) * (t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by ring
      calc
        ‖∫ t in Set.Ioi (0 : ℝ),
            (Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
              Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ)))‖
          ≤ ∫ t in Set.Ioi (0 : ℝ),
              ‖Complex.exp (-(t : ℂ) ^ 2 / 2 - w * (t : ℂ)) -
                Complex.exp (-(t : ℂ) ^ 2 / 2 - (0 : ℂ) * (t : ℂ))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ),
              (‖w‖ * Real.exp (144 / 10000 : ℝ)) * (t * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
            MeasureTheory.setIntegral_mono_on (hHw_int.sub hH0_int).norm hdom_int measurableSet_Ioi hpt
        _ = (‖w‖ * Real.exp (144 / 10000 : ℝ)) * (1 / (2 * (1 / 4 : ℝ))) := by
            rw [MeasureTheory.integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq (by norm_num)]
        _ = ‖w‖ * Real.exp (144 / 10000 : ℝ) * 2 := by ring
    have hexp_le : Real.exp (144 / 10000 : ℝ) ≤ 102 / 100 := by
      have hneg := Real.add_one_le_exp (-(144 / 10000 : ℝ))
      rw [Real.exp_neg] at hneg
      have hpos := Real.exp_pos (144 / 10000 : ℝ)
      have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hH0 : (5 / 4 : ℝ) < ‖H_complex 0‖ := by
      have h0_eq : H_complex 0 = (H_real 0 : ℂ) := by
        unfold H_complex H_real
        have hcomm := Complex.ofRealCLM.integral_comp_comm (H_real_integrable 0)
        symm
        change Complex.ofRealCLM (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - 0 * t)) = _
        rw [← hcomm]
        congr 1; ext t
        change ((Real.exp (-t ^ 2 / 2 - 0 * t) : ℝ) : ℂ) = _
        rw [Complex.ofReal_exp]; congr 1; simp
      rw [h0_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H_real_pos 0)]
      have href := H_real_reflection 0
      simp at href
      rw [← Real.sqrt_mul (by norm_num)] at href
      have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have hsqrt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    have htri : ‖H_complex 0‖ - ‖H_complex w - H_complex 0‖ ≤ ‖H_complex w‖ := by
      have h := norm_add_le (H_complex w) (H_complex 0 - H_complex w)
      have hsub : H_complex w + (H_complex 0 - H_complex w) = H_complex 0 := by ring
      rw [hsub, norm_sub_rev] at h
      linarith
    nlinarith [norm_nonneg w]
  · push Not at hy_small
    have hy13 : y ≤ 13 := by
      have := Complex.abs_im_le_norm w
      dsimp [w] at this
      rw [abs_of_nonneg hy] at this
      exact le_trans this hnorm
    have hrefl := H_complex_reflection w
    by_cases hxy_pi : x * y ≤ Real.pi
    · -- Case B: 0.1 ≤ y ≤ 13 and x y ≤ π, use reflection + sine lower bound
      have hxy_min : x * min 1 (1 / y) ≤ 501 / 1000 := by
        by_cases hy1 : y ≤ 1
        · have hm : min 1 (1 / y) = 1 := min_eq_left (one_le_one_div (by linarith) hy1)
          rw [hm, mul_one]; linarith
        · push Not at hy1
          have hm : min 1 (1 / y) = 1 / y := min_eq_right ((one_div_le (by linarith) zero_lt_one).mpr (by linarith))
          rw [hm, mul_one_div, div_le_iff₀ (by linarith)]
          linarith
      have hsine := H_complex_sine_lower_bound hx hy_small hy13 hxy_min
      rw [← hnegw] at hsine
      have hgauss_im : ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)).im ≤ 0 := by
        have hre_sq : (w ^ 2 / 2).re = (x ^ 2 - y ^ 2) / 2 := by
          dsimp [w]; rw [pow_two]; simp [Complex.div_ofNat_re, Complex.mul_re]; ring
        have him_sq : (w ^ 2 / 2).im = -(x * y) := by
          dsimp [w]; rw [pow_two]; simp [Complex.div_ofNat_im, Complex.mul_im]; ring
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_im, hre_sq, him_sq, Real.sin_neg]
        have hsin_nn : 0 ≤ Real.sin (x * y) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hx hy) hxy_pi
        have hpos : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp ((x ^ 2 - y ^ 2) / 2) := by positivity
        nlinarith
      have hw_im : (H_complex w).im + (H_complex (-w)).im =
          ((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)).im := by
        have := congrArg Complex.im hrefl
        simpa using this
      have hneg_im : (19 / 100000 : ℝ) < -(H_complex w).im := by linarith
      have habs_le : -(H_complex w).im ≤ ‖H_complex w‖ :=
        le_trans (neg_le_abs _) (Complex.abs_im_le_norm _)
      linarith
    · -- Case C: 0.1 ≤ y ≤ 13 and x y > π
      push Not at hxy_pi
      have hypos : 0 < y := by linarith
      have hpi_gt : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
      have hpi_lt : Real.pi < (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
      have hy2_gt : (627 / 100 : ℝ) < y ^ 2 := by nlinarith
      have hx_gt : Real.pi / y < x := (div_lt_iff₀ hypos).mpr hxy_pi
      have ha_lt : Real.pi / y < 1257 / 1000 := by
        rw [div_lt_iff₀ hypos]
        nlinarith [sq_nonneg (y - 25 / 10)]
      -- Lower bound on ‖H_complex (-w)‖ > 1.54 / y²
      have hibp := H_complex_ibp_lower (w := -w) (by rw [hnegw]; exact hx)
      rw [norm_mul, norm_neg, hnegw] at hibp
      have hmills := (H_real_mills_lower x).2
      have hxH_mono : 2 * (Real.pi / y) / (Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4)) ≤
          2 * x / (x + Real.sqrt (x ^ 2 + 4)) := by
        have ha_pos : 0 < Real.pi / y := div_pos Real.pi_pos hypos
        have hd1 : 0 < Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4) := by positivity
        have hd2 : 0 < x + Real.sqrt (x ^ 2 + 4) := by positivity
        rw [div_le_div_iff₀ hd1 hd2]
        have hsq_le : (Real.pi / y) * Real.sqrt (x ^ 2 + 4) ≤
            x * Real.sqrt ((Real.pi / y) ^ 2 + 4) := by
          have h1 : ((Real.pi / y) * Real.sqrt (x ^ 2 + 4)) ^ 2 ≤
              (x * Real.sqrt ((Real.pi / y) ^ 2 + 4)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            nlinarith
          nlinarith [mul_nonneg ha_pos.le (Real.sqrt_nonneg (x ^ 2 + 4)),
            mul_nonneg hx (Real.sqrt_nonneg ((Real.pi / y) ^ 2 + 4))]
        linarith
      have hH_piy : (55 / 100 : ℝ) <
          2 / (Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4)) := by
        have hsq_lt : Real.sqrt ((Real.pi / y) ^ 2 + 4) < 2363 / 1000 := by
          rw [Real.sqrt_lt' (by norm_num)]
          have ha_pos : 0 < Real.pi / y := div_pos Real.pi_pos hypos
          nlinarith
        have hd_pos : 0 < Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4) := by
          have : 0 < Real.pi / y := div_pos Real.pi_pos hypos
          positivity
        rw [lt_div_iff₀ hd_pos]
        linarith
      have hxH_gt : (55 / 100 : ℝ) * (Real.pi / y) < x * H_real x := by
        have h1 : 2 * x / (x + Real.sqrt (x ^ 2 + 4)) ≤ x * H_real x := by
          have := mul_le_mul_of_nonneg_left hmills hx
          linarith [show x * (2 / (x + Real.sqrt (x ^ 2 + 4))) =
            2 * x / (x + Real.sqrt (x ^ 2 + 4)) by ring]
        have h2 : (55 / 100 : ℝ) * (Real.pi / y) <
            2 * (Real.pi / y) / (Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4)) := by
          have ha_pos : 0 < Real.pi / y := div_pos Real.pi_pos hypos
          have := mul_lt_mul_of_pos_right hH_piy ha_pos
          linarith [show 2 / (Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4)) * (Real.pi / y) =
            2 * (Real.pi / y) / (Real.pi / y + Real.sqrt ((Real.pi / y) ^ 2 + 4)) by ring]
        linarith
      have hw_le : ‖w‖ ≤ (1119 / 1000 : ℝ) * y := by
        have hsq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w]; ring
        nlinarith [norm_nonneg w]
      have hw_pos : 0 < ‖w‖ := by
        have : y ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w
          dsimp [w] at this
          rwa [abs_of_nonneg hy] at this
        linarith
      have hHneg_gt : (154 / 100 : ℝ) / y ^ 2 < ‖H_complex (-w)‖ := by
        rw [hnegw]
        have h1 : (55 / 100 : ℝ) * (Real.pi / y) < ‖w‖ * ‖H_complex ⟨x, -y⟩‖ := by linarith
        have h2 : (154 / 100 : ℝ) * (1119 / 1000 : ℝ) < (55 / 100 : ℝ) * Real.pi := by linarith
        have h3 : (154 / 100 : ℝ) / y ^ 2 * ‖w‖ < (55 / 100 : ℝ) * (Real.pi / y) := by
          have hle1 : (154 / 100 : ℝ) / y ^ 2 * ‖w‖ ≤ (154 / 100 : ℝ) / y ^ 2 * ((1119 / 1000 : ℝ) * y) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
          have heq1 : (154 / 100 : ℝ) / y ^ 2 * ((1119 / 1000 : ℝ) * y) =
              ((154 / 100 : ℝ) * (1119 / 1000 : ℝ)) / y := by field_simp [hypos.ne']
          have hlt2 : ((154 / 100 : ℝ) * (1119 / 1000 : ℝ)) / y < ((55 / 100 : ℝ) * Real.pi) / y :=
            div_lt_div_of_pos_right h2 hypos
          have heq2 : ((55 / 100 : ℝ) * Real.pi) / y = (55 / 100 : ℝ) * (Real.pi / y) := by ring
          linarith
        nlinarith
      -- Upper bound on reflected Gaussian term < 1.51 / y²
      have hgauss_lt : ‖(Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)‖ <
          (151 / 100 : ℝ) / y ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_exp]
        have hre_sq : (w ^ 2 / 2).re = (x ^ 2 - y ^ 2) / 2 := by
          dsimp [w]; rw [pow_two]; simp [Complex.div_ofNat_re, Complex.mul_re]; ring
        rw [hre_sq]
        have hdec : y ^ 2 * Real.exp (-(3744 / 10000 : ℝ) * y ^ 2) ≤
            (627 / 100 : ℝ) * Real.exp (-(3744 / 10000 : ℝ) * (627 / 100 : ℝ)) := by
          let g : ℝ → ℝ := fun u => u * Real.exp (-(3744 / 10000 : ℝ) * u)
          have hanti : AntitoneOn g (Set.Ici (627 / 100 : ℝ)) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
            · exact (continuous_id.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id))).continuousOn
            · intro u _
              have hd : HasDerivAt g ((1 - (3744 / 10000 : ℝ) * u) *
                  Real.exp (-(3744 / 10000 : ℝ) * u)) u := by
                have harg : HasDerivAt (fun s : ℝ => -(3744 / 10000 : ℝ) * s) (-(3744 / 10000 : ℝ)) u := by
                  simpa using (hasDerivAt_id u).const_mul (-(3744 / 10000 : ℝ))
                refine ((hasDerivAt_id u).mul harg.exp).congr_deriv ?_; dsimp only [id]; ring
              exact hd.differentiableAt.differentiableWithinAt
            · intro u hu
              rw [interior_Ici] at hu
              have hd : HasDerivAt g ((1 - (3744 / 10000 : ℝ) * u) *
                  Real.exp (-(3744 / 10000 : ℝ) * u)) u := by
                have harg : HasDerivAt (fun s : ℝ => -(3744 / 10000 : ℝ) * s) (-(3744 / 10000 : ℝ)) u := by
                  simpa using (hasDerivAt_id u).const_mul (-(3744 / 10000 : ℝ))
                refine ((hasDerivAt_id u).mul harg.exp).congr_deriv ?_; dsimp only [id]; ring
              rw [hd.deriv]
              have hneg : 1 - (3744 / 10000 : ℝ) * u ≤ 0 := by linarith [Set.mem_Ioi.mp hu]
              exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
          exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy2_gt.le) hy2_gt.le
        have htaylor : (10428 / 1000 : ℝ) < Real.exp ((3744 / 10000 : ℝ) * (627 / 100 : ℝ)) := by
          have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have he2 : (7389 / 1000 : ℝ) < Real.exp 2 := by
            have hpow : Real.exp 2 = Real.exp 1 ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; norm_num
            rw [hpow]
            nlinarith [Real.exp_pos (1 : ℝ)]
          have he_rem : (1414 / 1000 : ℝ) < Real.exp (347 / 1000 : ℝ) := by
            have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 347 / 1000 by norm_num) 4
            norm_num [Finset.sum_range_succ, Nat.factorial] at h
            linarith
          have hle : Real.exp (2 + 347 / 1000 : ℝ) ≤ Real.exp ((3744 / 10000 : ℝ) * (627 / 100 : ℝ)) :=
            Real.exp_le_exp.mpr (by norm_num)
          rw [Real.exp_add] at hle
          nlinarith [Real.exp_pos (2 : ℝ), Real.exp_pos (347 / 1000 : ℝ)]
        have hsqrt_lt : Real.sqrt (2 * Real.pi) < 2507 / 1000 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith
        have hexp_le : Real.exp ((x ^ 2 - y ^ 2) / 2) ≤ Real.exp (-(3744 / 10000 : ℝ) * y ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hprod_lt : y ^ 2 * (Real.sqrt (2 * Real.pi) * Real.exp ((x ^ 2 - y ^ 2) / 2)) < 151 / 100 := by
          have h1 : y ^ 2 * Real.exp ((x ^ 2 - y ^ 2) / 2) ≤
              (627 / 100 : ℝ) * Real.exp (-(3744 / 10000 : ℝ) * (627 / 100 : ℝ)) :=
            le_trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg y)) hdec
          have h2 : (627 / 100 : ℝ) * Real.exp (-(3744 / 10000 : ℝ) * (627 / 100 : ℝ)) <
              (627 / 100 : ℝ) / (10428 / 1000 : ℝ) := by
            have heq_neg : -(3744 / 10000 : ℝ) * (627 / 100 : ℝ) =
                -((3744 / 10000 : ℝ) * (627 / 100 : ℝ)) := by ring
            rw [heq_neg, Real.exp_neg, ← div_eq_mul_inv]
            exact div_lt_div_of_pos_left (by norm_num) (by norm_num) htaylor
          have h3 : y ^ 2 * Real.exp ((x ^ 2 - y ^ 2) / 2) < (627 / 100 : ℝ) / (10428 / 1000 : ℝ) :=
            lt_of_le_of_lt h1 h2
          have h4 : y ^ 2 * (Real.sqrt (2 * Real.pi) * Real.exp ((x ^ 2 - y ^ 2) / 2)) =
              Real.sqrt (2 * Real.pi) * (y ^ 2 * Real.exp ((x ^ 2 - y ^ 2) / 2)) := by ring
          rw [h4]
          nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos ((x ^ 2 - y ^ 2) / 2)]
        rw [lt_div_iff₀ (by positivity)]
        linarith
      -- Triangle inequality: ‖H(w)‖ ≥ ‖H(-w)‖ - ‖√(2π) exp(w²/2)‖ > 0.03 / y² ≥ 0.03 / 169 > 1.7e-4
      have htri : ‖H_complex (-w)‖ - ‖(Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)‖ ≤
          ‖H_complex w‖ := by
        have h := norm_add_le (H_complex w) (-((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)))
        have heq : H_complex w + -((Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (w ^ 2 / 2)) =
            -H_complex (-w) := by linear_combination hrefl
        rw [heq, norm_neg, norm_neg] at h
        linarith
      have h03 : (17 / 100000 : ℝ) < (3 / 100 : ℝ) / y ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hdiff : (3 / 100 : ℝ) / y ^ 2 = (154 / 100 : ℝ) / y ^ 2 - (151 / 100 : ℝ) / y ^ 2 := by ring
      linarith

set_option maxHeartbeats 800000 in
/-- Lemma `lem:gaussian` (contour rotation via ray homotopy):\n    for `c² = γ` with `c.re > 0` and `|c.im| < c.re`,\n    `c * ∫₀^∞ exp(-z u - γ u² / 2) du = H_complex (z / c)`. -/
theorem gaussian_contour_rotation {z γ c : ℂ} (hc2 : c ^ 2 = γ) (hcre : 0 < c.re)
    (hcim : |c.im| < c.re) :
    c * ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) =
      H_complex (z / c) := by
  have hc_ne : c ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hcre; exact lt_irrefl 0 hcre
  let w : ℂ := z / c
  let a : ℝ → ℂ := fun θ => ((1 - θ : ℝ) : ℂ) + (θ : ℂ) * c
  have ha_re_sq_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < (a θ ^ 2).re := by
    intro θ hθ
    have hare : (a θ).re = (1 - θ) + θ * c.re := by
      dsimp [a]; simp [Complex.mul_re]
    have haim : (a θ).im = θ * c.im := by
      dsimp [a]; simp [Complex.mul_im]
    have hsq : (a θ ^ 2).re = (a θ).re ^ 2 - (a θ).im ^ 2 := by
      rw [pow_two, Complex.mul_re]; ring
    rw [hsq, hare, haim]
    have h1 : 0 < (1 - θ) + θ * c.re := by
      by_cases hθ0 : θ = 0
      · subst hθ0; norm_num
      · have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        nlinarith [hθ.2, mul_pos hθpos hcre]
    have h2 : |θ * c.im| < (1 - θ) + θ * c.re := by
      rw [abs_mul, abs_of_nonneg hθ.1]
      by_cases hθ0 : θ = 0
      · subst hθ0; simp
      · have hθpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
        nlinarith [hθ.2]
    have ⟨h2l, h2r⟩ := abs_lt.mp h2
    nlinarith
  let F : ℝ → ℝ → ℂ := fun θ t =>
    a θ * Complex.exp (-(a θ * (t : ℂ)) ^ 2 / 2 - w * (a θ * (t : ℂ)))
  let F' : ℝ → ℝ → ℂ := fun θ t =>
    (c - 1) * (1 + (-(a θ * (t : ℂ)) - w) * (a θ * (t : ℂ))) *
      Complex.exp (-(a θ * (t : ℂ)) ^ 2 / 2 - w * (a θ * (t : ℂ)))
  let J : ℝ → ℂ := fun θ => ∫ t in Set.Ioi (0 : ℝ), F θ t
  have hnorm_exp_a : ∀ (θ t : ℝ),
      ‖Complex.exp (-(a θ * (t : ℂ)) ^ 2 / 2 - w * (a θ * (t : ℂ)))‖ =
        Real.exp (-(a θ ^ 2).re / 2 * t ^ 2 - (w * a θ).re * t) := by
    intro θ t
    rw [Complex.norm_exp]
    congr 1
    have h1 : -(a θ * (t : ℂ)) ^ 2 / 2 - w * (a θ * (t : ℂ)) =
        (-(a θ ^ 2) / 2) * ((t ^ 2 : ℝ) : ℂ) - (w * a θ) * (t : ℂ) := by
      push_cast; ring
    rw [h1]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hF_int : ∀ θ : ℝ, 0 < (a θ ^ 2).re → MeasureTheory.IntegrableOn (F θ) (Set.Ioi 0) := by
    intro θ hpos
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => ‖a θ‖ * Real.exp (-(a θ ^ 2).re / 2 * t ^ 2 + (-(w * a θ).re) * t))
        (Set.Ioi 0) := by
      have h := ((integrable_poly_exp_neg_mul_sq (a := (a θ ^ 2).re / 2) (b := -(w * a θ).re)
        (by linarith) 0).const_mul ‖a θ‖).integrableOn (s := Set.Ioi 0)
      refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only; rw [pow_zero, one_mul]; congr 2; ring
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · dsimp [F]
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((((continuous_const.mul Complex.continuous_ofReal).pow 2).neg.div_const 2).sub
          (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))))).aestronglyMeasurable
    · dsimp [F]
      rw [norm_mul, hnorm_exp_a]
      apply le_of_eq; congr 1; congr 1; ring
  have hJ_deriv : ∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt J 0 θ₀ := by
    intro θ₀ hθ₀
    let m₀ : ℝ := (a θ₀ ^ 2).re / 2
    have hm₀ : 0 < m₀ := by dsimp [m₀]; linarith [ha_re_sq_pos θ₀ hθ₀]
    let M₀ : ℝ := ‖w * a θ₀‖ + 1
    let A₀ : ℝ := ‖a θ₀‖ + 1
    let s : Set ℝ := {θ : ℝ | m₀ < (a θ ^ 2).re ∧ ‖w * a θ‖ < M₀ ∧ ‖a θ‖ < A₀}
    have ha_cont : Continuous a := by
      dsimp [a]
      exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hs_open : IsOpen s :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp (ha_cont.pow 2))).inter
        ((isOpen_lt ((continuous_const.mul ha_cont).norm) continuous_const).inter
          (isOpen_lt ha_cont.norm continuous_const))
    have hθ₀_mem : θ₀ ∈ s := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [m₀]; linarith [ha_re_sq_pos θ₀ hθ₀]
      · dsimp [M₀]; linarith
      · dsimp [A₀]; linarith
    have hs_nhds : s ∈ nhds θ₀ := hs_open.mem_nhds hθ₀_mem
    let bound : ℝ → ℝ := fun t =>
      ‖c - 1‖ * (1 + A₀ ^ 2 * |t| ^ 2 + ‖w‖ * A₀ * |t|) *
        Real.exp (-m₀ / 2 * t ^ 2 + M₀ * t)
    have hbound_int : MeasureTheory.IntegrableOn bound (Set.Ioi 0) := by
      have h0 := (integrable_poly_exp_neg_mul_sq (a := m₀ / 2) (b := M₀) (by linarith) 0).integrableOn (s := Set.Ioi 0)
      have h1 := (integrable_poly_exp_neg_mul_sq (a := m₀ / 2) (b := M₀) (by linarith) 1).integrableOn (s := Set.Ioi 0)
      have h2 := (integrable_poly_exp_neg_mul_sq (a := m₀ / 2) (b := M₀) (by linarith) 2).integrableOn (s := Set.Ioi 0)
      have hsum := ((h0.const_mul (‖c - 1‖)).add (h2.const_mul (‖c - 1‖ * A₀ ^ 2))).add
        (h1.const_mul (‖c - 1‖ * (‖w‖ * A₀)))
      refine MeasureTheory.IntegrableOn.congr_fun hsum (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply, bound, pow_zero, one_mul, pow_one]
      rw [show -(m₀ / 2) = -m₀ / 2 by ring]
      ring
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := θ₀) (s := s) (bound := bound)
      hs_nhds
      (by
        filter_upwards [hs_nhds] with θ hθ
        exact (hF_int θ (lt_trans hm₀ hθ.1)).aestronglyMeasurable)
      (hF_int θ₀ (ha_re_sq_pos θ₀ hθ₀))
      (by
        dsimp [F']
        exact ((continuous_const.mul (continuous_const.add
          (((continuous_const.mul Complex.continuous_ofReal).neg.sub continuous_const).mul
            (continuous_const.mul Complex.continuous_ofReal)))).mul
          (Complex.continuous_exp.comp
            ((((continuous_const.mul Complex.continuous_ofReal).pow 2).neg.div_const 2).sub
              (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))))).aestronglyMeasurable)
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        intro θ hθ
        dsimp [F', bound]
        rw [norm_mul, norm_mul, hnorm_exp_a]
        have hpoly : ‖1 + (-(a θ * (t : ℂ)) - w) * (a θ * (t : ℂ))‖ ≤
            1 + A₀ ^ 2 * |t| ^ 2 + ‖w‖ * A₀ * |t| := by
          have h1 : ‖1 + (-(a θ * (t : ℂ)) - w) * (a θ * (t : ℂ))‖ ≤
              ‖(1 : ℂ)‖ + ‖(-(a θ * (t : ℂ)) - w) * (a θ * (t : ℂ))‖ := norm_add_le _ _
          have h2 : ‖(-(a θ * (t : ℂ)) - w) * (a θ * (t : ℂ))‖ ≤
              (‖a θ‖ * |t| + ‖w‖) * (‖a θ‖ * |t|) := by
            rw [norm_mul]
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · calc
                ‖-(a θ * (t : ℂ)) - w‖ ≤ ‖-(a θ * (t : ℂ))‖ + ‖w‖ := norm_sub_le _ _
                _ = ‖a θ‖ * |t| + ‖w‖ := by
                  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hA : ‖a θ‖ ≤ A₀ := hθ.2.2.le
          have hA0 : 0 ≤ A₀ := le_trans (norm_nonneg _) hA
          have h3 : (‖a θ‖ * |t| + ‖w‖) * (‖a θ‖ * |t|) ≤ A₀ ^ 2 * |t| ^ 2 + ‖w‖ * A₀ * |t| := by
            have hAt : ‖a θ‖ * |t| ≤ A₀ * |t| := mul_le_mul_of_nonneg_right hA (abs_nonneg t)
            have hmul := mul_le_mul (add_le_add_right hAt ‖w‖) hAt (by positivity) (by positivity)
            linarith [show (A₀ * |t| + ‖w‖) * (A₀ * |t|) = A₀ ^ 2 * |t| ^ 2 + ‖w‖ * A₀ * |t| by ring]
          rw [norm_one] at h1
          linarith
        have hexp_le : Real.exp (-(a θ ^ 2).re / 2 * t ^ 2 - (w * a θ).re * t) ≤
            Real.exp (-m₀ / 2 * t ^ 2 + M₀ * t) := by
          apply Real.exp_le_exp.mpr
          have hre_le : -(w * a θ).re ≤ M₀ := by
            have := neg_le_abs (w * a θ).re
            have := Complex.abs_re_le_norm (w * a θ)
            linarith [hθ.2.1]
          have ht0 : 0 ≤ t := le_of_lt ht
          nlinarith [hθ.1, sq_nonneg t]
        have hmul1 := mul_le_mul_of_nonneg_left hpoly (norm_nonneg (c - 1))
        have hmul2 := mul_le_mul hmul1 hexp_le (Real.exp_pos _).le (by positivity)
        linarith)
      hbound_int
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
        intro θ _
        dsimp [F, F']
        have ha_d : HasDerivAt a (c - 1) θ := by
          dsimp [a]
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) θ := by
            change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) θ
            exact Complex.ofRealCLM.hasDerivAt
          have h1 : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ)) (-1 : ℂ) θ := by
            have heq : (fun u : ℝ => ((1 - u : ℝ) : ℂ)) = fun u : ℝ => (1 : ℂ) - (u : ℂ) := by
              ext u; push_cast; rfl
            rw [heq]
            exact hof.const_sub (1 : ℂ)
          have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * c) c θ := by
            simpa using hof.mul_const c
          refine (h1.add h2).congr_deriv ?_; ring
        have harg : HasDerivAt (fun u : ℝ => -(a u * (t : ℂ)) ^ 2 / 2 - w * (a u * (t : ℂ)))
            ((-(a θ * (t : ℂ)) - w) * ((c - 1) * (t : ℂ))) θ := by
          have hat := ha_d.mul_const (t : ℂ)
          refine ((((hat.pow 2).neg).div_const 2).sub (hat.const_mul w)).congr_deriv ?_; ring
        refine (ha_d.mul harg.cexp).congr_deriv ?_; ring)
    -- Show `∫ t in Ioi 0, F' θ₀ t = 0` by FTC on `G(t) = (c - 1) * t * exp(...)`
    have hzero : ∫ t in Set.Ioi (0 : ℝ), F' θ₀ t = 0 := by
      let G : ℝ → ℂ := fun t =>
        (c - 1) * (t : ℂ) * Complex.exp (-(a θ₀ * (t : ℂ)) ^ 2 / 2 - w * (a θ₀ * (t : ℂ)))
      have hG_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (F' θ₀ t) t := by
        intro t _
        dsimp [G, F']
        have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
          change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
          exact Complex.ofRealCLM.hasDerivAt
        have harg : HasDerivAt (fun u : ℝ => -(a θ₀ * (u : ℂ)) ^ 2 / 2 - w * (a θ₀ * (u : ℂ)))
            ((-(a θ₀ * (t : ℂ)) - w) * a θ₀) t := by
          have hat : HasDerivAt (fun u : ℝ => a θ₀ * (u : ℂ)) (a θ₀) t := by
            simpa using hof.const_mul (a θ₀)
          refine ((((hat.pow 2).neg).div_const 2).sub (hat.const_mul w)).congr_deriv ?_; ring
        refine ((hof.const_mul (c - 1)).mul harg.cexp).congr_deriv ?_; ring
      have hG_top : Filter.Tendsto G Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdom0 : Filter.Tendsto
            (fun t : ℝ => ‖c - 1‖ * (1 + 4 / (a θ₀ ^ 2).re) *
              Real.exp (-(a θ₀ ^ 2).re / 4 * t ^ 2 - (w * a θ₀).re * t))
            Filter.atTop (nhds 0) := by
          have hexp0 : Filter.Tendsto
              (fun t : ℝ => Real.exp (-(a θ₀ ^ 2).re / 4 * t ^ 2 - (w * a θ₀).re * t))
              Filter.atTop (nhds 0) := by
            refine Real.tendsto_exp_atBot.comp ?_
            have hpos := ha_re_sq_pos θ₀ hθ₀
            refine Filter.tendsto_atBot_mono' Filter.atTop ?_
              (Filter.Tendsto.const_mul_atTop_of_neg
                (show -(a θ₀ ^ 2).re / 8 < 0 by linarith) Filter.tendsto_id)
            filter_upwards [Filter.eventually_ge_atTop
              (8 * |(w * a θ₀).re| / (a θ₀ ^ 2).re + 1)] with t ht
            have h1 : -(w * a θ₀).re * t ≤ |(w * a θ₀).re| * t := by
              have ht0 : 0 ≤ t := by
                have : 0 ≤ 8 * |(w * a θ₀).re| / (a θ₀ ^ 2).re := by positivity
                linarith
              nlinarith [neg_le_abs (w * a θ₀).re]
            have h2 : 8 * |(w * a θ₀).re| ≤ (a θ₀ ^ 2).re * t := by
              have := (div_le_iff₀ hpos).mp (show 8 * |(w * a θ₀).re| / (a θ₀ ^ 2).re ≤ t by linarith)
              linarith
            change -(a θ₀ ^ 2).re / 4 * t ^ 2 - (w * a θ₀).re * t ≤ -(a θ₀ ^ 2).re / 8 * t
            have ht1 : 1 ≤ t := by
              have : 0 ≤ 8 * |(w * a θ₀).re| / (a θ₀ ^ 2).re := by positivity
              linarith
            have h3 : (a θ₀ ^ 2).re / 8 * t ≤ (a θ₀ ^ 2).re / 8 * t ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
            have h4 : |(w * a θ₀).re| * t ≤ (a θ₀ ^ 2).re / 8 * t ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ t by linarith)
              linarith
            linarith
          have hmul := hexp0.const_mul (‖c - 1‖ * (1 + 4 / (a θ₀ ^ 2).re))
          rw [mul_zero] at hmul
          exact hmul
        refine squeeze_zero_norm' ?_ hdom0
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp [G]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hnorm_exp_a]
        have hpos := ha_re_sq_pos θ₀ hθ₀
        have ht_le : t ≤ (1 + 4 / (a θ₀ ^ 2).re) * Real.exp ((a θ₀ ^ 2).re / 4 * t ^ 2) := by
          have h1 : 1 + (a θ₀ ^ 2).re / 4 * t ^ 2 ≤ Real.exp ((a θ₀ ^ 2).re / 4 * t ^ 2) := by
            linarith [Real.add_one_le_exp ((a θ₀ ^ 2).re / 4 * t ^ 2)]
          have h2 : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
          have h3 : 1 + t ^ 2 ≤ (1 + 4 / (a θ₀ ^ 2).re) * (1 + (a θ₀ ^ 2).re / 4 * t ^ 2) := by
            have hdiff : (1 + 4 / (a θ₀ ^ 2).re) * (1 + (a θ₀ ^ 2).re / 4 * t ^ 2) - (1 + t ^ 2) =
                4 / (a θ₀ ^ 2).re + (a θ₀ ^ 2).re / 4 * t ^ 2 := by
              field_simp [hpos.ne']; ring
            have hnn : 0 ≤ 4 / (a θ₀ ^ 2).re + (a θ₀ ^ 2).re / 4 * t ^ 2 := by positivity
            linarith
          nlinarith [show (0 : ℝ) ≤ 1 + 4 / (a θ₀ ^ 2).re by positivity]
        calc
          ‖c - 1‖ * t * Real.exp (-(a θ₀ ^ 2).re / 2 * t ^ 2 - (w * a θ₀).re * t)
            ≤ ‖c - 1‖ * ((1 + 4 / (a θ₀ ^ 2).re) * Real.exp ((a θ₀ ^ 2).re / 4 * t ^ 2)) *
                Real.exp (-(a θ₀ ^ 2).re / 2 * t ^ 2 - (w * a θ₀).re * t) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)) (Real.exp_pos _).le
          _ = ‖c - 1‖ * (1 + 4 / (a θ₀ ^ 2).re) *
                Real.exp (-(a θ₀ ^ 2).re / 4 * t ^ 2 - (w * a θ₀).re * t) := by
              rw [← mul_assoc ‖c - 1‖, mul_assoc (‖c - 1‖ * (1 + 4 / (a θ₀ ^ 2).re)), ← Real.exp_add]
              congr 2; ring
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hleib.1 hG_top
      rw [hftc]; dsimp [G]; simp
    rw [hzero] at hleib
    exact hleib.2
  have hJ_eq : J 1 = J 0 := const_of_hasDerivAt_zero_Icc zero_le_one hJ_deriv
  have hJ0 : J 0 = H_complex w := by
    have ha0 : a 0 = 1 := by dsimp [a]; simp
    dsimp [J, F, H_complex]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [ha0, one_mul, one_mul]
  have hJ1 : J 1 = c * ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) := by
    have ha1 : a 1 = c := by dsimp [a]; simp
    dsimp [J, F]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [ha1]
    congr 2
    have hwc : w * c = z := div_mul_cancel₀ z hc_ne
    linear_combination -(u : ℂ) ^ 2 / 2 * hc2 - (u : ℂ) * hwc
  rw [← hJ1, hJ_eq, hJ0]

/-- Elementary existence of principal square root `c` of `γ` with `0.599 ≤ Re(γ)` and `‖γ‖ ≤ 1`. -/
theorem complex_principal_sqrt_exists {γ : ℂ} (hre : (599 / 1000 : ℝ) ≤ γ.re)
    (hnorm : ‖γ‖ ≤ 1) :
    ∃ c : ℂ, c ^ 2 = γ ∧ 0 < c.re ∧ ‖c‖ ≤ 1 ∧ |c.im| ≤ (501 / 1000 : ℝ) * c.re := by
  let r : ℝ := ‖γ‖
  have hr_ge : γ.re ≤ r := Complex.re_le_norm γ
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans hre hr_ge)
  have hsq_r : r ^ 2 = γ.re ^ 2 + γ.im ^ 2 := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let a : ℝ := Real.sqrt ((r + γ.re) / 2)
  let b : ℝ := if 0 ≤ γ.im then Real.sqrt ((r - γ.re) / 2) else -Real.sqrt ((r - γ.re) / 2)
  refine ⟨⟨a, b⟩, ?_, ?_, ?_, ?_⟩
  · have ha2 : a ^ 2 = (r + γ.re) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (r - γ.re) / 2 := by
      dsimp [b]; split_ifs <;> [exact Real.sq_sqrt (by linarith); (rw [neg_sq]; exact Real.sq_sqrt (by linarith))]
    have hab : 2 * (a * b) = γ.im := by
      have hprod : a * Real.sqrt ((r - γ.re) / 2) = |γ.im| / 2 := by
        dsimp [a]
        rw [← Real.sqrt_mul (by linarith)]
        have hident : (r + γ.re) / 2 * ((r - γ.re) / 2) = (|γ.im| / 2) ^ 2 := by
          rw [div_pow, sq_abs]; nlinarith [hsq_r]
        rw [hident, Real.sqrt_sq (by positivity)]
      dsimp [b]
      split_ifs with h
      · rw [hprod, abs_of_nonneg h]; ring
      · push Not at h
        rw [mul_neg, hprod, abs_of_neg h]; ring
    apply Complex.ext
    · rw [pow_two, Complex.mul_re]; dsimp; linarith
    · rw [pow_two, Complex.mul_im]; dsimp; linarith
  · dsimp [a]; exact Real.sqrt_pos.mpr (by linarith)
  · have ha2 : a ^ 2 = (r + γ.re) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (r - γ.re) / 2 := by
      dsimp [b]; split_ifs <;> [exact Real.sq_sqrt (by linarith); (rw [neg_sq]; exact Real.sq_sqrt (by linarith))]
    have hnorm2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = r := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp; linarith
    nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]
  · have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = (r + γ.re) / 2 := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (r - γ.re) / 2 := by
      dsimp [b]; split_ifs <;> [exact Real.sq_sqrt (by linarith); (rw [neg_sq]; exact Real.sq_sqrt (by linarith))]
    have hsq_le : b ^ 2 ≤ ((501 / 1000 : ℝ) * a) ^ 2 := by
      rw [mul_pow, ha2, hb2]
      nlinarith
    nlinarith [abs_nonneg b, sq_abs b]

/-- Complete unconditional Lemma `lem:gaussian`:\n    for `Re(z) ≥ 0`, `‖z‖ ≤ 10`, `Re(γ) ≥ 0.599`, `‖γ‖ ≤ 1`,\n    `1.6e-4 < ‖∫₀^6 exp(-z u - γ u² / 2) du‖`. -/
theorem lem_gaussian_complete {z γ : ℂ} (hzre : 0 ≤ z.re) (hznorm : ‖z‖ ≤ 10)
    (hγre : (599 / 1000 : ℝ) ≤ γ.re) (hγnorm : ‖γ‖ ≤ 1) :
    (16 / 100000 : ℝ) <
      ‖∫ u in (0 : ℝ)..6, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ := by
  obtain ⟨c, hc2, hcre, hcnorm, hcim⟩ := complex_principal_sqrt_exists hγre hγnorm
  have hcim_lt : |c.im| < c.re := by linarith
  have hrot := gaussian_contour_rotation (z := z) hc2 hcre hcim_lt
  let w : ℂ := z / c
  have hc_ne : c ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hcre; exact lt_irrefl 0 hcre
  have hc_norm_ge : (599 / 1000 : ℝ) ≤ ‖c‖ ^ 2 := by
    have : ‖c‖ ^ 2 = ‖γ‖ := by rw [← norm_pow, hc2]
    linarith [Complex.re_le_norm γ]
  have hw_norm : ‖w‖ ≤ 13 := by
    dsimp [w]
    rw [norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr hc_ne)]
    nlinarith [norm_nonneg c]
  -- Lower bound ‖H_complex w‖ > 1.7e-4 across both half-planes
  have hH_gt : (17 / 100000 : ℝ) < ‖H_complex w‖ := by
    by_cases hwre : 0 ≤ w.re
    · linarith [H_complex_right_half_plane_lower hwre hw_norm]
    · push Not at hwre
      have hwc_re : 0 ≤ (w * c).re := by
        have : w * c = z := div_mul_cancel₀ z hc_ne
        rw [this]; exact hzre
      rw [Complex.mul_re] at hwc_re
      -- Since w.re < 0 and c.re > 0, we have (-w.re) * c.re ≤ -(w.im * c.im) ≤ |w.im| * |c.im| ≤ 0.501 * |w.im| * c.re
      have hslope : -w.re ≤ (501 / 1000 : ℝ) * |w.im| := by
        have h1 : -(w.im * c.im) ≤ |w.im| * |c.im| := by
          rw [← abs_mul]; exact neg_le_abs _
        have h2 : |w.im| * |c.im| ≤ |w.im| * ((501 / 1000 : ℝ) * c.re) :=
          mul_le_mul_of_nonneg_left hcim (abs_nonneg _)
        nlinarith
      by_cases hwim : 0 ≤ w.im
      · have hw_eq : (⟨-(-w.re), w.im⟩ : ℂ) = w := by apply Complex.ext <;> simp
        have hleft := H_complex_left_half_plane_lower (x := -w.re) (y := w.im)
          (by linarith) hwim (by rw [hw_eq]; exact hw_norm)
          (by rwa [abs_of_nonneg hwim] at hslope)
        rwa [hw_eq] at hleft
      · push Not at hwim
        have hw_eq : (⟨-(-w.re), -w.im⟩ : ℂ) = starRingEnd ℂ w := by
          apply Complex.ext <;> simp
        have hleft := H_complex_left_half_plane_lower (x := -w.re) (y := -w.im)
          (by linarith) (by linarith) (by rw [hw_eq, Complex.norm_conj]; exact hw_norm)
          (by rwa [abs_of_neg hwim] at hslope)
        rw [hw_eq, H_complex_conj, Complex.norm_conj] at hleft
        exact hleft
  -- Full half-line integral has modulus > 1.7e-4 since ‖c‖ ≤ 1
  have hfull_gt : (17 / 100000 : ℝ) <
      ‖∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ := by
    have hnorm_rot : ‖c‖ * ‖∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ =
        ‖H_complex w‖ := by
      rw [← norm_mul, hrot]
    nlinarith [norm_nonneg (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2))]
  -- Split `∫₀^∞ = ∫₀^6 + ∫_6^∞` and apply `H_complex_tail_bound`
  have hint_full : MeasureTheory.IntegrableOn
      (fun u : ℝ => Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-(599 / 2000 : ℝ) * u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by norm_num)).integrableOn
    refine hdom.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).sub
          ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Complex.norm_exp]
      have hre : (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2).re = -z.re * u - γ.re * u ^ 2 / 2 := by
        rw [← Complex.ofReal_pow]
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre]
      exact Real.exp_le_exp.mpr (by nlinarith [le_of_lt (Set.mem_Ioi.mp hu), sq_nonneg u])
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)) =
      (∫ u in (0 : ℝ)..6, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)) +
        (∫ u in Set.Ioi (6 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have htail := H_complex_tail_bound (z := z) (γ := γ) (c := 599 / 1000) (T := 6)
    hzre (by norm_num) hγre (by norm_num)
  have htail_lt : Real.exp (-(599 / 1000 : ℝ) * 6 ^ 2 / 2) / ((599 / 1000 : ℝ) * 6) < 6 / 1000000 := by
    have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he10 : (22026 : ℝ) < Real.exp 10 := by
      have hpow : Real.exp 10 = Real.exp 1 ^ 10 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hpow]
      have h1 : (271828 / 100000 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have h2 : (22026 : ℝ) < (271828 / 100000 : ℝ) ^ 10 := by norm_num
      linarith
    have he_rem : (2167 / 1000 : ℝ) < Real.exp (782 / 1000 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 782 / 1000 by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have he_tot : (47730 : ℝ) < Real.exp ((599 / 1000 : ℝ) * 6 ^ 2 / 2) := by
      have hsp : Real.exp ((599 / 1000 : ℝ) * 6 ^ 2 / 2) =
          Real.exp 10 * Real.exp (782 / 1000 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsp]
      nlinarith [Real.exp_pos (10 : ℝ), Real.exp_pos (782 / 1000 : ℝ)]
    have hneg_eq : -(599 / 1000 : ℝ) * 6 ^ 2 / 2 = -((599 / 1000 : ℝ) * 6 ^ 2 / 2) := by ring
    rw [hneg_eq, Real.exp_neg, div_lt_iff₀ (by norm_num)]
    have hinv : (Real.exp ((599 / 1000 : ℝ) * 6 ^ 2 / 2))⁻¹ < (47730 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) he_tot
    linarith
  have htri : ‖∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ ≤
      ‖∫ u in (0 : ℝ)..6, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ +
        ‖∫ u in Set.Ioi (6 : ℝ), Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  linarith

#print axioms H_complex_reflection
#print axioms H_complex_left_half_plane_lower
#print axioms gaussian_contour_rotation
#print axioms complex_principal_sqrt_exists
#print axioms lem_gaussian_complete

/-! ### Complex Logarithm Remainders, Centered Product Stability, and Cluster Radial Extension -/

/-- Exact quadratic remainder for `Complex.log (1 - w)` on the open unit disk `‖w‖ < 1`:
    `1 - w = exp(-w + E)` with `‖E‖ ≤ ‖w‖^2 / (2 * (1 - ‖w‖))`. -/
theorem complex_log_one_sub_quadratic {w : ℂ} (hw : ‖w‖ < 1) :
    (1 : ℂ) - w = Complex.exp (-w + (Complex.log ((1 : ℂ) - w) + w)) ∧
      ‖Complex.log ((1 : ℂ) - w) + w‖ ≤ ‖w‖ ^ 2 / (2 * (1 - ‖w‖)) := by
  have h1w_re : 0 < ((1 : ℂ) - w).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm w]
  have h1w_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at h1w_re; exact lt_irrefl 0 h1w_re
  have hexp : (1 : ℂ) - w = Complex.exp (-w + (Complex.log ((1 : ℂ) - w) + w)) := by
    have hsimp : -w + (Complex.log ((1 : ℂ) - w) + w) = Complex.log ((1 : ℂ) - w) := by ring
    rw [hsimp, Complex.exp_log h1w_ne]
  refine ⟨hexp, ?_⟩
  let g : ℝ → ℂ := fun s => Complex.log ((1 : ℂ) - (s : ℂ) * w) + (s : ℂ) * w
  let g' : ℝ → ℂ := fun s => -(s : ℂ) * w ^ 2 / ((1 : ℂ) - (s : ℂ) * w)
  have hden_ge : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 1 - ‖w‖ ≤ ‖(1 : ℂ) - (s : ℂ) * w‖ := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hsw : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg w, hs.2]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (s : ℂ) * w‖ + ‖(s : ℂ) * w‖ := by
      simpa using norm_le_norm_sub_add (1 : ℂ) ((s : ℂ) * w)
    rw [norm_one] at htri
    linarith
  have hden_ne : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (1 : ℂ) - (s : ℂ) * w ≠ 0 := by
    intro s hs h0
    have h := hden_ge s hs
    rw [h0, norm_zero] at h
    linarith
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hslit : (1 : ℂ) - (s : ℂ) * w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hre : s * w.re ≤ ‖w‖ := by
        have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
        nlinarith [hs.1, hs.2, norm_nonneg w]
      linarith
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasDerivAt
    have hlinC : HasDerivAt (fun z : ℂ => (1 : ℂ) - z * w) (-w) (s : ℂ) := by
      convert (hasDerivAt_const (s : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id' (s : ℂ)).mul_const w) using 1
      ring
    have hlogC : HasDerivAt (fun z : ℂ => Complex.log ((1 : ℂ) - z * w))
        (((1 : ℂ) - (s : ℂ) * w)⁻¹ * (-w)) (s : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (s : ℂ) hlinC
    have hlog : HasDerivAt (fun u : ℝ => Complex.log ((1 : ℂ) - (u : ℂ) * w))
        (((1 : ℂ) - (s : ℂ) * w)⁻¹ * (-w)) s :=
      hlogC.comp_ofReal
    have htot := hlog.add (h1.mul_const w)
    have hne : (1 : ℂ) - (s : ℂ) * w ≠ 0 := hden_ne s (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hs)
    convert htot using 1
    dsimp [g']
    field_simp [hne]
    ring
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    have hnum : Continuous (fun s : ℝ => -(s : ℂ) * w ^ 2) :=
      (Complex.continuous_ofReal.neg).mul continuous_const
    have hden : Continuous (fun s : ℝ => (1 : ℂ) - (s : ℂ) * w) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact hnum.continuousOn.div hden.continuousOn hden_ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg1 : g 1 = Complex.log ((1 : ℂ) - w) + w := by dsimp [g]; simp
  rw [hg0, hg1, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖g' s‖ ≤ s * (‖w‖ ^ 2 / (1 - ‖w‖)) := by
    intro s hs
    have hs_u : s ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨le_of_lt hs.1, hs.2⟩
    have hden := hden_ge s hs_u
    dsimp [g']
    rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs.1),
      norm_pow]
    have hpos1 : 0 < 1 - ‖w‖ := by linarith
    have hpos2 : 0 < ‖(1 : ℂ) - (s : ℂ) * w‖ := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hpos2 hpos1]
    exact mul_le_mul_of_nonneg_left hden (mul_nonneg (le_of_lt hs.1) (sq_nonneg ‖w‖))
  have hle : ‖∫ s in (0 : ℝ)..1, g' s‖ ≤ ∫ s in (0 : ℝ)..1, s * (‖w‖ ^ 2 / (1 - ‖w‖)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall hbound)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
  have hint_rhs : (∫ s in (0 : ℝ)..1, s * (‖w‖ ^ 2 / (1 - ‖w‖))) =
      ‖w‖ ^ 2 / (2 * (1 - ‖w‖)) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    have hne1 : 1 - ‖w‖ ≠ 0 := by linarith
    field_simp [hne1]
    ring
  exact hle.trans_eq hint_rhs

/-- Exact cubic remainder for `Complex.log (1 - w)` on the open unit disk `‖w‖ < 1`:
    `1 - w = exp(-w - w^2 / 2 + E)` with `‖E‖ ≤ ‖w‖^3 / (3 * (1 - ‖w‖))`. -/
theorem complex_log_one_sub_cubic {w : ℂ} (hw : ‖w‖ < 1) :
    (1 : ℂ) - w = Complex.exp (-w - w ^ 2 / 2 + (Complex.log ((1 : ℂ) - w) + w + w ^ 2 / 2)) ∧
      ‖Complex.log ((1 : ℂ) - w) + w + w ^ 2 / 2‖ ≤ ‖w‖ ^ 3 / (3 * (1 - ‖w‖)) := by
  have h1w_re : 0 < ((1 : ℂ) - w).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm w]
  have h1w_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at h1w_re; exact lt_irrefl 0 h1w_re
  have hexp : (1 : ℂ) - w =
      Complex.exp (-w - w ^ 2 / 2 + (Complex.log ((1 : ℂ) - w) + w + w ^ 2 / 2)) := by
    have hsimp : -w - w ^ 2 / 2 + (Complex.log ((1 : ℂ) - w) + w + w ^ 2 / 2) =
        Complex.log ((1 : ℂ) - w) := by ring
    rw [hsimp, Complex.exp_log h1w_ne]
  refine ⟨hexp, ?_⟩
  let g : ℝ → ℂ := fun s =>
    Complex.log ((1 : ℂ) - (s : ℂ) * w) + (s : ℂ) * w + (s : ℂ) ^ 2 * w ^ 2 / 2
  let g' : ℝ → ℂ := fun s => -(s : ℂ) ^ 2 * w ^ 3 / ((1 : ℂ) - (s : ℂ) * w)
  have hden_ge : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 1 - ‖w‖ ≤ ‖(1 : ℂ) - (s : ℂ) * w‖ := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hsw : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg w, hs.2]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (s : ℂ) * w‖ + ‖(s : ℂ) * w‖ := by
      simpa using norm_le_norm_sub_add (1 : ℂ) ((s : ℂ) * w)
    rw [norm_one] at htri
    linarith
  have hden_ne : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (1 : ℂ) - (s : ℂ) * w ≠ 0 := by
    intro s hs h0
    have h := hden_ge s hs
    rw [h0, norm_zero] at h
    linarith
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hslit : (1 : ℂ) - (s : ℂ) * w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hre : s * w.re ≤ ‖w‖ := by
        have h1 : w.re ≤ ‖w‖ := Complex.re_le_norm w
        nlinarith [hs.1, hs.2, norm_nonneg w]
      linarith
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) s
      exact Complex.ofRealCLM.hasDerivAt
    have hlinC : HasDerivAt (fun z : ℂ => (1 : ℂ) - z * w) (-w) (s : ℂ) := by
      convert (hasDerivAt_const (s : ℂ) (1 : ℂ)).fun_sub ((hasDerivAt_id' (s : ℂ)).mul_const w) using 1
      ring
    have hlogC : HasDerivAt (fun z : ℂ => Complex.log ((1 : ℂ) - z * w))
        (((1 : ℂ) - (s : ℂ) * w)⁻¹ * (-w)) (s : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log hslit).comp (s : ℂ) hlinC
    have hlog : HasDerivAt (fun u : ℝ => Complex.log ((1 : ℂ) - (u : ℂ) * w))
        (((1 : ℂ) - (s : ℂ) * w)⁻¹ * (-w)) s :=
      hlogC.comp_ofReal
    have hsq : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 * w ^ 2 / 2) ((s : ℂ) * w ^ 2) s := by
      convert (((h1.pow 2).mul_const (w ^ 2)).div_const (2 : ℂ)) using 1
      ring
    have htot := (hlog.add (h1.mul_const w)).add hsq
    have hne : (1 : ℂ) - (s : ℂ) * w ≠ 0 := hden_ne s (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact hs)
    convert htot using 1
    dsimp [g']
    field_simp [hne]
    ring
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    have hnum : Continuous (fun s : ℝ => -((s : ℂ) ^ 2) * w ^ 3) :=
      ((Complex.continuous_ofReal.pow 2).neg).mul continuous_const
    have hden : Continuous (fun s : ℝ => (1 : ℂ) - (s : ℂ) * w) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact hnum.continuousOn.div hden.continuousOn hden_ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg1 : g 1 = Complex.log ((1 : ℂ) - w) + w + w ^ 2 / 2 := by dsimp [g]; simp
  rw [hg0, hg1, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ‖g' s‖ ≤ s ^ 2 * (‖w‖ ^ 3 / (1 - ‖w‖)) := by
    intro s hs
    have hs_u : s ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨le_of_lt hs.1, hs.2⟩
    have hden := hden_ge s hs_u
    dsimp [g']
    rw [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hs.1), norm_pow]
    have hpos1 : 0 < 1 - ‖w‖ := by linarith
    have hpos2 : 0 < ‖(1 : ℂ) - (s : ℂ) * w‖ := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hpos2 hpos1]
    exact mul_le_mul_of_nonneg_left hden (mul_nonneg (sq_nonneg s) (pow_nonneg (norm_nonneg w) 3))
  have hle : ‖∫ s in (0 : ℝ)..1, g' s‖ ≤ ∫ s in (0 : ℝ)..1, s ^ 2 * (‖w‖ ^ 3 / (1 - ‖w‖)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall hbound)
      (((continuous_id.pow 2).mul continuous_const).intervalIntegrable 0 1)
  have hint_rhs : (∫ s in (0 : ℝ)..1, s ^ 2 * (‖w‖ ^ 3 / (1 - ‖w‖))) =
      ‖w‖ ^ 3 / (3 * (1 - ‖w‖)) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    have hne1 : 1 - ‖w‖ ≠ 0 := by linarith
    field_simp [hne1]
    norm_num
    ring
  exact hle.trans_eq hint_rhs

/-- Full Lemma `lem:small-proj` (part 3) and rescaled cubic exponential expansion:
    for `‖v k‖ ≤ r` and `0 ≤ r * t < 1`,
    `∏ k ∈ S, (1 - t * v k) = exp(-t * ∑ v k - t^2 / 2 * ∑ v k^2 + E)`
    with `‖E‖ ≤ r * t^3 / (3 * (1 - r * t)) * ∑ ‖v k‖^2`. -/
theorem product_complex_log_cubic {ι : Type*} (S : Finset ι) (v : ι → ℂ) (r t : ℝ)
    (_hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t < 1) (hv : ∀ k ∈ S, ‖v k‖ ≤ r) :
    ∃ E : ℂ,
      (∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)) =
        Complex.exp (-(t : ℂ) * (∑ k ∈ S, v k) -
          (t : ℂ) ^ 2 / 2 * (∑ k ∈ S, v k ^ 2) + E) ∧
      ‖E‖ ≤ r * t ^ 3 / (3 * (1 - r * t)) * (∑ k ∈ S, ‖v k‖ ^ 2) := by
  let E : ℂ := ∑ k ∈ S,
    (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k + ((t : ℂ) * v k) ^ 2 / 2)
  refine ⟨E, ?_, ?_⟩
  · have hfac : ∀ k ∈ S, (1 : ℂ) - (t : ℂ) * v k =
        Complex.exp (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
          (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k + ((t : ℂ) * v k) ^ 2 / 2)) := by
      intro k hk
      have htv : ‖(t : ℂ) * v k‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
        nlinarith [hv k hk]
      have h := (complex_log_one_sub_cubic htv).1
      convert h using 2
      ring
    calc
      ∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)
        = ∏ k ∈ S, Complex.exp (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
            (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2)) := Finset.prod_congr rfl hfac
      _ = Complex.exp (∑ k ∈ S, (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
            (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2))) := (Complex.exp_sum _ _).symm
      _ = Complex.exp (-(t : ℂ) * (∑ k ∈ S, v k) -
            (t : ℂ) ^ 2 / 2 * (∑ k ∈ S, v k ^ 2) + E) := by
          congr 1
          dsimp [E]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
          have hsq_eq :
              (∑ k ∈ S, ((t : ℂ) * v k) ^ 2 / 2) = ∑ k ∈ S, (t : ℂ) ^ 2 / 2 * v k ^ 2 := by
            apply Finset.sum_congr rfl
            intro k _
            ring
          rw [hsq_eq]
  · calc
      ‖E‖ ≤ ∑ k ∈ S,
          ‖Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k + ((t : ℂ) * v k) ^ 2 / 2‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ S, r * t ^ 3 / (3 * (1 - r * t)) * ‖v k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have htv_le : ‖(t : ℂ) * v k‖ ≤ r * t := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
          nlinarith [hv k hk]
        have htv : ‖(t : ℂ) * v k‖ < 1 := lt_of_le_of_lt htv_le hrt
        have hpt := (complex_log_one_sub_cubic htv).2
        have hnum : ‖(t : ℂ) * v k‖ ^ 3 ≤ r * t ^ 3 * ‖v k‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, mul_pow]
          have hv3 : ‖v k‖ ^ 3 ≤ r * ‖v k‖ ^ 2 := by
            have := hv k hk
            nlinarith [sq_nonneg ‖v k‖]
          nlinarith [pow_nonneg ht 3]
        have hpos1 : 0 < 3 * (1 - r * t) := by linarith
        have hpos2 : 0 < 3 * (1 - ‖(t : ℂ) * v k‖) := by linarith
        have hdiv : ‖(t : ℂ) * v k‖ ^ 3 / (3 * (1 - ‖(t : ℂ) * v k‖)) ≤
            r * t ^ 3 / (3 * (1 - r * t)) * ‖v k‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos2 hpos1]
          nlinarith [pow_nonneg (norm_nonneg ((t : ℂ) * v k)) 3]
        exact hpt.trans hdiv
      _ = r * t ^ 3 / (3 * (1 - r * t)) * (∑ k ∈ S, ‖v k‖ ^ 2) := by
        rw [← Finset.mul_sum]

/-- Local stability small-`t` centered exponential expansion (Lemma `lem:compact-local` on `[0, 1/20]`):
    when `∑ k ∈ S, (v k - p) = 0`, `1 - t * p ≠ 0`, and `‖t * (v k - p) / (1 - t * p)‖ ≤ ρ < 1`,
    `∏ k ∈ S, (1 - t * v k) = (1 - t * p)^|S| * exp(E)` with
    `‖E‖ ≤ t^2 * (∑ ‖v k - p‖^2) / (2 * ‖1 - t * p‖^2 * (1 - ρ))`. -/
theorem centered_product_small_t_bound {ι : Type*} (S : Finset ι) (v : ι → ℂ) (p : ℂ) (t ρ : ℝ)
    (ht : 0 ≤ t) (hρ1 : ρ < 1) (hp : (1 : ℂ) - (t : ℂ) * p ≠ 0)
    (hcenter : ∑ k ∈ S, (v k - p) = 0)
    (hw_le : ∀ k ∈ S, ‖(t : ℂ) * (v k - p) / ((1 : ℂ) - (t : ℂ) * p)‖ ≤ ρ) :
    ∃ E : ℂ,
      (∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)) =
        ((1 : ℂ) - (t : ℂ) * p) ^ S.card * Complex.exp E ∧
      ‖E‖ ≤ t ^ 2 * (∑ k ∈ S, ‖v k - p‖ ^ 2) /
        (2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - ρ)) := by
  let w : ι → ℂ := fun k => (t : ℂ) * (v k - p) / ((1 : ℂ) - (t : ℂ) * p)
  let E : ℂ := ∑ k ∈ S, (Complex.log ((1 : ℂ) - w k) + w k)
  have hsum_w : ∑ k ∈ S, w k = 0 := by
    dsimp [w]
    have hfac : ∑ k ∈ S, (t : ℂ) * (v k - p) / ((1 : ℂ) - (t : ℂ) * p) =
        ((t : ℂ) / ((1 : ℂ) - (t : ℂ) * p)) * ∑ k ∈ S, (v k - p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfac, hcenter, mul_zero]
  refine ⟨E, ?_, ?_⟩
  · have hsplit : ∀ k ∈ S, (1 : ℂ) - (t : ℂ) * v k =
        ((1 : ℂ) - (t : ℂ) * p) * ((1 : ℂ) - w k) := by
      intro k _
      dsimp [w]
      field_simp [hp]
      ring
    have hprod_w : (∏ k ∈ S, ((1 : ℂ) - w k)) = Complex.exp E := by
      have hfac : ∀ k ∈ S, (1 : ℂ) - w k =
          Complex.exp (-w k + (Complex.log ((1 : ℂ) - w k) + w k)) := by
        intro k hk
        exact (complex_log_one_sub_quadratic (lt_of_le_of_lt (hw_le k hk) hρ1)).1
      calc
        ∏ k ∈ S, ((1 : ℂ) - w k)
          = ∏ k ∈ S, Complex.exp (-w k + (Complex.log ((1 : ℂ) - w k) + w k)) :=
            Finset.prod_congr rfl hfac
        _ = Complex.exp (∑ k ∈ S, (-w k + (Complex.log ((1 : ℂ) - w k) + w k))) :=
            (Complex.exp_sum _ _).symm
        _ = Complex.exp E := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_w, neg_zero, zero_add]
    calc
      ∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * v k)
        = ∏ k ∈ S, (((1 : ℂ) - (t : ℂ) * p) * ((1 : ℂ) - w k)) :=
          Finset.prod_congr rfl hsplit
      _ = (∏ _k ∈ S, ((1 : ℂ) - (t : ℂ) * p)) * (∏ k ∈ S, ((1 : ℂ) - w k)) :=
          Finset.prod_mul_distrib
      _ = ((1 : ℂ) - (t : ℂ) * p) ^ S.card * Complex.exp E := by
          rw [Finset.prod_const, hprod_w]
  · calc
      ‖E‖ ≤ ∑ k ∈ S, ‖Complex.log ((1 : ℂ) - w k) + w k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S, t ^ 2 * ‖v k - p‖ ^ 2 /
            (2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - ρ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hwk_le : ‖w k‖ ≤ ρ := hw_le k hk
        have hwk : ‖w k‖ < 1 := lt_of_le_of_lt hwk_le hρ1
        have hpt := (complex_log_one_sub_quadratic hwk).2
        have hnorm_w : ‖w k‖ ^ 2 = t ^ 2 * ‖v k - p‖ ^ 2 / ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 := by
          dsimp [w]
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, div_pow, mul_pow]
        have hpos1 : 0 < 2 * (1 - ρ) := by linarith
        have hpos2 : 0 < 2 * (1 - ‖w k‖) := by linarith
        have hdiv : ‖w k‖ ^ 2 / (2 * (1 - ‖w k‖)) ≤ ‖w k‖ ^ 2 / (2 * (1 - ρ)) := by
          rw [div_le_div_iff₀ hpos2 hpos1]
          nlinarith [sq_nonneg ‖w k‖]
        have hrew : ‖w k‖ ^ 2 / (2 * (1 - ρ)) =
            t ^ 2 * ‖v k - p‖ ^ 2 / (2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - ρ)) := by
          rw [hnorm_w, div_div]
          congr 1; ring
        exact hpt.trans (hrew ▸ hdiv)
      _ = t ^ 2 * (∑ k ∈ S, ‖v k - p‖ ^ 2) /
            (2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - ρ)) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]

private theorem hasDerivAt_finset_prod_linear {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ℂ) (b : ι → ℂ) (θ : ℝ) :
    HasDerivAt (fun u : ℝ => ∏ k ∈ S, (a - (u : ℂ) * b k))
      (∑ j ∈ S, (-b j) * ∏ k ∈ S.erase j, (a - (θ : ℂ) * b k)) θ := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const θ (1 : ℂ)
  | @insert x s hx ih =>
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) θ := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) θ
      exact Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => a - (u : ℂ) * b x) (-b x) θ := by
      convert (hasDerivAt_const θ a).fun_sub (h1.mul_const (b x)) using 1
      ring
    have hmul := hlin.mul ih
    have hfn : (fun u : ℝ => ∏ k ∈ insert x s, (a - (u : ℂ) * b k)) =
        (fun u : ℝ => (a - (u : ℂ) * b x) * ∏ k ∈ s, (a - (u : ℂ) * b k)) := by
      ext u; exact Finset.prod_insert hx
    rw [hfn]
    convert hmul using 1
    rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hxj : x ≠ j := fun h => hx (h ▸ hj)
    have herase : (insert x s).erase j = insert x (s.erase j) := Finset.erase_insert_of_ne hxj
    have hx_not : x ∉ s.erase j := fun h => hx (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hx_not]
    ring

/-- Second-order interpolation stability for centered products (Lemma `lem:compact-local` for `t ≥ 1/20`):
    if `3 ≤ |S|`, `∑ k ∈ S, δ k = 0`, and `∑ k ∈ S, ‖1 - t * p - θ * t * δ k‖ ≤ |S| * M`
    for all `θ ∈ [0, 1]`, then
    `‖∏ k ∈ S, (1 - t * p - t * δ k) - (1 - t * p)^|S|‖ ≤ (1/2) * exp(2) * |S| * (∑ ‖δ k‖^2) * t^2 * M^(|S|-2)`. -/
theorem centered_product_interpolation_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (p : ℂ) (δ : ι → ℂ) (t M : ℝ)
    (hcard : 3 ≤ S.card) (hM : 0 ≤ M)
    (hcenter : ∑ k ∈ S, δ k = 0)
    (havg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∑ k ∈ S, ‖(1 : ℂ) - (t : ℂ) * p - (θ : ℂ) * ((t : ℂ) * δ k)‖) ≤ (S.card : ℝ) * M) :
    ‖(∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * p - (t : ℂ) * δ k)) -
        ((1 : ℂ) - (t : ℂ) * p) ^ S.card‖ ≤
      (1 / 2 : ℝ) * Real.exp 2 * (S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) *
        t ^ 2 * M ^ (S.card - 2) := by
  let a : ℂ := (1 : ℂ) - (t : ℂ) * p
  let b : ι → ℂ := fun k => (t : ℂ) * δ k
  let F : ℝ → ℂ := fun θ => ∏ k ∈ S, (a - (θ : ℂ) * b k)
  let F' : ℝ → ℂ := fun θ => ∑ j ∈ S, (-b j) * ∏ k ∈ S.erase j, (a - (θ : ℂ) * b k)
  let F'' : ℝ → ℂ := fun θ =>
    ∑ j ∈ S, (-b j) * ∑ k ∈ S.erase j, (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)
  have hF_deriv : ∀ θ : ℝ, HasDerivAt F (F' θ) θ :=
    fun θ => hasDerivAt_finset_prod_linear S a b θ
  have hF'_deriv : ∀ θ : ℝ, HasDerivAt F' (F'' θ) θ := by
    intro θ
    have hterm : ∀ j ∈ S,
        HasDerivAt (fun u : ℝ => (-b j) * ∏ k ∈ S.erase j, (a - (u : ℂ) * b k))
          ((-b j) * ∑ k ∈ S.erase j, (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)) θ := by
      intro j _
      exact (hasDerivAt_finset_prod_linear (S.erase j) a b θ).const_mul (-b j)
    have hsum := HasDerivAt.sum (u := S) hterm
    convert hsum using 1
    ext u; simp [F', Finset.sum_apply]
  have hF'0 : F' 0 = 0 := by
    dsimp [F']
    have hterm : ∀ j ∈ S, (-b j) * ∏ k ∈ S.erase j, (a - ((0 : ℝ) : ℂ) * b k) =
        (-(t : ℂ) * a ^ (S.card - 1)) * δ j := by
      intro j hj
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, Finset.prod_const,
        Finset.card_erase_of_mem hj]
      dsimp [b]; ring
    calc
      ∑ j ∈ S, (-b j) * ∏ k ∈ S.erase j, (a - ((0 : ℝ) : ℂ) * b k)
        = ∑ j ∈ S, (-(t : ℂ) * a ^ (S.card - 1)) * δ j := Finset.sum_congr rfl hterm
      _ = (-(t : ℂ) * a ^ (S.card - 1)) * ∑ j ∈ S, δ j := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hcenter, mul_zero]
  let H : ℝ → ℂ := fun θ => F θ + ((1 : ℂ) - (θ : ℂ)) * F' θ
  have hH_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (((1 : ℂ) - (θ : ℂ)) * F'' θ) θ := by
    intro θ _
    have h0 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) θ := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) θ
      exact Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun u : ℝ => (1 : ℂ) - (u : ℂ)) (-1 : ℂ) θ := by
      convert (hasDerivAt_const θ (1 : ℂ)).fun_sub h0 using 1
      ring
    have hmul := h1.mul (hF'_deriv θ)
    have htot := (hF_deriv θ).add hmul
    convert htot using 1
    ring
  have hF''_cont : Continuous F'' := by
    have hsum_cont : ∀ (T : Finset ι) (f : ι → ℝ → ℂ),
        (∀ x ∈ T, Continuous (f x)) → Continuous (fun θ => ∑ x ∈ T, f x θ) := by
      intro T f hf
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert x s hx ih =>
        have hstep : (fun θ => ∑ y ∈ insert x s, f y θ) =
            fun θ => f x θ + ∑ y ∈ s, f y θ := by
          ext θ; exact Finset.sum_insert hx
        rw [hstep]
        exact (hf x (Finset.mem_insert_self x s)).add
          (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))
    dsimp only [F'']
    refine hsum_cont S
      (fun j θ => (-b j) * ∑ k ∈ S.erase j, (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i))
      fun j _ => ?_
    refine continuous_const.mul (hsum_cont (S.erase j)
      (fun k θ => (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i))
      fun k _ => ?_)
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun θ =>
      (hasDerivAt_finset_prod_linear ((S.erase j).erase k) a b θ).continuousAt)
  have hH'_cont : Continuous (fun θ : ℝ => ((1 : ℂ) - (θ : ℂ)) * F'' θ) :=
    (continuous_const.sub Complex.continuous_ofReal).mul hF''_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    (hH'_cont.intervalIntegrable 0 1)
  have hH1 : H 1 = ∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * p - (t : ℂ) * δ k) := by
    dsimp [H, F, a, b]
    simp
  have hH0 : H 0 = ((1 : ℂ) - (t : ℂ) * p) ^ S.card := by
    dsimp [H, F, a, b]
    rw [hF'0, mul_zero, add_zero]
    simp [Finset.prod_const]
  rw [hH1, hH0] at hftc
  rw [← hftc]
  -- Uniform bound on ‖F'' θ‖ for θ ∈ [0, 1]
  have hF''_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖F'' θ‖ ≤ Real.exp 2 * (S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) *
        t ^ 2 * M ^ (S.card - 2) := by
    intro θ hθ
    have hprod_bound : ∀ j ∈ S, ∀ k ∈ S.erase j,
        ‖∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)‖ ≤
          Real.exp 2 * M ^ (S.card - 2) := by
      intro j hj k hk
      let T : Finset ι := (S.erase j).erase k
      have hT_card : T.card = S.card - 2 := by
        dsimp [T]
        rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj]
        omega
      have hT_sub : T ⊆ S :=
        Finset.Subset.trans (Finset.erase_subset k _) (Finset.erase_subset j S)
      have hT_sum : (∑ i ∈ T, ‖a - (θ : ℂ) * b i‖) ≤ (S.card : ℝ) * M := by
        calc
          ∑ i ∈ T, ‖a - (θ : ℂ) * b i‖
            ≤ ∑ i ∈ S, ‖a - (θ : ℂ) * b i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => norm_nonneg _)
          _ ≤ (S.card : ℝ) * M := havg θ hθ
      rw [norm_prod]
      by_cases hM0 : M = 0
      · have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i₀, hi₀⟩ := hT_ne
        have hsum0 : ∑ i ∈ T, ‖a - (θ : ℂ) * b i‖ = 0 := by
          have hnn : 0 ≤ ∑ i ∈ T, ‖a - (θ : ℂ) * b i‖ :=
            Finset.sum_nonneg (fun _ _ => norm_nonneg _)
          rw [hM0, mul_zero] at hT_sum
          linarith
        have hi₀_zero : ‖a - (θ : ℂ) * b i₀‖ = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp hsum0 i₀ hi₀
          exact this
        have hprod0 : (∏ i ∈ T, ‖a - (θ : ℂ) * b i‖) = 0 :=
          Finset.prod_eq_zero hi₀ hi₀_zero
        rw [hprod0]
        positivity
      · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
        have hratio : ∀ i ∈ T, ‖a - (θ : ℂ) * b i‖ / M ≤
            Real.exp (‖a - (θ : ℂ) * b i‖ / M - 1) := by
          intro i _
          linarith [Real.add_one_le_exp (‖a - (θ : ℂ) * b i‖ / M - 1)]
        have hprod_div : (∏ i ∈ T, ‖a - (θ : ℂ) * b i‖) / M ^ T.card ≤ Real.exp 2 := by
          calc
            (∏ i ∈ T, ‖a - (θ : ℂ) * b i‖) / M ^ T.card
              = ∏ i ∈ T, (‖a - (θ : ℂ) * b i‖ / M) := by
                rw [Finset.prod_div_distrib, Finset.prod_const]
            _ ≤ ∏ i ∈ T, Real.exp (‖a - (θ : ℂ) * b i‖ / M - 1) :=
                Finset.prod_le_prod₀ (fun _ _ => div_nonneg (norm_nonneg _) hM_pos.le) hratio
            _ = Real.exp (∑ i ∈ T, (‖a - (θ : ℂ) * b i‖ / M - 1)) :=
                (Real.exp_sum _ _).symm
            _ ≤ Real.exp 2 := by
                apply Real.exp_le_exp.mpr
                rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul,
                  mul_one, hT_card]
                have hcast : ((S.card - 2 : ℕ) : ℝ) = (S.card : ℝ) - 2 := by
                  rw [Nat.cast_sub (by omega : 2 ≤ S.card)]; norm_num
                rw [hcast]
                have hdiv_le : (∑ i ∈ T, ‖a - (θ : ℂ) * b i‖) / M ≤ (S.card : ℝ) := by
                  rw [div_le_iff₀ hM_pos]; linarith
                linarith
        rw [hT_card] at hprod_div
        exact (div_le_iff₀ (pow_pos hM_pos _)).mp hprod_div
    have hcs_sum : (∑ j ∈ S, ‖b j‖) ^ 2 ≤ (S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) * t ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => ‖b j‖)
      have hsq_b : ∑ j ∈ S, ‖b j‖ ^ 2 = (∑ k ∈ S, ‖δ k‖ ^ 2) * t ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        dsimp [b]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hsq_b] at hcs
      linarith
    calc
      ‖F'' θ‖
        ≤ ∑ j ∈ S, ‖(-b j) * ∑ k ∈ S.erase j,
            (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ S, ‖b j‖ * ((∑ k ∈ S, ‖b k‖) * (Real.exp 2 * M ^ (S.card - 2))) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_neg]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc
          ‖∑ k ∈ S.erase j, (-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)‖
            ≤ ∑ k ∈ S.erase j,
                ‖(-b k) * ∏ i ∈ (S.erase j).erase k, (a - (θ : ℂ) * b i)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ S.erase j, ‖b k‖ * (Real.exp 2 * M ^ (S.card - 2)) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [norm_mul, norm_neg]
              exact mul_le_mul_of_nonneg_left (hprod_bound j hj k hk) (norm_nonneg _)
          _ = (∑ k ∈ S.erase j, ‖b k‖) * (Real.exp 2 * M ^ (S.card - 2)) := by
              rw [← Finset.sum_mul]
          _ ≤ (∑ k ∈ S, ‖b k‖) * (Real.exp 2 * M ^ (S.card - 2)) := by
              apply mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j S)
                  (fun _ _ _ => norm_nonneg _))
                (by positivity)
      _ = (∑ j ∈ S, ‖b j‖) ^ 2 * (Real.exp 2 * M ^ (S.card - 2)) := by
        rw [← Finset.sum_mul, sq]
        ring
      _ ≤ ((S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) * t ^ 2) * (Real.exp 2 * M ^ (S.card - 2)) :=
        mul_le_mul_of_nonneg_right hcs_sum (by positivity)
      _ = Real.exp 2 * (S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) * t ^ 2 * M ^ (S.card - 2) := by
        ring
  let C : ℝ := Real.exp 2 * (S.card : ℝ) * (∑ k ∈ S, ‖δ k‖ ^ 2) * t ^ 2 * M ^ (S.card - 2)
  have hle : ‖∫ θ in (0 : ℝ)..1, ((1 : ℂ) - (θ : ℂ)) * F'' θ‖ ≤
      ∫ θ in (0 : ℝ)..1, (1 - θ) * C := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun θ hθ => ?_)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
    have hsub_eq : (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, hsub_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith [hθ.2])]
    exact mul_le_mul_of_nonneg_left (hF''_bound θ ⟨le_of_lt hθ.1, hθ.2⟩)
      (by linarith [hθ.2])
  have hint_rhs : (∫ θ in (0 : ℝ)..1, (1 - θ) * C) = (1 / 2 : ℝ) * C := by
    have hid_int : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hid_int,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul, sub_zero, one_mul]
    ring
  dsimp [C] at hle hint_rhs
  linarith

private theorem clusterCoeff_le_one (k j : ℕ) : clusterCoeff k j ≤ 1 := by
  by_cases hk : k = 0
  · subst hk
    dsimp [clusterCoeff]
    by_cases hj : j = 0
    · subst hj; simp
    · have hnot : ¬ j ≤ 0 := by omega
      simp [hnot]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    induction j with
    | zero =>
      dsimp [clusterCoeff]; simp
    | succ j ih =>
      exact (clusterCoeff_antitone_step k j hkpos).trans ih

/-- Section 5.2 extended disk lower bound for the finite-cluster diagonal polynomial `T_k`:
    for `2 ≤ k`, `0 ≤ η ≤ 1 / (100 * k^4)`, and `‖w‖ ≤ 1 + η`,
    `1 / (32 * k^2) ≤ ‖clusterDiagPoly k w‖`. -/
theorem diagonal_poly_extended_disk_lower_bound {k : ℕ} {w : ℂ} {η : ℝ}
    (hk : 2 ≤ k) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * (k : ℝ) ^ 4)) (hw : ‖w‖ ≤ 1 + η) :
    (1 : ℝ) / (32 * (k : ℝ) ^ 2) ≤ ‖clusterDiagPoly k w‖ := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  by_cases hw1 : ‖w‖ ≤ 1
  · have hbase := diagonal_poly_unit_disk_lower_bound hk hw1
    have h32 : (1 : ℝ) / (32 * (k : ℝ) ^ 2) ≤ 1 / (16 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · push Not at hw1
    have hw_ne : w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw1; linarith
    let r : ℝ := ‖w‖
    let w0 : ℂ := w / (r : ℂ)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hw0_norm : ‖w0‖ = 1 := by
      dsimp [w0, r]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw_ne)]
    have hw_eq : w = (r : ℂ) * w0 := by
      dsimp [w0]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [mul_div_cancel₀ _ hr_ne]
    have hbase := diagonal_poly_unit_disk_lower_bound hk (le_of_eq hw0_norm)
    -- Bound (1 + η)^k ≤ 2 via exp(k * η) ≤ exp(1/2) < 2
    have hkη : (k : ℝ) * η ≤ 1 / 2 := by
      have h1 : (k : ℝ) * η ≤ (k : ℝ) * (1 / (100 * (k : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hη hk_pos.le
      have h2 : (k : ℝ) * (1 / (100 * (k : ℝ) ^ 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [pow_nonneg hk_pos.le 3]
      linarith
    have hpow_le2 : (1 + η) ^ k ≤ 2 := by
      have h1 : (1 + η) ^ k ≤ Real.exp ((k : ℝ) * η) := by
        have hle : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
        calc
          (1 + η) ^ k ≤ (Real.exp η) ^ k := pow_le_pow_left₀ (by linarith) hle k
          _ = Real.exp ((k : ℝ) * η) := (Real.exp_nat_mul η k).symm
      have h2 : Real.exp ((k : ℝ) * η) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hkη
      have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have he1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith
    have hdiff_bound : ‖clusterDiagPoly k w - clusterDiagPoly k w0‖ ≤
        (1 : ℝ) / (50 * (k : ℝ) ^ 2) := by
      dsimp [clusterDiagPoly]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ‖(clusterCoeff k j : ℂ) * w ^ j - (clusterCoeff k j : ℂ) * w0 ^ j‖ ≤
            (k : ℝ) * η * (1 + η) ^ k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfac : (clusterCoeff k j : ℂ) * w ^ j - (clusterCoeff k j : ℂ) * w0 ^ j =
            (clusterCoeff k j : ℂ) * (((r ^ j - 1 : ℝ) : ℂ) * w0 ^ j) := by
          rw [hw_eq, mul_pow, ← Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        rw [hfac, norm_mul, norm_mul, norm_pow, hw0_norm, one_pow, mul_one,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (clusterCoeff_nonneg k j)]
        have hrj_ge : (1 : ℝ) ≤ r ^ j := one_le_pow₀ (le_of_lt hw1)
        rw [Real.norm_of_nonneg (by linarith)]
        have hrj_sub_all : ∀ m : ℕ, r ^ m - 1 ≤ (m : ℝ) * (r - 1) * r ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ n ihn =>
            have hrn : (1 : ℝ) ≤ r ^ n := one_le_pow₀ (le_of_lt hw1)
            have hstep : r ^ (n + 1) - 1 = (r ^ n - 1) + (r - 1) * r ^ n := by ring
            rw [hstep, Nat.cast_succ]
            have h1 : r ^ n ≤ r ^ (n + 1) := by
              rw [pow_succ]; nlinarith
            have h2 : (n : ℝ) * (r - 1) * r ^ n ≤ (n : ℝ) * (r - 1) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg n) (by linarith))
            have h3 : (r - 1) * r ^ n ≤ (r - 1) * r ^ (n + 1) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
            linarith
        have hrj_sub : r ^ j - 1 ≤ (j : ℝ) * (r - 1) * r ^ j := hrj_sub_all j
        have hr_sub : r - 1 ≤ η := by dsimp [r]; linarith
        have hr_pow : r ^ j ≤ (1 + η) ^ k := by
          have h1 : r ^ j ≤ (1 + η) ^ j := pow_le_pow_left₀ hr_pos.le hw j
          have h2 : (1 + η) ^ j ≤ (1 + η) ^ k := pow_le_pow_right₀ (by linarith) hjk
          linarith
        have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        have hstep1 : r ^ j - 1 ≤ (k : ℝ) * η * (1 + η) ^ k := by
          have h1 : (j : ℝ) * (r - 1) ≤ (k : ℝ) * η := by
            nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, show (0 : ℝ) ≤ r - 1 by linarith]
          have h2 : (j : ℝ) * (r - 1) * r ^ j ≤ (k : ℝ) * η * (1 + η) ^ k :=
            mul_le_mul h1 hr_pow (pow_nonneg hr_pos.le j) (by positivity)
          exact hrj_sub.trans h2
        have hc1 := clusterCoeff_le_one k j
        nlinarith [clusterCoeff_nonneg k j, show (0 : ℝ) ≤ (k : ℝ) * η * (1 + η) ^ k by positivity]
      have h0 : (clusterCoeff k 0 : ℂ) * w ^ 0 - (clusterCoeff k 0 : ℂ) * w0 ^ 0 = 0 := by simp
      calc
        ‖∑ j ∈ Finset.range (k + 1),
            ((clusterCoeff k j : ℂ) * w ^ j - (clusterCoeff k j : ℂ) * w0 ^ j)‖
          = ‖∑ j ∈ (Finset.range (k + 1)).erase 0,
              ((clusterCoeff k j : ℂ) * w ^ j - (clusterCoeff k j : ℂ) * w0 ^ j)‖ := by
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos k)), h0, zero_add]
        _ ≤ ∑ j ∈ (Finset.range (k + 1)).erase 0,
              ‖(clusterCoeff k j : ℂ) * w ^ j - (clusterCoeff k j : ℂ) * w0 ^ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ (Finset.range (k + 1)).erase 0, ((k : ℝ) * η * (1 + η) ^ k) :=
            Finset.sum_le_sum fun j hj => hterm j (Finset.mem_of_mem_erase hj)
        _ = (k : ℝ) * ((k : ℝ) * η * (1 + η) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos k)), Finset.card_range]
            simp
        _ ≤ 2 * (k : ℝ) ^ 2 * η := by
            nlinarith [hpow_le2, show (0 : ℝ) ≤ (k : ℝ) ^ 2 * η by positivity]
        _ ≤ 1 / (50 * (k : ℝ) ^ 2) := by
            have hmul : 2 * (k : ℝ) ^ 2 * η ≤ 2 * (k : ℝ) ^ 2 * (1 / (100 * (k : ℝ) ^ 4)) :=
              mul_le_mul_of_nonneg_left hη (by positivity)
            have heq : 2 * (k : ℝ) ^ 2 * (1 / (100 * (k : ℝ) ^ 4)) =
                1 / (50 * (k : ℝ) ^ 2) := by
              field_simp [hk_pos.ne']; ring
            linarith
    have htri : ‖clusterDiagPoly k w0‖ ≤
        ‖clusterDiagPoly k w‖ + ‖clusterDiagPoly k w - clusterDiagPoly k w0‖ := by
      have := norm_add_le (clusterDiagPoly k w) (clusterDiagPoly k w0 - clusterDiagPoly k w)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    have hgap : (1 : ℝ) / (32 * (k : ℝ) ^ 2) + 1 / (50 * (k : ℝ) ^ 2) ≤
        1 / (16 * (k : ℝ) ^ 2) := by
      have heq : (1 : ℝ) / (16 * (k : ℝ) ^ 2) - 1 / (32 * (k : ℝ) ^ 2) - 1 / (50 * (k : ℝ) ^ 2) =
          9 / (800 * (k : ℝ) ^ 2) := by
        field_simp [hk_pos.ne']; ring
      have hpos : (0 : ℝ) ≤ 9 / (800 * (k : ℝ) ^ 2) := by positivity
      linarith
    linarith

#print axioms complex_log_one_sub_quadratic
#print axioms complex_log_one_sub_cubic
#print axioms product_complex_log_cubic
#print axioms centered_product_small_t_bound
#print axioms centered_product_interpolation_bound
#print axioms diagonal_poly_extended_disk_lower_bound

/-! ## Section 5.2: Finite-Cluster Multi-Affine Polarization & Polydisk Lower Bound

We formalize unconditionally:
1. `clusterPoly` and its diagonal identity `clusterPoly_diag_eq_clusterDiagPoly`.
2. `poly_nonvanishing_polar_step`: the Grace–Walsh–Szegő single-variable disk polarization
   step over `ℂ`, built directly from `IsAlgClosed.exists_root` and `disk_polarization_step`.
3. `symmetric_multiaffine_polydisk_nonvanishing`: full multi-affine symmetric polydisk
   nonvanishing by induction on the number of polarized coordinates.
4. `clusterPoly_polydisk_lower_bound`: `1 / (32 * k^2) ≤ ‖clusterPoly k ℓ‖` on the extended
   polydisk `‖ℓ_j‖ ≤ β` with `k * β ≤ 1 + η`, `η ≤ 1 / (100 * k^4)`.
5. `clusterIntegral_eq_clusterPoly` and `clusterIntegral_polydisk_lower_bound`: identifying
   `clusterPoly k ℓ` with the exact Laplace integral `∫_{Ioi 0} e^{-u} ∏_j (1 - u ℓ_j) du`. -/

/-- General multi-affine symmetric polynomial in `k` complex variables:
    `symMultiAffine c k ℓ = ∑_{S ⊆ Fin k} c(|S|) ∏_{j ∈ S} ℓ_j`. -/
noncomputable def symMultiAffine (c : ℕ → ℂ) (k : ℕ) (ℓ : Fin k → ℂ) : ℂ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, c S.card * ∏ j ∈ S, ℓ j

/-- Finite-cluster multi-affine symmetric polynomial (Section 5.2):
    `K(ℓ_1, …, ℓ_k) = ∑_{S ⊆ Fin k} (-1)^|S| * |S|! * ∏_{j ∈ S} ℓ_j`. -/
noncomputable def clusterPoly (k : ℕ) (ℓ : Fin k → ℂ) : ℂ :=
  symMultiAffine (fun m => (-1 : ℂ) ^ m * (Nat.factorial m : ℂ)) k ℓ

private theorem choose_mul_factorial_eq_falling (k j : ℕ) :
    Nat.choose k j * Nat.factorial j = ∏ i ∈ Finset.range j, (k - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have h := Nat.choose_succ_right_eq k j
    calc
      Nat.choose k (j + 1) * ((j + 1) * Nat.factorial j)
          = (Nat.choose k (j + 1) * (j + 1)) * Nat.factorial j := by ring
      _ = (Nat.choose k j * (k - j)) * Nat.factorial j := by rw [h]
      _ = Nat.choose k j * Nat.factorial j * (k - j) := by ring

private theorem symMultiAffine_diag (c : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    symMultiAffine c k (fun _ => z) =
      ∑ j ∈ Finset.range (k + 1), c j * (Nat.choose k j : ℂ) * z ^ j := by
  unfold symMultiAffine
  have hpow : (Finset.univ : Finset (Fin k)).powerset =
      (Finset.range (k + 1)).biUnion
        (fun j => (Finset.univ : Finset (Fin k)).powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨S.card, Nat.lt_succ_of_le ?_, trivial, rfl⟩
    simpa using Finset.card_le_univ S
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ)
      (fun j => (Finset.univ : Finset (Fin k)).powersetCard j) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)
  rw [hpow, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      c S.card * (∏ _ ∈ S, z) = c j * z ^ j := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [hS.2, Finset.prod_const, hS.2]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Diagonal identity: `clusterPoly k (z, …, z) = clusterDiagPoly k (-k * z)` for `k ≥ 1`. -/
theorem clusterPoly_diag_eq_clusterDiagPoly {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    clusterPoly k (fun _ => z) = clusterDiagPoly k (-(k : ℂ) * z) := by
  unfold clusterPoly clusterDiagPoly
  rw [symMultiAffine_diag]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfall : (Nat.choose k j : ℂ) * (Nat.factorial j : ℂ) =
      ∏ i ∈ Finset.range j, ((k - i : ℕ) : ℂ) := by
    have hnat := choose_mul_factorial_eq_falling k j
    exact_mod_cast hnat
  have hcoeff : (clusterCoeff k j : ℂ) =
      (∏ i ∈ Finset.range j, ((k - i : ℕ) : ℂ)) / (k : ℂ) ^ j := by
    unfold clusterCoeff
    simp only [hjk, ↓reduceIte]
    push_cast
    rfl
  rw [hcoeff, ← hfall]
  have hpow : (-(k : ℂ) * z) ^ j = (-1 : ℂ) ^ j * (k : ℂ) ^ j * z ^ j := by
    rw [show -(k : ℂ) * z = (-1 : ℂ) * (k : ℂ) * z by ring, mul_pow, mul_pow]
  rw [hpow]
  field_simp [hk0]

private theorem poly_complex_factor : ∀ (n : ℕ) (f : Polynomial ℂ),
    f ≠ 0 → f.natDegree ≤ n →
    ∃ (c : ℂ) (L : List ℂ), c ≠ 0 ∧ L.length = f.natDegree ∧
      f = Polynomial.C c * (L.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    have h0 : f.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨f.coeff 0, [], ?_, by simp [h0], ?_⟩
    · intro hc
      apply hf
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    · simpa using Polynomial.eq_C_of_natDegree_eq_zero h0
  | succ n ih =>
    intro f hf hdeg
    by_cases h0 : f.natDegree = 0
    · refine ⟨f.coeff 0, [], ?_, by simp [h0], ?_⟩
      · intro hc
        apply hf
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
      · simpa using Polynomial.eq_C_of_natDegree_eq_zero h0
    · have hdeg_ne : f.degree ≠ 0 := by
        intro hd
        exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg_ne
      obtain ⟨q, hfq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hlin_ne : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero r
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hfq
        exact hf hfq
      have hnat_eq : f.natDegree = 1 + q.natDegree := by
        rw [hfq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C]
      have hq_le : q.natDegree ≤ n := by omega
      obtain ⟨c, L, hc, hlen, hq_eq⟩ := ih q hq_ne hq_le
      refine ⟨c, r :: L, hc, ?_, ?_⟩
      · simp [hlen, hnat_eq, add_comm]
      · rw [hfq, hq_eq]
        simp only [List.map_cons, List.prod_cons]
        ring

private theorem linear_prod_deriv_eval {ι : Type*} (s : Finset ι) (r : ι → ℂ) (z : ℂ)
    (hz : ∀ i ∈ s, z ≠ r i) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).derivative.eval z =
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))).eval z * ∑ i ∈ s, (z - r i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hzs : ∀ j ∈ s, z ≠ r j := fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hzi : z - r i ≠ 0 := sub_ne_zero.mpr (hz i (Finset.mem_insert_self i s))
    rw [Finset.prod_insert hi, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih hzs, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.sum_insert hi]
    field_simp [hzi]

private theorem list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β] (L : List α) (g : α → β) :
    (L.map g).prod = ∏ i : Fin L.length, g (L.get i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ (n := L.length)
      (f := fun i : Fin (L.length + 1) => g ((a :: L).get i))).symm

/-- Unconditional Grace–Walsh–Szegő single-variable disk polarization step over `ℂ`:
    if `f ∈ ℂ[X]` has `natDegree ≤ r` (`1 ≤ r`) and has no zeros on `‖z‖ ≤ β`, then for any
    `‖a‖ ≤ β`, the polarized polynomial `f + (a - X) * f' / r` has no zeros on `‖z‖ ≤ β`. -/
theorem poly_nonvanishing_polar_step {f : Polynomial ℂ} {r : ℕ} {β : ℝ} {a : ℂ}
    (hr : 1 ≤ r) (hdeg : f.natDegree ≤ r) (hβ : 0 < β)
    (hf : ∀ z : ℂ, ‖z‖ ≤ β → f.eval z ≠ 0) (ha : ‖a‖ ≤ β) :
    ∀ z : ℂ, ‖z‖ ≤ β →
      (f + (Polynomial.C a - Polynomial.X) *
        (Polynomial.C ((r : ℂ)⁻¹) * f.derivative)).eval z ≠ 0 := by
  have hf_ne : f ≠ 0 := by
    intro h0
    have hzero := hf 0 (by simpa using hβ.le)
    rw [h0, Polynomial.eval_zero] at hzero
    exact hzero rfl
  obtain ⟨c, L, hc, hlen, hf_eq⟩ := poly_complex_factor f.natDegree f hf_ne le_rfl
  let roots : Fin L.length → ℂ := fun i => L.get i
  have hf_prod : f = Polynomial.C c * ∏ i : Fin L.length, (Polynomial.X - Polynomial.C (roots i)) := by
    rw [hf_eq, list_map_prod_eq_fin_prod]
  have hroots_gt : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), β < ‖roots i‖ := by
    intro i _
    by_contra hle
    push Not at hle
    have heval : f.eval (roots i) = 0 := by
      rw [hf_prod, Polynomial.eval_mul]
      have hprod_eval : (∏ j : Fin L.length, (Polynomial.X - Polynomial.C (roots j))).eval (roots i) =
          ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (roots j)).eval (roots i) := by
        change (Polynomial.evalRingHom (roots i)) (∏ j : Fin L.length, (Polynomial.X - Polynomial.C (roots j))) = _
        rw [map_prod]
        rfl
      rw [hprod_eval]
      have hzero : ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (roots j)).eval (roots i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp
      rw [hzero, mul_zero]
    exact hf (roots i) hle heval
  intro z hz hgz
  have hfz : f.eval z ≠ 0 := hf z hz
  have hz_ne_r : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), z ≠ roots i := by
    intro i hi hzr
    have hgt := hroots_gt i hi
    rw [← hzr] at hgt
    linarith
  have hderiv : f.derivative.eval z =
      f.eval z * ∑ i : Fin L.length, (z - roots i)⁻¹ := by
    rw [hf_prod, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      linear_prod_deriv_eval Finset.univ roots z hz_ne_r, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hfactor : (f + (Polynomial.C a - Polynomial.X) *
      (Polynomial.C ((r : ℂ)⁻¹) * f.derivative)).eval z =
      f.eval z * (1 + (a - z) * ((∑ i : Fin L.length, (z - roots i)⁻¹) / (r : ℂ))) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [hderiv, div_eq_mul_inv]
    ring
  rw [hfactor] at hgz
  rcases mul_eq_zero.mp hgz with hfz0 | hpol0
  · exact hfz hfz0
  · have hcard : (Finset.univ : Finset (Fin L.length)).card ≤ r := by
      rw [Finset.card_univ, Fintype.card_fin, hlen]
      exact hdeg
    have hgt := (disk_polarization_step Finset.univ roots hβ hz hr hcard hroots_gt).2 hpol0
    linarith

private noncomputable def binomPoly (c : ℕ → ℂ) (p r : ℕ) : Polynomial ℂ :=
  ∑ q ∈ Finset.range (r + 1),
    Polynomial.C (c (p + q) * (Nat.choose r q : ℂ)) * Polynomial.X ^ q

private theorem binomPoly_coeff (c : ℕ → ℂ) (p r n : ℕ) :
    (binomPoly c p r).coeff n = c (p + n) * (Nat.choose r n : ℂ) := by
  unfold binomPoly
  have hsum : (∑ q ∈ Finset.range (r + 1),
      Polynomial.C (c (p + q) * (Nat.choose r q : ℂ)) * Polynomial.X ^ q).coeff n =
      ∑ q ∈ Finset.range (r + 1),
        (Polynomial.C (c (p + q) * (Nat.choose r q : ℂ)) * Polynomial.X ^ q).coeff n := by
    change (Polynomial.lcoeff ℂ n) (∑ q ∈ Finset.range (r + 1), _) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ Finset.range (r + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn.symm]
    · intro hnot
      exact absurd hn hnot
  · rw [Finset.sum_eq_zero]
    · have hlt : r < n := by
        rw [Finset.mem_range] at hn
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro b hb
      have hne : n ≠ b := by
        intro heq
        subst heq
        exact hn hb
      simp [hne]

private theorem binomPoly_natDegree_le (c : ℕ → ℂ) (p r : ℕ) :
    (binomPoly c p r).natDegree ≤ r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [binomPoly_coeff, Nat.choose_eq_zero_of_lt hn]
  simp

private theorem succ_mul_choose_eq_choose_mul_succ (s m : ℕ) :
    (s + 1) * Nat.choose s m = Nat.choose (s + 1) (m + 1) * (m + 1) := by
  induction s generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have hz : Nat.choose 1 (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz]
  | succ s ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 := ih m
      have h2 := ih (m + 1)
      have hp1 : Nat.choose (s + 2) (m + 2) =
          Nat.choose (s + 1) (m + 1) + Nat.choose (s + 1) (m + 2) :=
        Nat.choose_succ_succ (s + 1) (m + 1)
      have hp2 : Nat.choose (s + 1) (m + 1) =
          Nat.choose s m + Nat.choose s (m + 1) :=
        Nat.choose_succ_succ s m
      calc
        (s + 1 + 1) * Nat.choose (s + 1) (m + 1)
            = (s + 1) * (Nat.choose s m + Nat.choose s (m + 1)) + Nat.choose (s + 1) (m + 1) := by
                rw [hp2]; ring
        _ = (s + 1) * Nat.choose s m + (s + 1) * Nat.choose s (m + 1) +
              Nat.choose (s + 1) (m + 1) := by ring
        _ = Nat.choose (s + 1) (m + 1) * (m + 1) + Nat.choose (s + 1) (m + 2) * (m + 2) +
              Nat.choose (s + 1) (m + 1) := by rw [h1, h2]
        _ = (Nat.choose (s + 1) (m + 1) + Nat.choose (s + 1) (m + 2)) * (m + 2) := by ring
        _ = Nat.choose (s + 1 + 1) (m + 1 + 1) * (m + 1 + 1) := by rw [← hp1]

private theorem binomPoly_polar_step (c : ℕ → ℂ) (p s : ℕ) (a : ℂ) :
    binomPoly c p s + Polynomial.C a * binomPoly c (p + 1) s =
      binomPoly c p (s + 1) + (Polynomial.C a - Polynomial.X) *
        (Polynomial.C (((s + 1 : ℕ) : ℂ)⁻¹) * (binomPoly c p (s + 1)).derivative) := by
  ext n
  have hs0 : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
  have hmul_choose : ∀ m : ℕ,
      (((s + 1 : ℕ) : ℂ)⁻¹) * ((m + 1 : ℕ) : ℂ) * (Nat.choose (s + 1) (m + 1) : ℂ) =
        (Nat.choose s m : ℂ) := by
    intro m
    have hnat := succ_mul_choose_eq_choose_mul_succ s m
    have hC : ((s + 1 : ℕ) : ℂ) * (Nat.choose s m : ℂ) =
        (Nat.choose (s + 1) (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      exact_mod_cast hnat
    field_simp [hs0]
    linear_combination -hC
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub,
    Polynomial.coeff_derivative, binomPoly_coeff]
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    have h0 := hmul_choose 0
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, add_zero,
      Nat.cast_zero] at h0 ⊢
    calc
      c p + a * c (p + 1)
          = c p + a * (c (p + 1) * (((s + 1 : ℕ) : ℂ)⁻¹ * (Nat.choose (s + 1) 1 : ℂ))) := by
              rw [h0]; ring
      _ = c p + (a * (((s + 1 : ℕ) : ℂ)⁻¹ * (c (p + 1) * (Nat.choose (s + 1) 1 : ℂ))) - 0) := by
              ring
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, binomPoly_coeff]
    have h1 := hmul_choose (m + 1)
    have h2 := hmul_choose m
    have hpascal : (Nat.choose (s + 1) (m + 1) : ℂ) =
        (Nat.choose s m : ℂ) + (Nat.choose s (m + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ s m
    have hp1 : p + 1 + (m + 1) = p + (m + 1 + 1) := by omega
    rw [hp1]
    calc
      c (p + (m + 1)) * (Nat.choose s (m + 1) : ℂ) +
          a * (c (p + (m + 1 + 1)) * (Nat.choose s (m + 1) : ℂ))
          = c (p + (m + 1)) * ((Nat.choose (s + 1) (m + 1) : ℂ) -
              (((s + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) * (Nat.choose (s + 1) (m + 1) : ℂ))) +
            a * (c (p + (m + 1 + 1)) *
              (((s + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 + 1 : ℕ) : ℂ) * (Nat.choose (s + 1) (m + 1 + 1) : ℂ))) := by
              rw [h1, h2, hpascal]; ring
      _ = c (p + (m + 1)) * (Nat.choose (s + 1) (m + 1) : ℂ) +
            (a * (((s + 1 : ℕ) : ℂ)⁻¹ *
              (c (p + (m + 1 + 1)) * (Nat.choose (s + 1) (m + 1 + 1) : ℂ) * (((m + 1 : ℕ) : ℂ) + 1))) -
              ((s + 1 : ℕ) : ℂ)⁻¹ *
              (c (p + (m + 1)) * (Nat.choose (s + 1) (m + 1) : ℂ) * ((m : ℂ) + 1))) := by
              push_cast; ring

private noncomputable def partialDiagPoly (c : ℕ → ℂ) (k : ℕ) (ℓ : Fin k → ℂ) (m : ℕ) :
    Polynomial ℂ :=
  ∑ A ∈ ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < m)).powerset,
    Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - m)

private theorem partialDiagPoly_natDegree_le (c : ℕ → ℂ) (k : ℕ) (ℓ : Fin k → ℂ) (m : ℕ) :
    (partialDiagPoly c k ℓ m).natDegree ≤ k - m := by
  unfold partialDiagPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro A _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (binomPoly_natDegree_le c A.card (k - m))

private theorem partialDiagPoly_step (c : ℕ → ℂ) (k : ℕ) (ℓ : Fin k → ℂ) {m : ℕ} (hm : m < k) :
    partialDiagPoly c k ℓ (m + 1) =
      partialDiagPoly c k ℓ m +
        (Polynomial.C (ℓ ⟨m, hm⟩) - Polynomial.X) *
          (Polynomial.C (((k - m : ℕ) : ℂ)⁻¹) * (partialDiagPoly c k ℓ m).derivative) := by
  let jm : Fin k := ⟨m, hm⟩
  let Fm : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun j => j.val < m)
  have hF_succ : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < m + 1) = insert jm Fm := by
    ext j
    simp only [Fm, jm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hjm_not_mem : jm ∉ Fm := by
    simp [Fm, jm]
  have hsub : k - m = (k - (m + 1)) + 1 := by omega
  unfold partialDiagPoly
  rw [hF_succ, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      have hsum_eq :
          ∑ A ∈ Fm.powerset,
            (Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - (m + 1)) +
              Polynomial.C (∏ j ∈ insert jm A, ℓ j) *
                binomPoly c (insert jm A).card (k - (m + 1))) =
          ∑ A ∈ Fm.powerset,
            (Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - m) +
              (Polynomial.C (ℓ jm) - Polynomial.X) *
                (Polynomial.C (((k - m : ℕ) : ℂ)⁻¹) *
                  (Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - m)).derivative)) := by
        refine Finset.sum_congr rfl ?_
        intro A hA
        have hjmA : jm ∉ A := fun h => hjm_not_mem (Finset.mem_powerset.mp hA h)
        rw [Finset.prod_insert hjmA, Finset.card_insert_of_notMem hjmA, map_mul, hsub,
          Polynomial.derivative_C_mul]
        have hstep := binomPoly_polar_step c A.card (k - (m + 1)) (ℓ jm)
        calc
          Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - (m + 1)) +
              Polynomial.C (ℓ jm) * Polynomial.C (∏ j ∈ A, ℓ j) *
                binomPoly c (A.card + 1) (k - (m + 1))
              = Polynomial.C (∏ j ∈ A, ℓ j) *
                  (binomPoly c A.card (k - (m + 1)) +
                    Polynomial.C (ℓ jm) * binomPoly c (A.card + 1) (k - (m + 1))) := by ring
          _ = Polynomial.C (∏ j ∈ A, ℓ j) *
                (binomPoly c A.card (k - (m + 1) + 1) +
                  (Polynomial.C (ℓ jm) - Polynomial.X) *
                    (Polynomial.C (((k - (m + 1) + 1 : ℕ) : ℂ)⁻¹) *
                      (binomPoly c A.card (k - (m + 1) + 1)).derivative)) := by rw [hstep]
          _ = Polynomial.C (∏ j ∈ A, ℓ j) * binomPoly c A.card (k - (m + 1) + 1) +
                (Polynomial.C (ℓ jm) - Polynomial.X) *
                  (Polynomial.C (((k - (m + 1) + 1 : ℕ) : ℂ)⁻¹) *
                    (Polynomial.C (∏ j ∈ A, ℓ j) *
                      (binomPoly c A.card (k - (m + 1) + 1)).derivative)) := by ring
      rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Polynomial.derivative_sum]
    · intro A hA B hB hAB
      have hjmA : jm ∉ A := fun h => hjm_not_mem (Finset.mem_powerset.mp hA h)
      have hjmB : jm ∉ B := fun h => hjm_not_mem (Finset.mem_powerset.mp hB h)
      have := congrArg (fun S => S.erase jm) hAB
      simpa [Finset.erase_insert hjmA, Finset.erase_insert hjmB] using this
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_image] at hS2
    rcases hS2 with ⟨A, _, rfl⟩
    exact hjm_not_mem (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self jm A))

/-- Unconditional Grace–Walsh–Szegő theorem for multi-affine symmetric polynomials on closed disks:
    if the diagonal `z ↦ symMultiAffine c k (z, …, z)` has no zeros on `‖z‖ ≤ β`, then
    `symMultiAffine c k ℓ ≠ 0` for every `ℓ : Fin k → ℂ` with `∀ j, ‖ℓ j‖ ≤ β`. -/
theorem symmetric_multiaffine_polydisk_nonvanishing (c : ℕ → ℂ) (k : ℕ) {β : ℝ} (hβ : 0 < β)
    (hdiag : ∀ z : ℂ, ‖z‖ ≤ β → symMultiAffine c k (fun _ => z) ≠ 0)
    (ℓ : Fin k → ℂ) (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β) :
    symMultiAffine c k ℓ ≠ 0 := by
  have hstep_all : ∀ m : ℕ, m ≤ k →
      ∀ z : ℂ, ‖z‖ ≤ β → (partialDiagPoly c k ℓ m).eval z ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      have h0 : (partialDiagPoly c k ℓ 0).eval z = symMultiAffine c k (fun _ => z) := by
        unfold partialDiagPoly binomPoly
        have hF0 : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < 0) = ∅ := by
          ext j; simp
        rw [hF0, Finset.powerset_empty, Finset.sum_singleton, symMultiAffine_diag]
        simp only [Finset.prod_empty, map_one, one_mul, Finset.card_empty, zero_add, Nat.sub_zero]
        change (Polynomial.evalRingHom z) (∑ q ∈ Finset.range (k + 1), _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        simp
      rw [h0]
      exact hdiag z hz
    | succ m ih =>
      intro hmk z hz
      have hm : m < k := Nat.lt_of_succ_le hmk
      have hrm : 1 ≤ k - m := by omega
      rw [partialDiagPoly_step c k ℓ hm]
      exact poly_nonvanishing_polar_step hrm (partialDiagPoly_natDegree_le c k ℓ m) hβ
        (ih (Nat.le_of_lt hm)) (hℓ ⟨m, hm⟩) z hz
  have hk_eval : (partialDiagPoly c k ℓ k).eval 0 = symMultiAffine c k ℓ := by
    unfold partialDiagPoly binomPoly symMultiAffine
    have hFk : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < k) = Finset.univ := by
      ext j; simp
    rw [hFk, Nat.sub_self]
    change (Polynomial.evalRingHom (0 : ℂ)) (∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro A _
    change Polynomial.eval (0 : ℂ)
        (Polynomial.C (∏ j ∈ A, ℓ j) *
          ∑ q ∈ Finset.range 1,
            Polynomial.C (c (A.card + q) * (Nat.choose 0 q : ℂ)) * Polynomial.X ^ q) =
      c A.card * ∏ j ∈ A, ℓ j
    rw [Finset.sum_range_one, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, mul_comm]
  rw [← hk_eval]
  exact hstep_all k le_rfl 0 (by simpa using hβ.le)

/-- Section 5.2 unconditional finite-cluster polydisk lower bound:
    for `k ≥ 2`, `0 < β`, `0 ≤ η ≤ 1 / (100 * k^4)` with `k * β ≤ 1 + η`, and
    `∀ j : Fin k, ‖ℓ j‖ ≤ β`, we have `1 / (32 * k^2) ≤ ‖clusterPoly k ℓ‖`. -/
theorem clusterPoly_polydisk_lower_bound {k : ℕ} (hk : 2 ≤ k) {β η : ℝ}
    (hβ : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * (k : ℝ) ^ 4))
    (hkβ : (k : ℝ) * β ≤ 1 + η) (ℓ : Fin k → ℂ) (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β) :
    (1 : ℝ) / (32 * (k : ℝ) ^ 2) ≤ ‖clusterPoly k ℓ‖ := by
  by_contra hlt
  push Not at hlt
  let A : ℂ := clusterPoly k ℓ
  let cA : ℕ → ℂ := fun m => if m = 0 then 1 - A else (-1 : ℂ) ^ m * (Nat.factorial m : ℂ)
  have hshift : ∀ v : Fin k → ℂ, symMultiAffine cA k v = clusterPoly k v - A := by
    intro v
    unfold clusterPoly
    unfold symMultiAffine
    have hempty : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hempty, ← Finset.add_sum_erase _ _ hempty]
    have hrest :
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, cA S.card * ∏ j ∈ S, v j =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
          (-1 : ℂ) ^ S.card * (Nat.factorial S.card : ℂ) * ∏ j ∈ S, v j := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hcard_ne : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [cA, hcard_ne]
    rw [hrest]
    simp [cA]
  have hdiag : ∀ z : ℂ, ‖z‖ ≤ β → symMultiAffine cA k (fun _ => z) ≠ 0 := by
    intro z hz hzero
    rw [hshift, clusterPoly_diag_eq_clusterDiagPoly (by omega)] at hzero
    have heq : clusterDiagPoly k (-(k : ℂ) * z) = A := sub_eq_zero.mp hzero
    have hw : ‖-(k : ℂ) * z‖ ≤ 1 + η := by
      rw [norm_mul, norm_neg, Complex.norm_natCast]
      calc
        (k : ℝ) * ‖z‖ ≤ (k : ℝ) * β := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
        _ ≤ 1 + η := hkβ
    have hlb := diagonal_poly_extended_disk_lower_bound hk hη0 hη hw
    rw [heq] at hlb
    linarith
  have hne := symmetric_multiaffine_polydisk_nonvanishing cA k hβ hdiag ℓ hℓ
  rw [hshift] at hne
  exact hne (sub_self A)

private theorem integral_Ioi_pow_mul_exp_neg (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => ((u : ℂ) ^ n) * Complex.exp (-(u : ℂ))) (Set.Ioi (0 : ℝ)) ∧
    ∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) ^ n) * Complex.exp (-(u : ℂ)) = (Nat.factorial n : ℂ) := by
  have hs : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hintR : MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ n * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
    have hG := Real.GammaIntegral_convergent hs
    refine hG.congr_fun ?_ measurableSet_Ioi
    intro u _
    dsimp only
    have hexp : (n + 1 : ℝ) - 1 = (n : ℝ) := by ring
    rw [hexp, Real.rpow_natCast, mul_comm]
  have hvalR : ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) = (Nat.factorial n : ℝ) := by
    have hG := Real.Gamma_eq_integral hs
    rw [Real.Gamma_nat_eq_factorial n] at hG
    have hfun : Set.EqOn (fun u : ℝ => u ^ n * Real.exp (-u))
        (fun u : ℝ => Real.exp (-u) * u ^ ((n + 1 : ℝ) - 1)) (Set.Ioi (0 : ℝ)) := by
      intro u _
      dsimp only
      have hexp : (n + 1 : ℝ) - 1 = (n : ℝ) := by ring
      rw [hexp, Real.rpow_natCast, mul_comm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun, ← hG]
  have hofReal : (fun u : ℝ => ((u : ℂ) ^ n) * Complex.exp (-(u : ℂ))) =
      (fun u : ℝ => Complex.ofRealCLM (u ^ n * Real.exp (-u))) := by
    funext u
    change ((u : ℂ) ^ n) * Complex.exp (-(u : ℂ)) = ((u ^ n * Real.exp (-u) : ℝ) : ℂ)
    push_cast [Complex.ofReal_exp]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hofReal]
    exact Complex.ofRealCLM.integrable_comp hintR
  · rw [hofReal, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hintR, hvalR]
    change ((Nat.factorial n : ℝ) : ℂ) = (Nat.factorial n : ℂ)
    norm_cast

/-- Exact Laplace-integral representation of the finite-cluster polynomial (Section 5.2):
    `∫_{u > 0} e^{-u} ∏_{j=1}^k (1 - u ℓ_j) du = clusterPoly k ℓ`. -/
theorem clusterIntegral_eq_clusterPoly (k : ℕ) (ℓ : Fin k → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * ∏ j : Fin k, (1 - (u : ℂ) * ℓ j) =
      clusterPoly k ℓ := by
  have hexpand : ∀ u : ℝ,
      Complex.exp (-(u : ℂ)) * ∏ j : Fin k, (1 - (u : ℂ) * ℓ j) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          ((-1 : ℂ) ^ S.card * (∏ j ∈ S, ℓ j)) * (((u : ℂ) ^ S.card) * Complex.exp (-(u : ℂ))) := by
    intro u
    have hprod : ∏ j : Fin k, (1 - (u : ℂ) * ℓ j) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ j ∈ S, (-(u : ℂ) * ℓ j) := by
      have h1 : ∀ j : Fin k, (1 - (u : ℂ) * ℓ j) = 1 + (-(u : ℂ) * ℓ j) := fun j => by ring
      simp_rw [h1]
      exact Finset.prod_one_add (Finset.univ : Finset (Fin k))
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _
    have hterm : ∏ j ∈ S, (-(u : ℂ) * ℓ j) =
        (-1 : ℂ) ^ S.card * (u : ℂ) ^ S.card * ∏ j ∈ S, ℓ j := by
      have h2 : ∀ j ∈ S, -(u : ℂ) * ℓ j = ((-1 : ℂ) * (u : ℂ)) * ℓ j := fun _ _ => by ring
      rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    rw [hterm]
    ring
  simp_rw [hexpand]
  have hint_sum : ∀ (T : Finset (Finset (Fin k))),
      MeasureTheory.IntegrableOn
        (fun u : ℝ => ∑ S ∈ T, ((-1 : ℂ) ^ S.card * (∏ j ∈ S, ℓ j)) *
          (((u : ℂ) ^ S.card) * Complex.exp (-(u : ℂ)))) (Set.Ioi (0 : ℝ)) ∧
      ∫ u in Set.Ioi (0 : ℝ), ∑ S ∈ T, ((-1 : ℂ) ^ S.card * (∏ j ∈ S, ℓ j)) *
          (((u : ℂ) ^ S.card) * Complex.exp (-(u : ℂ))) =
        ∑ S ∈ T, (-1 : ℂ) ^ S.card * (Nat.factorial S.card : ℂ) * ∏ j ∈ S, ℓ j := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp
    | insert S T hST ih =>
      have hS_int : MeasureTheory.IntegrableOn
          (fun u : ℝ => ((-1 : ℂ) ^ S.card * (∏ j ∈ S, ℓ j)) *
            (((u : ℂ) ^ S.card) * Complex.exp (-(u : ℂ)))) (Set.Ioi (0 : ℝ)) :=
        (integral_Ioi_pow_mul_exp_neg S.card).1.const_mul _
      simp_rw [Finset.sum_insert hST]
      refine ⟨hS_int.add ih.1, ?_⟩
      rw [MeasureTheory.integral_add hS_int ih.1, ih.2,
        MeasureTheory.integral_const_mul, (integral_Ioi_pow_mul_exp_neg S.card).2]
      ring
  exact (hint_sum (Finset.univ : Finset (Fin k)).powerset).2

/-- Section 5.2 unconditional lower bound on the finite-cluster Laplace integral:
    `1 / (32 * k^2) ≤ ‖∫_{u > 0} e^{-u} ∏_{j=1}^k (1 - u ℓ_j) du‖`. -/
theorem clusterIntegral_polydisk_lower_bound {k : ℕ} (hk : 2 ≤ k) {β η : ℝ}
    (hβ : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (100 * (k : ℝ) ^ 4))
    (hkβ : (k : ℝ) * β ≤ 1 + η) (ℓ : Fin k → ℂ) (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β) :
    (1 : ℝ) / (32 * (k : ℝ) ^ 2) ≤
      ‖∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * ∏ j : Fin k, (1 - (u : ℂ) * ℓ j)‖ := by
  rw [clusterIntegral_eq_clusterPoly]
  exact clusterPoly_polydisk_lower_bound hk hβ hη0 hη hkβ ℓ hℓ

/-- Section 5.2 case `k = 0`: the empty-cluster Laplace integral equals `1`. -/
theorem clusterIntegral_zero (ℓ : Fin 0 → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * ∏ j : Fin 0, (1 - (u : ℂ) * ℓ j) = 1 := by
  rw [clusterIntegral_eq_clusterPoly]
  simp [clusterPoly, symMultiAffine]

/-- Section 5.2 case `k = 1`: the single-cluster Laplace integral equals `1 - ℓ 0`. -/
theorem clusterIntegral_one (ℓ : Fin 1 → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(u : ℂ)) * ∏ j : Fin 1, (1 - (u : ℂ) * ℓ j) =
      1 - ℓ 0 := by
  rw [clusterIntegral_eq_clusterPoly]
  have hpow : (Finset.univ : Finset (Fin 1)).powerset = {∅, {(0 : Fin 1)}} := by decide
  unfold clusterPoly symMultiAffine
  rw [hpow, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- Elementary complex exponential Lipschitz bound: `‖exp z - 1‖ ≤ ‖z‖ * exp ‖z‖`. -/
theorem complex_norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let f : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * z)
  let f' : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * z) * z
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' s) s := by
    intro s _
    have hlinC : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by
      simpa using (hasDerivAt_id' (s : ℂ)).mul_const z
    have hexpC : HasDerivAt (fun w : ℂ => Complex.exp (w * z))
        (Complex.exp ((s : ℂ) * z) * z) (s : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp ((s : ℂ) * z)).comp (s : ℂ) hlinC
    simpa [f, f'] using hexpC.comp_ofReal
  have hcont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hf0 : f 0 = 1 := by dsimp [f]; simp
  have hf1 : f 1 = Complex.exp z := by dsimp [f]; simp
  rw [hf0, hf1] at hftc
  rw [← hftc]
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖f' s‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro s hs
    dsimp [f']
    rw [norm_mul, Complex.norm_exp]
    have hre : (((s : ℂ) * z).re) ≤ ‖z‖ := by
      calc
        (((s : ℂ) * z).re) ≤ ‖(s : ℂ) * z‖ := Complex.re_le_norm _
        _ = s * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs.1)]
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    have hexp : Real.exp (((s : ℂ) * z).re) ≤ Real.exp ‖z‖ := Real.exp_le_exp.mpr hre
    calc
      Real.exp (((s : ℂ) * z).re) * ‖z‖ ≤ Real.exp ‖z‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg z)
      _ = ‖z‖ * Real.exp ‖z‖ := mul_comm _ _
  have hle : ‖∫ s in (0 : ℝ)..1, f' s‖ ≤ ∫ _s in (0 : ℝ)..1, ‖z‖ * Real.exp ‖z‖ :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall hbound)
      (continuous_const.intervalIntegrable 0 1)
  simpa [intervalIntegral.integral_const] using hle

/-- Section 5.2 good-factor exponential approximation:
    if `‖(∑ g_j) - 1‖ ≤ η`, `∑ ‖g_j‖^2 ≤ C₂`, and `‖u g_j‖ ≤ 1/2`, then
    `∏ (1 - u g_j) = exp(-u + E)` with `‖E‖ ≤ η u + u^2 C₂`. -/
theorem good_product_exp_approx {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    {u η C₂ : ℝ} (hu : 0 ≤ u)
    (hsum : ‖(∑ j ∈ S, g j) - 1‖ ≤ η)
    (hsq : ∑ j ∈ S, ‖g j‖ ^ 2 ≤ C₂)
    (hsmall : ∀ j ∈ S, ‖(u : ℂ) * g j‖ ≤ 1 / 2) :
    ∃ E : ℂ,
      (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) = Complex.exp (-(u : ℂ) + E) ∧
      ‖E‖ ≤ η * u + u ^ 2 * C₂ := by
  let E : ℂ := (u : ℂ) * (1 - ∑ j ∈ S, g j) +
    ∑ j ∈ S, (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)
  refine ⟨E, ?_, ?_⟩
  · have hfac : ∀ j ∈ S, (1 : ℂ) - (u : ℂ) * g j =
        Complex.exp (-((u : ℂ) * g j) +
          (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)) := by
      intro j hj
      have hlt : ‖(u : ℂ) * g j‖ < 1 := lt_of_le_of_lt (hsmall j hj) (by norm_num)
      exact (complex_log_one_sub_quadratic hlt).1
    calc
      ∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)
        = ∏ j ∈ S, Complex.exp (-((u : ℂ) * g j) +
            (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)) :=
          Finset.prod_congr rfl hfac
      _ = Complex.exp (∑ j ∈ S, (-((u : ℂ) * g j) +
            (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j))) :=
          (Complex.exp_sum _ _).symm
      _ = Complex.exp (-(u : ℂ) + E) := by
          congr 1
          dsimp [E]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
  · have h1 : ‖(u : ℂ) * (1 - ∑ j ∈ S, g j)‖ ≤ η * u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, norm_sub_rev]
      calc
        u * ‖(∑ j ∈ S, g j) - 1‖ ≤ u * η := mul_le_mul_of_nonneg_left hsum hu
        _ = η * u := mul_comm _ _
    have h2 : ‖∑ j ∈ S, (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)‖ ≤
        u ^ 2 * C₂ := by
      calc
        ‖∑ j ∈ S, (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)‖
          ≤ ∑ j ∈ S, ‖Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ S, u ^ 2 * ‖g j‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro j hj
            have hle : ‖(u : ℂ) * g j‖ ≤ 1 / 2 := hsmall j hj
            have hlt : ‖(u : ℂ) * g j‖ < 1 := lt_of_le_of_lt hle (by norm_num)
            have hpt := (complex_log_one_sub_quadratic hlt).2
            have hden : (1 : ℝ) ≤ 2 * (1 - ‖(u : ℂ) * g j‖) := by linarith
            have hdiv : ‖(u : ℂ) * g j‖ ^ 2 / (2 * (1 - ‖(u : ℂ) * g j‖)) ≤
                ‖(u : ℂ) * g j‖ ^ 2 := by
              exact div_le_self (sq_nonneg _) hden
            have hnorm_sq : ‖(u : ℂ) * g j‖ ^ 2 = u ^ 2 * ‖g j‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, mul_pow]
            exact hpt.trans (hnorm_sq ▸ hdiv)
        _ = u ^ 2 * ∑ j ∈ S, ‖g j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ u ^ 2 * C₂ := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
    calc
      ‖E‖ ≤ ‖(u : ℂ) * (1 - ∑ j ∈ S, g j)‖ +
          ‖∑ j ∈ S, (Complex.log ((1 : ℂ) - (u : ℂ) * g j) + (u : ℂ) * g j)‖ :=
        norm_add_le _ _
      _ ≤ η * u + u ^ 2 * C₂ := add_le_add h1 h2

/-- Section 5.2 bad-factor envelope on `[0, ∞)`:
    if `‖ℓ_j‖ ≤ β` and `k * β ≤ 1 + η`, then `e^{-u} ‖∏_{j=1}^k (1 - u ℓ_j)‖ ≤ e^{η u}`. -/
theorem bad_product_exp_envelope {k : ℕ} (ℓ : Fin k → ℂ) {u β η : ℝ}
    (hu : 0 ≤ u) (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β) (hkβ : (k : ℝ) * β ≤ 1 + η) :
    Real.exp (-u) * ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖ ≤ Real.exp (η * u) := by
  have hprod : ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖ ≤ Real.exp (u * (1 + η)) := by
    rw [norm_prod]
    have hfac : ∀ j : Fin k, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ Real.exp (u * β) := by
      intro j
      have htri : ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ 1 + u * β := by
        calc
          ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * ℓ j‖ := norm_sub_le _ _
          _ = 1 + u * ‖ℓ j‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
          _ ≤ 1 + u * β := by linarith [mul_le_mul_of_nonneg_left (hℓ j) hu]
      have hexp : 1 + u * β ≤ Real.exp (u * β) := by
        linarith [Real.add_one_le_exp (u * β)]
      exact htri.trans hexp
    have hprod_le : ∀ s : Finset (Fin k),
        ∏ j ∈ s, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ ∏ _j ∈ s, Real.exp (u * β) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfac a) ih (Finset.prod_nonneg (fun j _ => norm_nonneg _))
          (Real.exp_pos (u * β)).le
    calc
      ∏ j : Fin k, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖
        ≤ ∏ _j : Fin k, Real.exp (u * β) := hprod_le Finset.univ
      _ = (Real.exp (u * β)) ^ k := by simp
      _ = Real.exp ((k : ℝ) * (u * β)) := (Real.exp_nat_mul (u * β) k).symm
      _ = Real.exp (u * ((k : ℝ) * β)) := by ring_nf
      _ ≤ Real.exp (u * (1 + η)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkβ hu)
  calc
    Real.exp (-u) * ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖
      ≤ Real.exp (-u) * Real.exp (u * (1 + η)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos (-u)).le
    _ = Real.exp (-u + u * (1 + η)) := (Real.exp_add _ _).symm
    _ = Real.exp (η * u) := by ring_nf

/-- Section 5.2 main-interval `[0, U]` comparison error between the actual integrand and the
    finite-cluster comparison integrand:
    `‖∫_{0}^{U} (∏_{good}(1 - u g_j) - e^{-u}) ∏_{bad}(1 - u ℓ_j) du‖ ≤ 4 U (η U + U^2 C₂)`. -/
theorem finite_cluster_main_interval_error {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    {k : ℕ} (ℓ : Fin k → ℂ) {U β η C₂ : ℝ}
    (hU : 0 ≤ U) (hη : 0 ≤ η) (hC₂ : 0 ≤ C₂)
    (hsum : ‖(∑ j ∈ S, g j) - 1‖ ≤ η)
    (hsq : ∑ j ∈ S, ‖g j‖ ^ 2 ≤ C₂)
    (hsmall : ∀ j ∈ S, U * ‖g j‖ ≤ 1 / 2)
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkβ : (k : ℝ) * β ≤ 1 + η)
    (hηU : η * U ≤ 1 / 2)
    (hEU : η * U + U ^ 2 * C₂ ≤ 1 / 2) :
    ‖∫ u in (0 : ℝ)..U,
        ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
      4 * U * (η * U + U ^ 2 * C₂) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq_e : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) U,
      ‖((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
        4 * (η * U + U ^ 2 * C₂) := by
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu.1
    have huU : u ≤ U := hu.2
    have hsmall_u : ∀ j ∈ S, ‖(u : ℂ) * g j‖ ≤ 1 / 2 := by
      intro j hj
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      exact (mul_le_mul_of_nonneg_right huU (norm_nonneg (g j))).trans (hsmall j hj)
    obtain ⟨E, hprod, hE⟩ := good_product_exp_approx S g hu0 hsum hsq hsmall_u
    have hE_le : ‖E‖ ≤ η * U + U ^ 2 * C₂ := by
      have h1 : η * u ≤ η * U := mul_le_mul_of_nonneg_left huU hη
      have h2 : u ^ 2 * C₂ ≤ U ^ 2 * C₂ := by
        have hsq_u : u ^ 2 ≤ U ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq_u hC₂
      linarith
    have hexpE : Real.exp ‖E‖ ≤ 2 :=
      (Real.exp_le_exp.mpr (hE_le.trans hEU)).trans hexp_half
    have hηu : Real.exp (η * u) ≤ 2 :=
      (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left huU hη).trans hηU)).trans hexp_half
    have hdiff : (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ)) =
        Complex.exp (-(u : ℂ)) * (Complex.exp E - 1) := by
      rw [hprod, Complex.exp_add]
      ring
    have hbad := bad_product_exp_envelope ℓ hu0 hℓ hkβ
    have hexp_neg : ‖Complex.exp (-(u : ℂ))‖ = Real.exp (-u) := by
      rw [Complex.norm_exp]
      simp
    have hE_nonneg : 0 ≤ η * U + U ^ 2 * C₂ := by positivity
    calc
      ‖((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖
        = ‖Complex.exp E - 1‖ *
            (Real.exp (-u) * ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖) := by
          rw [hdiff, norm_mul, norm_mul, hexp_neg]
          ring
      _ ≤ (‖E‖ * Real.exp ‖E‖) * Real.exp (η * u) :=
          mul_le_mul (complex_norm_exp_sub_one_le E) hbad
            (mul_nonneg (Real.exp_pos (-u)).le (norm_nonneg _))
            (mul_nonneg (norm_nonneg E) (Real.exp_pos ‖E‖).le)
      _ ≤ ((η * U + U ^ 2 * C₂) * 2) * 2 := by
          have h1 : ‖E‖ * Real.exp ‖E‖ ≤ (η * U + U ^ 2 * C₂) * 2 :=
            mul_le_mul hE_le hexpE (Real.exp_pos ‖E‖).le hE_nonneg
          exact mul_le_mul h1 hηu (Real.exp_pos (η * u)).le (by positivity)
      _ = 4 * (η * U + U ^ 2 * C₂) := by ring
  have hle : ‖∫ u in (0 : ℝ)..U,
        ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
      ∫ _u in (0 : ℝ)..U, 4 * (η * U + U ^ 2 * C₂) :=
    intervalIntegral.norm_integral_le_of_norm_le hU
      (Filter.Eventually.of_forall hbound)
      (continuous_const.intervalIntegrable 0 U)
  have hrhs : (∫ _u in (0 : ℝ)..U, 4 * (η * U + U ^ 2 * C₂)) =
      4 * U * (η * U + U ^ 2 * C₂) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  exact hle.trans_eq hrhs

/-- Elementary monotonicity: for `0 < U ≤ u`, `U * log (1 + u) ≤ u * log (1 + U)`,
    i.e., `log (1 + u) / u` is antitone on `(0, ∞)`. -/
theorem log_one_add_div_antitone {U u : ℝ} (hU : 0 < U) (hUu : U ≤ u) :
    U * Real.log (1 + u) ≤ u * Real.log (1 + U) := by
  have h1U : 0 < 1 + U := by linarith
  have hlogU : U / (1 + U) ≤ Real.log (1 + U) := by
    have hinv : 0 < (1 + U)⁻¹ := inv_pos.mpr h1U
    have h := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h
    have hEq : 1 - (1 + U)⁻¹ = U / (1 + U) := by field_simp; ring
    linarith
  let f : ℝ → ℝ := fun x => x * Real.log (1 + U) - U * Real.log (1 + x)
  have hderiv_at : ∀ x ∈ Set.Ioi U, HasDerivAt f (Real.log (1 + U) - U / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by have : U < x := hx; linarith
    have h1 : HasDerivAt (fun s : ℝ => s * Real.log (1 + U)) (Real.log (1 + U)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log (1 + U))
    have h2 : HasDerivAt (fun s : ℝ => 1 + s) 1 x :=
      (hasDerivAt_id x).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x :=
      h2.log h1x.ne'
    have h4 : HasDerivAt (fun s : ℝ => U * Real.log (1 + s)) (U / (1 + x)) x := by
      refine (h3.const_mul U).congr_deriv ?_
      ring
    exact h1.sub h4
  have hcont : ContinuousOn f (Set.Ici U) := by
    refine (continuousOn_id.mul continuousOn_const).sub ?_
    refine continuousOn_const.mul
      (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_)
    intro x hx
    have : U ≤ x := hx
    exact (by linarith : (0 : ℝ) < 1 + x).ne'
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici U)) := by
    rw [interior_Ici]
    intro x hx
    exact (hderiv_at x hx).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici U), 0 ≤ deriv f x := by
    rw [interior_Ici]
    intro x hx
    rw [(hderiv_at x hx).deriv]
    have hle : U / (1 + x) ≤ U / (1 + U) :=
      div_le_div_of_nonneg_left hU.le h1U (by have : U < x := hx; linarith)
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici U) hcont hdiff hnonneg
  have hfu : f U ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hUu) hUu
  dsimp [f] at hfu
  linarith

/-- Exact tail integral of `e^{-c u}` on `(U, ∞)` for `c > 0`. -/
theorem integral_Ioi_exp_neg_mul_tail {c : ℝ} (hc : 0 < c) (U : ℝ) :
    ∫ u in Set.Ioi U, Real.exp (-c * u) = Real.exp (-c * U) / c := by
  let F : ℝ → ℝ := fun u => -Real.exp (-c * u) / c
  have hderiv : ∀ u ∈ Set.Ici U, HasDerivAt F (Real.exp (-c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -c * s) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    have h2 := ((h1.exp).neg).div_const c
    refine h2.congr_deriv ?_
    field_simp [hc.ne']
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-c * u)) (Set.Ioi U) :=
    integrableOn_exp_mul_Ioi (by linarith) U
  have htop : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -c < 0) Filter.tendsto_id)
    simpa [F] using (h0.neg).div_const c
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp [F]
  ring

private lemma bad_product_tail_envelope {k : ℕ} (ℓ : Fin k → ℂ) {U u β : ℝ}
    (hU : 0 < U) (hUu : U ≤ u) (hβ : β ≤ 1)
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U) :
    ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖ ≤ Real.exp ((1 / 10 : ℝ) * u) := by
  have hu0 : 0 ≤ u := le_trans hU.le hUu
  have h1u : 0 < 1 + u := by linarith
  have hfac : ∀ j : Fin k, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ 1 + u := by
    intro j
    calc
      ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * ℓ j‖ := norm_sub_le _ _
      _ = 1 + u * ‖ℓ j‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      _ ≤ 1 + u * 1 := by
          linarith [mul_le_mul_of_nonneg_left ((hℓ j).trans hβ) hu0]
      _ = 1 + u := by ring
  have hprod_le : ∀ s : Finset (Fin k),
      ∏ j ∈ s, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ ≤ ∏ _j ∈ s, (1 + u) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfac a) ih (Finset.prod_nonneg (fun j _ => norm_nonneg _)) h1u.le
  have hklog : (k : ℝ) * Real.log (1 + u) ≤ (1 / 10 : ℝ) * u := by
    have hmono := log_one_add_div_antitone hU hUu
    have hmul : U * ((k : ℝ) * Real.log (1 + u)) ≤ u * ((k : ℝ) * Real.log (1 + U)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 := mul_le_mul_of_nonneg_left hmono hk0
      linarith
    have h2 : u * ((k : ℝ) * Real.log (1 + U)) ≤ u * ((1 / 10 : ℝ) * U) :=
      mul_le_mul_of_nonneg_left hkU hu0
    have h3 : U * ((k : ℝ) * Real.log (1 + u)) ≤ U * ((1 / 10 : ℝ) * u) := by linarith
    exact le_of_mul_le_mul_left h3 hU
  calc
    ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖
      = ∏ j : Fin k, ‖(1 : ℂ) - (u : ℂ) * ℓ j‖ := by rw [norm_prod]
    _ ≤ ∏ _j : Fin k, (1 + u) := hprod_le Finset.univ
    _ = (1 + u) ^ k := by simp
    _ = (Real.exp (Real.log (1 + u))) ^ k := by rw [Real.exp_log h1u]
    _ = Real.exp ((k : ℝ) * Real.log (1 + u)) := (Real.exp_nat_mul (Real.log (1 + u)) k).symm
    _ ≤ Real.exp ((1 / 10 : ℝ) * u) := Real.exp_le_exp.mpr hklog

private lemma continuous_finset_linear_prod {ι : Type*} (S : Finset ι) (a : ι → ℂ) :
    Continuous (fun u : ℝ => ∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * a j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hfac : Continuous (fun u : ℝ => (1 : ℂ) - (u : ℂ) * a i) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    convert hfac.mul ih using 1
    ext u
    exact Finset.prod_insert hi

/-- Section 5.2 comparison-integrand tail bound on `(U, ∞)`:
    if `0 < U`, `β ≤ 1`, `‖ℓ j‖ ≤ β`, and `k log (1 + U) ≤ (1 / 10) U`, then
    `‖∫_{u > U} e^{-u} ∏_{j=1}^k (1 - u ℓ_j) du‖ ≤ (10 / 9) e^{-(9/10) U}`. -/
theorem clusterIntegral_tail_bound {k : ℕ} (ℓ : Fin k → ℂ) {U β : ℝ}
    (hU : 0 < U) (hβ : β ≤ 1)
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U) :
    ‖∫ u in Set.Ioi U, Complex.exp (-(u : ℂ)) * ∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖ ≤
      (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U) := by
  let f : ℝ → ℂ := fun u => Complex.exp (-(u : ℂ)) * ∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)
  have hf_cont : Continuous f :=
    (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul
      (continuous_finset_linear_prod Finset.univ ℓ)
  have hnorm_le : ∀ u ∈ Set.Ioi U, ‖f u‖ ≤ Real.exp (-(9 / 10 : ℝ) * u) := by
    intro u hu
    have hUu : U ≤ u := le_of_lt hu
    have hbad := bad_product_tail_envelope ℓ hU hUu hβ hℓ hkU
    have hexp_neg : ‖Complex.exp (-(u : ℂ))‖ = Real.exp (-u) := by
      rw [Complex.norm_exp]; simp
    dsimp [f]
    rw [norm_mul, hexp_neg]
    calc
      Real.exp (-u) * ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖
        ≤ Real.exp (-u) * Real.exp ((1 / 10 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hbad (Real.exp_pos (-u)).le
      _ = Real.exp (-u + (1 / 10 : ℝ) * u) := (Real.exp_add _ _).symm
      _ = Real.exp (-(9 / 10 : ℝ) * u) := by ring_nf
  have hdom_int : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(9 / 10 : ℝ) * u))
      (Set.Ioi U) :=
    integrableOn_exp_mul_Ioi (by norm_num) U
  have hint_norm : MeasureTheory.IntegrableOn (fun u : ℝ => ‖f u‖) (Set.Ioi U) := by
    refine hdom_int.mono' (hf_cont.norm.aestronglyMeasurable) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hnorm_le u hu
  have htail := integral_Ioi_exp_neg_mul_tail (by norm_num : (0 : ℝ) < 9 / 10) U
  calc
    ‖∫ u in Set.Ioi U, f u‖
      ≤ ∫ u in Set.Ioi U, ‖f u‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u in Set.Ioi U, Real.exp (-(9 / 10 : ℝ) * u) :=
        MeasureTheory.setIntegral_mono_on hint_norm hdom_int measurableSet_Ioi hnorm_le
    _ = Real.exp (-(9 / 10 : ℝ) * U) / (9 / 10 : ℝ) := htail
    _ = (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U) := by ring

/-- Section 5.2 actual-integrand tail bound on `[U, m]` (from Equation `eq:large-envelope`):
    if `0 < U ≤ m`, `η ≤ 1 / 10`, `β ≤ 1`, the good product obeys the envelope
    `‖∏_{good} (1 - u g_j)‖ ≤ e^{-(1 - η) u}` on `(U, m]`, `‖ℓ j‖ ≤ β`, and
    `k log (1 + U) ≤ (1 / 10) U`, then
    `‖∫_{U}^{m} (∏_{good}(1 - u g_j)) (∏_{bad}(1 - u ℓ_j)) du‖ ≤ (5 / 4) e^{-(4/5) U}`. -/
theorem actual_integrand_tail_bound {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    {k : ℕ} (ℓ : Fin k → ℂ) {U m β η : ℝ}
    (hU : 0 < U) (hUm : U ≤ m) (hη : η ≤ 1 / 10) (hβ : β ≤ 1)
    (hgood : ∀ u ∈ Set.Ioc U m,
      ‖∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)‖ ≤ Real.exp (-(1 - η) * u))
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U) :
    ‖∫ u in U..m,
        (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
      (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) := by
  have hbound : ∀ u ∈ Set.Ioc U m,
      ‖(∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
        Real.exp (-(4 / 5 : ℝ) * u) := by
    intro u hu
    have hUu : U ≤ u := le_of_lt hu.1
    have hu0 : 0 ≤ u := le_trans hU.le hUu
    have hbad := bad_product_tail_envelope ℓ hU hUu hβ hℓ hkU
    rw [norm_mul]
    calc
      ‖∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)‖ *
          ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖
        ≤ Real.exp (-(1 - η) * u) * Real.exp ((1 / 10 : ℝ) * u) :=
          mul_le_mul (hgood u hu) hbad (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((-(1 - η) + 1 / 10) * u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(4 / 5 : ℝ) * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
  have hle : ‖∫ u in U..m,
        (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
      ∫ u in U..m, Real.exp (-(4 / 5 : ℝ) * u) :=
    intervalIntegral.norm_integral_le_of_norm_le hUm
      (Filter.Eventually.of_forall hbound)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable U m)
  let F : ℝ → ℝ := fun u => -(5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * u)
  have hderiv : ∀ u ∈ Set.uIcc U m, HasDerivAt F (Real.exp (-(4 / 5 : ℝ) * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -(4 / 5 : ℝ) * s) (-(4 / 5 : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(4 / 5 : ℝ))
    have h2 := (h1.exp).const_mul (-(5 / 4 : ℝ))
    refine h2.congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable U m)
  rw [hftc] at hle
  dsimp [F] at hle
  linarith [Real.exp_pos (-(4 / 5 : ℝ) * m)]

/-- Section 5.2 full comparison bound between the actual integral `J = ∫_0^m G(u) du`
    and the finite-cluster Laplace integral `K = ∫_{u > 0} e^{-u} ∏_{bad}(1 - u ℓ_j) du`:
    `‖J - K‖ ≤ 4 U (η U + U^2 C₂) + (5 / 4) e^{-(4/5) U} + (10 / 9) e^{-(9/10) U}`. -/
theorem finite_cluster_integral_comparison {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    {k : ℕ} (ℓ : Fin k → ℂ) {U m β η C₂ : ℝ}
    (hU : 0 < U) (hUm : U ≤ m) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (hβ : β ≤ 1) (hC₂ : 0 ≤ C₂)
    (hsum : ‖(∑ j ∈ S, g j) - 1‖ ≤ η)
    (hsq : ∑ j ∈ S, ‖g j‖ ^ 2 ≤ C₂)
    (hsmall : ∀ j ∈ S, U * ‖g j‖ ≤ 1 / 2)
    (hgood : ∀ u ∈ Set.Ioc U m,
      ‖∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)‖ ≤ Real.exp (-(1 - η) * u))
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkβ : (k : ℝ) * β ≤ 1 + η)
    (hηU : η * U ≤ 1 / 2)
    (hEU : η * U + U ^ 2 * C₂ ≤ 1 / 2)
    (hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U) :
    ‖(∫ u in (0 : ℝ)..m,
        (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))) -
      (∫ u in Set.Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ)) * ∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ ≤
      4 * U * (η * U + U ^ 2 * C₂) +
        (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) +
        (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U) := by
  let fActual : ℝ → ℂ := fun u =>
    (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) * (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))
  let fComp : ℝ → ℂ := fun u =>
    Complex.exp (-(u : ℂ)) * (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))
  have hfActual_cont : Continuous fActual :=
    (continuous_finset_linear_prod S g).mul (continuous_finset_linear_prod Finset.univ ℓ)
  have hfComp_cont : Continuous fComp :=
    (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul
      (continuous_finset_linear_prod Finset.univ ℓ)
  have hJ_split : (∫ u in (0 : ℝ)..m, fActual u) =
      (∫ u in (0 : ℝ)..U, fActual u) + (∫ u in U..m, fActual u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hfActual_cont.intervalIntegrable 0 U) (hfActual_cont.intervalIntegrable U m)).symm
  have hfComp_main_int : MeasureTheory.IntegrableOn fComp (Set.Ioc (0 : ℝ) U) :=
    hfComp_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfComp_tail_int : MeasureTheory.IntegrableOn fComp (Set.Ioi U) := by
    refine (integrableOn_exp_mul_Ioi (by norm_num : -(9 / 10 : ℝ) < 0) U).mono'
      hfComp_cont.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hbad := bad_product_tail_envelope ℓ hU (le_of_lt hu) hβ hℓ hkU
    have hexp_neg : ‖Complex.exp (-(u : ℂ))‖ = Real.exp (-u) := by
      rw [Complex.norm_exp]; simp
    dsimp [fComp]
    rw [norm_mul, hexp_neg]
    calc
      Real.exp (-u) * ‖∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖
        ≤ Real.exp (-u) * Real.exp ((1 / 10 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hbad (Real.exp_pos (-u)).le
      _ = Real.exp (-u + (1 / 10 : ℝ) * u) := (Real.exp_add _ _).symm
      _ = Real.exp (-(9 / 10 : ℝ) * u) := by ring_nf
  have hK_split : (∫ u in Set.Ioi (0 : ℝ), fComp u) =
      (∫ u in (0 : ℝ)..U, fComp u) + (∫ u in Set.Ioi U, fComp u) := by
    have hunion : Set.Ioc (0 : ℝ) U ∪ Set.Ioi U = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hU.le
    rw [← hunion,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hfComp_main_int hfComp_tail_int,
      intervalIntegral.integral_of_le hU.le]
  have hmain_sub : (∫ u in (0 : ℝ)..U, fActual u) - (∫ u in (0 : ℝ)..U, fComp u) =
      ∫ u in (0 : ℝ)..U,
        ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)) := by
    rw [← intervalIntegral.integral_sub
      (hfActual_cont.intervalIntegrable 0 U) (hfComp_cont.intervalIntegrable 0 U)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [fActual, fComp]
    ring
  have hdiff_eq : (∫ u in (0 : ℝ)..m, fActual u) - (∫ u in Set.Ioi (0 : ℝ), fComp u) =
      ((∫ u in (0 : ℝ)..U,
          ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
            (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))) +
        (∫ u in U..m, fActual u)) - (∫ u in Set.Ioi U, fComp u) := by
    rw [hJ_split, hK_split, ← hmain_sub]
    ring
  have h1 := finite_cluster_main_interval_error S g ℓ hU.le hη0 hC₂ hsum hsq hsmall hℓ hkβ hηU hEU
  have h2 := actual_integrand_tail_bound S g ℓ hU hUm hη hβ hgood hℓ hkU
  have h3 := clusterIntegral_tail_bound ℓ hU hβ hℓ hkU
  change ‖(∫ u in (0 : ℝ)..m, fActual u) - (∫ u in Set.Ioi (0 : ℝ), fComp u)‖ ≤ _
  rw [hdiff_eq]
  have htri1 := norm_sub_le
    ((∫ u in (0 : ℝ)..U,
        ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))) +
      (∫ u in U..m, fActual u))
    (∫ u in Set.Ioi U, fComp u)
  have htri2 := norm_add_le
    (∫ u in (0 : ℝ)..U,
      ((∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) - Complex.exp (-(u : ℂ))) *
        (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)))
    (∫ u in U..m, fActual u)
  linarith

/-- Section 5.2 unified finite-cluster contradiction (covering all `k : ℕ`, i.e.,
    `k = 0`, `k = 1`, and `k ≥ 2`): combining the polydisk lower bound on `K` with
    `finite_cluster_integral_comparison`, no configuration can satisfy `‖J‖` plus
    the comparison/tail error strictly below the lower bound on `K`. -/
theorem finite_cluster_scale_contradiction {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    {k : ℕ} (ℓ : Fin k → ℂ) {U m β η C₂ : ℝ}
    (hU : 0 < U) (hUm : U ≤ m) (hβ0 : 0 < β) (hβ : β ≤ 501 / 1000)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) (hC₂ : 0 ≤ C₂)
    (hηk : 2 ≤ k → η ≤ 1 / (100 * (k : ℝ) ^ 4))
    (hsum : ‖(∑ j ∈ S, g j) - 1‖ ≤ η)
    (hsq : ∑ j ∈ S, ‖g j‖ ^ 2 ≤ C₂)
    (hsmall : ∀ j ∈ S, U * ‖g j‖ ≤ 1 / 2)
    (hgood : ∀ u ∈ Set.Ioc U m,
      ‖∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)‖ ≤ Real.exp (-(1 - η) * u))
    (hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β)
    (hkβ : (k : ℝ) * β ≤ 1 + η)
    (hηU : η * U ≤ 1 / 2)
    (hEU : η * U + U ^ 2 * C₂ ≤ 1 / 2)
    (hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U)
    (hJ : ‖∫ u in (0 : ℝ)..m,
        (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ +
      (4 * U * (η * U + U ^ 2 * C₂) +
        (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) +
        (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U)) <
      (if k = 0 then (1 : ℝ) else if k = 1 then 499 / 1000 else 1 / (32 * (k : ℝ) ^ 2))) :
    False := by
  have hK_lower :
      (if k = 0 then (1 : ℝ) else if k = 1 then 499 / 1000 else 1 / (32 * (k : ℝ) ^ 2)) ≤
        ‖∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * ∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)‖ := by
    match k with
    | 0 =>
      simp only [↓reduceIte]
      rw [clusterIntegral_zero ℓ, norm_one]
    | 1 =>
      simp only [Nat.one_ne_zero, ↓reduceIte]
      rw [clusterIntegral_one ℓ]
      have htri : ‖(1 : ℂ)‖ - ‖ℓ 0‖ ≤ ‖(1 : ℂ) - ℓ 0‖ := norm_sub_norm_le 1 (ℓ 0)
      rw [norm_one] at htri
      linarith [hℓ 0]
    | n + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        Nat.reduceEqDiff]
      exact clusterIntegral_polydisk_lower_bound (by omega) hβ0 hη0 (hηk (by omega)) hkβ ℓ hℓ
  have hcomp := finite_cluster_integral_comparison S g ℓ hU hUm hη0 hη (by linarith) hC₂
    hsum hsq hsmall hgood hℓ hkβ hηU hEU hkU
  set J : ℂ := ∫ u in (0 : ℝ)..m,
    (∏ j ∈ S, ((1 : ℂ) - (u : ℂ) * g j)) *
      (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))
  set K : ℂ := ∫ u in Set.Ioi (0 : ℝ),
    Complex.exp (-(u : ℂ)) * ∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)
  have hK_le : ‖K‖ ≤ ‖J‖ + ‖J - K‖ := by
    simpa [sub_sub_cancel] using norm_sub_le J (J - K)
  linarith

#print axioms clusterPoly_diag_eq_clusterDiagPoly
#print axioms poly_nonvanishing_polar_step
#print axioms symmetric_multiaffine_polydisk_nonvanishing
#print axioms clusterPoly_polydisk_lower_bound
#print axioms clusterIntegral_eq_clusterPoly
#print axioms clusterIntegral_polydisk_lower_bound
#print axioms clusterIntegral_zero
#print axioms clusterIntegral_one
#print axioms complex_norm_exp_sub_one_le
#print axioms good_product_exp_approx
#print axioms bad_product_exp_envelope
#print axioms finite_cluster_main_interval_error
#print axioms log_one_add_div_antitone
#print axioms integral_Ioi_exp_neg_mul_tail
#print axioms clusterIntegral_tail_bound
#print axioms actual_integrand_tail_bound
#print axioms finite_cluster_integral_comparison
#print axioms finite_cluster_scale_contradiction

/-! ## Section 5.1 (`Small scale: β ≤ 10⁻¹²`): Large-offset tail envelope and all three branches -/

/-- Section 5.1 large-offset exponent decay (`eq:large-envelope`):
    for `x ≥ 0.001` and `0 ≤ η ≤ 2e-10`,
    `-(1 - η) x + (1 + η) log(1 + x) ≤ -0.00049 x`. -/
theorem large_offset_exponent_bound {x η : ℝ} (hx : (1 / 1000 : ℝ) ≤ x)
    (hη0 : 0 ≤ η) (hη : η ≤ (2 : ℝ) / 10 ^ 10) :
    -(1 - η) * x + (1 + η) * Real.log (1 + x) ≤ -(49 / 100000 : ℝ) * x := by
  have hx0 : (0 : ℝ) < 1 / 1000 := by norm_num
  have hanti := log_one_add_div_antitone hx0 hx
  have hlog_pt : Real.log (1 + (1 / 1000 : ℝ)) ≤ (999501 / 1000000000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 999501 / 1000000000) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hlt : (1 + (1 / 1000 : ℝ)) ≤ Real.exp (999501 / 1000000000 : ℝ) := by linarith
    have h := Real.log_le_log (by norm_num) hlt
    rwa [Real.log_exp] at h
  have hlog_x : Real.log (1 + x) ≤ (999501 / 1000000 : ℝ) * x := by
    have h1 : (1 / 1000 : ℝ) * Real.log (1 + x) ≤ x * (999501 / 1000000000 : ℝ) :=
      le_trans hanti (mul_le_mul_of_nonneg_left hlog_pt (by linarith))
    linarith
  have hmul : (1 + η) * Real.log (1 + x) ≤ (1 + η) * ((999501 / 1000000 : ℝ) * x) :=
    mul_le_mul_of_nonneg_left hlog_x (by linarith)
  nlinarith

/-- Section 5.1 tail integral bound on `[U₁, m]` from `eq:large-envelope`:
    when `β U₁ ≥ 0.001` and `‖G u‖ ≤ exp((-(1-η) β u + (1+η) log(1 + β u)) / β)` on `[U₁, m]`,
    `‖∫_{U₁}^m G(u) du‖ ≤ (100000 / 49) * exp(-0.00049 * U₁)`. -/
theorem large_offset_tail_integral_bound {G : ℝ → ℂ} {β η U₁ m : ℝ}
    (hβ : 0 < β) (hη0 : 0 ≤ η) (hη : η ≤ (2 : ℝ) / 10 ^ 10)
    (hUm : U₁ ≤ m) (hβU : (1 / 1000 : ℝ) ≤ β * U₁)
    (hGcont : ContinuousOn G (Set.Icc U₁ m))
    (hGenv : ∀ u ∈ Set.Icc U₁ m,
      ‖G u‖ ≤ Real.exp ((-(1 - η) * (β * u) + (1 + η) * Real.log (1 + β * u)) / β)) :
    ‖∫ u in U₁..m, G u‖ ≤ (100000 / 49 : ℝ) * Real.exp (-(49 / 100000 : ℝ) * U₁) := by
  have hc : (0 : ℝ) < 49 / 100000 := by norm_num
  have hG_int : IntervalIntegrable G MeasureTheory.volume U₁ m :=
    (hGcont.mono (by rw [Set.uIcc_of_le hUm])).intervalIntegrable
  have hdom_cont : Continuous (fun u : ℝ => Real.exp (-(49 / 100000 : ℝ) * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hdom_Ioi : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (-(49 / 100000 : ℝ) * u)) (Set.Ioi U₁) :=
    integrableOn_exp_mul_Ioi (by linarith) U₁
  have hpt : ∀ u ∈ Set.Icc U₁ m, ‖G u‖ ≤ Real.exp (-(49 / 100000 : ℝ) * u) := by
    intro u hu
    have hβu : (1 / 1000 : ℝ) ≤ β * u := le_trans hβU (mul_le_mul_of_nonneg_left hu.1 hβ.le)
    have hexp := large_offset_exponent_bound hβu hη0 hη
    have hdiv : (-(1 - η) * (β * u) + (1 + η) * Real.log (1 + β * u)) / β ≤
        -(49 / 100000 : ℝ) * u := by
      rw [div_le_iff₀ hβ]
      nlinarith
    exact le_trans (hGenv u hu) (Real.exp_le_exp.mpr hdiv)
  have hnorm_le : ‖∫ u in U₁..m, G u‖ ≤
      ∫ u in U₁..m, Real.exp (-(49 / 100000 : ℝ) * u) := by
    calc
      ‖∫ u in U₁..m, G u‖ ≤ ∫ u in U₁..m, ‖G u‖ :=
        intervalIntegral.norm_integral_le_integral_norm hUm
      _ ≤ ∫ u in U₁..m, Real.exp (-(49 / 100000 : ℝ) * u) :=
        intervalIntegral.integral_mono_on hUm hG_int.norm (hdom_cont.intervalIntegrable U₁ m) hpt
  have hsub : ∫ u in U₁..m, Real.exp (-(49 / 100000 : ℝ) * u) ≤
      ∫ u in Set.Ioi U₁, Real.exp (-(49 / 100000 : ℝ) * u) := by
    rw [intervalIntegral.integral_of_le hUm]
    exact MeasureTheory.setIntegral_mono_set hdom_Ioi
      (Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall (fun u hu => hu.1))
  have htail := integral_Ioi_exp_neg_mul_tail hc U₁
  have hval : Real.exp (-(49 / 100000 : ℝ) * U₁) / (49 / 100000 : ℝ) =
      (100000 / 49 : ℝ) * Real.exp (-(49 / 100000 : ℝ) * U₁) := by ring
  linarith

/-- Section 5.1, Branch 1 (`A ≥ 0.01`, where `A = p.re > 0`):
    one-step integration by parts gives
    `‖p ∫₀^{U₁} G(u) du - 1‖ ≤ exp(-A U₁ / 2) + 4.008 Q / A²`. -/
theorem small_scale_branch1_large_A {G P₀ : ℝ → ℂ} {p : ℂ} {Q U₁ : ℝ}
    (hU₁ : 0 ≤ U₁) (hQ : 0 < Q) (hA : 0 < p.re)
    (hG0 : G 0 = 1)
    (hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt G (-P₀ u * G u) u)
    (hGcont : ContinuousOn G (Set.uIcc (0 : ℝ) U₁))
    (hPcont : ContinuousOn P₀ (Set.uIcc (0 : ℝ) U₁))
    (hPbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀ u - p‖ ≤ (1002 / 1000 : ℝ) * Q * u)
    (hGbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖G u‖ ≤ Real.exp (-(p.re / 2) * u)) :
    ‖p * (∫ u in (0 : ℝ)..U₁, G u) - 1‖ ≤
      Real.exp (-(p.re / 2) * U₁) + (4008 / 1000 : ℝ) * Q / p.re ^ 2 := by
  have hibp := ibp_one_step p hderiv hGcont hPcont
  rw [hG0] at hibp
  have heq : p * (∫ u in (0 : ℝ)..U₁, G u) - 1 =
      -G U₁ + ∫ u in (0 : ℝ)..U₁, (p - P₀ u) * G u := by
    rw [hibp]; ring
  rw [heq]
  have hGU₁ : ‖-G U₁‖ ≤ Real.exp (-(p.re / 2) * U₁) := by
    rw [norm_neg]
    exact hGbound U₁ ⟨hU₁, le_rfl⟩
  have hf_int : IntervalIntegrable (fun u => (p - P₀ u) * G u) MeasureTheory.volume 0 U₁ :=
    ((continuousOn_const.sub hPcont).mul hGcont).intervalIntegrable
  have hdom_cont : Continuous (fun u : ℝ => ((1002 / 1000 : ℝ) * Q) * (u * Real.exp (-(p.re / 2) * u))) :=
    continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have ha : 0 < p.re / 2 := by linarith
  have hint_Ioi : MeasureTheory.IntegrableOn
      (fun u : ℝ => u * Real.exp (-(p.re / 2) * u)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (4 / p.re) * Real.exp (-(p.re / 4) * u)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (4 / p.re)
    refine hdom.mono' ?_ ?_
    · exact (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (mul_nonneg hu0 (Real.exp_pos _).le)]
      have hle : (p.re / 4) * u ≤ Real.exp ((p.re / 4) * u) := by
        linarith [Real.add_one_le_exp ((p.re / 4) * u)]
      have hmul : (p.re / 4) * u * Real.exp (-(p.re / 2) * u) ≤
          Real.exp ((p.re / 4) * u) * Real.exp (-(p.re / 2) * u) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      rw [← Real.exp_add] at hmul
      have hexp_eq : (p.re / 4) * u + -(p.re / 2) * u = -(p.re / 4) * u := by ring
      rw [hexp_eq] at hmul
      have hpos4 : 0 < p.re / 4 := by linarith
      have hdiv : u * Real.exp (-(p.re / 2) * u) ≤
          Real.exp (-(p.re / 4) * u) / (p.re / 4) := by
        rw [le_div_iff₀ hpos4]
        linarith
      have heq4 : Real.exp (-(p.re / 4) * u) / (p.re / 4) =
          (4 / p.re) * Real.exp (-(p.re / 4) * u) := by
        field_simp [hA.ne']
      linarith
  have hrem_le : ‖∫ u in (0 : ℝ)..U₁, (p - P₀ u) * G u‖ ≤
      (4008 / 1000 : ℝ) * Q / p.re ^ 2 := by
    calc
      ‖∫ u in (0 : ℝ)..U₁, (p - P₀ u) * G u‖
        ≤ ∫ u in (0 : ℝ)..U₁, ‖(p - P₀ u) * G u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hU₁
      _ ≤ ∫ u in (0 : ℝ)..U₁, ((1002 / 1000 : ℝ) * Q) * (u * Real.exp (-(p.re / 2) * u)) := by
          refine intervalIntegral.integral_mono_on hU₁ hf_int.norm
            (hdom_cont.intervalIntegrable 0 U₁) fun u hu => ?_
          rw [norm_mul, norm_sub_rev]
          have h1 := hPbound u hu
          have h2 := hGbound u hu
          have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by nlinarith [hu.1])
          linarith
      _ = ((1002 / 1000 : ℝ) * Q) * ∫ u in (0 : ℝ)..U₁, u * Real.exp (-(p.re / 2) * u) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((1002 / 1000 : ℝ) * Q) * ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(p.re / 2) * u) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le hU₁]
          refine MeasureTheory.setIntegral_mono_set hint_Ioi ?_
            (Filter.Eventually.of_forall (fun u hu => hu.1))
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (le_of_lt hu) (Real.exp_pos _).le
      _ = (4008 / 1000 : ℝ) * Q / p.re ^ 2 := by
          rw [integral_Ioi_mul_exp_neg_mul ha]
          field_simp [hA.ne']
          ring
  exact le_trans (norm_add_le _ _) (add_le_add hGU₁ hrem_le)

/-- Section 5.1, Branch 2 (`A < 0.01`, `|z| ≥ 10`): exact two-step IBP Gaussian-moment bound
    on `[0, U₁]`. -/
theorem small_scale_branch2_large_z {G P₀ P₀' : ℝ → ℂ} {p : ℂ} {Q U₁ : ℝ}
    (hU₁ : 0 ≤ U₁) (hQ : 0 < Q) (hp : p ≠ 0)
    (hG0 : G 0 = 1) (hP0 : P₀ 0 = p)
    (hGderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt G (-P₀ u * G u) u)
    (hPderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt P₀ (P₀' u) u)
    (hGcont : ContinuousOn G (Set.uIcc (0 : ℝ) U₁))
    (hPcont : ContinuousOn P₀ (Set.uIcc (0 : ℝ) U₁))
    (hP'cont : ContinuousOn P₀' (Set.uIcc (0 : ℝ) U₁))
    (hPbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀ u - p‖ ≤ (1002 / 1000 : ℝ) * Q * u)
    (hP'bound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀' u‖ ≤ (1003 / 1000 : ℝ) * Q)
    (hGbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖G u‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * u ^ 2)) :
    ‖p * (∫ u in (0 : ℝ)..U₁, G u) - 1‖ ≤
      Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
        ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
          ((1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / 2) +
            ((1002 / 1000 : ℝ) * Q) ^ 2 *
              (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / (4 * ((47 / 100 : ℝ) * Q))))) / ‖p‖ := by
  have hG_int : IntervalIntegrable G MeasureTheory.volume 0 U₁ := hGcont.intervalIntegrable
  have hPG_int : IntervalIntegrable (fun u => P₀ u * G u) MeasureTheory.volume 0 U₁ :=
    (hPcont.mul hGcont).intervalIntegrable
  have hR_int : IntervalIntegrable (fun u => (-P₀' u + (p - P₀ u) ^ 2) * G u)
      MeasureTheory.volume 0 U₁ :=
    (((hP'cont.neg).add ((continuousOn_const.sub hPcont).pow 2)).mul hGcont).intervalIntegrable
  have hRnorm_int : IntervalIntegrable (fun u => (‖P₀' u‖ + ‖p - P₀ u‖ ^ 2) * ‖G u‖)
      MeasureTheory.volume 0 U₁ :=
    (((hP'cont.norm).add ((continuousOn_const.sub hPcont).norm.pow 2)).mul hGcont.norm).intervalIntegrable
  have hibp2 := ibp_two_step_norm_bound hU₁ hp hG0 hP0 hGderiv hPderiv
    hG_int hPG_int hR_int hRnorm_int
  have hGU₁ : ‖G U₁‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) :=
    hGbound U₁ ⟨hU₁, le_rfl⟩
  have hPU₁ : ‖p - P₀ U₁‖ * ‖G U₁‖ ≤
      (1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) := by
    rw [norm_sub_rev]
    exact mul_le_mul (hPbound U₁ ⟨hU₁, le_rfl⟩) hGU₁ (norm_nonneg _) (by positivity)
  set a : ℝ := (47 / 100 : ℝ) * Q
  have ha : 0 < a := by positivity
  have hcont0 : Continuous (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hcont2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) :=
    (continuous_id.pow 2).mul hcont0
  have hint0_Ioi : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-a * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint2_Ioi : MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).integrableOn
    refine hdom.mono' hcont2.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
    have hle : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
    have hmul : (a / 2) * u ^ 2 * Real.exp (-a * u ^ 2) ≤
        Real.exp ((a / 2) * u ^ 2) * Real.exp (-a * u ^ 2) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (a / 2) * u ^ 2 + -a * u ^ 2 = -(a / 2) * u ^ 2 := by ring
    rw [hexp_eq] at hmul
    have hdiv : u ^ 2 * Real.exp (-a * u ^ 2) ≤ Real.exp (-(a / 2) * u ^ 2) / (a / 2) := by
      rw [le_div_iff₀ (by linarith : 0 < a / 2)]
      linarith
    have heq2 : Real.exp (-(a / 2) * u ^ 2) / (a / 2) = (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
      field_simp [ha.ne']
    linarith
  have hint_le : ∫ u in (0 : ℝ)..U₁, (‖P₀' u‖ + ‖p - P₀ u‖ ^ 2) * ‖G u‖ ≤
      (1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / a) / 2) +
        ((1002 / 1000 : ℝ) * Q) ^ 2 * (Real.sqrt (Real.pi / a) / (4 * a)) := by
    have hsum_cont : Continuous (fun u : ℝ =>
        ((1003 / 1000 : ℝ) * Q) * Real.exp (-a * u ^ 2) +
          ((1002 / 1000 : ℝ) * Q) ^ 2 * (u ^ 2 * Real.exp (-a * u ^ 2))) :=
      (continuous_const.mul hcont0).add (continuous_const.mul hcont2)
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) U₁,
        (‖P₀' u‖ + ‖p - P₀ u‖ ^ 2) * ‖G u‖ ≤
          ((1003 / 1000 : ℝ) * Q) * Real.exp (-a * u ^ 2) +
            ((1002 / 1000 : ℝ) * Q) ^ 2 * (u ^ 2 * Real.exp (-a * u ^ 2)) := by
      intro u hu
      have h1 := hP'bound u hu
      have h2 : ‖p - P₀ u‖ ^ 2 ≤ ((1002 / 1000 : ℝ) * Q * u) ^ 2 := by
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) (hPbound u hu) 2
      have h3 : ‖G u‖ ≤ Real.exp (-a * u ^ 2) := by
        simpa [a, mul_assoc] using hGbound u hu
      have hsum_le : ‖P₀' u‖ + ‖p - P₀ u‖ ^ 2 ≤
          (1003 / 1000 : ℝ) * Q + ((1002 / 1000 : ℝ) * Q) ^ 2 * u ^ 2 := by
        have hsq : ((1002 / 1000 : ℝ) * Q * u) ^ 2 = ((1002 / 1000 : ℝ) * Q) ^ 2 * u ^ 2 := by ring
        linarith
      have hmul := mul_le_mul hsum_le h3 (norm_nonneg _) (by positivity)
      linarith
    have hstep1 : ∫ u in (0 : ℝ)..U₁, (‖P₀' u‖ + ‖p - P₀ u‖ ^ 2) * ‖G u‖ ≤
        ∫ u in (0 : ℝ)..U₁,
          (((1003 / 1000 : ℝ) * Q) * Real.exp (-a * u ^ 2) +
            ((1002 / 1000 : ℝ) * Q) ^ 2 * (u ^ 2 * Real.exp (-a * u ^ 2))) :=
      intervalIntegral.integral_mono_on hU₁ hRnorm_int (hsum_cont.intervalIntegrable 0 U₁) hpt
    have hi1 : IntervalIntegrable
        (fun u : ℝ => ((1003 / 1000 : ℝ) * Q) * Real.exp (-a * u ^ 2)) MeasureTheory.volume 0 U₁ :=
      (continuous_const.mul hcont0).intervalIntegrable 0 U₁
    have hi2 : IntervalIntegrable
        (fun u : ℝ => ((1002 / 1000 : ℝ) * Q) ^ 2 * (u ^ 2 * Real.exp (-a * u ^ 2)))
        MeasureTheory.volume 0 U₁ :=
      (continuous_const.mul hcont2).intervalIntegrable 0 U₁
    have hsplit : ∫ u in (0 : ℝ)..U₁,
        (((1003 / 1000 : ℝ) * Q) * Real.exp (-a * u ^ 2) +
          ((1002 / 1000 : ℝ) * Q) ^ 2 * (u ^ 2 * Real.exp (-a * u ^ 2))) =
        ((1003 / 1000 : ℝ) * Q) * (∫ u in (0 : ℝ)..U₁, Real.exp (-a * u ^ 2)) +
          ((1002 / 1000 : ℝ) * Q) ^ 2 * (∫ u in (0 : ℝ)..U₁, u ^ 2 * Real.exp (-a * u ^ 2)) := by
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0_le : ∫ u in (0 : ℝ)..U₁, Real.exp (-a * u ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
      rw [← integral_Ioi_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hU₁]
      exact MeasureTheory.setIntegral_mono_set hint0_Ioi
        (Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le))
        (Filter.Eventually.of_forall (fun u hu => hu.1))
    have h2_le : ∫ u in (0 : ℝ)..U₁, u ^ 2 * Real.exp (-a * u ^ 2) ≤
        Real.sqrt (Real.pi / a) / (4 * a) := by
      rw [← integral_Ioi_sq_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hU₁]
      exact MeasureTheory.setIntegral_mono_set hint2_Ioi
        (Filter.Eventually.of_forall (fun u => mul_nonneg (sq_nonneg u) (Real.exp_pos _).le))
        (Filter.Eventually.of_forall (fun u hu => hu.1))
    have hc1 : 0 ≤ (1003 / 1000 : ℝ) * Q := by positivity
    have hc2 : 0 ≤ ((1002 / 1000 : ℝ) * Q) ^ 2 := by positivity
    nlinarith
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hdiv_le : (‖p - P₀ U₁‖ * ‖G U₁‖ + ∫ u in (0 : ℝ)..U₁, (‖P₀' u‖ + ‖p - P₀ u‖ ^ 2) * ‖G u‖) / ‖p‖ ≤
      ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
        ((1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / a) / 2) +
          ((1002 / 1000 : ℝ) * Q) ^ 2 * (Real.sqrt (Real.pi / a) / (4 * a)))) / ‖p‖ := by
    gcongr
  linarith

/-- Section 5.1, Branch 2 numeric simplification matching `2.7 √Q / |p|`. -/
theorem small_scale_branch2_large_z_numeric {G P₀ P₀' : ℝ → ℂ} {p : ℂ} {Q U₁ : ℝ}
    (hU₁ : 0 ≤ U₁) (hQ : 0 < Q) (hp : p ≠ 0)
    (hG0 : G 0 = 1) (hP0 : P₀ 0 = p)
    (hGderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt G (-P₀ u * G u) u)
    (hPderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt P₀ (P₀' u) u)
    (hGcont : ContinuousOn G (Set.uIcc (0 : ℝ) U₁))
    (hPcont : ContinuousOn P₀ (Set.uIcc (0 : ℝ) U₁))
    (hP'cont : ContinuousOn P₀' (Set.uIcc (0 : ℝ) U₁))
    (hPbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀ u - p‖ ≤ (1002 / 1000 : ℝ) * Q * u)
    (hP'bound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀' u‖ ≤ (1003 / 1000 : ℝ) * Q)
    (hGbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖G u‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * u ^ 2)) :
    ‖p * (∫ u in (0 : ℝ)..U₁, G u) - 1‖ ≤
      Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
        ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
          (27 / 10 : ℝ) * Real.sqrt Q) / ‖p‖ := by
  have hbase := small_scale_branch2_large_z hU₁ hQ hp hG0 hP0 hGderiv hPderiv
    hGcont hPcont hP'cont hPbound hP'bound hGbound
  have hsQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsQ_sq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsqrt_c : Real.sqrt (Real.pi / (47 / 100 : ℝ)) ≤ (259 / 100 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    linarith
  have hsqrt_split : Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) =
      Real.sqrt (Real.pi / (47 / 100 : ℝ)) / Real.sqrt Q := by
    have hdiv : Real.pi / ((47 / 100 : ℝ) * Q) = (Real.pi / (47 / 100 : ℝ)) / Q := by ring
    rw [hdiv, Real.sqrt_div (by positivity)]
  have hnum : (1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / 2) +
      ((1002 / 1000 : ℝ) * Q) ^ 2 *
        (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / (4 * ((47 / 100 : ℝ) * Q))) ≤
      (27 / 10 : ℝ) * Real.sqrt Q := by
    rw [hsqrt_split]
    have hQ_div : Q / Real.sqrt Q = Real.sqrt Q := by
      rw [div_eq_iff hsQ_pos.ne']
      nlinarith [hsQ_sq]
    have h1 : (1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / (47 / 100 : ℝ)) / Real.sqrt Q / 2) =
        (1003 / 2000 : ℝ) * Real.sqrt Q * Real.sqrt (Real.pi / (47 / 100 : ℝ)) := by
      have h : (1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / (47 / 100 : ℝ)) / Real.sqrt Q / 2) =
          (1003 / 2000 : ℝ) * (Q / Real.sqrt Q) * Real.sqrt (Real.pi / (47 / 100 : ℝ)) := by ring
      rw [h, hQ_div]
    have h2 : ((1002 / 1000 : ℝ) * Q) ^ 2 *
          (Real.sqrt (Real.pi / (47 / 100 : ℝ)) / Real.sqrt Q / (4 * ((47 / 100 : ℝ) * Q))) =
        ((1002 / 1000 : ℝ) ^ 2 / (188 / 100 : ℝ)) * Real.sqrt Q *
          Real.sqrt (Real.pi / (47 / 100 : ℝ)) := by
      have h : ((1002 / 1000 : ℝ) * Q) ^ 2 *
            (Real.sqrt (Real.pi / (47 / 100 : ℝ)) / Real.sqrt Q / (4 * ((47 / 100 : ℝ) * Q))) =
          ((1002 / 1000 : ℝ) ^ 2 / (188 / 100 : ℝ)) * (Q / Real.sqrt Q) *
            Real.sqrt (Real.pi / (47 / 100 : ℝ)) := by
        field_simp [hQ.ne']
        ring
      rw [h, hQ_div]
    rw [h1, h2]
    nlinarith
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hdiv_le :
      ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
        ((1003 / 1000 : ℝ) * Q * (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / 2) +
          ((1002 / 1000 : ℝ) * Q) ^ 2 *
            (Real.sqrt (Real.pi / ((47 / 100 : ℝ) * Q)) / (4 * ((47 / 100 : ℝ) * Q))))) / ‖p‖ ≤
      ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
        (27 / 10 : ℝ) * Real.sqrt Q) / ‖p‖ := by
    gcongr
  linarith

/-- Section 5.1, Branch 3 (`A < 0.01`, `|z| < 10`): Gaussian comparison on `[0, 6 / √Q]`
    plus Gaussian tail bound on `[6 / √Q, U₁]` yields `10⁻⁴ < √Q ‖∫₀^{U₁} G(u) du‖`. -/
theorem small_scale_branch3_bounded_z {G E : ℝ → ℂ} {p γ : ℂ} {Q U₁ : ℝ}
    (hQ : 0 < Q) (hU₁ : 6 / Real.sqrt Q ≤ U₁)
    (hpre : 0 ≤ p.re) (hpnorm : ‖p‖ ≤ 10 * Real.sqrt Q)
    (hγre : (95 / 100 : ℝ) ≤ γ.re) (hγnorm : ‖γ‖ ≤ 1)
    (hGcont : ContinuousOn G (Set.Icc (0 : ℝ) U₁))
    (hGform : ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
      G u = Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u))
    (hEbound : ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
      ‖E u‖ ≤ (34 / 100000000 : ℝ) * (Real.sqrt Q * u) ^ 3)
    (hGtail : ∀ u ∈ Set.Icc (6 / Real.sqrt Q) U₁,
      ‖G u‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * u ^ 2)) :
    (1 / 10000 : ℝ) < Real.sqrt Q * ‖∫ u in (0 : ℝ)..U₁, G u‖ := by
  set s : ℝ := Real.sqrt Q
  have hs : 0 < s := Real.sqrt_pos.mpr hQ
  have hs_sq : s ^ 2 = Q := Real.sq_sqrt hQ.le
  have h6s_nonneg : 0 ≤ 6 / s := by positivity
  have hU₁_nonneg : 0 ≤ U₁ := le_trans h6s_nonneg hU₁
  -- Scaled Gaussian parameter `z = p / √Q`
  set z : ℂ := p / (s : ℂ)
  have hzre : 0 ≤ z.re := by
    dsimp [z]
    rw [Complex.div_ofReal_re]
    exact div_nonneg hpre hs.le
  have hznorm : ‖z‖ ≤ 10 := by
    dsimp [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
    exact hpnorm
  have hgauss := lem_gaussian_complete hzre hznorm (by linarith : (599 / 1000 : ℝ) ≤ γ.re) hγnorm
  -- Split `∫₀^{U₁} G = ∫₀^{6/s} G + ∫_{6/s}^{U₁} G`
  have hG_int1 : IntervalIntegrable G MeasureTheory.volume 0 (6 / s) :=
    (hGcont.mono (by
      rw [Set.uIcc_of_le h6s_nonneg]
      intro u hu; exact ⟨hu.1, le_trans hu.2 hU₁⟩)).intervalIntegrable
  have hG_int2 : IntervalIntegrable G MeasureTheory.volume (6 / s) U₁ :=
    (hGcont.mono (by
      rw [Set.uIcc_of_le hU₁]
      intro u hu; exact ⟨le_trans h6s_nonneg hu.1, hu.2⟩)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hG_int1 hG_int2
  -- Model Gaussian integrand on `[0, 6/s]`
  let G₀ : ℝ → ℂ := fun u => Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2)
  have hG₀_cont : Continuous G₀ :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).sub
        (((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2)))
  -- Change of variables: `s • ∫₀^{6/s} G₀ = ∫₀^6 exp(-z y - γ y² / 2)`
  have hcov : (s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), G₀ u) =
      ∫ y in (0 : ℝ)..6, Complex.exp (-z * (y : ℂ) - γ * (y : ℂ) ^ 2 / 2) := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := G₀) (a := (0 : ℝ)) (b := 6) hs.ne'
    rw [zero_div] at hcomp
    have hsmul : s • (∫ u in (0 : ℝ)..(6 / s), G₀ u) =
        (s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), G₀ u) := Complex.real_smul
    rw [← hsmul, ← hcomp]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [G₀, z]
    congr 1
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hQ_eq : (Q : ℂ) = (s : ℂ) ^ 2 := by exact_mod_cast hs_sq.symm
    rw [hQ_eq, Complex.ofReal_div]
    field_simp [hsC]
  -- Approximation error on `[0, 6/s]`
  have hdiff_int : IntervalIntegrable (fun u => G u - G₀ u) MeasureTheory.volume 0 (6 / s) :=
    hG_int1.sub (hG₀_cont.intervalIntegrable 0 (6 / s))
  have hdom_cont : Continuous (fun u : ℝ =>
      (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2)) :=
    (continuous_const.mul ((continuous_const.mul continuous_id).pow 3)).mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)))
  have hmain_err : s * ‖∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)‖ ≤ (2 / 1000000 : ℝ) := by
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) (6 / s),
        ‖G u - G₀ u‖ ≤
          (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2) := by
      intro u hu
      have hGu := hGform u hu
      have hsu0 : 0 ≤ s * u := mul_nonneg hs.le hu.1
      have hsu6 : s * u ≤ 6 := by
        have h := mul_le_mul_of_nonneg_left hu.2 hs.le
        rwa [mul_div_cancel₀ 6 hs.ne'] at h
      have hEu := hEbound u hu
      have hEu_half : ‖E u‖ ≤ 1 / 2 := by
        have hcube : (s * u) ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ hsu0 hsu6 3
        nlinarith
      have hexpE_le2 : Real.exp ‖E u‖ ≤ 2 := by
        have h1 : 1 - ‖E u‖ ≤ Real.exp (-‖E u‖) := by
          linarith [Real.add_one_le_exp (-‖E u‖)]
        have hmul : (1 - ‖E u‖) * Real.exp ‖E u‖ ≤ Real.exp (-‖E u‖) * Real.exp ‖E u‖ :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        nlinarith [Real.exp_pos ‖E u‖]
      have hfactor : G u - G₀ u = G₀ u * (Complex.exp (E u) - 1) := by
        rw [hGu]
        dsimp [G₀]
        rw [Complex.exp_add]
        ring
      rw [hfactor, norm_mul]
      have hG₀_norm : ‖G₀ u‖ ≤ Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2) := by
        dsimp [G₀]
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2).re =
            -p.re * u - γ.re * Q * u ^ 2 / 2 := by
          simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_re, sq]
        rw [hre]
        have hsu_sq : (s * u) ^ 2 = Q * u ^ 2 := by rw [mul_pow, hs_sq]
        rw [hsu_sq]
        nlinarith [mul_nonneg hpre hu.1, mul_nonneg hQ.le (sq_nonneg u)]
      have hexp_diff : ‖Complex.exp (E u) - 1‖ ≤ (68 / 100000000 : ℝ) * (s * u) ^ 3 := by
        have h1 := complex_norm_exp_sub_one_le (E u)
        have h2 : ‖E u‖ * Real.exp ‖E u‖ ≤ ‖E u‖ * 2 :=
          mul_le_mul_of_nonneg_left hexpE_le2 (norm_nonneg _)
        linarith
      have hmul := mul_le_mul hG₀_norm hexp_diff (norm_nonneg _) (Real.exp_pos _).le
      linarith
    have hnorm_int : ‖∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)‖ ≤
        ∫ u in (0 : ℝ)..(6 / s),
          (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2) := by
      calc
        ‖∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)‖
          ≤ ∫ u in (0 : ℝ)..(6 / s), ‖G u - G₀ u‖ :=
            intervalIntegral.norm_integral_le_integral_norm h6s_nonneg
        _ ≤ ∫ u in (0 : ℝ)..(6 / s),
              (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2) :=
            intervalIntegral.integral_mono_on h6s_nonneg hdiff_int.norm
              (hdom_cont.intervalIntegrable 0 (6 / s)) hpt
    -- Change of variables `y = s * u` on the real upper bound
    have hcov_real : s * (∫ u in (0 : ℝ)..(6 / s),
        (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2)) =
        (68 / 100000000 : ℝ) *
          ∫ y in (0 : ℝ)..6, y ^ 3 * Real.exp (-(47 / 100 : ℝ) * y ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_div
        (f := fun u : ℝ =>
          (68 / 100000000 : ℝ) * (s * u) ^ 3 * Real.exp (-(47 / 100 : ℝ) * (s * u) ^ 2))
        (a := (0 : ℝ)) (b := 6) hs.ne'
      rw [zero_div, smul_eq_mul] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [mul_div_cancel₀ y hs.ne']
      ring
    have hcube_Ioi : MeasureTheory.IntegrableOn
        (fun y : ℝ => y ^ 3 * Real.exp (-(47 / 100 : ℝ) * y ^ 2)) (Set.Ioi 0) := by
      have hdom : MeasureTheory.IntegrableOn
          (fun y : ℝ => (100 : ℝ) * Real.exp (-(23 / 100 : ℝ) * y ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 23 / 100)).const_mul 100).integrableOn
      refine hdom.mono' ((continuous_id.pow 3).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := le_of_lt hy
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy0 3) (Real.exp_pos _).le)]
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (24 / 100 : ℝ) * y ^ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hy3 : y ^ 3 ≤ 100 * Real.exp ((24 / 100 : ℝ) * y ^ 2) := by
        have hsq : y ^ 3 ≤ 1 + y ^ 4 := by
          by_cases h1 : y ≤ 1
          · have : y ^ 3 ≤ 1 := by nlinarith [sq_nonneg y]
            linarith [pow_nonneg hy0 4]
          · push Not at h1
            have : y ^ 3 ≤ y ^ 4 := by nlinarith [pow_nonneg hy0 3]
            linarith
        nlinarith [sq_nonneg y]
      have hmul : y ^ 3 * Real.exp (-(47 / 100 : ℝ) * y ^ 2) ≤
          (100 * Real.exp ((24 / 100 : ℝ) * y ^ 2)) * Real.exp (-(47 / 100 : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right hy3 (Real.exp_pos _).le
      rw [mul_assoc, ← Real.exp_add] at hmul
      have hexp_eq : (24 / 100 : ℝ) * y ^ 2 + -(47 / 100 : ℝ) * y ^ 2 = -(23 / 100 : ℝ) * y ^ 2 := by ring
      rwa [hexp_eq] at hmul
    have h06_le : ∫ y in (0 : ℝ)..6, y ^ 3 * Real.exp (-(47 / 100 : ℝ) * y ^ 2) ≤
        1 / (2 * (47 / 100 : ℝ) ^ 2) := by
      rw [← integral_Ioi_cube_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 47 / 100),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      refine MeasureTheory.setIntegral_mono_set hcube_Ioi ?_
        (Filter.Eventually.of_forall (fun y hy => hy.1))
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
      exact mul_nonneg (pow_nonneg (le_of_lt hy) 3) (Real.exp_pos _).le
    have hmul_s := mul_le_mul_of_nonneg_left hnorm_int hs.le
    rw [hcov_real] at hmul_s
    linarith
  -- Tail bound on `[6/s, U₁]`
  have htail_err : s * ‖∫ u in (6 / s)..U₁, G u‖ ≤ (2 / 100000 : ℝ) := by
    have hdom_cont : Continuous (fun u : ℝ => Real.exp (-(282 / 100 : ℝ) * s * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hc : (0 : ℝ) < (282 / 100 : ℝ) * s := by positivity
    have hdom_Ioi : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-((282 / 100 : ℝ) * s) * u)) (Set.Ioi (6 / s)) :=
      integrableOn_exp_mul_Ioi (by linarith) (6 / s)
    have hpt : ∀ u ∈ Set.Icc (6 / s) U₁,
        ‖G u‖ ≤ Real.exp (-((282 / 100 : ℝ) * s) * u) := by
      intro u hu
      have hsu6 : 6 ≤ s * u := by
        have h := mul_le_mul_of_nonneg_left hu.1 hs.le
        rwa [mul_div_cancel₀ 6 hs.ne'] at h
      have hsu_sq : Q * u ^ 2 = (s * u) ^ 2 := by rw [mul_pow, hs_sq]
      refine le_trans (hGtail u hu) (Real.exp_le_exp.mpr ?_)
      have hquad : 6 * (s * u) ≤ (s * u) ^ 2 := by nlinarith
      nlinarith
    have hnorm_tail : ‖∫ u in (6 / s)..U₁, G u‖ ≤
        Real.exp (-((282 / 100 : ℝ) * s) * (6 / s)) / ((282 / 100 : ℝ) * s) := by
      calc
        ‖∫ u in (6 / s)..U₁, G u‖ ≤ ∫ u in (6 / s)..U₁, ‖G u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hU₁
        _ ≤ ∫ u in (6 / s)..U₁, Real.exp (-((282 / 100 : ℝ) * s) * u) :=
          intervalIntegral.integral_mono_on hU₁ hG_int2.norm
            (by
              have : (fun u : ℝ => Real.exp (-((282 / 100 : ℝ) * s) * u)) =
                  fun u : ℝ => Real.exp (-(282 / 100 : ℝ) * s * u) := by ext u; ring_nf
              rw [this]
              exact hdom_cont.intervalIntegrable (6 / s) U₁) hpt
        _ ≤ ∫ u in Set.Ioi (6 / s), Real.exp (-((282 / 100 : ℝ) * s) * u) := by
          rw [intervalIntegral.integral_of_le hU₁]
          exact MeasureTheory.setIntegral_mono_set hdom_Ioi
            (Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le))
            (Filter.Eventually.of_forall (fun u hu => hu.1))
        _ = Real.exp (-((282 / 100 : ℝ) * s) * (6 / s)) / ((282 / 100 : ℝ) * s) :=
          integral_Ioi_exp_neg_mul_tail hc (6 / s)
    have hsimp_tail : s * (Real.exp (-((282 / 100 : ℝ) * s) * (6 / s)) / ((282 / 100 : ℝ) * s)) =
        Real.exp (-(1692 / 100 : ℝ)) / (282 / 100 : ℝ) := by
      have harg : -((282 / 100 : ℝ) * s) * (6 / s) = -(1692 / 100 : ℝ) := by
        field_simp [hs.ne']
        ring
      rw [harg]
      field_simp [hs.ne']
    have hexp16 : (35000 : ℝ) ≤ Real.exp (1692 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16) 7
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hmono : Real.exp (16 : ℝ) ≤ Real.exp (1692 / 100 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hnum_tail : Real.exp (-(1692 / 100 : ℝ)) / (282 / 100 : ℝ) ≤ (2 / 100000 : ℝ) := by
      rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 282 / 100)]
      have hinv : (Real.exp (1692 / 100 : ℝ))⁻¹ ≤ (35000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp16
      linarith
    have hmul_s := mul_le_mul_of_nonneg_left hnorm_tail hs.le
    rw [hsimp_tail] at hmul_s
    linarith
  -- Combine via triangle inequality
  have hG1_eq : (∫ u in (0 : ℝ)..(6 / s), G u) =
      (∫ u in (0 : ℝ)..(6 / s), G₀ u) + (∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)) := by
    rw [← intervalIntegral.integral_add (hG₀_cont.intervalIntegrable 0 (6 / s)) hdiff_int]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  have htot_eq : (s : ℂ) * (∫ u in (0 : ℝ)..U₁, G u) =
      (∫ y in (0 : ℝ)..6, Complex.exp (-z * (y : ℂ) - γ * (y : ℂ) ^ 2 / 2)) +
        ((s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)) +
          (s : ℂ) * (∫ u in (6 / s)..U₁, G u)) := by
    rw [← hsplit, hG1_eq, mul_add, mul_add, hcov]
    ring
  have hnorm_tot : ‖(s : ℂ) * (∫ u in (0 : ℝ)..U₁, G u)‖ = s * ‖∫ u in (0 : ℝ)..U₁, G u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have htri : ‖∫ y in (0 : ℝ)..6, Complex.exp (-z * (y : ℂ) - γ * (y : ℂ) ^ 2 / 2)‖ ≤
      ‖(s : ℂ) * (∫ u in (0 : ℝ)..U₁, G u)‖ +
        ‖(s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)) +
          (s : ℂ) * (∫ u in (6 / s)..U₁, G u)‖ := by
    have hsub : (∫ y in (0 : ℝ)..6, Complex.exp (-z * (y : ℂ) - γ * (y : ℂ) ^ 2 / 2)) =
        (s : ℂ) * (∫ u in (0 : ℝ)..U₁, G u) -
          ((s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)) +
            (s : ℂ) * (∫ u in (6 / s)..U₁, G u)) := by
      rw [htot_eq]; ring
    rw [hsub]
    exact norm_sub_le _ _
  have herr_sum : ‖(s : ℂ) * (∫ u in (0 : ℝ)..(6 / s), (G u - G₀ u)) +
      (s : ℂ) * (∫ u in (6 / s)..U₁, G u)‖ ≤ (2 / 1000000 : ℝ) + (2 / 100000 : ℝ) := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    linarith
  linarith

#print axioms large_offset_exponent_bound
#print axioms large_offset_tail_integral_bound
#print axioms small_scale_branch1_large_A
#print axioms small_scale_branch2_large_z
#print axioms small_scale_branch2_large_z_numeric
#print axioms small_scale_branch3_bounded_z

/-! ## Section 3.4 (`thm:t54`): Complete small-offset regime (tail IBP, Case 3, Case 1, Case 2) -/

/-- Section 3.4 shared tail bound on `[4/5, 1]` for `R ≥ 80`:
    one-step integration by parts with `B = W₁` gives
    `‖W₁ * ∫_{4/5}^1 F(t) dt‖ ≤ ‖F(4/5)‖ + ‖F(1)‖ + 6.53 / R²`. -/
theorem t54_tail_ibp_bound {F W : ℝ → ℂ} {W₁ : ℂ} {R : ℝ}
    (hR : (80 : ℝ) ≤ R)
    (hderiv : ∀ t ∈ Set.uIcc (4 / 5 : ℝ) 1, HasDerivAt F (-W t * F t) t)
    (hFcont : ContinuousOn F (Set.uIcc (4 / 5 : ℝ) 1))
    (hWcont : ContinuousOn W (Set.uIcc (4 / 5 : ℝ) 1))
    (hWbound : ∀ t ∈ Set.Icc (4 / 5 : ℝ) 1,
      ‖W₁ - W t‖ ≤ (1002 / 1000 : ℝ) * R ^ 2 * (1 - t))
    (hFbound : ∀ t ∈ Set.Icc (4 / 5 : ℝ) 1,
      ‖F t‖ ≤ Real.exp (-(392 / 1000 : ℝ) * R ^ 2 * (1 - t))) :
    ‖W₁ * (∫ t in (4 / 5 : ℝ)..1, F t)‖ ≤
      ‖F (4 / 5 : ℝ)‖ + ‖F 1‖ + (653 / 100 : ℝ) / R ^ 2 := by
  have hibp := ibp_one_step W₁ hderiv hFcont hWcont
  rw [hibp]
  have hRpos : 0 < R := by linarith
  set c : ℝ := (392 / 1000 : ℝ) * R ^ 2
  have hc : 0 < c := by positivity
  have hf_int : IntervalIntegrable (fun t => (W₁ - W t) * F t) MeasureTheory.volume (4 / 5 : ℝ) 1 :=
    ((continuousOn_const.sub hWcont).mul hFcont).intervalIntegrable
  have hdom_cont : Continuous (fun t : ℝ =>
      ((1002 / 1000 : ℝ) * R ^ 2) * ((1 - t) * Real.exp (-c * (1 - t)))) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
  have hrem_le : ‖∫ t in (4 / 5 : ℝ)..1, (W₁ - W t) * F t‖ ≤ (653 / 100 : ℝ) / R ^ 2 := by
    have h1 : ‖∫ t in (4 / 5 : ℝ)..1, (W₁ - W t) * F t‖ ≤
        ((1002 / 1000 : ℝ) * R ^ 2) * ∫ t in (4 / 5 : ℝ)..1, (1 - t) * Real.exp (-c * (1 - t)) := by
      calc
        ‖∫ t in (4 / 5 : ℝ)..1, (W₁ - W t) * F t‖
          ≤ ∫ t in (4 / 5 : ℝ)..1, ‖(W₁ - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ t in (4 / 5 : ℝ)..1,
              ((1002 / 1000 : ℝ) * R ^ 2) * ((1 - t) * Real.exp (-c * (1 - t))) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hf_int.norm
              (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul]
            have hw := hWbound t ht
            have hf : ‖F t‖ ≤ Real.exp (-c * (1 - t)) := by
              simpa [c, mul_assoc] using hFbound t ht
            have hmul := mul_le_mul hw hf (norm_nonneg _) (by nlinarith [ht.2])
            linarith
        _ = ((1002 / 1000 : ℝ) * R ^ 2) *
              ∫ t in (4 / 5 : ℝ)..1, (1 - t) * Real.exp (-c * (1 - t)) :=
            intervalIntegral.integral_const_mul _ _
    have h2 : ∫ t in (4 / 5 : ℝ)..1, (1 - t) * Real.exp (-c * (1 - t)) ≤ 1 / c ^ 2 := by
      let G : ℝ → ℝ := fun t => (c * (1 - t) + 1) * Real.exp (-c * (1 - t)) / c ^ 2
      have hG : ∀ t ∈ Set.uIcc (4 / 5 : ℝ) 1,
          HasDerivAt G ((1 - t) * Real.exp (-c * (1 - t))) t := by
        intro t _
        have h1mt : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hlin : HasDerivAt (fun s : ℝ => c * (1 - s) + 1) (-c) t := by
          have h := (h1mt.const_mul c).add_const 1
          refine h.congr_deriv ?_
          ring
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * (1 - s)))
            (c * Real.exp (-c * (1 - t))) t := by
          have h := (h1mt.const_mul (-c)).exp
          refine h.congr_deriv ?_
          ring
        have hprod := (hlin.mul hexp).div_const (c ^ 2)
        refine hprod.congr_deriv ?_
        field_simp [hc.ne']
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (((continuous_const.sub continuous_id).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _)
      rw [hftc]
      dsimp [G]
      have hpos_diff : (0 : ℝ) ≤ 1 - (4 / 5 : ℝ) := by norm_num
      have hnonneg : 0 ≤ (c * (1 - (4 / 5 : ℝ)) + 1) *
          Real.exp (-c * (1 - (4 / 5 : ℝ))) / c ^ 2 := by
        positivity
      have h1_val : (c * (1 - 1) + 1) * Real.exp (-c * (1 - 1)) / c ^ 2 = 1 / c ^ 2 := by
        rw [sub_self, mul_zero, zero_add, mul_zero, Real.exp_zero, mul_one]
      rw [h1_val]
      linarith
    have h3 : ((1002 / 1000 : ℝ) * R ^ 2) * (1 / c ^ 2) ≤ (653 / 100 : ℝ) / R ^ 2 := by
      have hc2 : c ^ 2 = (392 / 1000 : ℝ) ^ 2 * R ^ 4 := by dsimp [c]; ring
      have hnum : ((1002 / 1000 : ℝ) * R ^ 2) * (1 / c ^ 2) =
          ((1002 / 1000 : ℝ) / (392 / 1000 : ℝ) ^ 2) / R ^ 2 := by
        rw [hc2]
        field_simp [hRpos.ne']
      rw [hnum]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg R)
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1002 / 1000 : ℝ) * R ^ 2)
    linarith
  have htri1 := norm_add_le (F (4 / 5 : ℝ) - F 1) (∫ t in (4 / 5 : ℝ)..1, (W₁ - W t) * F t)
  have htri2 := norm_sub_le (F (4 / 5 : ℝ)) (F 1)
  linarith

/-- Section 3.4 (`thm:t54`), Case 3 (`R < 80`, `A = Re(Z) > 4700`):
    one-step integration by parts on `[0, 1]` yields `‖Z ∫₀¹ F(t) dt - 1‖ < 0.002`. -/
theorem t54_case3_small_R {F W : ℝ → ℂ} {Z : ℂ} {R : ℝ}
    (hR0 : 0 < R) (hR80 : R < 80) (hA : (4700 : ℝ) < Z.re)
    (hF0 : F 0 = 1)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (-W t * F t) t)
    (hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) 1))
    (hWbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 * t)
    (hFbound1 : ∀ t ∈ Set.Icc (0 : ℝ) (min 1 (Z.re / R ^ 2)),
      ‖F t‖ ≤ Real.exp (-(Z.re / 2) * t))
    (hFbound2 : ∀ t ∈ Set.Icc (min 1 (Z.re / R ^ 2)) 1,
      ‖F t‖ ≤ Real.exp (-(24 / 100 : ℝ) * R ^ 2 * t)) :
    ‖Z * (∫ t in (0 : ℝ)..1, F t) - 1‖ < (2 / 1000 : ℝ) := by
  have hibp := ibp_one_step Z hderiv hFcont hWcont
  rw [hF0] at hibp
  have heq : Z * (∫ t in (0 : ℝ)..1, F t) - 1 =
      -F 1 + ∫ t in (0 : ℝ)..1, (Z - W t) * F t := by
    rw [hibp]; ring
  rw [heq]
  set τ : ℝ := min 1 (Z.re / R ^ 2)
  have hτ0 : 0 ≤ τ := le_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hApos : 0 < Z.re := by linarith
  have ha : 0 < Z.re / 2 := by linarith
  have hf_int1 : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume 0 τ :=
    (((continuousOn_const.sub hWcont).mul hFcont).mono (by
      rw [Set.uIcc_of_le hτ0, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro t ht; exact ⟨ht.1, le_trans ht.2 hτ1⟩)).intervalIntegrable
  have hf_int2 : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume τ 1 :=
    (((continuousOn_const.sub hWcont).mul hFcont).mono (by
      rw [Set.uIcc_of_le hτ1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      intro t ht; exact ⟨le_trans hτ0 ht.1, ht.2⟩)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  -- First piece `[0, τ]`: `≤ 4.004 R² / A² < 0.0012`
  have hint_Ioi : MeasureTheory.IntegrableOn
      (fun t : ℝ => t * Real.exp (-(Z.re / 2) * t)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (4 / Z.re) * Real.exp (-(Z.re / 4) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (4 / Z.re)
    refine hdom.mono' (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
    have hle : (Z.re / 4) * t ≤ Real.exp ((Z.re / 4) * t) := by
      linarith [Real.add_one_le_exp ((Z.re / 4) * t)]
    have hmul : (Z.re / 4) * t * Real.exp (-(Z.re / 2) * t) ≤
        Real.exp ((Z.re / 4) * t) * Real.exp (-(Z.re / 2) * t) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (Z.re / 4) * t + -(Z.re / 2) * t = -(Z.re / 4) * t := by ring
    rw [hexp_eq] at hmul
    have hdiv : t * Real.exp (-(Z.re / 2) * t) ≤ Real.exp (-(Z.re / 4) * t) / (Z.re / 4) := by
      rw [le_div_iff₀ (by linarith : 0 < Z.re / 4)]
      linarith
    have heq4 : Real.exp (-(Z.re / 4) * t) / (Z.re / 4) =
        (4 / Z.re) * Real.exp (-(Z.re / 4) * t) := by
      field_simp [hApos.ne']
    linarith
  have hpart1 : ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖ < (12 / 10000 : ℝ) := by
    have hdom_cont : Continuous (fun t : ℝ =>
        ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-(Z.re / 2) * t))) :=
      continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))
    have hle : ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖ ≤ (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 := by
      calc
        ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖
          ≤ ∫ t in (0 : ℝ)..τ, ‖(Z - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ0
        _ ≤ ∫ t in (0 : ℝ)..τ, ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-(Z.re / 2) * t)) := by
            refine intervalIntegral.integral_mono_on hτ0 hf_int1.norm
              (hdom_cont.intervalIntegrable 0 τ) fun t ht => ?_
            rw [norm_mul, norm_sub_rev]
            have hw := hWbound t ⟨ht.1, le_trans ht.2 hτ1⟩
            have hf := hFbound1 t ht
            have hmul := mul_le_mul hw hf (norm_nonneg _) (by nlinarith [ht.1])
            linarith
        _ = ((1001 / 1000 : ℝ) * R ^ 2) * ∫ t in (0 : ℝ)..τ, t * Real.exp (-(Z.re / 2) * t) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((1001 / 1000 : ℝ) * R ^ 2) *
              ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(Z.re / 2) * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [intervalIntegral.integral_of_le hτ0]
            refine MeasureTheory.setIntegral_mono_set hint_Ioi ?_
              (Filter.Eventually.of_forall (fun t ht => ht.1))
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
        _ = (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 := by
            rw [integral_Ioi_mul_exp_neg_mul ha]
            field_simp [hApos.ne']
            ring
    have hnum : (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 < (12 / 10000 : ℝ) := by
      rw [div_lt_iff₀ (sq_pos_of_pos hApos)]
      nlinarith
    linarith
  -- Second piece `[τ, 1]` and endpoint `‖-F 1‖`: sum `< 10⁻⁴`
  have htail_and_end : ‖-F 1‖ + ‖∫ t in τ..1, (Z - W t) * F t‖ < (1 / 10000 : ℝ) := by
    rw [norm_neg]
    by_cases hcase : 1 ≤ Z.re / R ^ 2
    · have hτ_eq : τ = 1 := min_eq_left hcase
      rw [hτ_eq, intervalIntegral.integral_same, norm_zero, add_zero]
      have hF1 : ‖F 1‖ ≤ Real.exp (-(Z.re / 2)) := by
        simpa [hτ_eq] using hFbound1 1 ⟨by norm_num, by rw [hτ_eq]⟩
      have hexp : (20000 : ℝ) < Real.exp (Z.re / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ Z.re / 2) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith
      have hinv : Real.exp (-(Z.re / 2)) < (1 / 10000 : ℝ) := by
        rw [Real.exp_neg]
        have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 20000) hexp
        linarith
      linarith
    · push Not at hcase
      have hτ_eq : τ = Z.re / R ^ 2 := min_eq_right hcase.le
      have hR2_gt : Z.re < R ^ 2 := by
        rwa [div_lt_one (sq_pos_of_pos hR0)] at hcase
      have hF1 : ‖F 1‖ ≤ Real.exp (-(24 / 100 : ℝ) * R ^ 2) := by
        simpa using hFbound2 1 ⟨hτ1, le_rfl⟩
      have hexp_A : (100000 : ℝ) < Real.exp ((24 / 100 : ℝ) * Z.re) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (24 / 100 : ℝ) * Z.re) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith
      have hF1_lt : ‖F 1‖ < (1 / 100000 : ℝ) := by
        have hmono : Real.exp (-(24 / 100 : ℝ) * R ^ 2) ≤ Real.exp (-(24 / 100 : ℝ) * Z.re) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hinv : Real.exp (-(24 / 100 : ℝ) * Z.re) < (1 / 100000 : ℝ) := by
          have hneg : -(24 / 100 : ℝ) * Z.re = -((24 / 100 : ℝ) * Z.re) := by ring
          rw [hneg, Real.exp_neg]
          have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100000) hexp_A
          linarith
        linarith
      set c : ℝ := (24 / 100 : ℝ) * R ^ 2
      have hc : 0 < c := by positivity
      have hdom_cont : Continuous (fun t : ℝ => ((1001 / 1000 : ℝ) * R ^ 2) * Real.exp (-c * t)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hdom_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi τ) :=
        integrableOn_exp_mul_Ioi (by linarith) τ
      have hpart2 : ‖∫ t in τ..1, (Z - W t) * F t‖ ≤
          ((1001 / 1000 : ℝ) / (24 / 100 : ℝ)) * Real.exp (-(24 / 100 : ℝ) * Z.re) := by
        have hstep : ‖∫ t in τ..1, (Z - W t) * F t‖ ≤
            ((1001 / 1000 : ℝ) * R ^ 2) * (Real.exp (-c * τ) / c) := by
          calc
            ‖∫ t in τ..1, (Z - W t) * F t‖
              ≤ ∫ t in τ..1, ‖(Z - W t) * F t‖ :=
                intervalIntegral.norm_integral_le_integral_norm hτ1
            _ ≤ ∫ t in τ..1, ((1001 / 1000 : ℝ) * R ^ 2) * Real.exp (-c * t) := by
                refine intervalIntegral.integral_mono_on hτ1 hf_int2.norm
                  (hdom_cont.intervalIntegrable τ 1) fun t ht => ?_
                rw [norm_mul, norm_sub_rev]
                have hw : ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 := by
                  have h1 := hWbound t ⟨le_trans hτ0 ht.1, ht.2⟩
                  nlinarith [ht.2]
                have hf : ‖F t‖ ≤ Real.exp (-c * t) := by
                  simpa [c, mul_assoc] using hFbound2 t ht
                exact mul_le_mul hw hf (norm_nonneg _) (by positivity)
            _ = ((1001 / 1000 : ℝ) * R ^ 2) * ∫ t in τ..1, Real.exp (-c * t) :=
                intervalIntegral.integral_const_mul _ _
            _ ≤ ((1001 / 1000 : ℝ) * R ^ 2) * ∫ t in Set.Ioi τ, Real.exp (-c * t) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [intervalIntegral.integral_of_le hτ1]
                exact MeasureTheory.setIntegral_mono_set hdom_Ioi
                  (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
                  (Filter.Eventually.of_forall (fun t ht => ht.1))
            _ = ((1001 / 1000 : ℝ) * R ^ 2) * (Real.exp (-c * τ) / c) := by
                rw [integral_Ioi_exp_neg_mul_tail hc τ]
        have hsimp : ((1001 / 1000 : ℝ) * R ^ 2) * (Real.exp (-c * τ) / c) =
            ((1001 / 1000 : ℝ) / (24 / 100 : ℝ)) * Real.exp (-(24 / 100 : ℝ) * Z.re) := by
          have hcτ : -c * τ = -(24 / 100 : ℝ) * Z.re := by
            dsimp [c]
            rw [hτ_eq]
            field_simp [hR0.ne']
          rw [hcτ]
          dsimp [c]
          field_simp [hR0.ne']
        linarith
      have hpart2_lt : ‖∫ t in τ..1, (Z - W t) * F t‖ < (5 / 100000 : ℝ) := by
        have hinv : Real.exp (-(24 / 100 : ℝ) * Z.re) < (1 / 100000 : ℝ) := by
          have hneg : -(24 / 100 : ℝ) * Z.re = -((24 / 100 : ℝ) * Z.re) := by ring
          rw [hneg, Real.exp_neg]
          have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 100000) hexp_A
          linarith
        linarith
      linarith
  rw [← hsplit]
  have htri1 := norm_add_le (-F 1)
    ((∫ t in (0 : ℝ)..τ, (Z - W t) * F t) + ∫ t in τ..1, (Z - W t) * F t)
  have htri2 := norm_add_le (∫ t in (0 : ℝ)..τ, (Z - W t) * F t) (∫ t in τ..1, (Z - W t) * F t)
  linarith

/-- Section 3.4 (`thm:t54`), Case 1 (`R ≥ 80`, `A = Re(Z) ≥ 0.1 R²`):
    main-interval bound `‖Z ∫₀^{4/5} F(t) dt - 1‖ < 0.064`. -/
theorem t54_case1_large_A_main {F W : ℝ → ℂ} {Z : ℂ} {R : ℝ}
    (hR : (80 : ℝ) ≤ R) (hA : (1 / 10 : ℝ) * R ^ 2 ≤ Z.re)
    (hF0 : F 0 = 1)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (4 / 5 : ℝ), HasDerivAt F (-W t * F t) t)
    (hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)))
    (hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)))
    (hWbound : ∀ t ∈ Set.Icc (0 : ℝ) (4 / 5 : ℝ), ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 * t)
    (hFbound1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 10 : ℝ), ‖F t‖ ≤ Real.exp (-(Z.re / 2) * t))
    (hFbound2 : ∀ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 2 : ℝ),
      ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * t ^ 2))
    (hFbound3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 5 : ℝ),
      ‖F t‖ ≤ Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) :
    ‖Z * (∫ t in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1‖ < (64 / 1000 : ℝ) := by
  have hibp := ibp_one_step Z hderiv hFcont hWcont
  rw [hF0] at hibp
  have heq : Z * (∫ t in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1 =
      -F (4 / 5 : ℝ) + ∫ t in (0 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t := by
    rw [hibp]; ring
  rw [heq]
  have hRpos : 0 < R := by linarith
  have hR2 : (6400 : ℝ) ≤ R ^ 2 := by nlinarith
  have hApos : 0 < Z.re := by nlinarith
  have ha : 0 < Z.re / 2 := by linarith
  have hf_int1 : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume 0 (1 / 10 : ℝ) :=
    (((continuousOn_const.sub hWcont).mul hFcont).mono (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
  have hf_int2 : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume (1 / 10 : ℝ) (1 / 2 : ℝ) :=
    (((continuousOn_const.sub hWcont).mul hFcont).mono (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
  have hf_int3 : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume (1 / 2 : ℝ) (4 / 5 : ℝ) :=
    (((continuousOn_const.sub hWcont).mul hFcont).mono (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
  have hsplit12 := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have hsplit123 := intervalIntegral.integral_add_adjacent_intervals (hf_int1.trans hf_int2) hf_int3
  -- Piece 1 on `[0, 1/10]`: `≤ 4.004 R² / A² ≤ 0.062563`
  have hint_Ioi : MeasureTheory.IntegrableOn
      (fun t : ℝ => t * Real.exp (-(Z.re / 2) * t)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (4 / Z.re) * Real.exp (-(Z.re / 4) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (4 / Z.re)
    refine hdom.mono' (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
    have hle : (Z.re / 4) * t ≤ Real.exp ((Z.re / 4) * t) := by
      linarith [Real.add_one_le_exp ((Z.re / 4) * t)]
    have hmul : (Z.re / 4) * t * Real.exp (-(Z.re / 2) * t) ≤
        Real.exp ((Z.re / 4) * t) * Real.exp (-(Z.re / 2) * t) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (Z.re / 4) * t + -(Z.re / 2) * t = -(Z.re / 4) * t := by ring
    rw [hexp_eq] at hmul
    have hdiv : t * Real.exp (-(Z.re / 2) * t) ≤ Real.exp (-(Z.re / 4) * t) / (Z.re / 4) := by
      rw [le_div_iff₀ (by linarith : 0 < Z.re / 4)]
      linarith
    have heq4 : Real.exp (-(Z.re / 4) * t) / (Z.re / 4) =
        (4 / Z.re) * Real.exp (-(Z.re / 4) * t) := by
      field_simp [hApos.ne']
    linarith
  have hpart1 : ‖∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t‖ ≤ (62563 / 1000000 : ℝ) := by
    have hdom_cont : Continuous (fun t : ℝ =>
        ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-(Z.re / 2) * t))) :=
      continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))
    have hle : ‖∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t‖ ≤
        (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 := by
      calc
        ‖∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t‖
          ≤ ∫ t in (0 : ℝ)..(1 / 10 : ℝ), ‖(Z - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..(1 / 10 : ℝ),
              ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-(Z.re / 2) * t)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hf_int1.norm
              (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul, norm_sub_rev]
            have hw := hWbound t ⟨ht.1, by linarith [ht.2]⟩
            have hf := hFbound1 t ht
            have hmul := mul_le_mul hw hf (norm_nonneg _) (by nlinarith [ht.1])
            linarith
        _ = ((1001 / 1000 : ℝ) * R ^ 2) *
              ∫ t in (0 : ℝ)..(1 / 10 : ℝ), t * Real.exp (-(Z.re / 2) * t) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((1001 / 1000 : ℝ) * R ^ 2) *
              ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(Z.re / 2) * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [intervalIntegral.integral_of_le (by norm_num)]
            refine MeasureTheory.setIntegral_mono_set hint_Ioi ?_
              (Filter.Eventually.of_forall (fun t ht => ht.1))
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
        _ = (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 := by
            rw [integral_Ioi_mul_exp_neg_mul ha]
            field_simp [hApos.ne']
            ring
    have hnum : (4004 / 1000 : ℝ) * R ^ 2 / Z.re ^ 2 ≤ (62563 / 1000000 : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hApos)]
      have hA2 : (1 / 100 : ℝ) * R ^ 4 ≤ Z.re ^ 2 := by nlinarith
      nlinarith
    linarith
  -- Piece 2 on `[1/10, 1/2]`: exact antiderivative of `t * exp(-0.49 R² t²)` gives `< 0.0004`
  have hpart2 : ‖∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t‖ ≤ (4 / 10000 : ℝ) := by
    set a : ℝ := (49 / 100 : ℝ) * R ^ 2
    have ha_pos : 0 < a := by positivity
    have hdom_cont : Continuous (fun t : ℝ =>
        ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-a * t ^ 2))) :=
      continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2))))
    have hftc : ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), t * Real.exp (-a * t ^ 2) =
        (Real.exp (-a * (1 / 10 : ℝ) ^ 2) - Real.exp (-a * (1 / 2 : ℝ) ^ 2)) / (2 * a) := by
      let G : ℝ → ℝ := fun t => -Real.exp (-a * t ^ 2) / (2 * a)
      have hG : ∀ t ∈ Set.uIcc (1 / 10 : ℝ) (1 / 2 : ℝ),
          HasDerivAt G (t * Real.exp (-a * t ^ 2)) t := by
        intro t _
        have harg : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * t) t := by
          have h1 := (hasDerivAt_pow 2 t).const_mul (-a)
          refine h1.congr_deriv ?_
          ring
        have h2 := ((harg.exp).neg).div_const (2 * a)
        refine h2.congr_deriv ?_
        field_simp [ha_pos.ne']
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        ((continuous_id.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable _ _)
      rw [h]
      dsimp [G]
      ring
    have hle : ‖∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t‖ ≤
        ((1001 / 1000 : ℝ) / (98 / 100 : ℝ)) * Real.exp (-(49 / 10000 : ℝ) * R ^ 2) := by
      calc
        ‖∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t‖
          ≤ ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), ‖(Z - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ),
              ((1001 / 1000 : ℝ) * R ^ 2) * (t * Real.exp (-a * t ^ 2)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hf_int2.norm
              (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul, norm_sub_rev]
            have hw := hWbound t ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hf : ‖F t‖ ≤ Real.exp (-a * t ^ 2) := by
              simpa [a, mul_assoc] using hFbound2 t ht
            have hmul := mul_le_mul hw hf (norm_nonneg _) (by nlinarith [ht.1])
            linarith
        _ = ((1001 / 1000 : ℝ) * R ^ 2) *
              ((Real.exp (-a * (1 / 10 : ℝ) ^ 2) - Real.exp (-a * (1 / 2 : ℝ) ^ 2)) / (2 * a)) := by
            rw [intervalIntegral.integral_const_mul, hftc]
        _ ≤ ((1001 / 1000 : ℝ) * R ^ 2) * (Real.exp (-a * (1 / 10 : ℝ) ^ 2) / (2 * a)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a * (1 / 2 : ℝ) ^ 2)]) (by positivity)
        _ = ((1001 / 1000 : ℝ) / (98 / 100 : ℝ)) * Real.exp (-(49 / 10000 : ℝ) * R ^ 2) := by
            have harg : -a * (1 / 10 : ℝ) ^ 2 = -(49 / 10000 : ℝ) * R ^ 2 := by dsimp [a]; ring
            rw [harg]
            dsimp [a]
            field_simp [hRpos.ne']
            ring
    have hexp31 : (4000 : ℝ) ≤ Real.exp ((49 / 10000 : ℝ) * R ^ 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (49 / 10000 : ℝ) * R ^ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hx : (31 : ℝ) ≤ (49 / 10000 : ℝ) * R ^ 2 := by nlinarith
      nlinarith
    have hinv : Real.exp (-(49 / 10000 : ℝ) * R ^ 2) ≤ (1 / 4000 : ℝ) := by
      have hneg : -(49 / 10000 : ℝ) * R ^ 2 = -((49 / 10000 : ℝ) * R ^ 2) := by ring
      rw [hneg, Real.exp_neg]
      simpa [one_div] using inv_anti₀ (by norm_num) hexp31
    linarith
  -- Shared exponential decay `exp(-0.0784 R²)` for Piece 3 and endpoint `F(4/5)`
  have hexp_tail : (49 / 1000000 : ℝ) * R ^ 6 ≤ Real.exp ((784 / 10000 : ℝ) * R ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (784 / 10000 : ℝ) * R ^ 2) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpow : ((784 / 10000 : ℝ) * R ^ 2) ^ 3 / 6 = (784 / 10000 : ℝ) ^ 3 / 6 * R ^ 6 := by ring
    nlinarith [pow_nonneg hRpos.le 2, pow_nonneg hRpos.le 4, pow_nonneg hRpos.le 6]
  have hR2_exp : R ^ 2 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (1 / 1000 : ℝ) := by
    have hneg : -(784 / 10000 : ℝ) * R ^ 2 = -((784 / 10000 : ℝ) * R ^ 2) := by ring
    rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hR4 : (40960000 : ℝ) ≤ R ^ 4 := by nlinarith
    nlinarith
  -- Piece 3 on `[1/2, 4/5]`: `≤ 0.3003 R² exp(-0.0784 R²) ≤ 0.0004`
  have hpart3 : ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t‖ ≤ (4 / 10000 : ℝ) := by
    have hle : ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t‖ ≤
        (3003 / 10000 : ℝ) * (R ^ 2 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
      calc
        ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t‖
          ≤ ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), ‖(Z - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ _t in (1 / 2 : ℝ)..(4 / 5 : ℝ),
              ((1001 / 1000 : ℝ) * R ^ 2 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hf_int3.norm
              intervalIntegrable_const fun t ht => ?_
            rw [norm_mul, norm_sub_rev]
            have hw : ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 := by
              have h1 := hWbound t ⟨by linarith [ht.1], ht.2⟩
              nlinarith [ht.2]
            have hf := hFbound3 t ht
            exact mul_le_mul hw hf (norm_nonneg _) (by positivity)
        _ = (3003 / 10000 : ℝ) * (R ^ 2 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    linarith
  -- Endpoint `‖-F (4/5)‖ ≤ exp(-0.0784 R²) ≤ 0.0001`
  have hend : ‖-F (4 / 5 : ℝ)‖ ≤ (1 / 10000 : ℝ) := by
    rw [norm_neg]
    have h1 := hFbound3 (4 / 5 : ℝ) ⟨by norm_num, le_rfl⟩
    have h2 : Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (1 / 1000 : ℝ) / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hRpos)]
      linarith
    have h3 : (1 / 1000 : ℝ) / R ^ 2 ≤ (1 / 10000 : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hRpos)]
      linarith
    linarith
  rw [← hsplit123, ← hsplit12]
  have htri1 := norm_add_le (-F (4 / 5 : ℝ))
    (((∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t) +
      ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t) +
      ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t)
  have htri2 := norm_add_le
    ((∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t) +
      ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t)
    (∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (Z - W t) * F t)
  have htri3 := norm_add_le
    (∫ t in (0 : ℝ)..(1 / 10 : ℝ), (Z - W t) * F t)
    (∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), (Z - W t) * F t)
  linarith

/-- Section 3.4 (`thm:t54`), Case 2 (`R ≥ 80`, `|z| ≥ 10`, i.e., `10 R ≤ ‖Z‖`):
    two-step integration by parts on `[0, 4/5]` gives `‖Z ∫₀^{4/5} F(t) dt - 1‖ < 0.260`. -/
theorem t54_case2_large_z_main {F W W' : ℝ → ℂ} {Z : ℂ} {R : ℝ}
    (hR : (80 : ℝ) ≤ R) (hZ10 : 10 * R ≤ ‖Z‖)
    (hF0 : F 0 = 1) (hW0 : W 0 = Z)
    (hFderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (4 / 5 : ℝ), HasDerivAt F (-W t * F t) t)
    (hWderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (4 / 5 : ℝ), HasDerivAt W (W' t) t)
    (hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)))
    (hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)))
    (hW'cont : ContinuousOn W' (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)))
    (hWbound : ∀ t ∈ Set.Icc (0 : ℝ) (4 / 5 : ℝ), ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 * t)
    (hW'bound : ∀ t ∈ Set.Icc (0 : ℝ) (4 / 5 : ℝ), ‖W' t‖ ≤ (1002 / 1000 : ℝ) * R ^ 2)
    (hFbound1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
      ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * t ^ 2))
    (hFbound2 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 5 : ℝ),
      ‖F t‖ ≤ Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) :
    ‖Z * (∫ t in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1‖ < (260 / 1000 : ℝ) := by
  have hRpos : 0 < R := by linarith
  have hZpos : 0 < ‖Z‖ := by linarith
  have hZne : Z ≠ 0 := norm_pos_iff.mp hZpos
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 (4 / 5 : ℝ) := hFcont.intervalIntegrable
  have hWF_int : IntervalIntegrable (fun t => W t * F t) MeasureTheory.volume 0 (4 / 5 : ℝ) :=
    (hWcont.mul hFcont).intervalIntegrable
  have hR_int : IntervalIntegrable (fun t => (-W' t + (Z - W t) ^ 2) * F t)
      MeasureTheory.volume 0 (4 / 5 : ℝ) :=
    (((hW'cont.neg).add ((continuousOn_const.sub hWcont).pow 2)).mul hFcont).intervalIntegrable
  have hRnorm_cont : ContinuousOn (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      (Set.uIcc (0 : ℝ) (4 / 5 : ℝ)) :=
    ((hW'cont.norm).add ((continuousOn_const.sub hWcont).norm.pow 2)).mul hFcont.norm
  have hRnorm_int : IntervalIntegrable (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      MeasureTheory.volume 0 (4 / 5 : ℝ) := hRnorm_cont.intervalIntegrable
  have hibp2 := ibp_two_step_norm_bound (by norm_num : (0 : ℝ) ≤ 4 / 5) hZne hF0 hW0
    hFderiv hWderiv hF_int hWF_int hR_int hRnorm_int
  -- Split `∫₀^{4/5} = ∫₀^{1/2} + ∫_{1/2}^{4/5}`
  have hRn1 : IntervalIntegrable (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      MeasureTheory.volume 0 (1 / 2 : ℝ) :=
    (hRnorm_cont.mono (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
  have hRn2 : IntervalIntegrable (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      MeasureTheory.volume (1 / 2 : ℝ) (4 / 5 : ℝ) :=
    (hRnorm_cont.mono (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5),
        Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hRn1 hRn2
  -- Gaussian integral bound on `[0, 1/2]`: `≤ 2.57 R`
  set a : ℝ := (49 / 100 : ℝ) * R ^ 2
  have ha : 0 < a := by positivity
  have hcont0 : Continuous (fun t : ℝ => Real.exp (-a * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hcont2 : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) :=
    (continuous_id.pow 2).mul hcont0
  have hint0_Ioi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint2_Ioi : MeasureTheory.IntegrableOn
      (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) (Set.Ioi 0) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ => (2 / a) * Real.exp (-(a / 2) * t ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).integrableOn
    refine hdom.mono' hcont2.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    have hle : (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
    have hmul : (a / 2) * t ^ 2 * Real.exp (-a * t ^ 2) ≤
        Real.exp ((a / 2) * t ^ 2) * Real.exp (-a * t ^ 2) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (a / 2) * t ^ 2 + -a * t ^ 2 = -(a / 2) * t ^ 2 := by ring
    rw [hexp_eq] at hmul
    have hdiv : t ^ 2 * Real.exp (-a * t ^ 2) ≤ Real.exp (-(a / 2) * t ^ 2) / (a / 2) := by
      rw [le_div_iff₀ (by linarith : 0 < a / 2)]
      linarith
    have heq2 : Real.exp (-(a / 2) * t ^ 2) / (a / 2) = (2 / a) * Real.exp (-(a / 2) * t ^ 2) := by
      field_simp [ha.ne']
    linarith
  have hpart1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤ (257 / 100 : ℝ) * R := by
    have hi1 : IntervalIntegrable
        (fun t : ℝ => ((1002 / 1000 : ℝ) * R ^ 2) * Real.exp (-a * t ^ 2))
        MeasureTheory.volume 0 (1 / 2 : ℝ) :=
      (continuous_const.mul hcont0).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t : ℝ => ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * (t ^ 2 * Real.exp (-a * t ^ 2)))
        MeasureTheory.volume 0 (1 / 2 : ℝ) :=
      (continuous_const.mul hcont2).intervalIntegrable _ _
    have hstep : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
        ((1002 / 1000 : ℝ) * R ^ 2) * (Real.sqrt (Real.pi / a) / 2) +
          ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * (Real.sqrt (Real.pi / a) / (4 * a)) := by
      have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            (((1002 / 1000 : ℝ) * R ^ 2) * Real.exp (-a * t ^ 2) +
              ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * (t ^ 2 * Real.exp (-a * t ^ 2))) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hRn1 (hi1.add hi2) fun t ht => ?_
        have hw' := hW'bound t ⟨ht.1, by linarith [ht.2]⟩
        have hw : ‖Z - W t‖ ^ 2 ≤ ((1001 / 1000 : ℝ) * R ^ 2 * t) ^ 2 := by
          rw [norm_sub_rev]
          exact pow_le_pow_left₀ (norm_nonneg _) (hWbound t ⟨ht.1, by linarith [ht.2]⟩) 2
        have hf : ‖F t‖ ≤ Real.exp (-a * t ^ 2) := by
          simpa [a, mul_assoc] using hFbound1 t ht
        have hsum_le : ‖W' t‖ + ‖Z - W t‖ ^ 2 ≤
            (1002 / 1000 : ℝ) * R ^ 2 + ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * t ^ 2 := by
          have hsq : ((1001 / 1000 : ℝ) * R ^ 2 * t) ^ 2 =
              ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * t ^ 2 := by ring
          linarith
        have hmul := mul_le_mul hsum_le hf (norm_nonneg _) (by positivity)
        linarith
      have h0_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-a * t ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
        rw [← integral_Ioi_exp_neg_mul_sq ha, intervalIntegral.integral_of_le (by norm_num)]
        exact MeasureTheory.setIntegral_mono_set hint0_Ioi
          (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
          (Filter.Eventually.of_forall (fun t ht => ht.1))
      have h2_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ 2 * Real.exp (-a * t ^ 2) ≤
          Real.sqrt (Real.pi / a) / (4 * a) := by
        rw [← integral_Ioi_sq_exp_neg_mul_sq ha, intervalIntegral.integral_of_le (by norm_num)]
        exact MeasureTheory.setIntegral_mono_set hint2_Ioi
          (Filter.Eventually.of_forall (fun t => mul_nonneg (sq_nonneg t) (Real.exp_pos _).le))
          (Filter.Eventually.of_forall (fun t ht => ht.1))
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      have hc1 : 0 ≤ (1002 / 1000 : ℝ) * R ^ 2 := by positivity
      have hc2 : 0 ≤ ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 := by positivity
      nlinarith
    have hsqrt_a : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi / ((7 / 10 : ℝ) * R) := by
      have hdiv : Real.pi / a = Real.pi / ((7 / 10 : ℝ) * R) ^ 2 := by dsimp [a]; ring
      rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt_pi : Real.sqrt Real.pi ≤ (1773 / 1000 : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith [Real.pi_lt_d6]
    have hsimp :
        ((1002 / 1000 : ℝ) * R ^ 2) * (Real.sqrt (Real.pi / a) / 2) +
          ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 * (Real.sqrt (Real.pi / a) / (4 * a)) =
        ((1002 / 1000 : ℝ) / (14 / 10 : ℝ) + (1001 / 1000 : ℝ) ^ 2 / (1372 / 1000 : ℝ)) *
          Real.sqrt Real.pi * R := by
      rw [hsqrt_a]
      dsimp [a]
      field_simp [hRpos.ne']
      ring
    rw [hsimp] at hstep
    nlinarith
  -- Tail `[1/2, 4/5]` and endpoints using `exp(0.0784 R²) ≥ (0.0784 R²)⁴ / 24`
  have hexp_deg4 : (1 / 1000000 : ℝ) * R ^ 8 ≤ Real.exp ((784 / 10000 : ℝ) * R ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (784 / 10000 : ℝ) * R ^ 2) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpow : ((784 / 10000 : ℝ) * R ^ 2) ^ 4 / 24 = (784 / 10000 : ℝ) ^ 4 / 24 * R ^ 8 := by ring
    nlinarith [pow_nonneg hRpos.le 2, pow_nonneg hRpos.le 4, pow_nonneg hRpos.le 6, pow_nonneg hRpos.le 8]
  have hR4_exp : R ^ 4 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (3 / 100 : ℝ) := by
    have hneg : -(784 / 10000 : ℝ) * R ^ 2 = -((784 / 10000 : ℝ) * R ^ 2) := by ring
    rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hR4 : (40960000 : ℝ) ≤ R ^ 4 := by
      calc (40960000 : ℝ) = 80 ^ 4 := by norm_num
      _ ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR 4
    have hR8 : R ^ 8 = R ^ 4 * R ^ 4 := by ring
    nlinarith [pow_pos hRpos 4, hR4, hR8, hexp_deg4]
  have hpart2 : ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤ (1 / 100 : ℝ) * R := by
    have hle : ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
        (3 / 10 : ℝ) * (2 * R ^ 4 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
      calc
        ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖
          ≤ ∫ _t in (1 / 2 : ℝ)..(4 / 5 : ℝ),
              (2 * R ^ 4 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hRn2 intervalIntegrable_const fun t ht => ?_
            have hw' := hW'bound t ⟨by linarith [ht.1], ht.2⟩
            have hw : ‖Z - W t‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 := by
              rw [norm_sub_rev]
              have h1 := hWbound t ⟨by linarith [ht.1], ht.2⟩
              nlinarith [ht.2]
            have hw2 : ‖Z - W t‖ ^ 2 ≤ ((1001 / 1000 : ℝ) * R ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw 2
            have hf := hFbound2 t ht
            have hsum_le : ‖W' t‖ + ‖Z - W t‖ ^ 2 ≤ 2 * R ^ 4 := by
              have hR2 : (6400 : ℝ) ≤ R ^ 2 := by nlinarith
              nlinarith
            exact mul_le_mul hsum_le hf (norm_nonneg _) (by positivity)
        _ = (3 / 10 : ℝ) * (2 * R ^ 4 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    nlinarith
  have hF_end : ‖F (4 / 5 : ℝ)‖ ≤ (1 / 10000 : ℝ) := by
    have h1 := hFbound2 (4 / 5 : ℝ) ⟨by norm_num, le_rfl⟩
    have h2 : Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (3 / 100 : ℝ) / R ^ 4 := by
      rw [le_div_iff₀ (pow_pos hRpos 4)]
      linarith
    have h3 : (3 / 100 : ℝ) / R ^ 4 ≤ (1 / 10000 : ℝ) := by
      rw [div_le_iff₀ (pow_pos hRpos 4)]
      have hR4 : (40960000 : ℝ) ≤ R ^ 4 := by
        calc (40960000 : ℝ) = 80 ^ 4 := by norm_num
        _ ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR 4
      nlinarith
    linarith
  have hWF_end : ‖Z - W (4 / 5 : ℝ)‖ * ‖F (4 / 5 : ℝ)‖ ≤ (1 / 100 : ℝ) * R := by
    have hw : ‖Z - W (4 / 5 : ℝ)‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 := by
      rw [norm_sub_rev]
      have h1 := hWbound (4 / 5 : ℝ) ⟨by norm_num, le_rfl⟩
      nlinarith
    have hf := hFbound2 (4 / 5 : ℝ) ⟨by norm_num, le_rfl⟩
    have hmul := mul_le_mul hw hf (norm_nonneg _) (by positivity)
    have hR2_le : R ^ 2 * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (3 / 100 : ℝ) := by
      have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith [Real.exp_pos (-(784 / 10000 : ℝ) * R ^ 2)]
    nlinarith
  have htot_num : ‖Z - W (4 / 5 : ℝ)‖ * ‖F (4 / 5 : ℝ)‖ +
      ∫ t in (0 : ℝ)..(4 / 5 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤ (259 / 100 : ℝ) * R := by
    rw [← hsplit]
    linarith
  have hdiv_le : (‖Z - W (4 / 5 : ℝ)‖ * ‖F (4 / 5 : ℝ)‖ +
      ∫ t in (0 : ℝ)..(4 / 5 : ℝ), (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖) / ‖Z‖ ≤ (259 / 1000 : ℝ) := by
    rw [div_le_iff₀ hZpos]
    nlinarith
  linarith

/-- Section 3.4 (`thm:t54`), Case 2 (`R ≥ 80`, `|z| < 10`):
    Gaussian comparison on `[0, 4/5]` gives
    `‖R ∫₀^{4/5} F(t) dt - ∫₀⁶ exp(-z u - γ u² / 2) du‖ < 2 × 10⁻⁵`. -/
theorem t54_case2_bounded_z_main {F E : ℝ → ℂ} {Z γ : ℂ} {R : ℝ}
    (hR : (80 : ℝ) ≤ R) (hZre : 0 ≤ Z.re)
    (hγre : (599 / 1000 : ℝ) ≤ γ.re)
    (hFcont : ContinuousOn F (Set.Icc (0 : ℝ) (4 / 5 : ℝ)))
    (hFform : ∀ t ∈ Set.Icc (0 : ℝ) (6 / R),
      F t = Complex.exp (-Z * (t : ℂ) - γ * (R : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 + E t))
    (hEbound : ∀ t ∈ Set.Icc (0 : ℝ) (6 / R),
      ‖E t‖ ≤ (209 / 100000000 : ℝ) * (R * t) ^ 3)
    (hFbound1 : ∀ t ∈ Set.Icc (6 / R) (1 / 2 : ℝ),
      ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * t ^ 2))
    (hFbound2 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 5 : ℝ),
      ‖F t‖ ≤ Real.exp (-(784 / 10000 : ℝ) * R ^ 2)) :
    ‖(R : ℂ) * (∫ t in (0 : ℝ)..(4 / 5 : ℝ), F t) -
      ∫ u in (0 : ℝ)..6, Complex.exp (-(Z / (R : ℂ)) * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ <
      (2 / 100000 : ℝ) := by
  have hRpos : 0 < R := by linarith
  have h6R_nonneg : 0 ≤ 6 / R := by positivity
  have h6R_le : 6 / R ≤ (1 / 2 : ℝ) := by rw [div_le_iff₀ hRpos]; linarith
  -- Split `∫₀^{4/5} F = ∫₀^{6/R} F + ∫_{6/R}^{1/2} F + ∫_{1/2}^{4/5} F`
  have hF_int1 : IntervalIntegrable F MeasureTheory.volume 0 (6 / R) :=
    (hFcont.mono (by
      rw [Set.uIcc_of_le h6R_nonneg]
      intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩)).intervalIntegrable
  have hF_int2 : IntervalIntegrable F MeasureTheory.volume (6 / R) (1 / 2 : ℝ) :=
    (hFcont.mono (by
      rw [Set.uIcc_of_le h6R_le]
      intro t ht; exact ⟨le_trans h6R_nonneg ht.1, by linarith [ht.2]⟩)).intervalIntegrable
  have hF_int3 : IntervalIntegrable F MeasureTheory.volume (1 / 2 : ℝ) (4 / 5 : ℝ) :=
    (hFcont.mono (by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5)]
      intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)).intervalIntegrable
  have hsplit12 := intervalIntegral.integral_add_adjacent_intervals hF_int1 hF_int2
  have hsplit123 := intervalIntegral.integral_add_adjacent_intervals (hF_int1.trans hF_int2) hF_int3
  -- Model Gaussian integrand on `[0, 6/R]`
  let F₀ : ℝ → ℂ := fun t => Complex.exp (-Z * (t : ℂ) - γ * (R : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)
  have hF₀_cont : Continuous F₀ :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).sub
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))
  have hcov : (R : ℂ) * (∫ t in (0 : ℝ)..(6 / R), F₀ t) =
      ∫ u in (0 : ℝ)..6, Complex.exp (-(Z / (R : ℂ)) * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) := by
    have hcomp := intervalIntegral.integral_comp_div
      (f := F₀) (a := (0 : ℝ)) (b := 6) hRpos.ne'
    rw [zero_div] at hcomp
    have hsmul : R • (∫ t in (0 : ℝ)..(6 / R), F₀ t) =
        (R : ℂ) * (∫ t in (0 : ℝ)..(6 / R), F₀ t) := Complex.real_smul
    rw [← hsmul, ← hcomp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [F₀]
    congr 1
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    rw [Complex.ofReal_div]
    field_simp [hRC]
  -- Approximation error on `[0, 6/R]`: `≤ 1.2e-5`
  have hdiff_int : IntervalIntegrable (fun t => F t - F₀ t) MeasureTheory.volume 0 (6 / R) :=
    hF_int1.sub (hF₀_cont.intervalIntegrable 0 (6 / R))
  have hmain_err : R * ‖∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)‖ ≤ (12 / 1000000 : ℝ) := by
    have hdom_cont : Continuous (fun t : ℝ =>
        ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
          Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2)) :=
      (continuous_const.mul ((continuous_const.mul continuous_id).pow 3)).mul
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_id).pow 2)))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (6 / R),
        ‖F t - F₀ t‖ ≤
          ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
            Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2) := by
      intro t ht
      have hRt0 : 0 ≤ R * t := mul_nonneg hRpos.le ht.1
      have hRt6 : R * t ≤ 6 := by
        have h := mul_le_mul_of_nonneg_left ht.2 hRpos.le
        rwa [mul_div_cancel₀ 6 hRpos.ne'] at h
      have hEt := hEbound t ht
      have hEt_small : ‖E t‖ ≤ (1 / 1000 : ℝ) := by
        have hcube : (R * t) ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ hRt0 hRt6 3
        nlinarith
      have hexpE_le : Real.exp ‖E t‖ ≤ (1002 / 1000 : ℝ) := by
        have h1 : 1 - ‖E t‖ ≤ Real.exp (-‖E t‖) := by
          linarith [Real.add_one_le_exp (-‖E t‖)]
        have hmul : (1 - ‖E t‖) * Real.exp ‖E t‖ ≤ Real.exp (-‖E t‖) * Real.exp ‖E t‖ :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        nlinarith [Real.exp_pos ‖E t‖]
      have hfactor : F t - F₀ t = F₀ t * (Complex.exp (E t) - 1) := by
        rw [hFform t ht]
        dsimp [F₀]
        rw [Complex.exp_add]
        ring
      rw [hfactor, norm_mul]
      have hF₀_norm : ‖F₀ t‖ ≤ Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2) := by
        dsimp [F₀]
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-Z * (t : ℂ) - γ * (R : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2).re =
            -Z.re * t - γ.re * R ^ 2 * t ^ 2 / 2 := by
          simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.neg_re, sq]
        rw [hre]
        have hsq : (R * t) ^ 2 = R ^ 2 * t ^ 2 := mul_pow R t 2
        rw [hsq]
        nlinarith [mul_nonneg hZre ht.1, mul_nonneg (sq_nonneg R) (sq_nonneg t)]
      have hexp_diff : ‖Complex.exp (E t) - 1‖ ≤
          ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 := by
        have h1 := complex_norm_exp_sub_one_le (E t)
        have h2 : ‖E t‖ * Real.exp ‖E t‖ ≤ ‖E t‖ * (1002 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hexpE_le (norm_nonneg _)
        linarith
      have hmul := mul_le_mul hF₀_norm hexp_diff (norm_nonneg _) (Real.exp_pos _).le
      linarith
    have hnorm_int : ‖∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)‖ ≤
        ∫ t in (0 : ℝ)..(6 / R),
          ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
            Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2) := by
      calc
        ‖∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)‖
          ≤ ∫ t in (0 : ℝ)..(6 / R), ‖F t - F₀ t‖ :=
            intervalIntegral.norm_integral_le_integral_norm h6R_nonneg
        _ ≤ ∫ t in (0 : ℝ)..(6 / R),
              ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
                Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2) :=
            intervalIntegral.integral_mono_on h6R_nonneg hdiff_int.norm
              (hdom_cont.intervalIntegrable 0 (6 / R)) hpt
    have hcov_real : R * (∫ t in (0 : ℝ)..(6 / R),
        ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
          Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2)) =
        ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) *
          ∫ u in (0 : ℝ)..6, u ^ 3 * Real.exp (-(2995 / 10000 : ℝ) * u ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_div
        (f := fun t : ℝ =>
          ((1002 / 1000 : ℝ) * (209 / 100000000 : ℝ)) * (R * t) ^ 3 *
            Real.exp (-(2995 / 10000 : ℝ) * (R * t) ^ 2))
        (a := (0 : ℝ)) (b := 6) hRpos.ne'
      rw [zero_div, smul_eq_mul] at hcomp
      rw [← hcomp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [mul_div_cancel₀ u hRpos.ne']
      ring
    have hcube_Ioi : MeasureTheory.IntegrableOn
        (fun u : ℝ => u ^ 3 * Real.exp (-(2995 / 10000 : ℝ) * u ^ 2)) (Set.Ioi 0) := by
      have hdom : MeasureTheory.IntegrableOn
          (fun u : ℝ => (1000 : ℝ) * Real.exp (-(1495 / 10000 : ℝ) * u ^ 2)) (Set.Ioi 0) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1495 / 10000)).const_mul 1000).integrableOn
      refine hdom.mono' ((continuous_id.pow 3).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0 3) (Real.exp_pos _).le)]
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (15 / 100 : ℝ) * u ^ 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hu3 : u ^ 3 ≤ 1000 * Real.exp ((15 / 100 : ℝ) * u ^ 2) := by
        have hsq : u ^ 3 ≤ 1 + u ^ 4 := by
          by_cases h1 : u ≤ 1
          · have : u ^ 3 ≤ 1 := by nlinarith [sq_nonneg u]
            linarith [pow_nonneg hu0 4]
          · push Not at h1
            have : u ^ 3 ≤ u ^ 4 := by nlinarith [pow_nonneg hu0 3]
            linarith
        nlinarith [sq_nonneg u]
      have hmul : u ^ 3 * Real.exp (-(2995 / 10000 : ℝ) * u ^ 2) ≤
          (1000 * Real.exp ((15 / 100 : ℝ) * u ^ 2)) * Real.exp (-(2995 / 10000 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right hu3 (Real.exp_pos _).le
      rw [mul_assoc, ← Real.exp_add] at hmul
      have hexp_eq : (15 / 100 : ℝ) * u ^ 2 + -(2995 / 10000 : ℝ) * u ^ 2 =
          -(1495 / 10000 : ℝ) * u ^ 2 := by ring
      rwa [hexp_eq] at hmul
    have h06_le : ∫ u in (0 : ℝ)..6, u ^ 3 * Real.exp (-(2995 / 10000 : ℝ) * u ^ 2) ≤
        1 / (2 * (2995 / 10000 : ℝ) ^ 2) := by
      rw [← integral_Ioi_cube_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2995 / 10000),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      refine MeasureTheory.setIntegral_mono_set hcube_Ioi ?_
        (Filter.Eventually.of_forall (fun u hu => hu.1))
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (pow_nonneg (le_of_lt hu) 3) (Real.exp_pos _).le
    have hmul_R := mul_le_mul_of_nonneg_left hnorm_int hRpos.le
    rw [hcov_real] at hmul_R
    linarith
  -- Tail 1 on `[6/R, 1/2]`: `≤ 4e-6`
  have htail1 : R * ‖∫ t in (6 / R)..(1 / 2 : ℝ), F t‖ ≤ (4 / 1000000 : ℝ) := by
    have hc : (0 : ℝ) < (294 / 100 : ℝ) * R := by positivity
    have hdom_cont : Continuous (fun t : ℝ => Real.exp (-((294 / 100 : ℝ) * R) * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hdom_Ioi : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-((294 / 100 : ℝ) * R) * t)) (Set.Ioi (6 / R)) :=
      integrableOn_exp_mul_Ioi (by linarith) (6 / R)
    have hpt : ∀ t ∈ Set.Icc (6 / R) (1 / 2 : ℝ),
        ‖F t‖ ≤ Real.exp (-((294 / 100 : ℝ) * R) * t) := by
      intro t ht
      have hRt6 : 6 ≤ R * t := by
        have h := mul_le_mul_of_nonneg_left ht.1 hRpos.le
        rwa [mul_div_cancel₀ 6 hRpos.ne'] at h
      refine le_trans (hFbound1 t ht) (Real.exp_le_exp.mpr ?_)
      have hquad : 6 * (R * t) ≤ (R * t) ^ 2 := by nlinarith
      have hsq : R ^ 2 * t ^ 2 = (R * t) ^ 2 := (mul_pow R t 2).symm
      nlinarith
    have hnorm_tail : ‖∫ t in (6 / R)..(1 / 2 : ℝ), F t‖ ≤
        Real.exp (-((294 / 100 : ℝ) * R) * (6 / R)) / ((294 / 100 : ℝ) * R) := by
      calc
        ‖∫ t in (6 / R)..(1 / 2 : ℝ), F t‖ ≤ ∫ t in (6 / R)..(1 / 2 : ℝ), ‖F t‖ :=
          intervalIntegral.norm_integral_le_integral_norm h6R_le
        _ ≤ ∫ t in (6 / R)..(1 / 2 : ℝ), Real.exp (-((294 / 100 : ℝ) * R) * t) :=
          intervalIntegral.integral_mono_on h6R_le hF_int2.norm
            (hdom_cont.intervalIntegrable _ _) hpt
        _ ≤ ∫ t in Set.Ioi (6 / R), Real.exp (-((294 / 100 : ℝ) * R) * t) := by
          rw [intervalIntegral.integral_of_le h6R_le]
          exact MeasureTheory.setIntegral_mono_set hdom_Ioi
            (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
            (Filter.Eventually.of_forall (fun t ht => ht.1))
        _ = Real.exp (-((294 / 100 : ℝ) * R) * (6 / R)) / ((294 / 100 : ℝ) * R) :=
          integral_Ioi_exp_neg_mul_tail hc (6 / R)
    have hsimp_tail : R * (Real.exp (-((294 / 100 : ℝ) * R) * (6 / R)) / ((294 / 100 : ℝ) * R)) =
        Real.exp (-(1764 / 100 : ℝ)) / (294 / 100 : ℝ) := by
      have harg : -((294 / 100 : ℝ) * R) * (6 / R) = -(1764 / 100 : ℝ) := by
        field_simp [hRpos.ne']
        ring
      rw [harg]
      field_simp [hRpos.ne']
    have hexp17 : (100000 : ℝ) ≤ Real.exp (1764 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 17) 8
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hmono : Real.exp (17 : ℝ) ≤ Real.exp (1764 / 100 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hnum_tail : Real.exp (-(1764 / 100 : ℝ)) / (294 / 100 : ℝ) ≤ (4 / 1000000 : ℝ) := by
      rw [Real.exp_neg, div_le_iff₀ (by norm_num : (0 : ℝ) < 294 / 100)]
      have hinv : (Real.exp (1764 / 100 : ℝ))⁻¹ ≤ (100000 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hexp17
      linarith
    have hmul_R := mul_le_mul_of_nonneg_left hnorm_tail hRpos.le
    rw [hsimp_tail] at hmul_R
    linarith
  -- Tail 2 on `[1/2, 4/5]`: `≤ 1e-6`
  have htail2 : R * ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), F t‖ ≤ (1 / 1000000 : ℝ) := by
    have hnorm_tail : ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), F t‖ ≤
        (3 / 10 : ℝ) * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) := by
      calc
        ‖∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), F t‖ ≤ ∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), ‖F t‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ _t in (1 / 2 : ℝ)..(4 / 5 : ℝ), Real.exp (-(784 / 10000 : ℝ) * R ^ 2) :=
          intervalIntegral.integral_mono_on (by norm_num) hF_int3.norm intervalIntegrable_const hFbound2
        _ = (3 / 10 : ℝ) * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
    have hexp_tail : (15 / 10000000 : ℝ) * R ^ 8 ≤ Real.exp ((784 / 10000 : ℝ) * R ^ 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (784 / 10000 : ℝ) * R ^ 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hpow : ((784 / 10000 : ℝ) * R ^ 2) ^ 4 / 24 = (784 / 10000 : ℝ) ^ 4 / 24 * R ^ 8 := by ring
      nlinarith [pow_nonneg hRpos.le 2, pow_nonneg hRpos.le 4, pow_nonneg hRpos.le 6, pow_nonneg hRpos.le 8]
    have hR_exp : R * Real.exp (-(784 / 10000 : ℝ) * R ^ 2) ≤ (1 / 1000000 : ℝ) := by
      have hneg : -(784 / 10000 : ℝ) * R ^ 2 = -((784 / 10000 : ℝ) * R ^ 2) := by ring
      rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hR7 : (20971520000000 : ℝ) ≤ R ^ 7 := by
        calc (20971520000000 : ℝ) = 80 ^ 7 := by norm_num
        _ ≤ R ^ 7 := pow_le_pow_left₀ (by norm_num) hR 7
      have hR8 : R ^ 8 = R * R ^ 7 := by ring
      nlinarith [hRpos, hR7, hR8, hexp_tail]
    have hmul_R := mul_le_mul_of_nonneg_left hnorm_tail hRpos.le
    linarith
  -- Combine all three pieces
  have hF1_eq : (∫ t in (0 : ℝ)..(6 / R), F t) =
      (∫ t in (0 : ℝ)..(6 / R), F₀ t) + (∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)) := by
    rw [← intervalIntegral.integral_add (hF₀_cont.intervalIntegrable 0 (6 / R)) hdiff_int]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hdiff_eq :
      (R : ℂ) * (∫ t in (0 : ℝ)..(4 / 5 : ℝ), F t) -
        ∫ u in (0 : ℝ)..6, Complex.exp (-(Z / (R : ℂ)) * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) =
      ((R : ℂ) * (∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)) +
        (R : ℂ) * (∫ t in (6 / R)..(1 / 2 : ℝ), F t)) +
      (R : ℂ) * (∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), F t) := by
    rw [← hsplit123, ← hsplit12, hF1_eq, mul_add, mul_add, mul_add, hcov]
    ring
  rw [hdiff_eq]
  have htri1 := norm_add_le
    ((R : ℂ) * (∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)) +
      (R : ℂ) * (∫ t in (6 / R)..(1 / 2 : ℝ), F t))
    ((R : ℂ) * (∫ t in (1 / 2 : ℝ)..(4 / 5 : ℝ), F t))
  have htri2 := norm_add_le
    ((R : ℂ) * (∫ t in (0 : ℝ)..(6 / R), (F t - F₀ t)))
    ((R : ℂ) * (∫ t in (6 / R)..(1 / 2 : ℝ), F t))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le] at htri1
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRpos.le] at htri2
  linarith

#print axioms t54_tail_ibp_bound
#print axioms t54_case3_small_R
#print axioms t54_case1_large_A_main
#print axioms t54_case2_large_z_main
#print axioms t54_case2_bounded_z_main

/-!
## Section 4: Compact-range analytic closure (`lem:compact-smallA`, `lem:compact-largeA`, `lem:compact-local`, `thm:compact`)
-/

/-- Section 4 (`lem:compact-smallA`), large-`|z|` branch (`|z| ≥ 10^{66}`):
    two-step integration by parts on `[0, 1/(2B)]` (`B = 10^{20}`) yields
    `‖Z ∫₀^{1/(2B)} F(t) dt - 1‖ < 0.011`. -/
theorem compact_smallA_large_z {F W W' : ℝ → ℂ} {Z : ℂ} {R : ℝ}
    (hR : (10 : ℝ) ^ 100 ≤ R) (hZ : (10 : ℝ) ^ 66 * R ≤ ‖Z‖)
    (hF0 : F 0 = 1) (hW0 : W 0 = Z)
    (hFderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20)), HasDerivAt F (-W t * F t) t)
    (hWderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20)), HasDerivAt W (W' t) t)
    (hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20))))
    (hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20))))
    (hW'cont : ContinuousOn W' (Set.uIcc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20))))
    (hWbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20)), ‖W t - Z‖ ≤ 2 * R ^ 2 * t)
    (hW'bound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20)), ‖W' t‖ ≤ 4 * R ^ 2)
    (hFbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (10 : ℝ) ^ 20)),
      ‖F t‖ ≤ Real.exp (-(1 / (10 : ℝ) ^ 42) * R ^ 2 * t ^ 2)) :
    ‖Z * (∫ t in (0 : ℝ)..(1 / (2 * (10 : ℝ) ^ 20)), F t) - 1‖ < (11 / 1000 : ℝ) := by
  set b0 : ℝ := 1 / (2 * (10 : ℝ) ^ 20)
  have hb0_pos : 0 < b0 := by positivity
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hZpos : 0 < ‖Z‖ := lt_of_lt_of_le (by positivity) hZ
  have hZne : Z ≠ 0 := norm_ne_zero_iff.mp hZpos.ne'
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 b0 := hFcont.intervalIntegrable
  have hWF_int : IntervalIntegrable (fun t => W t * F t) MeasureTheory.volume 0 b0 :=
    (hWcont.mul hFcont).intervalIntegrable
  have hR_int : IntervalIntegrable (fun t => (-W' t + (Z - W t) ^ 2) * F t)
      MeasureTheory.volume 0 b0 :=
    (((hW'cont.neg).add ((continuousOn_const.sub hWcont).pow 2)).mul hFcont).intervalIntegrable
  have hRn_int : IntervalIntegrable (fun t => (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖)
      MeasureTheory.volume 0 b0 :=
    (((hW'cont.norm.add ((continuousOn_const.sub hWcont).norm.pow 2)).mul
      hFcont.norm)).intervalIntegrable
  have hibp := ibp_two_step_norm_bound hb0_pos.le hZne hF0 hW0 hFderiv hWderiv
    hF_int hWF_int hR_int hRn_int
  let a : ℝ := (1 / (10 : ℝ) ^ 42) * R ^ 2
  have ha : 0 < a := by positivity
  have hdom_cont : Continuous (fun t : ℝ =>
      4 * R ^ 2 * Real.exp (-a * t ^ 2) + 4 * R ^ 4 * (t ^ 2 * Real.exp (-a * t ^ 2))) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).add
      (continuous_const.mul ((continuous_id.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))))
  have hdom0 : Continuous (fun t : ℝ => Real.exp (-a * t ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hdom2 : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) :=
    (continuous_id.pow 2).mul hdom0
  have hint_Ioi0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a * t ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint_Ioi2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) (Set.Ioi 0) := by
    have hdom_exp : MeasureTheory.IntegrableOn
        (fun t : ℝ => (2 / a) * Real.exp (-(a / 2) * t ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).integrableOn
    refine hdom_exp.mono' hdom2.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos _).le)]
    have hle : (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-a * t ^ 2)).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (a / 2) * t ^ 2 + -a * t ^ 2 = -(a / 2) * t ^ 2 := by ring
    rw [hexp_eq] at hmul
    have hdiv : t ^ 2 * Real.exp (-a * t ^ 2) ≤ Real.exp (-(a / 2) * t ^ 2) / (a / 2) := by
      rw [le_div_iff₀ (by linarith : 0 < a / 2)]
      linarith
    have heq2 : Real.exp (-(a / 2) * t ^ 2) / (a / 2) = (2 / a) * Real.exp (-(a / 2) * t ^ 2) := by
      field_simp [ha.ne']
    linarith
  have hI0 : ∫ t in (0 : ℝ)..b0, Real.exp (-a * t ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
    rw [← integral_Ioi_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hb0_pos.le]
    refine MeasureTheory.setIntegral_mono_set hint_Ioi0 ?_
      (Filter.Eventually.of_forall (fun t ht => ht.1))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    exact (Real.exp_pos _).le
  have hI2 : ∫ t in (0 : ℝ)..b0, t ^ 2 * Real.exp (-a * t ^ 2) ≤
      Real.sqrt (Real.pi / a) / (4 * a) := by
    rw [← integral_Ioi_sq_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hb0_pos.le]
    refine MeasureTheory.setIntegral_mono_set hint_Ioi2 ?_
      (Filter.Eventually.of_forall (fun t ht => ht.1))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    exact mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
  have hsqrt_a : Real.sqrt (Real.pi / a) = Real.sqrt Real.pi * (10 : ℝ) ^ 21 / R := by
    have ha_sq : a = (R / (10 : ℝ) ^ 21) ^ 2 := by dsimp [a]; ring
    rw [ha_sq, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity : 0 ≤ R / (10 : ℝ) ^ 21)]
    field_simp [hRpos.ne']
  have hsqrt_pi : Real.sqrt Real.pi < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
  have hint_le : ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
      3 * (10 : ℝ) ^ 63 * R := by
    have hi1 : IntervalIntegrable (fun t : ℝ => 4 * R ^ 2 * Real.exp (-a * t ^ 2))
        MeasureTheory.volume 0 b0 := (continuous_const.mul hdom0).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => 4 * R ^ 4 * (t ^ 2 * Real.exp (-a * t ^ 2)))
        MeasureTheory.volume 0 b0 := (continuous_const.mul hdom2).intervalIntegrable _ _
    have hstep : ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
        4 * R ^ 2 * (Real.sqrt (Real.pi / a) / 2) +
          4 * R ^ 4 * (Real.sqrt (Real.pi / a) / (4 * a)) := by
      calc
        ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖
          ≤ ∫ t in (0 : ℝ)..b0,
              (4 * R ^ 2 * Real.exp (-a * t ^ 2) +
                4 * R ^ 4 * (t ^ 2 * Real.exp (-a * t ^ 2))) := by
            refine intervalIntegral.integral_mono_on hb0_pos.le hRn_int
              (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            have hw' := hW'bound t ht
            have hw : ‖Z - W t‖ ≤ 2 * R ^ 2 * t := by rw [norm_sub_rev]; exact hWbound t ht
            have hw2 : ‖Z - W t‖ ^ 2 ≤ (2 * R ^ 2 * t) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw 2
            have hf : ‖F t‖ ≤ Real.exp (-a * t ^ 2) := by
              simpa [a, mul_assoc] using hFbound t ht
            have hsum_le : ‖W' t‖ + ‖Z - W t‖ ^ 2 ≤ 4 * R ^ 2 + 4 * R ^ 4 * t ^ 2 := by
              nlinarith
            have hmul := mul_le_mul hsum_le hf (norm_nonneg _) (by positivity)
            linarith
        _ = 4 * R ^ 2 * (∫ t in (0 : ℝ)..b0, Real.exp (-a * t ^ 2)) +
              4 * R ^ 4 * (∫ t in (0 : ℝ)..b0, t ^ 2 * Real.exp (-a * t ^ 2)) := by
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ 4 * R ^ 2 * (Real.sqrt (Real.pi / a) / 2) +
              4 * R ^ 4 * (Real.sqrt (Real.pi / a) / (4 * a)) := by
            gcongr
    have hsimp :
        4 * R ^ 2 * (Real.sqrt (Real.pi / a) / 2) +
          4 * R ^ 4 * (Real.sqrt (Real.pi / a) / (4 * a)) =
        (2 * (10 : ℝ) ^ 21 + (10 : ℝ) ^ 63) * Real.sqrt Real.pi * R := by
      rw [hsqrt_a]
      dsimp [a]
      field_simp [hRpos.ne']
      ring
    rw [hsimp] at hstep
    nlinarith [hRpos, hsqrt_pi]
  have hR2_ge : (10 : ℝ) ^ 200 ≤ R ^ 2 := by
    calc (10 : ℝ) ^ 200 = ((10 : ℝ) ^ 100) ^ 2 := by norm_num
    _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR 2
  have hexp_b0 : (1 / (4 * (10 : ℝ) ^ 82)) * R ^ 2 ≤ Real.exp (a * b0 ^ 2) := by
    have harg : a * b0 ^ 2 = (1 / (4 * (10 : ℝ) ^ 82)) * R ^ 2 := by dsimp [a, b0]; ring
    rw [harg]
    linarith [Real.add_one_le_exp ((1 / (4 * (10 : ℝ) ^ 82)) * R ^ 2)]
  have hFb0_le : ‖F b0‖ ≤ (4 * (10 : ℝ) ^ 82) / R ^ 2 := by
    have h1 : ‖F b0‖ ≤ Real.exp (-(a * b0 ^ 2)) := by
      have h := hFbound b0 ⟨hb0_pos.le, le_rfl⟩
      have heq : -(1 / (10 : ℝ) ^ 42) * R ^ 2 * b0 ^ 2 = -(a * b0 ^ 2) := by dsimp [a]; ring
      rwa [heq] at h
    have h2 : Real.exp (-(a * b0 ^ 2)) ≤ (4 * (10 : ℝ) ^ 82) / R ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have hinv : ((4 * (10 : ℝ) ^ 82) / R ^ 2)⁻¹ = (1 / (4 * (10 : ℝ) ^ 82)) * R ^ 2 := by
        field_simp [hRpos.ne']
      rw [hinv]
      exact hexp_b0
    exact h1.trans h2
  have hFb0_small : ‖F b0‖ ≤ (1 / 1000 : ℝ) := by
    have hdiv : (4 * (10 : ℝ) ^ 82) / R ^ 2 ≤ (1 / 1000 : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hRpos)]
      nlinarith [hR2_ge]
    linarith
  have hWFb0_le : ‖Z - W b0‖ * ‖F b0‖ ≤ 4 * (10 : ℝ) ^ 62 := by
    have hw : ‖Z - W b0‖ ≤ 2 * R ^ 2 * b0 := by
      rw [norm_sub_rev]
      exact hWbound b0 ⟨hb0_pos.le, le_rfl⟩
    have hmul := mul_le_mul hw hFb0_le (norm_nonneg _) (by positivity)
    have heq : (2 * R ^ 2 * b0) * ((4 * (10 : ℝ) ^ 82) / R ^ 2) = 4 * (10 : ℝ) ^ 62 := by
      dsimp [b0]
      field_simp [hRpos.ne']
    exact hmul.trans_eq heq
  have hnum_le : ‖Z - W b0‖ * ‖F b0‖ + ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖ ≤
      (4 / 1000 : ℝ) * ‖Z‖ := by
    have h1 : 4 * (10 : ℝ) ^ 62 ≤ (10 : ℝ) ^ 63 * R := by nlinarith [hR]
    have h2 : (4 : ℝ) * (10 : ℝ) ^ 63 * R ≤ (4 / 1000 : ℝ) * ‖Z‖ := by
      have h3 : (4 : ℝ) * (10 : ℝ) ^ 63 = (4 / 1000 : ℝ) * (10 : ℝ) ^ 66 := by norm_num
      nlinarith [hZ, h3]
    calc ‖Z - W b0‖ * ‖F b0‖ + ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖
      ≤ (10 : ℝ) ^ 63 * R + 3 * (10 : ℝ) ^ 63 * R := add_le_add (hWFb0_le.trans h1) hint_le
      _ = 4 * (10 : ℝ) ^ 63 * R := by ring
      _ ≤ (4 / 1000 : ℝ) * ‖Z‖ := h2
  have hquot_le : (‖Z - W b0‖ * ‖F b0‖ +
      ∫ t in (0 : ℝ)..b0, (‖W' t‖ + ‖Z - W t‖ ^ 2) * ‖F t‖) / ‖Z‖ ≤ (4 / 1000 : ℝ) := by
    rw [div_le_iff₀ hZpos]
    exact hnum_le
  linarith [hibp, hFb0_small, hquot_le]

/-- Section 4 (`lem:compact-smallA`), intermediate-`|z|` branch (`10 ≤ |z| ≤ 10^{66}`):
    two-step integration by parts on `[0, U]` (`U ≥ 10^{24}`) for the Gaussian model
    `e^{-zu - γ u²/2}` (`Re γ ≥ 0.96`, `|γ| ≤ 1`) gives
    `‖z ∫₀^U e^{-zu - γ u²/2} du - 1‖ < 4 / ‖z‖`. -/
theorem compact_smallA_mid_z_model {z γ : ℂ} {U : ℝ}
    (hz_re : 0 ≤ z.re) (hz_lo : (10 : ℝ) ≤ ‖z‖) (hz_hi : ‖z‖ ≤ (10 : ℝ) ^ 66)
    (hγ_re : (96 / 100 : ℝ) ≤ γ.re) (hγ_norm : ‖γ‖ ≤ 1)
    (hU : (10 : ℝ) ^ 24 ≤ U) :
    ‖z * (∫ u in (0 : ℝ)..U, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)) - 1‖ <
      4 / ‖z‖ := by
  have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lo
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  let F : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)
  let W : ℝ → ℂ := fun u => z + γ * (u : ℂ)
  let W' : ℝ → ℂ := fun _ => γ
  have hF0 : F 0 = 1 := by simp [F]
  have hW0 : W 0 = z := by simp [W]
  have hFderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U, HasDerivAt F (-W u * F u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) u := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-z)
      refine h.congr_deriv ?_
      simp
    have h2 : HasDerivAt (fun s : ℝ => γ * (s : ℂ) ^ 2 / 2) (γ * (u : ℂ)) u := by
      have h := (((Complex.ofRealCLM.hasDerivAt (x := u)).pow 2).const_mul γ).div_const 2
      refine h.congr_deriv ?_
      simp
      ring
    have hexp := (h1.sub h2).cexp
    refine hexp.congr_deriv ?_
    dsimp [F, W]
    ring
  have hWderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U, HasDerivAt W (W' u) u := by
    intro u _
    have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul γ).const_add z
    refine h.congr_deriv ?_
    simp [W']
  have hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) U) := by
    refine Continuous.continuousOn ?_
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).sub
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))
  have hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) U) :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hW'cont : ContinuousOn W' (Set.uIcc (0 : ℝ) U) := continuous_const.continuousOn
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 U := hFcont.intervalIntegrable
  have hWF_int : IntervalIntegrable (fun u => W u * F u) MeasureTheory.volume 0 U :=
    (hWcont.mul hFcont).intervalIntegrable
  have hR_int : IntervalIntegrable (fun u => (-W' u + (z - W u) ^ 2) * F u)
      MeasureTheory.volume 0 U :=
    (((hW'cont.neg).add ((continuousOn_const.sub hWcont).pow 2)).mul hFcont).intervalIntegrable
  have hRn_int : IntervalIntegrable (fun u => (‖W' u‖ + ‖z - W u‖ ^ 2) * ‖F u‖)
      MeasureTheory.volume 0 U :=
    ((hW'cont.norm.add ((continuousOn_const.sub hWcont).norm.pow 2)).mul
      hFcont.norm).intervalIntegrable
  have hibp := ibp_two_step_norm_bound hUpos.le hzne hF0 hW0 hFderiv hWderiv
    hF_int hWF_int hR_int hRn_int
  let a : ℝ := 48 / 100
  have ha : 0 < a := by norm_num [a]
  have hFbound : ∀ u : ℝ, 0 ≤ u → ‖F u‖ ≤ Real.exp (-a * u ^ 2) := by
    intro u hu
    dsimp [F]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2).re = -z.re * u - γ.re * u ^ 2 / 2 := by
      simp [Complex.sub_re, Complex.mul_re, sq]
    rw [hre]
    dsimp [a]
    nlinarith [sq_nonneg u]
  have hdom0 : Continuous (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
  have hdom2 : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) :=
    (continuous_id.pow 2).mul hdom0
  have hint_Ioi0 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-a * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hint_Ioi2 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-a * u ^ 2)) (Set.Ioi 0) := by
    have hdom_exp : MeasureTheory.IntegrableOn
        (fun u : ℝ => (2 / a) * Real.exp (-(a / 2) * u ^ 2)) (Set.Ioi 0) :=
      ((integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)).integrableOn
    refine hdom_exp.mono' hdom2.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)]
    have hle : (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-a * u ^ 2)).le
    rw [← Real.exp_add] at hmul
    have hexp_eq : (a / 2) * u ^ 2 + -a * u ^ 2 = -(a / 2) * u ^ 2 := by ring
    rw [hexp_eq] at hmul
    have hdiv : u ^ 2 * Real.exp (-a * u ^ 2) ≤ Real.exp (-(a / 2) * u ^ 2) / (a / 2) := by
      rw [le_div_iff₀ (by linarith : 0 < a / 2)]
      linarith
    have heq2 : Real.exp (-(a / 2) * u ^ 2) / (a / 2) = (2 / a) * Real.exp (-(a / 2) * u ^ 2) := by
      field_simp [ha.ne']
    linarith
  have hI0 : ∫ u in (0 : ℝ)..U, Real.exp (-a * u ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
    rw [← integral_Ioi_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hUpos.le]
    refine MeasureTheory.setIntegral_mono_set hint_Ioi0 ?_
      (Filter.Eventually.of_forall (fun u hu => hu.1))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
    exact (Real.exp_pos _).le
  have hI2 : ∫ u in (0 : ℝ)..U, u ^ 2 * Real.exp (-a * u ^ 2) ≤
      Real.sqrt (Real.pi / a) / (4 * a) := by
    rw [← integral_Ioi_sq_exp_neg_mul_sq ha, intervalIntegral.integral_of_le hUpos.le]
    refine MeasureTheory.setIntegral_mono_set hint_Ioi2 ?_
      (Filter.Eventually.of_forall (fun u hu => hu.1))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
    exact mul_nonneg (sq_nonneg u) (Real.exp_pos _).le
  have hsqrt_le : Real.sqrt (Real.pi / a) < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [h9]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hpi := Real.pi_lt_four
    dsimp [a]
    linarith
  have hint_le : ∫ u in (0 : ℝ)..U, (‖W' u‖ + ‖z - W u‖ ^ 2) * ‖F u‖ ≤ (32 / 10 : ℝ) := by
    have hstep : ∫ u in (0 : ℝ)..U, (‖W' u‖ + ‖z - W u‖ ^ 2) * ‖F u‖ ≤
        Real.sqrt (Real.pi / a) / 2 + Real.sqrt (Real.pi / a) / (4 * a) := by
      calc
        ∫ u in (0 : ℝ)..U, (‖W' u‖ + ‖z - W u‖ ^ 2) * ‖F u‖
          ≤ ∫ u in (0 : ℝ)..U, (Real.exp (-a * u ^ 2) + u ^ 2 * Real.exp (-a * u ^ 2)) := by
            refine intervalIntegral.integral_mono_on hUpos.le hRn_int
              ((hdom0.add hdom2).intervalIntegrable _ _) fun u hu => ?_
            have hw : ‖z - W u‖ ≤ u := by
              have hsub : z - W u = -(γ * (u : ℂ)) := by dsimp [W]; ring
              rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
              nlinarith [hu.1, hγ_norm]
            have hw2 : ‖z - W u‖ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
            have hf := hFbound u hu.1
            have hsum_le : ‖W' u‖ + ‖z - W u‖ ^ 2 ≤ 1 + u ^ 2 := by
              dsimp [W']
              linarith
            have hmul := mul_le_mul hsum_le hf (norm_nonneg _) (by positivity)
            linarith
        _ = (∫ u in (0 : ℝ)..U, Real.exp (-a * u ^ 2)) +
              (∫ u in (0 : ℝ)..U, u ^ 2 * Real.exp (-a * u ^ 2)) :=
            intervalIntegral.integral_add (hdom0.intervalIntegrable _ _) (hdom2.intervalIntegrable _ _)
        _ ≤ Real.sqrt (Real.pi / a) / 2 + Real.sqrt (Real.pi / a) / (4 * a) := by
            linarith [hI0, hI2]
    dsimp [a] at hstep hsqrt_le
    have hcoef : Real.sqrt (Real.pi / (48 / 100)) / 2 +
        Real.sqrt (Real.pi / (48 / 100)) / (4 * (48 / 100)) =
        (49 / 48 : ℝ) * Real.sqrt (Real.pi / (48 / 100)) := by ring
    rw [hcoef] at hstep
    linarith
  have hU4_ge : (10 : ℝ) ^ 96 ≤ U ^ 4 := by
    calc (10 : ℝ) ^ 96 = ((10 : ℝ) ^ 24) ^ 4 := by norm_num
    _ ≤ U ^ 4 := pow_le_pow_left₀ (by positivity) hU 4
  have hexp_U : (1 / 10 : ℝ) * U ^ 4 ≤ Real.exp (a * U ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a * U ^ 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpow : (a * U ^ 2) ^ 2 / 2 = (a ^ 2 / 2) * U ^ 4 := by ring
    dsimp [a] at hsum hpow ⊢
    nlinarith [sq_nonneg U, pow_nonneg hUpos.le 4]
  have hFU_le : ‖F U‖ ≤ 10 / U ^ 4 := by
    have h1 := hFbound U hUpos.le
    have hneg : -a * U ^ 2 = -(a * U ^ 2) := by ring
    rw [hneg, Real.exp_neg] at h1
    have h2 : (Real.exp (a * U ^ 2))⁻¹ ≤ 10 / U ^ 4 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have hinv : (10 / U ^ 4)⁻¹ = (1 / 10 : ℝ) * U ^ 4 := by field_simp [hUpos.ne']
      rw [hinv]
      exact hexp_U
    linarith
  have hFU_div : ‖F U‖ ≤ (1 / 10 : ℝ) / ‖z‖ := by
    rw [le_div_iff₀ hzpos]
    have hmul := mul_le_mul_of_nonneg_right hFU_le hzpos.le
    have hle : (10 / U ^ 4) * ‖z‖ ≤ (1 / 10 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hUpos 4)]
      nlinarith [hU4_ge, hz_hi]
    linarith
  have hWFU_le : ‖z - W U‖ * ‖F U‖ ≤ (1 / 10 : ℝ) := by
    have hw : ‖z - W U‖ ≤ U := by
      have hsub : z - W U = -(γ * (U : ℂ)) := by dsimp [W]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hUpos.le]
      nlinarith [hUpos, hγ_norm]
    have hmul := mul_le_mul hw hFU_le (norm_nonneg _) hUpos.le
    have hle : U * (10 / U ^ 4) ≤ (1 / 10 : ℝ) := by
      have heq : U * (10 / U ^ 4) = 10 / U ^ 3 := by field_simp [hUpos.ne']
      rw [heq, div_le_iff₀ (pow_pos hUpos 3)]
      have hU3 : (10 : ℝ) ^ 72 ≤ U ^ 3 := by
        calc (10 : ℝ) ^ 72 = ((10 : ℝ) ^ 24) ^ 3 := by norm_num
        _ ≤ U ^ 3 := pow_le_pow_left₀ (by positivity) hU 3
      nlinarith
    linarith
  have hquot : (‖z - W U‖ * ‖F U‖ + ∫ u in (0 : ℝ)..U, (‖W' u‖ + ‖z - W u‖ ^ 2) * ‖F u‖) / ‖z‖ ≤
      (33 / 10 : ℝ) / ‖z‖ :=
    div_le_div_of_nonneg_right (by linarith) hzpos.le
  have hfinal : (1 / 10 : ℝ) / ‖z‖ + (33 / 10 : ℝ) / ‖z‖ < 4 / ‖z‖ := by
    have heq : (1 / 10 : ℝ) / ‖z‖ + (33 / 10 : ℝ) / ‖z‖ = (34 / 10 : ℝ) / ‖z‖ := by ring
    rw [heq]
    exact div_lt_div_of_pos_right (by norm_num) hzpos
  linarith [hibp, hFU_div, hquot, hfinal]

/-- Section 4 (`lem:compact-largeA`), main-interval first-order approximation on
    `[0, τ]` (`τ = 10^{-23}`): `‖Z ∫₀^τ F(t) dt - 1‖ < 10^{-9}`. -/
theorem compact_largeA_main {F W : ℝ → ℂ} {Z : ℂ} {m A S : ℝ}
    (hm : (10 : ℝ) ^ 200 ≤ m) (hA : (1 / (10 : ℝ) ^ 30) ≤ A)
    (hS0 : 0 ≤ S) (hS : S ≤ (10 : ℝ) ^ 40)
    (hF0 : F 0 = 1)
    (hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (10 : ℝ) ^ 23), HasDerivAt F (-W t * F t) t)
    (hFcont : ContinuousOn F (Set.uIcc (0 : ℝ) (1 / (10 : ℝ) ^ 23)))
    (hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) (1 / (10 : ℝ) ^ 23)))
    (hWbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (10 : ℝ) ^ 23), ‖W t - Z‖ ≤ 2 * m * S * t)
    (hFbound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (10 : ℝ) ^ 23),
      ‖F t‖ ≤ Real.exp (-(m * A * t / 2))) :
    ‖Z * (∫ t in (0 : ℝ)..(1 / (10 : ℝ) ^ 23), F t) - 1‖ < (1 / (10 : ℝ) ^ 9) := by
  set τ : ℝ := 1 / (10 : ℝ) ^ 23
  have hτ_pos : 0 < τ := by positivity
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
  let c : ℝ := m * A / 2
  have hc : 0 < c := by positivity
  have hibp := ibp_one_step Z hderiv hFcont hWcont
  rw [hF0] at hibp
  have heq : Z * (∫ t in (0 : ℝ)..τ, F t) - 1 =
      -F τ + ∫ t in (0 : ℝ)..τ, (Z - W t) * F t := by
    rw [hibp]; ring
  rw [heq]
  have hf_int : IntervalIntegrable (fun t => (Z - W t) * F t) MeasureTheory.volume 0 τ :=
    ((continuousOn_const.sub hWcont).mul hFcont).intervalIntegrable
  have hdom_cont : Continuous (fun t : ℝ => (2 * m * S) * (t * Real.exp (-c * t))) :=
    continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hftc_le : ∫ t in (0 : ℝ)..τ, t * Real.exp (-c * t) ≤ 1 / c ^ 2 := by
    let G : ℝ → ℝ := fun t => -(c * t + 1) * Real.exp (-c * t) / c ^ 2
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt G (t * Real.exp (-c * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => -(c * s + 1)) (-c) t := by
        have h1 := (((hasDerivAt_id t).const_mul c).add_const 1).neg
        refine h1.congr_deriv ?_
        ring
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * t)) t := by
        have h1 := ((hasDerivAt_id t).const_mul (-c)).exp
        refine h1.congr_deriv ?_
        simp only [id_eq]
        ring
      have hprod := (hlin.mul hexp).div_const (c ^ 2)
      refine hprod.congr_deriv ?_
      field_simp [hc.ne']
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [hftc]
    dsimp [G]
    have hnonneg : 0 ≤ (c * τ + 1) * Real.exp (-c * τ) / c ^ 2 := by positivity
    have h0 : -(c * 0 + 1) * Real.exp (-c * 0) / c ^ 2 = -(1 / c ^ 2) := by
      simp [neg_div]
    rw [h0, neg_mul, neg_div]
    linarith
  have hint_le : ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖ ≤ 8 * S / (m * A ^ 2) := by
    have h1 : ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖ ≤
        (2 * m * S) * ∫ t in (0 : ℝ)..τ, t * Real.exp (-c * t) := by
      calc
        ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖
          ≤ ∫ t in (0 : ℝ)..τ, ‖(Z - W t) * F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hτ_pos.le
        _ ≤ ∫ t in (0 : ℝ)..τ, (2 * m * S) * (t * Real.exp (-c * t)) := by
            refine intervalIntegral.integral_mono_on hτ_pos.le hf_int.norm
              (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            rw [norm_mul, norm_sub_rev]
            have hw := hWbound t ht
            have hf : ‖F t‖ ≤ Real.exp (-c * t) := by
              have h := hFbound t ht
              have harg : -(m * A * t / 2) = -c * t := by dsimp [c]; ring
              rwa [harg] at h
            have ht0 : 0 ≤ t := ht.1
            have hmul := mul_le_mul hw hf (norm_nonneg _) (by positivity)
            linarith
        _ = (2 * m * S) * ∫ t in (0 : ℝ)..τ, t * Real.exp (-c * t) :=
            intervalIntegral.integral_const_mul _ _
    have hmul := mul_le_mul_of_nonneg_left hftc_le (by positivity : 0 ≤ 2 * m * S)
    have hsimp : (2 * m * S) * (1 / c ^ 2) = 8 * S / (m * A ^ 2) := by
      dsimp [c]
      field_simp [hm_pos.ne', hA_pos.ne']
      ring
    exact (h1.trans hmul).trans_eq hsimp
  have hA2_ge : (1 / (10 : ℝ) ^ 60) ≤ A ^ 2 := by
    calc (1 / (10 : ℝ) ^ 60) = (1 / (10 : ℝ) ^ 30) ^ 2 := by norm_num
    _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
  have hterm1 : 8 * S / (m * A ^ 2) ≤ (1 / (4 * (10 : ℝ) ^ 9)) := by
    rw [div_le_iff₀ (by positivity : 0 < m * A ^ 2)]
    have hmA2 : (10 : ℝ) ^ 140 ≤ m * A ^ 2 := by
      calc (10 : ℝ) ^ 140 = (10 : ℝ) ^ 200 * (1 / (10 : ℝ) ^ 60) := by norm_num
      _ ≤ m * A ^ 2 := mul_le_mul hm hA2_ge (by positivity) hm_pos.le
    nlinarith [hS, hmA2]
  have hterm2 : ‖-F τ‖ ≤ (1 / (4 * (10 : ℝ) ^ 9)) := by
    rw [norm_neg]
    have h1 := hFbound τ ⟨hτ_pos.le, le_rfl⟩
    have harg : -(m * A * τ / 2) = -(c * τ) := by dsimp [c]; ring
    rw [harg, Real.exp_neg] at h1
    have hct_ge : (10 : ℝ) ^ 146 ≤ c * τ := by
      have hmA : (10 : ℝ) ^ 170 ≤ m * A := by
        calc (10 : ℝ) ^ 170 = (10 : ℝ) ^ 200 * (1 / (10 : ℝ) ^ 30) := by norm_num
        _ ≤ m * A := mul_le_mul hm hA (by positivity) hm_pos.le
      dsimp [c, τ]
      linarith
    have hexp_ge : 4 * (10 : ℝ) ^ 9 ≤ Real.exp (c * τ) := by
      linarith [Real.add_one_le_exp (c * τ)]
    have hinv : (Real.exp (c * τ))⁻¹ ≤ 1 / (4 * (10 : ℝ) ^ 9) := by
      simpa [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < 4 * (10 : ℝ) ^ 9) hexp_ge
    linarith
  have htri := norm_add_le (-F τ) (∫ t in (0 : ℝ)..τ, (Z - W t) * F t)
  have hsum_lt : (1 / (4 * (10 : ℝ) ^ 9)) + (1 / (4 * (10 : ℝ) ^ 9)) < (1 / (10 : ℝ) ^ 9) := by
    norm_num
  calc ‖-F τ + ∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖
    ≤ ‖-F τ‖ + ‖∫ t in (0 : ℝ)..τ, (Z - W t) * F t‖ := htri
    _ ≤ (1 / (4 * (10 : ℝ) ^ 9)) + (1 / (4 * (10 : ℝ) ^ 9)) :=
        add_le_add hterm2 (hint_le.trans hterm1)
    _ < (1 / (10 : ℝ) ^ 9) := hsum_lt

/-- Section 4 (`lem:compact-local`): final contradiction combining the finite centered
    integral approximation `eq:compact-centered` with the upper bound `n |p| |I| ≤ e^{-B}`. -/
theorem compact_local_contradiction {p I : ℂ} {n : ℕ} {B ν : ℝ}
    (hn : 10 ^ 6 ≤ n) (hBpos : 0 < B)
    (_hν0 : 0 ≤ ν) (hν_le : ν ≤ 1 / 10000) (hν_B : ν ≤ 2 * B)
    (hcentered : ‖(n : ℂ) * p * I - (1 - (1 - p) ^ n)‖ ≤ 1000 * ν / ((n : ℝ) - 1))
    (hupper : (n : ℝ) * ‖p‖ * ‖I‖ ≤ Real.exp (-B))
    (hp : ‖1 - p‖ ≤ 52 / 100)
    (hp_small : B < 1 / 1000 → ‖1 - p‖ ^ 2 ≤ 100 * B) : False := by
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1_le : (1 : ℝ) ≤ Real.exp (-B) + ‖1 - p‖ ^ n + 1000 * ν / ((n : ℝ) - 1) := by
    have hsplit : (1 : ℂ) = ((n : ℂ) * p * I) + (1 - p) ^ n -
        ((n : ℂ) * p * I - (1 - (1 - p) ^ n)) := by ring
    have hnorm1 : (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
    have htri1 := norm_sub_le (((n : ℂ) * p * I) + (1 - p) ^ n)
      ((n : ℂ) * p * I - (1 - (1 - p) ^ n))
    have htri2 := norm_add_le ((n : ℂ) * p * I) ((1 - p) ^ n)
    have hmul_norm : ‖(n : ℂ) * p * I‖ = (n : ℝ) * ‖p‖ * ‖I‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hpow_norm : ‖(1 - p) ^ n‖ = ‖1 - p‖ ^ n := norm_pow (1 - p) n
    rw [hsplit] at hnorm1
    rw [hmul_norm, hpow_norm] at htri2
    linarith
  by_cases hB : (1 / 1000 : ℝ) ≤ B
  · have hexp_le : Real.exp (-B) ≤ 1000 / 1001 := by
      rw [Real.exp_neg]
      have hge : (1001 / 1000 : ℝ) ≤ Real.exp B := by
        linarith [Real.add_one_le_exp B]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1001 / 1000) hge
      norm_num at hinv
      exact hinv
    have hp_pow : ‖1 - p‖ ^ n ≤ 1 / 10000 := by
      have h1 : ‖1 - p‖ ^ n ≤ (52 / 100 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hp n
      have h2 : (52 / 100 : ℝ) ^ n ≤ (52 / 100 : ℝ) ^ (20 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (52 / 100 : ℝ) ^ (20 : ℕ) ≤ 1 / 10000 := by norm_num
      linarith
    have hrem : 1000 * ν / ((n : ℝ) - 1) ≤ 1 / 10000 := by
      rw [div_le_iff₀ hm_pos]
      nlinarith
    linarith
  · push Not at hB
    have hexp_gap : B / 2 ≤ 1 - Real.exp (-B) := by
      rw [Real.exp_neg]
      have h1 : 1 + B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
      have h2 : (Real.exp B)⁻¹ ≤ (1 + B)⁻¹ := inv_anti₀ (by linarith) h1
      have h3 : B / 2 ≤ 1 - (1 + B)⁻¹ := by
        have hpos : 0 < 1 + B := by linarith
        rw [le_sub_iff_add_le, inv_eq_one_div, ← le_sub_iff_add_le']
        rw [div_le_iff₀ hpos]
        nlinarith
      linarith
    have hp2 := hp_small hB
    have hp_pow : ‖1 - p‖ ^ n ≤ B / 10 := by
      have hn2 : n = 2 + (n - 2) := by omega
      rw [hn2, pow_add]
      have h1 : ‖1 - p‖ ^ (n - 2) ≤ (52 / 100 : ℝ) ^ (n - 2) :=
        pow_le_pow_left₀ (norm_nonneg _) hp (n - 2)
      have h2 : (52 / 100 : ℝ) ^ (n - 2) ≤ (52 / 100 : ℝ) ^ (20 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (52 / 100 : ℝ) ^ (20 : ℕ) ≤ 1 / 1000 := by norm_num
      have hmul := mul_le_mul hp2 (by linarith : ‖1 - p‖ ^ (n - 2) ≤ 1 / 1000)
        (pow_nonneg (norm_nonneg _) _) (by positivity)
      linarith
    have hrem : 1000 * ν / ((n : ℝ) - 1) ≤ B / 10 := by
      rw [div_le_iff₀ hm_pos]
      nlinarith
    linarith

/-- Section 4 (`thm:compact`): outside the local box
    `(0.99 ≤ r ≤ 1.01, s ≥ 0.9999, ν ≤ 10^{-4}, ρ ≤ 0.001)`, the strengthened upper
    bound factor is at most `1 - 10^{-6}`. -/
theorem thm_compact_outside_local_upper {n : ℕ} {r s ν ρ : ℝ}
    (hn : 10 ^ 6 ≤ n) (hr : 0 < r) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hν0 : 0 ≤ ν) (hνs : ν ≤ s) (hρ : 0 ≤ ρ)
    (hout : ¬ ((99 / 100 : ℝ) ≤ r ∧ r ≤ (101 / 100 : ℝ) ∧
      (9999 / 10000 : ℝ) ≤ s ∧ ν ≤ (1 / 10000 : ℝ) ∧ ρ ≤ (1 / 1000 : ℝ))) :
    r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) *
      Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 := by
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF1_nn : 0 ≤ r * Real.exp (1 - r) := by positivity
  have hF1_le : r * Real.exp (1 - r) ≤ 1 := by
    have h := Real.add_one_le_exp (r - 1)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : r ≤ Real.exp (r - 1))
      (Real.exp_pos (1 - r)).le
    rw [← Real.exp_add] at hmul
    have h0 : (r - 1) + (1 - r) = 0 := by ring
    rwa [h0, Real.exp_zero] at hmul
  have hF2_nn : 0 ≤ s ^ (n / 2 : ℕ) := pow_nonneg hs0.le _
  have hF2_le : s ^ (n / 2 : ℕ) ≤ 1 := pow_le_one₀ hs0.le hs1
  have hdiv_le : ν / s ≤ 1 := (div_le_one hs0).mpr hνs
  have hF3_nn : 0 ≤ Real.sqrt (1 - ν / s) := Real.sqrt_nonneg _
  have hF3_le : Real.sqrt (1 - ν / s) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 ≤ ν / s := div_nonneg hν0 hs0.le
    linarith
  have hF4_nn : 0 ≤ Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) := (Real.exp_pos _).le
  have hF4_le : Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (n : ℝ) * ρ ^ 2 / 8 := by positivity
    linarith
  have hprod_of_1 : r * Real.exp (1 - r) ≤ 1 - 1 / 1000000 →
      r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) *
        Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 := by
    intro h
    have h12 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) ≤ 1 - 1 / 1000000 := by nlinarith
    have h123 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) ≤
        1 - 1 / 1000000 := by nlinarith
    nlinarith
  have hprod_of_2 : s ^ (n / 2 : ℕ) ≤ 1 - 1 / 1000000 →
      r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) *
        Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 := by
    intro h
    have h12 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) ≤ 1 - 1 / 1000000 := by nlinarith
    have h123 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) ≤
        1 - 1 / 1000000 := by nlinarith
    nlinarith
  have hprod_of_3 : Real.sqrt (1 - ν / s) ≤ 1 - 1 / 1000000 →
      r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) *
        Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 := by
    intro h
    have h12 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) ≤ 1 := by nlinarith
    have h123 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) ≤
        1 - 1 / 1000000 := by nlinarith
    nlinarith
  have hprod_of_4 : Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 →
      r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) *
        Real.exp (-((n : ℝ) * ρ ^ 2 / 8)) ≤ 1 - 1 / 1000000 := by
    intro h
    have h12 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) ≤ 1 := by nlinarith
    have h123 : r * Real.exp (1 - r) * s ^ (n / 2 : ℕ) * Real.sqrt (1 - ν / s) ≤ 1 := by
      nlinarith
    nlinarith
  by_cases hr1 : r < 99 / 100
  · apply hprod_of_1
    have hent := entropy_below hr (by linarith)
    have hlog_le : Real.log r + (1 - r) ≤ -(1 / 20000 : ℝ) := by nlinarith
    have heq : r * Real.exp (1 - r) = Real.exp (Real.log r + (1 - r)) := by
      rw [Real.exp_add, Real.exp_log hr]
    rw [heq]
    have h1 : Real.exp (Real.log r + (1 - r)) ≤ Real.exp (-(1 / 20000 : ℝ)) :=
      Real.exp_le_exp.mpr hlog_le
    have h2 : Real.exp (-(1 / 20000 : ℝ)) ≤ 1 - 1 / 1000000 := by
      rw [Real.exp_neg]
      have hge : (20001 / 20000 : ℝ) ≤ Real.exp (1 / 20000 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 20000 : ℝ)]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 20001 / 20000) hge
      norm_num at hinv ⊢
      linarith
    linarith
  · push Not at hr1
    by_cases hr2 : 101 / 100 < r
    · apply hprod_of_1
      set y : ℝ := r - 1
      have hy : (1 / 100 : ℝ) < y := by dsimp [y]; linarith
      have hexp_ge : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
        have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ y) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have harg : 1 - r = -y := by dsimp [y]; ring
      rw [harg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hr_eq : r = 1 + y := by dsimp [y]; ring
      rw [hr_eq]
      nlinarith
    · push Not at hr2
      by_cases hs_lt : s < 9999 / 10000
      · apply hprod_of_2
        have hpow : s ^ (n / 2 : ℕ) ≤ s ^ (1 : ℕ) :=
          pow_le_pow_of_le_one hs0.le hs1 (by omega)
        simp only [pow_one] at hpow
        linarith
      · push Not at hs_lt
        by_cases hν_gt : 1 / 10000 < ν
        · apply hprod_of_3
          have hdiv_ge : (1 / 10000 : ℝ) ≤ ν / s := by
            rw [le_div_iff₀ hs0]
            nlinarith
          have hsq : 1 - ν / s ≤ (1 - 1 / 1000000 : ℝ) ^ 2 := by
            nlinarith
          calc Real.sqrt (1 - ν / s)
            ≤ Real.sqrt ((1 - 1 / 1000000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 - 1 / 1000000 := Real.sqrt_sq (by norm_num)
        · push Not at hν_gt
          have hρ_gt : (1 / 1000 : ℝ) < ρ := by
            by_contra hle
            push Not at hle
            exact hout ⟨hr1, hr2, hs_lt, hν_gt, hle⟩
          apply hprod_of_4
          have harg_ge : (1 / 8 : ℝ) ≤ (n : ℝ) * ρ ^ 2 / 8 := by
            have hρ2 : (1 / 1000000 : ℝ) ≤ ρ ^ 2 := by nlinarith
            nlinarith
          rw [Real.exp_neg]
          have hge : (9 / 8 : ℝ) ≤ Real.exp ((n : ℝ) * ρ ^ 2 / 8) := by
            linarith [Real.add_one_le_exp ((n : ℝ) * ρ ^ 2 / 8)]
          have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 8) hge
          norm_num at hinv ⊢
          linarith

#print axioms compact_smallA_large_z
#print axioms compact_smallA_mid_z_model
#print axioms compact_largeA_main
#print axioms compact_local_contradiction
#print axioms thm_compact_outside_local_upper

/-! ## Section 5 (`thm:large`): Parameter reduction, chord lower bound, and unified closure -/

private lemma ten_pow_le_ten_pow {a b : ℕ} (h : a ≤ b) : (10 : ℝ) ^ a ≤ (10 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) h

/-- Section 4/5 uniform chord lower bound (`lem:chord-all`):
    for any `v : Fin m → ℂ` with `‖v k‖ ≤ r` and `m⁻¹ ∑ ‖1 - v k‖ ≤ 1`,
    writing `p = m⁻¹ ∑ v k`, `A = p.re`, `S = m⁻¹ ∑ ‖v k‖²`, `Γ = ∑ (v k)²`,
    one has `0 ≤ A`, `m⁻¹ ∑ (v k).im² ≤ 2 (1 + r) A`, and
    `(Γ / m).re ≥ S - 4 (1 + r) A`. -/
theorem lem_chord_gamma_lower {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r)
    (v : Fin m → ℂ) (hv : ∀ k, ‖v k‖ ≤ r)
    (hLsum : (∑ k : Fin m, ‖(1 : ℂ) - v k‖) ≤ (m : ℝ)) :
    let A : ℝ := ((∑ k : Fin m, v k) / (m : ℂ)).re
    let S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    let Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
    0 ≤ A ∧
      (∑ k : Fin m, (v k).im ^ 2) / (m : ℝ) ≤ 2 * (1 + r) * A ∧
      S - 4 * (1 + r) * A ≤ (Γ / (m : ℂ)).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA_eq : ((∑ k : Fin m, v k) / (m : ℂ)).re = (∑ k : Fin m, (v k).re) / (m : ℝ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
  have hΓ_eq : ((∑ k : Fin m, (v k) ^ 2) / (m : ℂ)).re =
      (∑ k : Fin m, ((v k).re ^ 2 - (v k).im ^ 2)) / (m : ℝ) := by
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sq, Complex.mul_re]
  have hL_ge : ∀ k : Fin m, 1 - (v k).re ≤ ‖(1 : ℂ) - v k‖ := by
    intro k
    have hre : ((1 : ℂ) - v k).re = 1 - (v k).re := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have hA_nonneg : 0 ≤ (∑ k : Fin m, (v k).re) / (m : ℝ) := by
    have hsum : (m : ℝ) - ∑ k : Fin m, (v k).re ≤ ∑ k : Fin m, ‖(1 : ℂ) - v k‖ := by
      calc (m : ℝ) - ∑ k : Fin m, (v k).re
          = ∑ k : Fin m, (1 - (v k).re) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ ≤ ∑ k : Fin m, ‖(1 : ℂ) - v k‖ := Finset.sum_le_sum fun k _ => hL_ge k
    exact div_nonneg (by linarith) hm_pos.le
  have him_pt : ∀ k : Fin m,
      (v k).im ^ 2 ≤ 2 * (1 + r) * (‖(1 : ℂ) - v k‖ - 1 + (v k).re) := by
    intro k
    have hnorm_sq : ‖(1 : ℂ) - v k‖ ^ 2 = (1 - (v k).re) ^ 2 + (v k).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      ring
    have hfac : (v k).im ^ 2 =
        (‖(1 : ℂ) - v k‖ - 1 + (v k).re) * (‖(1 : ℂ) - v k‖ + 1 - (v k).re) := by
      linarith
    have h1 : 0 ≤ ‖(1 : ℂ) - v k‖ - 1 + (v k).re := by linarith [hL_ge k]
    have hL_le : ‖(1 : ℂ) - v k‖ ≤ 1 + r := by
      calc ‖(1 : ℂ) - v k‖ ≤ ‖(1 : ℂ)‖ + ‖v k‖ := norm_sub_le _ _
        _ = 1 + ‖v k‖ := by rw [norm_one]
        _ ≤ 1 + r := by linarith [hv k]
    have hre_ge : -(r : ℝ) ≤ (v k).re := by
      have h := Complex.abs_re_le_norm (v k)
      have habs := abs_le.mp h
      linarith [hv k, habs.1]
    have h2 : ‖(1 : ℂ) - v k‖ + 1 - (v k).re ≤ 2 * (1 + r) := by linarith
    rw [hfac]
    nlinarith
  have him_sum : (∑ k : Fin m, (v k).im ^ 2) / (m : ℝ) ≤
      2 * (1 + r) * ((∑ k : Fin m, (v k).re) / (m : ℝ)) := by
    have h1 : ∑ k : Fin m, (v k).im ^ 2 ≤
        2 * (1 + r) * ((∑ k : Fin m, ‖(1 : ℂ) - v k‖) - (m : ℝ) + ∑ k : Fin m, (v k).re) := by
      calc ∑ k : Fin m, (v k).im ^ 2
          ≤ ∑ k : Fin m, 2 * (1 + r) * (‖(1 : ℂ) - v k‖ - 1 + (v k).re) :=
            Finset.sum_le_sum fun k _ => him_pt k
        _ = 2 * (1 + r) * ∑ k : Fin m, (‖(1 : ℂ) - v k‖ - 1 + (v k).re) := by
            rw [Finset.mul_sum]
        _ = 2 * (1 + r) * ((∑ k : Fin m, ‖(1 : ℂ) - v k‖) - (m : ℝ) + ∑ k : Fin m, (v k).re) := by
            congr 1
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : ∑ k : Fin m, (v k).im ^ 2 ≤ 2 * (1 + r) * ∑ k : Fin m, (v k).re := by
      nlinarith
    rw [div_le_iff₀ hm_pos]
    have hmul : 2 * (1 + r) * ((∑ k : Fin m, (v k).re) / (m : ℝ)) * (m : ℝ) =
        2 * (1 + r) * ∑ k : Fin m, (v k).re := by
      field_simp [hm_pos.ne']
    linarith
  have hS_sub : (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) -
      2 * ((∑ k : Fin m, (v k).im ^ 2) / (m : ℝ)) =
      (∑ k : Fin m, ((v k).re ^ 2 - (v k).im ^ 2)) / (m : ℝ) := by
    have hsum_eq : ∑ k : Fin m, ((v k).re ^ 2 - (v k).im ^ 2) =
        (∑ k : Fin m, ‖v k‖ ^ 2) - 2 * ∑ k : Fin m, (v k).im ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hsum_eq]
    field_simp [hm_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · simpa [hA_eq] using hA_nonneg
  · simpa [hA_eq] using him_sum
  · rw [hA_eq, hΓ_eq]
    linarith

/-- Section 5 good/bad index split (`d_k ≥ √r` vs `d_k < √r`):
    proves all six parameter bounds from `sec:large`:
    `k₀ / m ≤ (r - √r)⁻¹`, `m⁻¹ ∑_good ‖1 - v_k‖ ≤ r⁻¹/²`, `m⁻¹ ∑_bad ‖v_k‖ ≤ (1 - r⁻¹/²)⁻¹`,
    `‖m⁻¹ ∑_good v_k - 1‖ ≤ η`, `k₀ β ≤ 1 + η`, `‖p‖ < 3`, and `∑_good ‖v_k / m‖² ≤ 2 / √r`. -/
theorem large_offset_good_bad_split {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : (10 ^ 20 : ℝ) ≤ r)
    (hβ1 : r / (m : ℝ) ≤ 1)
    (v : Fin m → ℂ) (d e : Fin m → ℝ)
    (hd : ∀ k, 1 < d k)
    (hv_norm : ∀ k, ‖v k‖ = r / d k)
    (he_eq : ∀ k, e k = d k * ‖(1 : ℂ) - v k‖)
    (he_ge : ∀ k, r - d k ≤ e k)
    (he_sum : ∑ k : Fin m, e k ≤ (m : ℝ)) :
    let good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
    let bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
    let k₀ : ℕ := bad.card
    let β : ℝ := r / (m : ℝ)
    let η : ℝ := 2 / Real.sqrt r
    ((k₀ : ℝ) / (m : ℝ) ≤ (r - Real.sqrt r)⁻¹) ∧
      ((∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ) ≤ (Real.sqrt r)⁻¹) ∧
      ((∑ k ∈ bad, ‖v k‖) / (m : ℝ) ≤ (1 - (Real.sqrt r)⁻¹)⁻¹) ∧
      (‖(∑ k ∈ good, v k) / (m : ℂ) - 1‖ ≤ η) ∧
      ((k₀ : ℝ) * β ≤ 1 + η) ∧
      (‖(∑ k : Fin m, v k) / (m : ℂ)‖ < 3) ∧
      (∑ k ∈ good, ‖v k / (m : ℂ)‖ ^ 2 ≤ 2 / Real.sqrt r) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := by linarith
  have hsr_ge : (10 ^ 10 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]
    norm_num
    linarith
  have hsr_pos : 0 < Real.sqrt r := by linarith
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hrmsr_pos : 0 < r - Real.sqrt r := by nlinarith
  have he_nonneg : ∀ k, 0 ≤ e k := fun k => by
    rw [he_eq k]
    exact mul_nonneg (by linarith [hd k]) (norm_nonneg _)
  set good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
  set bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
  set k₀ : ℕ := bad.card
  set β : ℝ := r / (m : ℝ)
  set η : ℝ := 2 / Real.sqrt r
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext k
    simp [good, bad, le_or_gt]
  have hcard_sum : good.card + k₀ = m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  -- 1. `k₀ / m ≤ (r - √r)⁻¹`
  have hk0_m : (k₀ : ℝ) / (m : ℝ) ≤ (r - Real.sqrt r)⁻¹ := by
    have hbad_sum : (k₀ : ℝ) * (r - Real.sqrt r) ≤ ∑ k ∈ bad, e k := by
      calc (k₀ : ℝ) * (r - Real.sqrt r)
          = ∑ _k ∈ bad, (r - Real.sqrt r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ bad, e k := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hdk : d k < Real.sqrt r := (Finset.mem_filter.mp hk).2
            linarith [he_ge k]
    have hbad_le : ∑ k ∈ bad, e k ≤ (m : ℝ) :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg he_nonneg) he_sum
    rw [div_le_iff₀ hm_pos, ← mul_le_mul_iff_right₀ hrmsr_pos]
    have hcancel : (r - Real.sqrt r)⁻¹ * (m : ℝ) * (r - Real.sqrt r) = (m : ℝ) := by
      field_simp [hrmsr_pos.ne']
    linarith
  -- 2. `m⁻¹ ∑_good ‖1 - v_k‖ ≤ (√r)⁻¹`
  have hgood_L : (∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ) ≤ (Real.sqrt r)⁻¹ := by
    have hpt : ∀ k ∈ good, Real.sqrt r * ‖(1 : ℂ) - v k‖ ≤ e k := by
      intro k hk
      have hdk : Real.sqrt r ≤ d k := (Finset.mem_filter.mp hk).2
      rw [he_eq k]
      exact mul_le_mul_of_nonneg_right hdk (norm_nonneg _)
    have hsum_le : Real.sqrt r * ∑ k ∈ good, ‖(1 : ℂ) - v k‖ ≤ (m : ℝ) := by
      calc Real.sqrt r * ∑ k ∈ good, ‖(1 : ℂ) - v k‖
          = ∑ k ∈ good, Real.sqrt r * ‖(1 : ℂ) - v k‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ good, e k := Finset.sum_le_sum hpt
        _ ≤ ∑ k : Fin m, e k := Finset.sum_le_univ_sum_of_nonneg he_nonneg
        _ ≤ (m : ℝ) := he_sum
    rw [div_le_iff₀ hm_pos, ← mul_le_mul_iff_left₀ hsr_pos]
    have hcancel : Real.sqrt r * ((Real.sqrt r)⁻¹ * (m : ℝ)) = (m : ℝ) := by
      field_simp [hsr_pos.ne']
    linarith
  -- Helper: `(r - √r)⁻¹ * r = (1 - (√r)⁻¹)⁻¹ ≤ 1 + η`
  have hinv_eq : (r - Real.sqrt r)⁻¹ * r = (1 - (Real.sqrt r)⁻¹)⁻¹ := by
    have h1 : 1 - (Real.sqrt r)⁻¹ ≠ 0 := by
      have : (Real.sqrt r)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith
      linarith
    have hsr1 : Real.sqrt r - 1 ≠ 0 := by linarith
    field_simp [hrmsr_pos.ne', hsr_pos.ne', h1, hsr1]
    nlinarith [hsr_sq]
  have hinv_le : (1 - (Real.sqrt r)⁻¹)⁻¹ ≤ 1 + η := by
    have h1 : 0 < 1 - (Real.sqrt r)⁻¹ := by
      have : (Real.sqrt r)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith
      linarith
    rw [inv_le_iff_one_le_mul₀ h1]
    dsimp [η]
    have hsr2 : 2 ≤ Real.sqrt r := by linarith
    have hprod : (1 - (Real.sqrt r)⁻¹) * (1 + 2 / Real.sqrt r) =
        1 + (Real.sqrt r - 2) / r := by
      field_simp [hsr_pos.ne', hr_pos.ne']
      nlinarith [hsr_sq]
    rw [mul_comm, hprod]
    have hnn : 0 ≤ (Real.sqrt r - 2) / r := div_nonneg (by linarith) hr_pos.le
    linarith
  -- 3. `m⁻¹ ∑_bad ‖v_k‖ ≤ (1 - (√r)⁻¹)⁻¹`
  have hbad_v : (∑ k ∈ bad, ‖v k‖) / (m : ℝ) ≤ (1 - (Real.sqrt r)⁻¹)⁻¹ := by
    have hsum_le : ∑ k ∈ bad, ‖v k‖ ≤ (k₀ : ℝ) * r := by
      calc ∑ k ∈ bad, ‖v k‖
          ≤ ∑ _k ∈ bad, r := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hv_norm k, div_le_iff₀ (by linarith [hd k])]
            nlinarith [hd k]
        _ = (k₀ : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    have hdiv : (∑ k ∈ bad, ‖v k‖) / (m : ℝ) ≤ ((k₀ : ℝ) / (m : ℝ)) * r := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum_le hm_pos.le
    have hmul : ((k₀ : ℝ) / (m : ℝ)) * r ≤ (r - Real.sqrt r)⁻¹ * r :=
      mul_le_mul_of_nonneg_right hk0_m hr_pos.le
    linarith [hinv_eq]
  -- 4. `‖m⁻¹ ∑_good v_k - 1‖ ≤ η`
  have hgood_mean : ‖(∑ k ∈ good, v k) / (m : ℂ) - 1‖ ≤ η := by
    have hsub : (∑ k ∈ good, v k) / (m : ℂ) - 1 =
        -((∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)) - ((k₀ : ℝ) / (m : ℝ) : ℂ) := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hcard_c : (good.card : ℂ) + (k₀ : ℂ) = (m : ℂ) := by exact_mod_cast hcard_sum
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      push_cast
      field_simp [hm_ne]
      rw [← hcard_c]
      ring
    rw [hsub]
    have htri : ‖-((∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)) - ((k₀ : ℝ) / (m : ℝ) : ℂ)‖ ≤
        ‖(∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)‖ + ‖((k₀ : ℝ) / (m : ℝ) : ℂ)‖ := by
      calc ‖-((∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)) - ((k₀ : ℝ) / (m : ℝ) : ℂ)‖
          ≤ ‖-((∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ))‖ + ‖((k₀ : ℝ) / (m : ℝ) : ℂ)‖ :=
            norm_sub_le _ _
        _ = ‖(∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)‖ + ‖((k₀ : ℝ) / (m : ℝ) : ℂ)‖ := by
            rw [norm_neg]
    have h1 : ‖(∑ k ∈ good, ((1 : ℂ) - v k)) / (m : ℂ)‖ ≤ (Real.sqrt r)⁻¹ := by
      rw [norm_div, Complex.norm_natCast]
      exact le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) hm_pos.le) hgood_L
    have h2 : ‖((k₀ : ℝ) / (m : ℝ) : ℂ)‖ ≤ (Real.sqrt r)⁻¹ := by
      rw [norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg k₀), Real.norm_of_nonneg hm_pos.le]
      have hsr_le : Real.sqrt r ≤ r - Real.sqrt r := by nlinarith
      exact le_trans hk0_m (inv_anti₀ hsr_pos hsr_le)
    have hη_eq : η = (Real.sqrt r)⁻¹ + (Real.sqrt r)⁻¹ := by
      dsimp [η]; ring
    linarith
  -- 5. `k₀ * β ≤ 1 + η`
  have hk0_β : (k₀ : ℝ) * β ≤ 1 + η := by
    have heq : (k₀ : ℝ) * β = ((k₀ : ℝ) / (m : ℝ)) * r := by
      dsimp [β]; ring
    rw [heq]
    calc ((k₀ : ℝ) / (m : ℝ)) * r
        ≤ (r - Real.sqrt r)⁻¹ * r := mul_le_mul_of_nonneg_right hk0_m hr_pos.le
      _ = (1 - (Real.sqrt r)⁻¹)⁻¹ := hinv_eq
      _ ≤ 1 + η := hinv_le
  -- 6. `‖p‖ < 3`
  have hp_lt3 : ‖(∑ k : Fin m, v k) / (m : ℂ)‖ < 3 := by
    have hsplit : (∑ k : Fin m, v k) / (m : ℂ) =
        (∑ k ∈ good, v k) / (m : ℂ) + (∑ k ∈ bad, v k) / (m : ℂ) := by
      rw [← hunion, Finset.sum_union hdisj, add_div]
    rw [hsplit]
    have hgood_norm : ‖(∑ k ∈ good, v k) / (m : ℂ)‖ ≤ 1 + η := by
      have htri := norm_sub_le ((∑ k ∈ good, v k) / (m : ℂ) - 1) (-1)
      have heq : ((∑ k ∈ good, v k) / (m : ℂ) - 1) - (-1) = (∑ k ∈ good, v k) / (m : ℂ) := by ring
      rw [heq, norm_neg, norm_one] at htri
      linarith
    have hbad_norm : ‖(∑ k ∈ bad, v k) / (m : ℂ)‖ ≤ 1 + η := by
      rw [norm_div, Complex.norm_natCast]
      exact le_trans (le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) hm_pos.le) hbad_v) hinv_le
    have hη_small : η ≤ 1 / 10 := by
      dsimp [η]
      rw [div_le_iff₀ hsr_pos]
      linarith
    have htri := norm_add_le ((∑ k ∈ good, v k) / (m : ℂ)) ((∑ k ∈ bad, v k) / (m : ℂ))
    linarith
  -- 7. `∑_good ‖v_k / m‖² ≤ 2 / √r`
  have hgood_sq : ∑ k ∈ good, ‖v k / (m : ℂ)‖ ^ 2 ≤ 2 / Real.sqrt r := by
    have hmax : ∀ k ∈ good, ‖v k / (m : ℂ)‖ ≤ (Real.sqrt r)⁻¹ := by
      intro k hk
      have hdk : Real.sqrt r ≤ d k := (Finset.mem_filter.mp hk).2
      rw [norm_div, Complex.norm_natCast, hv_norm k]
      have h1 : r / d k ≤ Real.sqrt r := by
        rw [div_le_iff₀ (by linarith [hd k])]
        nlinarith [hsr_sq]
      calc r / d k / (m : ℝ)
          ≤ Real.sqrt r / (m : ℝ) := div_le_div_of_nonneg_right h1 hm_pos.le
        _ = (r / (m : ℝ)) / Real.sqrt r := by
            field_simp [hsr_pos.ne', hm_pos.ne']
            nlinarith [hsr_sq]
        _ ≤ 1 / Real.sqrt r := div_le_div_of_nonneg_right hβ1 hsr_pos.le
        _ = (Real.sqrt r)⁻¹ := one_div _
    have hsum1 : ∑ k ∈ good, ‖v k / (m : ℂ)‖ ≤ 2 := by
      have hpt : ∀ k ∈ good, ‖v k‖ ≤ 1 + ‖(1 : ℂ) - v k‖ := fun k _ => by
        have h := norm_sub_le (1 : ℂ) (1 - v k)
        rw [sub_sub_cancel, norm_one] at h
        exact h
      have hsum_v : ∑ k ∈ good, ‖v k‖ ≤ (m : ℝ) + ∑ k ∈ good, ‖(1 : ℂ) - v k‖ := by
        calc ∑ k ∈ good, ‖v k‖
            ≤ ∑ k ∈ good, (1 + ‖(1 : ℂ) - v k‖) := Finset.sum_le_sum hpt
          _ = (good.card : ℝ) + ∑ k ∈ good, ‖(1 : ℂ) - v k‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (m : ℝ) + ∑ k ∈ good, ‖(1 : ℂ) - v k‖ := by
              have hcm : (good.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show good.card ≤ m by omega)
              linarith
      calc ∑ k ∈ good, ‖v k / (m : ℂ)‖
          = (∑ k ∈ good, ‖v k‖) / (m : ℝ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_div, Complex.norm_natCast]
        _ ≤ ((m : ℝ) + ∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ) :=
            div_le_div_of_nonneg_right hsum_v hm_pos.le
        _ = 1 + (∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ) := by
            rw [add_div, div_self hm_pos.ne']
        _ ≤ 1 + (Real.sqrt r)⁻¹ := by linarith
        _ ≤ 2 := by
            have : (Real.sqrt r)⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right; linarith
            linarith
    calc ∑ k ∈ good, ‖v k / (m : ℂ)‖ ^ 2
        ≤ ∑ k ∈ good, (Real.sqrt r)⁻¹ * ‖v k / (m : ℂ)‖ := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmax k hk) (norm_nonneg _)
      _ = (Real.sqrt r)⁻¹ * ∑ k ∈ good, ‖v k / (m : ℂ)‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.sqrt r)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 2 / Real.sqrt r := by ring
  exact ⟨hk0_m, hgood_L, hbad_v, hgood_mean, hk0_β, hp_lt3, hgood_sq⟩

/-- Section 5 product envelope (`eq:large-envelope`):
    for `0 ≤ u ≤ m`, the good subproduct satisfies `‖∏_{good} (1 - (u/m) v_k)‖ ≤ exp(-(1 - η) u)`,
    and the full product `G(u) = ∏_k (1 - (u/m) v_k)` satisfies
    `‖G(u)‖ ≤ exp(-(1 - η) u) * (1 + β u)^{k₀} ≤ exp((-(1 - η)(β u) + (1 + η) log(1 + β u)) / β)`. -/
theorem large_offset_product_envelope {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : (10 ^ 20 : ℝ) ≤ r)
    (v : Fin m → ℂ) (d e : Fin m → ℝ)
    (hd : ∀ k, 1 < d k)
    (hv_norm : ∀ k, ‖v k‖ = r / d k)
    (he_eq : ∀ k, e k = d k * ‖(1 : ℂ) - v k‖)
    (he_ge : ∀ k, r - d k ≤ e k)
    (he_sum : ∑ k : Fin m, e k ≤ (m : ℝ))
    (hβ1 : r / (m : ℝ) ≤ 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hum : u ≤ (m : ℝ)) :
    let good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
    let β : ℝ := r / (m : ℝ)
    let η : ℝ := 2 / Real.sqrt r
    ‖∏ k ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤ Real.exp (-(1 - η) * u) ∧
      ‖∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤
        Real.exp ((-(1 - η) * (β * u) + (1 + η) * Real.log (1 + β * u)) / β) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := by linarith
  have hsr_ge : (10 ^ 10 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]
    norm_num
    linarith
  have hsr_pos : 0 < Real.sqrt r := by linarith
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  set good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
  set bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
  set β : ℝ := r / (m : ℝ)
  set η : ℝ := 2 / Real.sqrt r
  have hβ_pos : 0 < β := div_pos hr_pos hm_pos
  have hsplit := large_offset_good_bad_split hm hr hβ1 v d e hd hv_norm he_eq he_ge he_sum
  have hk0_m : (bad.card : ℝ) / (m : ℝ) ≤ (r - Real.sqrt r)⁻¹ := hsplit.1
  have hgood_L : (∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ) ≤ (Real.sqrt r)⁻¹ := hsplit.2.1
  have hk0_β : (bad.card : ℝ) * β ≤ 1 + η := hsplit.2.2.2.2.1
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext k
    simp [good, bad, le_or_gt]
  have hcard_sum : good.card + bad.card = m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  set t : ℝ := u / (m : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hu0 hm_pos.le
  have ht1 : t ≤ 1 := (div_le_one hm_pos).mpr hum
  -- Good subproduct bound
  have hgood_bound : ‖∏ k ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤
      Real.exp (-(1 - η) * u) := by
    have hfac : ∀ k ∈ good,
        ‖(1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k‖ ≤ Real.exp (-t * (1 - ‖(1 : ℂ) - v k‖)) := by
      intro k _
      have heq : (1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k =
          ((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 : ℂ) - v k) := by
        dsimp [t]; push_cast; ring
      rw [heq]
      calc ‖((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 : ℂ) - v k)‖
          ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖(t : ℂ) * ((1 : ℂ) - v k)‖ := norm_add_le _ _
        _ = (1 - t) + t * ‖(1 : ℂ) - v k‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        _ = (-t * (1 - ‖(1 : ℂ) - v k‖)) + 1 := by ring
        _ ≤ Real.exp (-t * (1 - ‖(1 : ℂ) - v k‖)) := Real.add_one_le_exp _
    rw [norm_prod]
    calc ∏ k ∈ good, ‖(1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k‖
        ≤ ∏ k ∈ good, Real.exp (-t * (1 - ‖(1 : ℂ) - v k‖)) := by
          gcongr with k hk
          exact hfac k hk
      _ = Real.exp (∑ k ∈ good, -t * (1 - ‖(1 : ℂ) - v k‖)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (-(1 - η) * u) := by
          apply Real.exp_le_exp.mpr
          have hsum_eq : ∑ k ∈ good, -t * (1 - ‖(1 : ℂ) - v k‖) =
              -u * (1 - (bad.card : ℝ) / (m : ℝ) -
                (∑ k ∈ good, ‖(1 : ℂ) - v k‖) / (m : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcm : (good.card : ℝ) = (m : ℝ) - (bad.card : ℝ) := by
              have : (good.card : ℝ) + (bad.card : ℝ) = (m : ℝ) := by exact_mod_cast hcard_sum
              linarith
            rw [hcm]
            dsimp [t]
            field_simp [hm_pos.ne']
          rw [hsum_eq]
          have hsr_le : Real.sqrt r ≤ r - Real.sqrt r := by nlinarith
          have hk0_le : (bad.card : ℝ) / (m : ℝ) ≤ (Real.sqrt r)⁻¹ :=
            le_trans hk0_m (inv_anti₀ hsr_pos hsr_le)
          have hη_eq : η = (Real.sqrt r)⁻¹ + (Real.sqrt r)⁻¹ := by dsimp [η]; ring
          nlinarith
  -- Bad subproduct bound
  have hbad_bound : ‖∏ k ∈ bad, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤
      (1 + β * u) ^ bad.card := by
    rw [norm_prod]
    calc ∏ k ∈ bad, ‖(1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k‖
        ≤ ∏ _k ∈ bad, (1 + β * u) := by
          gcongr with k _
          have h1 : ‖(1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k‖ ≤
              1 + ‖((u : ℂ) / (m : ℂ)) * v k‖ := by
            simpa [norm_one] using norm_sub_le (1 : ℂ) (((u : ℂ) / (m : ℂ)) * v k)
          have h2 : ‖((u : ℂ) / (m : ℂ)) * v k‖ ≤ β * u := by
            rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast,
              Real.norm_of_nonneg hu0, hv_norm k]
            have hrv : r / d k ≤ r := by
              rw [div_le_iff₀ (by linarith [hd k])]; nlinarith [hd k]
            dsimp [β]
            have hmul := mul_le_mul_of_nonneg_left hrv (div_nonneg hu0 hm_pos.le)
            calc u / (m : ℝ) * (r / d k) ≤ u / (m : ℝ) * r := hmul
              _ = r / (m : ℝ) * u := by ring
          linarith
      _ = (1 + β * u) ^ bad.card := Finset.prod_const _
  -- Combine good and bad products
  refine ⟨hgood_bound, ?_⟩
  have hprod_split : ∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k) =
      (∏ k ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)) *
        (∏ k ∈ bad, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)) := by
    rw [← hunion, Finset.prod_union hdisj]
  rw [hprod_split, norm_mul]
  have h1βu_pos : 0 < 1 + β * u := by positivity
  have hpow_exp : (1 + β * u) ^ bad.card = Real.exp ((bad.card : ℝ) * Real.log (1 + β * u)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1βu_pos]
  calc ‖∏ k ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ *
        ‖∏ k ∈ bad, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖
      ≤ Real.exp (-(1 - η) * u) * (1 + β * u) ^ bad.card :=
        mul_le_mul hgood_bound hbad_bound (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(1 - η) * u + (bad.card : ℝ) * Real.log (1 + β * u)) := by
        rw [hpow_exp, Real.exp_add]
    _ ≤ Real.exp ((-(1 - η) * (β * u) + (1 + η) * Real.log (1 + β * u)) / β) := by
        apply Real.exp_le_exp.mpr
        have hlog_nn : 0 ≤ Real.log (1 + β * u) := Real.log_nonneg (by nlinarith)
        have hk0_le : (bad.card : ℝ) ≤ (1 + η) / β := (le_div_iff₀ hβ_pos).mpr hk0_β
        have hmul := mul_le_mul_of_nonneg_right hk0_le hlog_nn
        have hrhs : (-(1 - η) * (β * u) + (1 + η) * Real.log (1 + β * u)) / β =
            -(1 - η) * u + ((1 + η) / β) * Real.log (1 + β * u) := by
          field_simp [hβ_pos.ne']
        linarith

/-- Section 5.1 small-`A` (`A < 0.01`) parameter bounds via Cauchy–Schwarz and `lem:chord-all`:
    proves `0 < k₀`, `0.97 r < S`, `0.97 β < Q ≤ 1.001 β`, and `0.95 S < (Γ / m).re`,
    hence `γ = Γ / (m S)` satisfies `0.95 < γ.re` and `‖γ‖ ≤ 1`. -/
theorem large_offset_small_A_params {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : (10 ^ 20 : ℝ) ≤ r)
    (hβ1 : r / (m : ℝ) ≤ 1)
    (v : Fin m → ℂ) (d e : Fin m → ℝ)
    (hd : ∀ k, 1 < d k)
    (hv_norm : ∀ k, ‖v k‖ = r / d k)
    (he_eq : ∀ k, e k = d k * ‖(1 : ℂ) - v k‖)
    (he_ge : ∀ k, r - d k ≤ e k)
    (he_sum : ∑ k : Fin m, e k ≤ (m : ℝ))
    (hS_upper : (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) ≤ r + 2)
    (hA_small : ((∑ k : Fin m, v k) / (m : ℂ)).re < 1 / 100) :
    let bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
    let β : ℝ := r / (m : ℝ)
    let S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    let Q : ℝ := S / (m : ℝ)
    let Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
    let γ : ℂ := Γ / ((m : ℂ) * (S : ℂ))
    0 < bad.card ∧
      (97 / 100 : ℝ) * r < S ∧
      (97 / 100 : ℝ) * β < Q ∧
      Q ≤ (1001 / 1000 : ℝ) * β ∧
      (95 / 100 : ℝ) * S < (Γ / (m : ℂ)).re ∧
      (95 / 100 : ℝ) < γ.re ∧
      ‖γ‖ ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := by linarith
  have hsr_ge : (10 ^ 10 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]
    norm_num
    linarith
  have hsr_pos : 0 < Real.sqrt r := by linarith
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  set good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
  set bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
  set β : ℝ := r / (m : ℝ)
  set η : ℝ := 2 / Real.sqrt r
  set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
  set Q : ℝ := S / (m : ℝ)
  set Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
  set γ : ℂ := Γ / ((m : ℂ) * (S : ℂ))
  have hsplit := large_offset_good_bad_split hm hr hβ1 v d e hd hv_norm he_eq he_ge he_sum
  have hk0_m : (bad.card : ℝ) / (m : ℝ) ≤ (r - Real.sqrt r)⁻¹ := hsplit.1
  have hgood_mean : ‖(∑ k ∈ good, v k) / (m : ℂ) - 1‖ ≤ η := hsplit.2.2.2.1
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; linarith
  have hunion : good ∪ bad = Finset.univ := by
    ext k
    simp [good, bad, le_or_gt]
  have hη_le : η ≤ 2 / 10 ^ 10 := by
    dsimp [η]
    rw [div_le_div_iff₀ hsr_pos (by norm_num)]
    linarith
  -- Bad mean has modulus > 0.989
  have hbad_mean_gt : (989 / 1000 : ℝ) < ‖(∑ k ∈ bad, v k) / (m : ℂ)‖ := by
    have hgood_re : 1 - η ≤ ((∑ k ∈ good, v k) / (m : ℂ)).re := by
      have h1 := Complex.abs_re_le_norm ((∑ k ∈ good, v k) / (m : ℂ) - 1)
      have h2 := (abs_le.mp (le_trans h1 hgood_mean)).1
      simp only [Complex.sub_re, Complex.one_re] at h2
      linarith
    have hsum_re : ((∑ k : Fin m, v k) / (m : ℂ)).re =
        ((∑ k ∈ good, v k) / (m : ℂ)).re + ((∑ k ∈ bad, v k) / (m : ℂ)).re := by
      have h : (∑ k : Fin m, v k) / (m : ℂ) =
          (∑ k ∈ good, v k) / (m : ℂ) + (∑ k ∈ bad, v k) / (m : ℂ) := by
        rw [← hunion, Finset.sum_union hdisj, add_div]
      rw [h, Complex.add_re]
    have hbad_re : ((∑ k ∈ bad, v k) / (m : ℂ)).re < -(989 / 1000 : ℝ) := by
      linarith
    have habs := Complex.abs_re_le_norm ((∑ k ∈ bad, v k) / (m : ℂ))
    have hneg := (abs_le.mp habs).1
    linarith
  -- Hence `0 < bad.card`
  have hk0_pos : 0 < bad.card := by
    by_contra h0
    have hcard0 : bad.card = 0 := Nat.eq_zero_of_not_pos h0
    have hbad_empty : bad = ∅ := Finset.card_eq_zero.mp hcard0
    rw [hbad_empty, Finset.sum_empty, zero_div, norm_zero] at hbad_mean_gt
    norm_num at hbad_mean_gt
  have hk0_pos_r : (0 : ℝ) < (bad.card : ℝ) := Nat.cast_pos.mpr hk0_pos
  -- Cauchy-Schwarz on `bad`
  have hcs : (‖(∑ k ∈ bad, v k) / (m : ℂ)‖) ^ 2 ≤ ((bad.card : ℝ) / (m : ℝ)) * S := by
    have h1 : ‖∑ k ∈ bad, v k‖ ^ 2 ≤ (bad.card : ℝ) * ∑ k ∈ bad, ‖v k‖ ^ 2 := by
      have htri : ‖∑ k ∈ bad, v k‖ ≤ ∑ k ∈ bad, ‖v k‖ := norm_sum_le _ _
      have hsq1 : ‖∑ k ∈ bad, v k‖ ^ 2 ≤ (∑ k ∈ bad, ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (∑ k ∈ bad, ‖v k‖) ^ 2 ≤ (bad.card : ℝ) * ∑ k ∈ bad, ‖v k‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := bad) (f := fun k => ‖v k‖)
      exact le_trans hsq1 hsq2
    have h2 : ∑ k ∈ bad, ‖v k‖ ^ 2 ≤ ∑ k : Fin m, ‖v k‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
    rw [norm_div, Complex.norm_natCast, div_pow]
    dsimp [S]
    rw [div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_left h2 hk0_pos_r.le))
      (sq_nonneg _)
  -- `0.97 r < S`
  have hS_gt : (97 / 100 : ℝ) * r < S := by
    have hrmsr_pos : 0 < r - Real.sqrt r := by nlinarith
    have hS_nn : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hm_pos.le
    have h1 : (989 / 1000 : ℝ) ^ 2 < ((bad.card : ℝ) / (m : ℝ)) * S := by
      have hlt : (989 / 1000 : ℝ) ^ 2 < ‖(∑ k ∈ bad, v k) / (m : ℂ)‖ ^ 2 := by nlinarith
      exact lt_of_lt_of_le hlt hcs
    have h2 : ((bad.card : ℝ) / (m : ℝ)) * S ≤ (r - Real.sqrt r)⁻¹ * S :=
      mul_le_mul_of_nonneg_right hk0_m hS_nn
    have h3 : (989 / 1000 : ℝ) ^ 2 * (r - Real.sqrt r) < S := by
      have hlt : (989 / 1000 : ℝ) ^ 2 < (r - Real.sqrt r)⁻¹ * S := lt_of_lt_of_le h1 h2
      have hmul := mul_lt_mul_of_pos_right hlt hrmsr_pos
      have hcancel : (r - Real.sqrt r)⁻¹ * S * (r - Real.sqrt r) = S := by
        field_simp [hrmsr_pos.ne']
      linarith
    have hsr_le : Real.sqrt r ≤ r / 10 ^ 10 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 10)]
      nlinarith [hsr_sq]
    nlinarith
  have hS_pos : 0 < S := by linarith
  -- `0.97 β < Q ≤ 1.001 β`
  have hQ_gt : (97 / 100 : ℝ) * β < Q := by
    dsimp [Q, β]
    have h := div_lt_div_of_pos_right hS_gt hm_pos
    rwa [mul_div_assoc] at h
  have hQ_le : Q ≤ (1001 / 1000 : ℝ) * β := by
    dsimp [Q, β]
    have h1 : S ≤ (1001 / 1000 : ℝ) * r := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hm_pos.le
    rwa [mul_div_assoc] at h2
  -- Chord lower bound via `lem_chord_gamma_lower`
  have hv_le_r : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    rw [hv_norm k, div_le_iff₀ (by linarith [hd k])]
    nlinarith [hd k]
  have hLsum : ∑ k : Fin m, ‖(1 : ℂ) - v k‖ ≤ (m : ℝ) := by
    calc ∑ k : Fin m, ‖(1 : ℂ) - v k‖
        ≤ ∑ k : Fin m, e k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [he_eq k]
          nlinarith [hd k, norm_nonneg ((1 : ℂ) - v k)]
      _ ≤ (m : ℝ) := he_sum
  have hchord := lem_chord_gamma_lower hm hr_pos.le v hv_le_r hLsum
  have hΓ_ge : S - 4 * (1 + r) * ((∑ k : Fin m, v k) / (m : ℂ)).re ≤ (Γ / (m : ℂ)).re :=
    hchord.2.2
  have hΓ_gt : (95 / 100 : ℝ) * S < (Γ / (m : ℂ)).re := by
    nlinarith
  -- `0.95 < γ.re` and `‖γ‖ ≤ 1`
  have hγ_re : (95 / 100 : ℝ) < γ.re := by
    dsimp [γ]
    rw [← div_div, Complex.div_ofReal_re, lt_div_iff₀ hS_pos]
    exact hΓ_gt
  have hγ_norm : ‖γ‖ ≤ 1 := by
    dsimp [γ, Γ]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hS_pos.le,
      div_le_one (mul_pos hm_pos hS_pos)]
    have hmS : (m : ℝ) * S = ∑ k : Fin m, ‖v k‖ ^ 2 := by
      dsimp [S]; field_simp [hm_pos.ne']
    rw [hmS]
    calc ‖∑ k : Fin m, (v k) ^ 2‖
        ≤ ∑ k : Fin m, ‖(v k) ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖v k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => norm_pow _ 2
  exact ⟨hk0_pos, hS_gt, hQ_gt, hQ_le, hΓ_gt, hγ_re, hγ_norm⟩

/-- Section 5.1 unified small-scale (`β ≤ 10⁻¹²`) contradiction:
    exhausts Branch 1 (`A ≥ 0.01`), Branch 2 (`A < 0.01, ‖p‖ ≥ 10 √Q`),
    and Branch 3 (`A < 0.01, ‖p‖ < 10 √Q`), combining the `[U₁, m]` tail estimate
    from `eq:large-envelope` with the three main-interval bounds against `‖J‖ ≤ exp(1 - r)`. -/
theorem thm_large_small_scale_closure {G P₀ P₀' E : ℝ → ℂ} {p γ : ℂ} {r m Q : ℝ}
    (hr : (10 ^ 20 : ℝ) ≤ r) (hm : (10 ^ 3400 : ℝ) ≤ m)
    (hβ_le : r / m ≤ 1 / 10 ^ 12)
    (hQ_pos : 0 < Q) (hQ_le : Q ≤ (1001 / 1000 : ℝ) * (r / m))
    (hp_re : 0 ≤ p.re) (hp_lt3 : ‖p‖ < 3)
    (hG0 : G 0 = 1) (hP0 : P₀ 0 = p)
    (hGcont : ContinuousOn G (Set.Icc (0 : ℝ) m))
    (hGenv : ∀ u ∈ Set.Icc ((1 / 1000 : ℝ) / (r / m)) m,
      ‖G u‖ ≤ Real.exp ((-(1 - 2 / Real.sqrt r) * ((r / m) * u) +
        (1 + 2 / Real.sqrt r) * Real.log (1 + (r / m) * u)) / (r / m)))
    (hGderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)), HasDerivAt G (-P₀ u * G u) u)
    (hPderiv : ∀ u ∈ Set.uIcc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)), HasDerivAt P₀ (P₀' u) u)
    (hPcont : ContinuousOn P₀ (Set.uIcc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m))))
    (hP'cont : ContinuousOn P₀' (Set.uIcc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m))))
    (hPbound : ∀ u ∈ Set.Icc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)),
      ‖P₀ u - p‖ ≤ (1002 / 1000 : ℝ) * Q * u)
    (hP'bound : ∀ u ∈ Set.Icc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)),
      ‖P₀' u‖ ≤ (1003 / 1000 : ℝ) * Q)
    (hGlin : ∀ u ∈ Set.Icc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)),
      ‖G u‖ ≤ Real.exp (-p.re * u + Q * u ^ 2 / 2))
    -- Small-`A` (`p.re < 0.01`) hypotheses from `large_offset_small_A_params` and log series:
    (hQ_low : p.re < 1 / 100 → (97 / 100 : ℝ) * (r / m) < Q)
    (hγre : p.re < 1 / 100 → (95 / 100 : ℝ) ≤ γ.re)
    (hγnorm : p.re < 1 / 100 → ‖γ‖ ≤ 1)
    (hGquad : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) ((1 / 1000 : ℝ) / (r / m)),
      ‖G u‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * u ^ 2))
    (hGform : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
      G u = Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u))
    (hEbound : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
      ‖E u‖ ≤ (34 / 100000000 : ℝ) * (Real.sqrt Q * u) ^ 3)
    (hJ_upper : ‖∫ u in (0 : ℝ)..m, G u‖ ≤ Real.exp (1 - r)) :
    False := by
  have hr_pos : 0 < r := by linarith
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  clear hm
  set β : ℝ := r / m
  have hβ_pos : 0 < β := div_pos hr_pos hm_pos
  set η : ℝ := 2 / Real.sqrt r
  have hsr_ge : (10 ^ 10 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr_pos.le]
    norm_num
    linarith
  have hsr_pos : 0 < Real.sqrt r := by linarith
  have hη0 : 0 ≤ η := by positivity
  have hη_le : η ≤ 2 / 10 ^ 10 := by
    dsimp [η]
    rw [div_le_div_iff₀ hsr_pos (by norm_num)]
    linarith
  set U₁ : ℝ := (1 / 1000 : ℝ) / β
  have hU₁_ge : (10 ^ 9 : ℝ) ≤ U₁ := by
    dsimp [U₁]
    rw [le_div_iff₀ hβ_pos]
    linarith
  have hU₁_pos : 0 < U₁ := by linarith
  have hβU₁ : β * U₁ = 1 / 1000 := by
    dsimp [U₁]; field_simp [hβ_pos.ne']
  have hUm : U₁ ≤ m := by
    dsimp [U₁, β]
    rw [div_div_eq_mul_div, div_le_iff₀ hr_pos]
    nlinarith
  -- Split `J = ∫₀^{U₁} G + ∫_{U₁}^m G`
  have hG_int1 : IntervalIntegrable G MeasureTheory.volume 0 U₁ :=
    (hGcont.mono (by
      rw [Set.uIcc_of_le hU₁_pos.le]
      intro u hu; exact ⟨hu.1, le_trans hu.2 hUm⟩)).intervalIntegrable
  have hG_int2 : IntervalIntegrable G MeasureTheory.volume U₁ m :=
    (hGcont.mono (by
      rw [Set.uIcc_of_le hUm]
      intro u hu; exact ⟨le_trans hU₁_pos.le hu.1, hu.2⟩)).intervalIntegrable
  have hJ_split : (∫ u in (0 : ℝ)..m, G u) =
      (∫ u in (0 : ℝ)..U₁, G u) + (∫ u in U₁..m, G u) :=
    (intervalIntegral.integral_add_adjacent_intervals hG_int1 hG_int2).symm
  -- Tail bound on `[U₁, m]`: `‖∫_{U₁}^m G‖ ≤ 10⁻¹⁰`
  have htail : ‖∫ u in U₁..m, G u‖ ≤ 1 / 10 ^ 10 := by
    have hGcont2 : ContinuousOn G (Set.Icc U₁ m) :=
      hGcont.mono fun u hu => ⟨le_trans hU₁_pos.le hu.1, hu.2⟩
    have hraw := large_offset_tail_integral_bound hβ_pos hη0 hη_le hUm (by linarith) hGcont2 hGenv
    have harg : (490000 : ℝ) ≤ (49 / 100000 : ℝ) * U₁ := by linarith
    have hexp_ge : (10 ^ 16 : ℝ) ≤ Real.exp ((49 / 100000 : ℝ) * U₁) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 490000) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hmono : Real.exp 490000 ≤ Real.exp ((49 / 100000 : ℝ) * U₁) :=
        Real.exp_le_exp.mpr harg
      linarith
    have hinv : Real.exp (-((49 / 100000 : ℝ) * U₁)) ≤ 1 / 10 ^ 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp_ge
    have hneg_eq : -(49 / 100000 : ℝ) * U₁ = -((49 / 100000 : ℝ) * U₁) := by ring
    rw [hneg_eq] at hraw
    calc ‖∫ u in U₁..m, G u‖
        ≤ (100000 / 49 : ℝ) * Real.exp (-((49 / 100000 : ℝ) * U₁)) := hraw
      _ ≤ (100000 / 49 : ℝ) * (1 / 10 ^ 16) := by gcongr
      _ ≤ 1 / 10 ^ 10 := by norm_num
  -- Counterexample bound: `‖J‖ ≤ 10⁻¹⁰`
  have hJ_small : ‖∫ u in (0 : ℝ)..m, G u‖ ≤ 1 / 10 ^ 10 := by
    have hexp_ge : (10 ^ 10 : ℝ) ≤ Real.exp (r - 1) := by
      have h := Real.add_one_le_exp (r - 1)
      linarith
    have h1 : Real.exp (1 - r) ≤ 1 / 10 ^ 10 := by
      have heq : (1 : ℝ) - r = -(r - 1) := by ring
      rw [heq, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp_ge
    exact le_trans hJ_upper h1
  -- Main-interval integral norm bound: `‖∫₀^{U₁} G‖ ≤ 2 / 10¹⁰`
  have hmain_small : ‖∫ u in (0 : ℝ)..U₁, G u‖ ≤ 2 / 10 ^ 10 := by
    have heq : (∫ u in (0 : ℝ)..U₁, G u) =
        (∫ u in (0 : ℝ)..m, G u) - (∫ u in U₁..m, G u) := by
      rw [hJ_split]; ring
    rw [heq]
    have htri := norm_sub_le (∫ u in (0 : ℝ)..m, G u) (∫ u in U₁..m, G u)
    linarith
  have hGcont1 : ContinuousOn G (Set.uIcc (0 : ℝ) U₁) := by
    rw [Set.uIcc_of_le hU₁_pos.le]
    exact hGcont.mono fun u hu => ⟨hu.1, le_trans hu.2 hUm⟩
  -- Split on `p.re ≥ 1/100` vs `p.re < 1/100`
  by_cases hA : (1 / 100 : ℝ) ≤ p.re
  · -- Branch 1: `A ≥ 0.01`
    have hGbound1 : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖G u‖ ≤ Real.exp (-(p.re / 2) * u) := by
      intro u hu
      have hQu : Q * u ≤ p.re := by
        have h1 : Q * u ≤ (1001 / 1000 : ℝ) * (β * U₁) := by
          have hβu : β * u ≤ β * U₁ := mul_le_mul_of_nonneg_left hu.2 hβ_pos.le
          nlinarith [hu.1]
        rw [hβU₁] at h1
        linarith
      refine le_trans (hGlin u hu) (Real.exp_le_exp.mpr ?_)
      nlinarith [hu.1]
    have hb1 := small_scale_branch1_large_A hU₁_pos.le hQ_pos (by linarith) hG0 hGderiv
      hGcont1 hPcont hPbound hGbound1
    have hexp1 : Real.exp (-(p.re / 2) * U₁) ≤ 1 / 1000 := by
      have harg : (1000 : ℝ) ≤ (p.re / 2) * U₁ := by nlinarith
      have hge : (1000 : ℝ) ≤ Real.exp ((p.re / 2) * U₁) := by
        linarith [Real.add_one_le_exp ((p.re / 2) * U₁)]
      have heq : -(p.re / 2) * U₁ = -((p.re / 2) * U₁) := by ring
      rw [heq, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hge
    have hterm2 : (4008 / 1000 : ℝ) * Q / p.re ^ 2 ≤ 1 / 1000 := by
      have hQ_num : Q ≤ (1001 / 1000 : ℝ) * (1 / 10 ^ 12) := by linarith
      have hA2 : (1 / 10000 : ℝ) ≤ p.re ^ 2 := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have htri : 1 ≤ ‖p * (∫ u in (0 : ℝ)..U₁, G u) - 1‖ + ‖p‖ * ‖∫ u in (0 : ℝ)..U₁, G u‖ := by
      have h := norm_sub_le (p * (∫ u in (0 : ℝ)..U₁, G u)) (p * (∫ u in (0 : ℝ)..U₁, G u) - 1)
      have heq : p * (∫ u in (0 : ℝ)..U₁, G u) - (p * (∫ u in (0 : ℝ)..U₁, G u) - 1) = 1 := by ring
      rw [heq, norm_one, norm_mul] at h
      linarith
    have hpJ : ‖p‖ * ‖∫ u in (0 : ℝ)..U₁, G u‖ ≤ 3 * (2 / 10 ^ 10) := by
      nlinarith [norm_nonneg (∫ u in (0 : ℝ)..U₁, G u)]
    linarith
  · -- `A < 0.01`
    push Not at hA
    have hQ_gt := hQ_low hA
    have hsQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
    have hsQ_sq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ_pos.le
    have hsQU_ge : (900 : ℝ) ≤ Real.sqrt Q * U₁ := by
      have hsq : (900 : ℝ) ^ 2 ≤ (Real.sqrt Q * U₁) ^ 2 := by
        rw [mul_pow, hsQ_sq]
        have h1 : (97 / 100 : ℝ) * (β * U₁) * U₁ < Q * U₁ ^ 2 := by
          have hlt : (97 / 100 : ℝ) * β * U₁ ^ 2 < Q * U₁ ^ 2 :=
            mul_lt_mul_of_pos_right hQ_gt (sq_pos_of_pos hU₁_pos)
          linarith only [hlt]
        rw [hβU₁] at h1
        linarith only [h1, hU₁_ge]
      nlinarith only [hsq, mul_nonneg hsQ_pos.le hU₁_pos.le]
    by_cases hz : 10 * Real.sqrt Q ≤ ‖p‖
    · -- Branch 2: `‖z‖ ≥ 10`
      have hp_pos : 0 < ‖p‖ := by linarith only [hz, hsQ_pos]
      have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
      have hb2 := small_scale_branch2_large_z_numeric hU₁_pos.le hQ_pos hp_ne hG0 hP0
        hGderiv hPderiv hGcont1 hPcont hP'cont hPbound hP'bound (hGquad hA)
      set x : ℝ := Real.sqrt Q * U₁
      have hx_pos : 0 < x := by linarith only [hsQU_ge]
      have hx2 : Q * U₁ ^ 2 = x ^ 2 := by dsimp [x]; rw [mul_pow, hsQ_sq]
      have hexp_x : Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) ≤ 1 / ((47 / 100 : ℝ) * x ^ 2) := by
        have harg : -(47 / 100 : ℝ) * Q * U₁ ^ 2 = -((47 / 100 : ℝ) * x ^ 2) := by
          rw [mul_assoc, hx2]; ring
        rw [harg, Real.exp_neg, one_div]
        have hpos : 0 < (47 / 100 : ℝ) * x ^ 2 := by positivity
        exact inv_anti₀ hpos (by linarith only [Real.add_one_le_exp ((47 / 100 : ℝ) * x ^ 2)])
      have hterm1 : Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) ≤ 1 / 1000 := by
        refine le_trans hexp_x ?_
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (47 / 100 : ℝ) * x ^ 2)]
        nlinarith only [hsQU_ge]
      have hterm2 : (1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) / ‖p‖ ≤
          1 / 100 := by
        have h1 : (1002 / 1000 : ℝ) * Q * U₁ / ‖p‖ ≤ (1002 / 10000 : ℝ) * x := by
          rw [div_le_iff₀ hp_pos]
          have hQx : Q * U₁ = Real.sqrt Q * x := by
            dsimp [x]; rw [← mul_assoc, ← sq, hsQ_sq]
          rw [mul_assoc, hQx]
          nlinarith only [hz, hsQU_ge]
        have h2 : (1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) / ‖p‖ =
            ((1002 / 1000 : ℝ) * Q * U₁ / ‖p‖) * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) := by
          ring
        rw [h2]
        calc ((1002 / 1000 : ℝ) * Q * U₁ / ‖p‖) * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2)
            ≤ ((1002 / 10000 : ℝ) * x) * (1 / ((47 / 100 : ℝ) * x ^ 2)) :=
              mul_le_mul h1 hexp_x (Real.exp_pos _).le (by positivity)
          _ = (1002 / 4700 : ℝ) / x := by
              field_simp [hx_pos.ne']
              ring
          _ ≤ 1 / 100 := by
              rw [div_le_iff₀ hx_pos]
              linarith only [hsQU_ge]
      have hterm3 : (27 / 10 : ℝ) * Real.sqrt Q / ‖p‖ ≤ 27 / 100 := by
        rw [div_le_iff₀ hp_pos]
        linarith only [hz]
      have hsplit_div : ((1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) +
            (27 / 10 : ℝ) * Real.sqrt Q) / ‖p‖ =
          (1002 / 1000 : ℝ) * Q * U₁ * Real.exp (-(47 / 100 : ℝ) * Q * U₁ ^ 2) / ‖p‖ +
            (27 / 10 : ℝ) * Real.sqrt Q / ‖p‖ := add_div _ _ _
      rw [hsplit_div] at hb2
      have htri : 1 ≤ ‖p * (∫ u in (0 : ℝ)..U₁, G u) - 1‖ + ‖p‖ * ‖∫ u in (0 : ℝ)..U₁, G u‖ := by
        have h := norm_sub_le (p * (∫ u in (0 : ℝ)..U₁, G u)) (p * (∫ u in (0 : ℝ)..U₁, G u) - 1)
        have heq : p * (∫ u in (0 : ℝ)..U₁, G u) - (p * (∫ u in (0 : ℝ)..U₁, G u) - 1) = 1 := by ring
        rw [heq, norm_one, norm_mul] at h
        linarith only [h]
      have hpJ : ‖p‖ * ‖∫ u in (0 : ℝ)..U₁, G u‖ ≤ 3 * (2 / 10 ^ 10) := by
        nlinarith only [hp_lt3, hmain_small, norm_nonneg (∫ u in (0 : ℝ)..U₁, G u)]
      linarith only [hb2, hterm1, hterm2, hterm3, htri, hpJ]
    · -- Branch 3: `‖z‖ < 10`
      push Not at hz
      have h6U : 6 / Real.sqrt Q ≤ U₁ := by
        rw [div_le_iff₀ hsQ_pos]
        linarith
      have hb3 := small_scale_branch3_bounded_z hQ_pos h6U hp_re hz.le (hγre hA) (hγnorm hA)
        (hGcont.mono fun u hu => ⟨hu.1, le_trans hu.2 hUm⟩)
        (hGform hA) (hEbound hA)
        (fun u hu => hGquad hA u ⟨le_trans (by positivity) hu.1, hu.2⟩)
      have hsQ_le1 : Real.sqrt Q ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith
      have hupper : Real.sqrt Q * ‖∫ u in (0 : ℝ)..U₁, G u‖ ≤ 2 / 10 ^ 10 := by
        nlinarith [norm_nonneg (∫ u in (0 : ℝ)..U₁, G u)]
      linarith

/-- Section 5.2 unified finite-cluster (`β > 10⁻¹²`) contradiction directly on the full product
    `G(u) = ∏_{k : Fin m} (1 - (u / m) v_k)`:
    verifies all numeric side conditions (`r > 10^{3388}`, `k₀ ≤ 2 · 10^{12}`, `U = 10^{17}`,
    `k₀ log(1 + U) ≤ U / 10`, `η ≤ 1 / (100 k₀⁴)`, and `‖J‖ + err < K_lower`) and applies
    `finite_cluster_scale_contradiction`. -/
theorem thm_large_finite_cluster_closure {m : ℕ} (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    {r : ℝ} (hβ_gt : (1 / 10 ^ 12 : ℝ) < r / (m : ℝ))
    (hβ_le : r / (m : ℝ) ≤ 501 / 1000)
    (v : Fin m → ℂ) (d e : Fin m → ℝ)
    (hd : ∀ k, 1 < d k)
    (hv_norm : ∀ k, ‖v k‖ = r / d k)
    (he_eq : ∀ k, e k = d k * ‖(1 : ℂ) - v k‖)
    (he_ge : ∀ k, r - d k ≤ e k)
    (he_sum : ∑ k : Fin m, e k ≤ (m : ℝ))
    (hJ_upper : ‖∫ u in (0 : ℝ)..(m : ℝ),
      ∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤ Real.exp (1 - r)) :
    False := by
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hm : 0 < m := by exact_mod_cast hm_pos_r
  set β : ℝ := r / (m : ℝ)
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ_gt
  have hr_ge_3388 : (10 : ℝ) ^ 3388 ≤ r := by
    have h1 : (1 / 10 ^ 12 : ℝ) * (m : ℝ) < r := (lt_div_iff₀ hm_pos_r).mp hβ_gt
    have h2 : (10 : ℝ) ^ 3388 ≤ (1 / 10 ^ 12 : ℝ) * (m : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 12)]
      have hpow : (10 : ℝ) ^ 3388 * (10 : ℝ) ^ 12 = (10 : ℝ) ^ 3400 := by rw [← pow_add]
      calc (10 : ℝ) ^ 3388 * (10 : ℝ) ^ 12 = (10 : ℝ) ^ 3400 := hpow
        _ ≤ (m : ℝ) := hm_ge
    exact le_trans h2 h1.le
  have hr20 : (10 : ℝ) ^ 20 ≤ r := le_trans (ten_pow_le_ten_pow (by omega)) hr_ge_3388
  have hr90 : (10 : ℝ) ^ 90 ≤ r := le_trans (ten_pow_le_ten_pow (by omega)) hr_ge_3388
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr20
  have hsr_ge_1694 : (10 : ℝ) ^ 1694 ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by positivity) hr_pos.le]
    have hsq : ((10 : ℝ) ^ 1694) ^ 2 = (10 : ℝ) ^ 3388 := by rw [← pow_mul]
    rw [hsq]
    exact hr_ge_3388
  have hsr_ge : (10 : ℝ) ^ 90 ≤ Real.sqrt r :=
    le_trans (ten_pow_le_ten_pow (by omega)) hsr_ge_1694
  have hUm : (10 : ℝ) ^ 17 ≤ (m : ℝ) :=
    le_trans (ten_pow_le_ten_pow (by omega)) hm_ge
  clear hm_ge hr_ge_3388 hsr_ge_1694
  have hsr_pos : 0 < Real.sqrt r := by positivity
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
  set good : Finset (Fin m) := Finset.univ.filter (fun k => Real.sqrt r ≤ d k)
  set bad : Finset (Fin m) := Finset.univ.filter (fun k => d k < Real.sqrt r)
  set k : ℕ := bad.card
  set η : ℝ := 2 / Real.sqrt r
  set U : ℝ := 10 ^ 17
  set C₂ : ℝ := 2 / Real.sqrt r
  have hsplit := large_offset_good_bad_split hm hr20 (by linarith) v d e hd hv_norm he_eq he_ge he_sum
  have hgood_mean : ‖(∑ j ∈ good, v j) / (m : ℂ) - 1‖ ≤ η := hsplit.2.2.2.1
  have hkβ : (k : ℝ) * β ≤ 1 + η := hsplit.2.2.2.2.1
  have hgood_sq : ∑ j ∈ good, ‖v j / (m : ℂ)‖ ^ 2 ≤ 2 / Real.sqrt r := hsplit.2.2.2.2.2.2
  -- Reindex `bad` by `Fin k`
  let e_bad : {x : Fin m // x ∈ bad} ≃ Fin k :=
    Fintype.equivOfCardEq ((Fintype.card_coe bad).trans (Fintype.card_fin k).symm)
  let g : Fin m → ℂ := fun j => v j / (m : ℂ)
  let ℓ : Fin k → ℂ := fun j => v (e_bad.symm j).1 / (m : ℂ)
  -- Verify `∑_{j ∈ good} g j = (∑_{j ∈ good} v j) / m`
  have hsum_g : ‖(∑ j ∈ good, g j) - 1‖ ≤ η := by
    have heq : (∑ j ∈ good, g j) = (∑ j ∈ good, v j) / (m : ℂ) := by
      dsimp [g]; rw [Finset.sum_div]
    rwa [heq]
  have hη0 : 0 ≤ η := by positivity
  have hη_le_pow : η ≤ 2 / 10 ^ 90 := by
    dsimp [η]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsr_ge
  have hη_le : η ≤ 1 / 10 := by
    have : (2 / 10 ^ 90 : ℝ) ≤ 1 / 10 := by norm_num
    linarith
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hk_le : (k : ℝ) ≤ 2 * 10 ^ 12 := by
    have h1 : (k : ℝ) * (1 / 10 ^ 12 : ℝ) ≤ (k : ℝ) * β :=
      mul_le_mul_of_nonneg_left hβ_gt.le (Nat.cast_nonneg k)
    have h2 : 1 + η ≤ 2 := by linarith
    have h3 : (k : ℝ) * (1 / 10 ^ 12 : ℝ) ≤ 2 := by linarith
    linarith
  have hηk : 2 ≤ k → η ≤ 1 / (100 * (k : ℝ) ^ 4) := by
    intro hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hpow : (100 : ℝ) * (k : ℝ) ^ 4 ≤ 16 * 10 ^ 50 := by
      have h4 : (k : ℝ) ^ 4 ≤ (2 * 10 ^ 12 : ℝ) ^ 4 :=
        pow_le_pow_left₀ hk_pos.le hk_le 4
      have hnum : (100 : ℝ) * (2 * 10 ^ 12 : ℝ) ^ 4 = 16 * 10 ^ 50 := by norm_num
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc η * (100 * (k : ℝ) ^ 4)
        ≤ (2 / 10 ^ 90) * (16 * 10 ^ 50) := mul_le_mul hη_le_pow hpow (by positivity) (by positivity)
      _ ≤ 1 := by norm_num
  have hsmall : ∀ j ∈ good, U * ‖g j‖ ≤ 1 / 2 := by
    intro j hj
    have hdj : Real.sqrt r ≤ d j := (Finset.mem_filter.mp hj).2
    have hgj : ‖g j‖ ≤ 1 / 10 ^ 90 := by
      dsimp [g]
      rw [norm_div, Complex.norm_natCast, hv_norm j]
      have hdj_pos : 0 < d j := lt_trans zero_lt_one (hd j)
      have h1 : r / d j ≤ Real.sqrt r := by
        rw [div_le_iff₀ hdj_pos]
        nlinarith only [hdj, hsr_sq, hsr_pos]
      calc r / d j / (m : ℝ)
          ≤ Real.sqrt r / (m : ℝ) := div_le_div_of_nonneg_right h1 hm_pos_r.le
        _ = β / Real.sqrt r := by
            dsimp [β]; field_simp [hsr_pos.ne', hm_pos_r.ne']; linarith only [hsr_sq]
        _ ≤ 1 / Real.sqrt r := div_le_div_of_nonneg_right (by linarith) hsr_pos.le
        _ ≤ 1 / 10 ^ 90 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsr_ge
    calc U * ‖g j‖ ≤ (10 ^ 17 : ℝ) * (1 / 10 ^ 90) :=
          mul_le_mul_of_nonneg_left hgj (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hgood_env : ∀ u ∈ Set.Ioc U (m : ℝ),
      ‖∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)‖ ≤ Real.exp (-(1 - η) * u) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity : (0 : ℝ) ≤ U) (le_of_lt hu.1)
    have henv := (large_offset_product_envelope hm hr20 v d e hd hv_norm he_eq he_ge he_sum
      (by linarith) hu0 hu.2).1
    have hprod_eq : (∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)) =
        ∏ j ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [g]; ring
    rw [hprod_eq]
    exact henv
  have hℓ : ∀ j : Fin k, ‖ℓ j‖ ≤ β := by
    intro j
    dsimp [ℓ, β]
    rw [norm_div, Complex.norm_natCast, hv_norm]
    have h1 : r / d (e_bad.symm j).1 ≤ r := by
      rw [div_le_iff₀ (lt_trans zero_lt_one (hd (e_bad.symm j).1))]
      nlinarith only [hd (e_bad.symm j).1, hr_pos]
    exact div_le_div_of_nonneg_right h1 hm_pos_r.le
  have hηU : η * U ≤ 1 / 2 := by
    calc η * U ≤ (2 / 10 ^ 90) * (10 ^ 17 : ℝ) :=
          mul_le_mul_of_nonneg_right hη_le_pow (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hEU : η * U + U ^ 2 * C₂ ≤ 1 / 2 := by
    have hC₂_le : C₂ ≤ 2 / 10 ^ 90 := hη_le_pow
    calc η * U + U ^ 2 * C₂
        ≤ (2 / 10 ^ 90) * (10 ^ 17 : ℝ) + (10 ^ 17 : ℝ) ^ 2 * (2 / 10 ^ 90) := by
          gcongr
      _ ≤ 1 / 2 := by norm_num
  have hkU : (k : ℝ) * Real.log (1 + U) ≤ (1 / 10 : ℝ) * U := by
    have hlog_le : Real.log (1 + U) ≤ 60 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (1 + U) ≤ Real.exp 60 := by
        have h60 : (2 : ℝ) ^ 60 ≤ Real.exp 60 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp1 60
          rw [← Real.exp_nat_mul] at this
          simpa using this
        have hnum : (1 + (10 ^ 17 : ℝ)) ≤ (2 : ℝ) ^ 60 := by norm_num
        linarith
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_exp] at h
    calc (k : ℝ) * Real.log (1 + U)
        ≤ (2 * 10 ^ 12 : ℝ) * 60 :=
          mul_le_mul hk_le hlog_le (Real.log_nonneg (by dsimp [U]; norm_num)) (by positivity)
      _ ≤ (1 / 10 : ℝ) * (10 ^ 17 : ℝ) := by norm_num
  -- Rewrite the full product integral as `good * bad`
  have hprod_eq : ∀ u : ℝ,
      (∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)) * (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)) =
        ∏ j : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j) := by
    intro u
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
    have hunion : good ∪ bad = Finset.univ := by
      ext j
      simp [good, bad, le_or_gt]
    have hgood_eq : (∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)) =
        ∏ j ∈ good, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j) := by
      refine Finset.prod_congr rfl fun j _ => ?_; dsimp [g]; ring
    have hbad_eq : (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)) =
        ∏ j ∈ bad, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j) := by
      have h1 : (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j)) =
          ∏ x : {x : Fin m // x ∈ bad}, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v x.1) := by
        rw [← Equiv.prod_comp e_bad.symm]
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp [ℓ]; ring
      rw [h1, Finset.prod_coe_sort bad (fun j => ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j))]
    rw [hgood_eq, hbad_eq, ← Finset.prod_union hdisj, hunion]
  -- Final numeric comparison for `hJ`
  have hJ_lt :
      ‖∫ u in (0 : ℝ)..(m : ℝ),
        (∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))‖ +
      (4 * U * (η * U + U ^ 2 * C₂) +
        (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) +
        (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U)) <
      (if k = 0 then (1 : ℝ) else if k = 1 then 499 / 1000 else 1 / (32 * (k : ℝ) ^ 2)) := by
    have hint_eq : (∫ u in (0 : ℝ)..(m : ℝ),
        (∏ j ∈ good, ((1 : ℂ) - (u : ℂ) * g j)) *
          (∏ j : Fin k, ((1 : ℂ) - (u : ℂ) * ℓ j))) =
        ∫ u in (0 : ℝ)..(m : ℝ), ∏ j : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j) :=
      intervalIntegral.integral_congr fun u _ => hprod_eq u
    rw [hint_eq]
    have h1 : ‖∫ u in (0 : ℝ)..(m : ℝ), ∏ j : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j)‖ ≤
        1 / (4 * 10 ^ 27) := by
      have hexp_ge : (4 * 10 ^ 27 : ℝ) ≤ Real.exp (r - 1) := by
        have h := Real.add_one_le_exp (r - 1)
        have hnum : (4 * 10 ^ 27 : ℝ) ≤ (10 ^ 90 : ℝ) := by norm_num
        linarith
      have hle : Real.exp (1 - r) ≤ 1 / (4 * 10 ^ 27) := by
        have heq : (1 : ℝ) - r = -(r - 1) := by ring
        rw [heq, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) hexp_ge
      exact le_trans hJ_upper hle
    have h2 : 4 * U * (η * U + U ^ 2 * C₂) ≤ 1 / (4 * 10 ^ 27) := by
      have hC₂_le : C₂ ≤ 2 / 10 ^ 90 := hη_le_pow
      calc 4 * U * (η * U + U ^ 2 * C₂)
          ≤ 4 * (10 ^ 17 : ℝ) *
              ((2 / 10 ^ 90) * (10 ^ 17 : ℝ) + (10 ^ 17 : ℝ) ^ 2 * (2 / 10 ^ 90)) := by
            gcongr
        _ ≤ 1 / (4 * 10 ^ 27) := by norm_num
    have hexp_U : Real.exp (-(4 / 5 : ℝ) * U) ≤ 1 / (5 * 10 ^ 31) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 16) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hmono : Real.exp (10 ^ 16 : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * U) :=
        Real.exp_le_exp.mpr (by dsimp [U]; norm_num)
      have hge : (5 * 10 ^ 31 : ℝ) ≤ Real.exp ((4 / 5 : ℝ) * U) := by linarith
      have heq : -(4 / 5 : ℝ) * U = -((4 / 5 : ℝ) * U) := by ring
      rw [heq, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hge
    have h3 : (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) ≤ 1 / (4 * 10 ^ 27) := by
      calc (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U)
          ≤ (5 / 4 : ℝ) * (1 / (5 * 10 ^ 31)) := by gcongr
        _ ≤ 1 / (4 * 10 ^ 27) := by norm_num
    have h4 : (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U) ≤ 1 / (4 * 10 ^ 27) := by
      have hmono : Real.exp (-(9 / 10 : ℝ) * U) ≤ Real.exp (-(4 / 5 : ℝ) * U) :=
        Real.exp_le_exp.mpr (by dsimp [U]; norm_num)
      calc (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U)
          ≤ (10 / 9 : ℝ) * (1 / (5 * 10 ^ 31)) := by
            gcongr; exact le_trans hmono hexp_U
        _ ≤ 1 / (4 * 10 ^ 27) := by norm_num
    have hrhs : (1 / 10 ^ 27 : ℝ) <
        (if k = 0 then (1 : ℝ) else if k = 1 then 499 / 1000 else 1 / (32 * (k : ℝ) ^ 2)) := by
      split_ifs with hk0 hk1
      · norm_num
      · norm_num
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hsq : 32 * (k : ℝ) ^ 2 ≤ 32 * (2 * 10 ^ 12 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ hk_pos.le hk_le 2
          linarith
        rw [lt_div_iff₀ (by positivity)]
        have hnum : (1 / 10 ^ 27 : ℝ) * (32 * (2 * 10 ^ 12 : ℝ) ^ 2) < 1 := by norm_num
        nlinarith only [hsq, hnum]
    have hsum_lhs :
        ‖∫ u in (0 : ℝ)..(m : ℝ), ∏ j : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v j)‖ +
          (4 * U * (η * U + U ^ 2 * C₂) +
            (5 / 4 : ℝ) * Real.exp (-(4 / 5 : ℝ) * U) +
            (10 / 9 : ℝ) * Real.exp (-(9 / 10 : ℝ) * U)) ≤ 1 / 10 ^ 27 := by
      have hadd := add_le_add h1 (add_le_add (add_le_add h2 h3) h4)
      have hnum : (1 / (4 * 10 ^ 27 : ℝ)) +
          (1 / (4 * 10 ^ 27 : ℝ) + 1 / (4 * 10 ^ 27 : ℝ) + 1 / (4 * 10 ^ 27 : ℝ)) =
          1 / 10 ^ 27 := by norm_num
      exact hadd.trans_eq hnum
    exact lt_of_le_of_lt hsum_lhs hrhs
  exact finite_cluster_scale_contradiction good g ℓ (by positivity) hUm hβ_pos hβ_le
    hη0 hη_le hC₂_nn hηk hsum_g hgood_sq hsmall hgood_env hℓ hkβ hηU hEU hkU hJ_lt

#print axioms lem_chord_gamma_lower
#print axioms large_offset_good_bad_split
#print axioms large_offset_product_envelope
#print axioms large_offset_small_A_params
#print axioms thm_large_small_scale_closure
#print axioms thm_large_finite_cluster_closure

/-! ### Section 2: Unconditional Malamud–Pereira L¹ Majorization (Lemma 2.1(a))
    Via unitary compression characteristic polynomial and unitary Schur triangularization. -/

section MalamudPereira
open scoped Matrix

/-- Extend any unit vector `v : Fin (m + 1) → ℂ` to a unitary matrix with `v` as column `idx`. -/
private theorem exists_unitary_with_col {m : ℕ} (idx : Fin (m + 1)) (v : Fin (m + 1) → ℂ)
    (hv : ∑ j : Fin (m + 1), ‖v j‖ ^ 2 = 1) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ j : Fin (m + 1), U j idx = v j := by
  let v_e : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 v
  have hnorm_sq : ‖v_e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [v_e] using hv
  have hinner : @inner ℂ _ _ v_e v_e = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖v_e‖ : ℂ) ^ 2) = 1
    rw [← Complex.ofReal_pow, hnorm_sq, Complex.ofReal_one]
  let I : Set (Fin (m + 1)) := {idx}
  let u : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun _ => v_e
  have hu : Orthonormal ℂ (I.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = idx := i.2
    have hj : j.1 = idx := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simpa [u] using hinner
  obtain ⟨B, hB⟩ := hu.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = Fintype.card (Fin (m + 1)))
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.toMatrix B
  refine ⟨U, ?_, ?_, ?_⟩
  · exact (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self B
  · exact (EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose B
  · intro j
    have hBidx : B idx = v_e := hB idx rfl
    change ((EuclideanSpace.basisFun (Fin (m + 1)) ℂ).toBasis.repr (B idx)) j = v j
    rw [hBidx]
    simp [EuclideanSpace.basisFun_repr, v_e]

/-- Evaluating the characteristic polynomial of a complex matrix at `μ` yields `det (μ • 1 - M)`. -/
private theorem charpoly_eval_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (μ : ℂ) :
    M.charpoly.eval μ = (μ • (1 : Matrix (Fin m) (Fin m) ℂ) - M).det := by
  change (Polynomial.evalRingHom μ) (Matrix.charmatrix M).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.charmatrix]
  · simp [Matrix.charmatrix, h]

/-- Every `(m + 1) × (m + 1)` complex matrix admits a unit eigenvector. -/
private theorem exists_unit_eigenvector {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∃ (μ : ℂ) (v : Fin (m + 1) → ℂ),
      (∑ j : Fin (m + 1), ‖v j‖ ^ 2 = 1) ∧ M *ᵥ v = μ • v := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact fun h => Nat.succ_ne_zero m (WithBot.coe_inj.mp h)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  have hdet : (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - M).det = 0 := by
    rw [← charpoly_eval_eq_det]
    exact hμ
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMw : M *ᵥ w = μ • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw_mul
    exact hw_mul.symm
  have hS_pos : 0 < ∑ j : Fin (m + 1), ‖w j‖ ^ 2 := by
    have hex : ∃ j : Fin (m + 1), w j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, by positivity⟩
  let s : ℝ := Real.sqrt (∑ j : Fin (m + 1), ‖w j‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  let v : Fin (m + 1) → ℂ := ((s⁻¹ : ℝ) : ℂ) • w
  refine ⟨μ, v, ?_, ?_⟩
  · have hterm : ∀ j : Fin (m + 1), ‖v j‖ ^ 2 = (s ^ 2)⁻¹ * ‖w j‖ ^ 2 := by
      intro j
      dsimp [v]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow]
    simp_rw [hterm, ← Finset.mul_sum]
    have hs2 : s ^ 2 = ∑ j : Fin (m + 1), ‖w j‖ ^ 2 := Real.sq_sqrt hS_pos.le
    rw [hs2, inv_mul_cancel₀ (ne_of_gt hS_pos)]
  · dsimp [v]
    rw [Matrix.mulVec_smul, hMw, smul_comm]

/-- Unitary Schur triangularization for complex square matrices. -/
theorem matrix_unitary_schur :
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ),
      ∃ Q : Matrix (Fin m) (Fin m) ℂ,
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
          ∀ i j : Fin m, j < i → (Qᴴ * M * Q) i j = 0
  | 0, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | m + 1, M => by
    obtain ⟨μ, v, hv, hMv⟩ := exists_unit_eigenvector M
    obtain ⟨Q₁, hQ₁1, hQ₁2, hQ₁col⟩ := exists_unitary_with_col 0 v hv
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Q₁ᴴ * M * Q₁
    have hM₁_col0 : ∀ i : Fin m, M₁ i.succ 0 = 0 := by
      intro i
      have hMQ : ∀ k : Fin (m + 1), (M * Q₁) k 0 = μ * v k := by
        intro k
        have hk := congrFun hMv k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ₁col] using hk
      have h1 : M₁ i.succ 0 = ∑ k : Fin (m + 1), star (Q₁ k i.succ) * (μ * v k) := by
        dsimp [M₁]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hMQ]
        rfl
      have h2 : (∑ k : Fin (m + 1), star (Q₁ k i.succ) * (μ * v k)) =
          μ * (Q₁ᴴ * Q₁) i.succ 0 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, hQ₁col]
        ring
      rw [h1, h2, hQ₁1, Matrix.one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    let M₂ : Matrix (Fin m) (Fin m) ℂ := M₁.submatrix Fin.succ Fin.succ
    obtain ⟨Q₂, hQ₂1, hQ₂2, hQ₂T⟩ := matrix_unitary_schur m M₂
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => Q₂ i j))
    have hB00 : B 0 0 = 1 := rfl
    have hB0s : ∀ j : Fin m, B 0 j.succ = 0 := fun _ => rfl
    have hBs0 : ∀ i : Fin m, B i.succ 0 = 0 := fun _ => rfl
    have hBss : ∀ i j : Fin m, B i.succ j.succ = Q₂ i j := fun _ _ => rfl
    have hB1 : Bᴴ * B = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hBs0]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hB0s, hBs0, eq_comm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hB0s, hBs0]
      · have h := congrFun (congrFun hQ₂1 i') j'
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, hB0s, hBss, Matrix.one_apply] using h
    have hB2 : B * Bᴴ = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hB0s]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hB0s, hBs0, eq_comm]
      · simp [Matrix.mul_apply, Fin.sum_univ_succ, hB00, hB0s, hBs0]
      · have h := congrFun (congrFun hQ₂2 i') j'
        simpa [Matrix.mul_apply, Fin.sum_univ_succ, hBs0, hBss, Matrix.one_apply] using h
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Q₁ * B
    refine ⟨Q, ?_, ?_, ?_⟩
    · dsimp [Q]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᴴ Q₁ B,
        hQ₁1, Matrix.one_mul, hB1]
    · dsimp [Q]
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Q₁ᴴ,
        hB2, Matrix.one_mul, hQ₁2]
    · intro i j hji
      have hsim : Qᴴ * M * Q = Bᴴ * M₁ * B := by
        dsimp [Q, M₁]
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hsim]
      refine Fin.cases (fun h => absurd h (Fin.not_lt_zero j)) (fun i' hji' => ?_) i hji
      refine Fin.cases (fun _ => ?_) (fun j' hlt => ?_) j hji'
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
          hB00, hB0s, hBs0, hBss, hM₁_col0, star_zero, zero_mul, mul_zero, add_zero,
          Finset.sum_const_zero]
      · have hlt' : j' < i' := Fin.succ_lt_succ_iff.mp hlt
        have hstep : (Bᴴ * M₁ * B) i'.succ j'.succ = (Q₂ᴴ * M₂ * Q₂) i' j' := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
            hB0s, hBss, star_zero, zero_mul, mul_zero, zero_add]
          rfl
        rw [hstep]
        exact hQ₂T i' j' hlt'

/-- The characteristic polynomial of an upper-triangular complex matrix factors along its diagonal. -/
private theorem upper_triangular_charpoly {m : ℕ} (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ i j : Fin m, j < i → T i j = 0) :
    T.charpoly = ∏ k : Fin m, (Polynomial.X - Polynomial.C (T k k)) := by
  have hbt : (Matrix.charmatrix T).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, hne, hT i j hij]
  change (Matrix.charmatrix T).det = _
  rw [Matrix.det_of_isUpperTriangular hbt]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Matrix.charmatrix]

/-- Unitary similarity preserves the characteristic polynomial. -/
private theorem charpoly_unitary_conj {m : ℕ} (M Q : Matrix (Fin m) (Fin m) ℂ)
    (hQ1 : Qᴴ * Q = 1) :
    (Qᴴ * M * Q).charpoly = M.charpoly := by
  have hQ1C : (Qᴴ.map Polynomial.C) * (Q.map Polynomial.C) = 1 := by
    rw [← Matrix.map_mul, hQ1]
    exact Matrix.ext fun i j => by
      by_cases h : i = j
      · subst h
        simp
      · simp [h]
  have hcm : Matrix.charmatrix (Qᴴ * M * Q) =
      (Qᴴ.map Polynomial.C) * Matrix.charmatrix M * (Q.map Polynomial.C) := by
    have hcm_def : ∀ N : Matrix (Fin m) (Fin m) ℂ,
        Matrix.charmatrix N =
          (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) -
            N.map Polynomial.C := fun N =>
      Matrix.ext fun i j => by
        by_cases h : i = j
        · subst h
          simp [Matrix.charmatrix]
        · simp [Matrix.charmatrix, h]
    have h1 : (Qᴴ.map Polynomial.C) *
        ((Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ))) *
        (Q.map Polynomial.C) =
        (Polynomial.X : Polynomial ℂ) • (1 : Matrix (Fin m) (Fin m) (Polynomial ℂ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1C]
    have h2 : (Qᴴ.map Polynomial.C) * (M.map Polynomial.C) * (Q.map Polynomial.C) =
        (Qᴴ * M * Q).map Polynomial.C := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]
    rw [hcm_def (Qᴴ * M * Q), hcm_def M, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  change (Matrix.charmatrix (Qᴴ * M * Q)).det = (Matrix.charmatrix M).det
  have hQdet : (Qᴴ.map Polynomial.C).det * (Q.map Polynomial.C).det = 1 := by
    rw [← Matrix.det_mul, hQ1C, Matrix.det_one]
  calc (Matrix.charmatrix (Qᴴ * M * Q)).det
      = (Qᴴ.map Polynomial.C).det * (Matrix.charmatrix M).det * (Q.map Polynomial.C).det := by
        rw [hcm, Matrix.det_mul, Matrix.det_mul]
    _ = ((Qᴴ.map Polynomial.C).det * (Q.map Polynomial.C).det) * (Matrix.charmatrix M).det := by
        ring
    _ = (Matrix.charmatrix M).det := by rw [hQdet, one_mul]

/-- Characteristic polynomial of the `(n - 1) × (n - 1)` compression of `diag(z)` onto `e⊥`
    equals `n⁻¹ * P'(X)`. -/
theorem compression_charpoly {m : ℕ} (z : Fin (m + 1) → ℂ)
    (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (hUlast : ∀ j : Fin (m + 1),
      U j (Fin.last m) = ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ)) :
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Uᴴ * Matrix.diagonal z * U
    let C : Matrix (Fin m) (Fin m) ℂ := A.submatrix Fin.castSucc Fin.castSucc
    C.charpoly =
      Polynomial.C (((m + 1 : ℕ) : ℂ)⁻¹) *
        (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j))).derivative := by
  dsimp only
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Uᴴ * Matrix.diagonal z * U
  let C : Matrix (Fin m) (Fin m) ℂ := A.submatrix Fin.castSucc Fin.castSucc
  let P : Polynomial ℂ := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j))
  let RHS : Polynomial ℂ := Polynomial.C (((m + 1 : ℕ) : ℂ)⁻¹) * P.derivative
  suffices hzero : C.charpoly - RHS = 0 from sub_eq_zero.mp hzero
  have hroots : Set.Infinite {w : ℂ | (C.charpoly - RHS).IsRoot w} := by
    have hsub : ((Finset.univ.image z : Finset ℂ) : Set ℂ)ᶜ ⊆
        {w : ℂ | (C.charpoly - RHS).IsRoot w} := by
      intro w hw
      have hwz : ∀ j : Fin (m + 1), w ≠ z j := by
        intro j heq
        apply hw
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)
      show (C.charpoly - RHS).eval w = 0
      rw [Polynomial.eval_sub, sub_eq_zero]
      let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        w • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - A
      let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Uᴴ * Matrix.diagonal (fun j => (w - z j)⁻¹) * U
      have hM_eq : M = Uᴴ * Matrix.diagonal (fun j => w - z j) * U := by
        have hdiag : Matrix.diagonal (fun j : Fin (m + 1) => w - z j) =
            w • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - Matrix.diagonal z := by
          ext i j
          by_cases h : i = j
          · simp [h]
          · simp [h]
        rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU1]
      have hMN : M * N = 1 := by
        rw [hM_eq]
        dsimp [N]
        have h1 : (Uᴴ * Matrix.diagonal (fun j => w - z j) * U) *
            (Uᴴ * Matrix.diagonal (fun j => (w - z j)⁻¹) * U) =
            Uᴴ * (Matrix.diagonal (fun j => w - z j) * (U * Uᴴ) *
              Matrix.diagonal (fun j => (w - z j)⁻¹)) * U := by
          simp only [Matrix.mul_assoc]
        rw [h1, hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have hdiag1 : Matrix.diagonal (fun j : Fin (m + 1) => (w - z j) * (w - z j)⁻¹) = 1 := by
          ext i j
          by_cases h : i = j
          · subst h
            simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hwz i))]
          · simp [h]
        rw [hdiag1, Matrix.mul_one, hU1]
      have hadj : M.adjugate = M.det • N := by
        calc M.adjugate = M.adjugate * (M * N) := by rw [hMN, Matrix.mul_one]
          _ = (M.adjugate * M) * N := by rw [Matrix.mul_assoc]
          _ = M.det • N := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      have hadj_entry : M.adjugate (Fin.last m) (Fin.last m) =
          M.det * N (Fin.last m) (Fin.last m) := by
        have h := congrFun (congrFun hadj (Fin.last m)) (Fin.last m)
        simpa [Matrix.smul_apply, smul_eq_mul] using h
      have hM_sub : M.submatrix Fin.castSucc Fin.castSucc =
          w • (1 : Matrix (Fin m) (Fin m) ℂ) - C := by
        ext i j
        by_cases h : i = j <;>
          simp [M, C, Matrix.submatrix_apply, Fin.castSucc_inj, h]
      have hadj_lhs : M.adjugate (Fin.last m) (Fin.last m) = C.charpoly.eval w := by
        rw [Matrix.adjugate_apply, charpoly_eval_eq_det, ← hM_sub]
        rw [Matrix.det_succ_row _ (Fin.last m)]
        rw [Finset.sum_eq_single (Fin.last m)]
        · have hsign : (-1 : ℂ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
            rw [← two_mul, pow_mul]
            norm_num
          have hsub : (M.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)).submatrix
              Fin.castSucc Fin.castSucc =
              M.submatrix Fin.castSucc Fin.castSucc := by
            ext i j
            simp [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.castSucc_ne_last i]
          rw [Fin.succAbove_last, hsub, Matrix.updateRow_self, Pi.single_eq_same, hsign,
            one_mul, one_mul]
        · intro k _ hkne
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne hkne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hM_det : M.det = P.eval w := by
        rw [hM_eq, Matrix.det_mul, Matrix.det_mul]
        have hUdet : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
        have hdet : Uᴴ.det * (Matrix.diagonal fun j => w - z j).det * U.det =
            (Matrix.diagonal fun j => w - z j).det := by
          calc Uᴴ.det * (Matrix.diagonal fun j => w - z j).det * U.det
              = (Uᴴ.det * U.det) * (Matrix.diagonal fun j => w - z j).det := by ring
            _ = (Matrix.diagonal fun j => w - z j).det := by rw [hUdet, one_mul]
        rw [hdet, Matrix.det_diagonal]
        simpa [P] using (eval_root_product (Finset.univ : Finset (Fin (m + 1))) z w).symm
      have hN_last : N (Fin.last m) (Fin.last m) =
          (((m + 1 : ℕ) : ℂ)⁻¹) * ∑ j : Fin (m + 1), (w - z j)⁻¹ := by
        dsimp [N]
        have h1 : (Uᴴ * Matrix.diagonal (fun j => (w - z j)⁻¹) * U) (Fin.last m) (Fin.last m) =
            ∑ j : Fin (m + 1),
              star (U j (Fin.last m)) * (w - z j)⁻¹ * U j (Fin.last m) := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hUlast j]
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hsq : (((Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℂ)⁻¹) *
            (((Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℂ)⁻¹) = (((m + 1 : ℕ) : ℂ)⁻¹) := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le,
            Complex.ofReal_natCast]
        have hstar : star (((Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℂ)⁻¹) =
            (((Real.sqrt ((m + 1 : ℕ) : ℝ)) : ℂ)⁻¹) := by
          simp
        rw [hstar]
        linear_combination (w - z j)⁻¹ * hsq
      have hderiv : P.derivative.eval w = P.eval w * ∑ j : Fin (m + 1), (w - z j)⁻¹ :=
        linear_prod_deriv_eval Finset.univ z w (fun j _ => hwz j)
      rw [← hadj_lhs, hadj_entry, hM_det, hN_last]
      dsimp [RHS]
      rw [Polynomial.eval_mul, Polynomial.eval_C, hderiv]
      ring
    exact ((Finset.finite_toSet _).infinite_compl).mono hsub
  exact Polynomial.eq_zero_of_infinite_isRoot _ hroots

/-- **Lemma 2.1(a) (Unconditional Malamud–Pereira L¹ Majorization)**:
    For any monic degree `n = m + 1 ≥ 2` complex polynomial `P(X) = ∏_{j=1}^n (X - z_j)`
    with critical points `ζ_1, …, ζ_m` (`P'(X) = n ∏_{k=1}^m (X - ζ_k)`) and any center `b ∈ ℂ`,
    `∑_{k=1}^m ‖ζ_k - b‖ ≤ (m / n) ∑_{j=1}^n ‖z_j - b‖`. -/
theorem malamud_pereira_l1_majorization {m : ℕ} (z : Fin (m + 1) → ℂ) (ζ : Fin m → ℂ) (b : ℂ)
    (hderiv : (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j))).derivative =
      Polynomial.C ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ k))) :
    (∑ k : Fin m, ‖ζ k - b‖) ≤
      ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ∑ j : Fin (m + 1), ‖z j - b‖ := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let e_vec : Fin (m + 1) → ℂ := fun _ => ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ)⁻¹)
  have he_norm : ∑ j : Fin (m + 1), ‖e_vec j‖ ^ 2 = 1 := by
    have hterm : ∀ j : Fin (m + 1), ‖e_vec j‖ ^ 2 = (((m + 1 : ℕ) : ℝ))⁻¹ := by
      intro j
      dsimp [e_vec]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hm1_pos.le]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hm1_pos)
  obtain ⟨U, hU1, hU2, hUlast⟩ := exists_unitary_with_col (Fin.last m) e_vec he_norm
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Uᴴ * Matrix.diagonal z * U
  let C : Matrix (Fin m) (Fin m) ℂ := A.submatrix Fin.castSucc Fin.castSucc
  have hC_char : C.charpoly =
      Polynomial.C (((m + 1 : ℕ) : ℂ)⁻¹) *
        (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j))).derivative :=
    compression_charpoly z U hU1 hU2 hUlast
  obtain ⟨Q, hQ1, hQ2, hQT⟩ := matrix_unitary_schur m C
  let T : Matrix (Fin m) (Fin m) ℂ := Qᴴ * C * Q
  have hT_char : T.charpoly = ∏ k : Fin m, (Polynomial.X - Polynomial.C (T k k)) :=
    upper_triangular_charpoly T hQT
  have hprod_eq : (∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ k))) =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (T k k)) := by
    rw [← hT_char, charpoly_unitary_conj C Q hQ1, hC_char, hderiv, ← mul_assoc,
      ← Polynomial.C_mul, inv_mul_cancel₀ (by exact_mod_cast ne_of_gt hm1_pos),
      Polynomial.C_1, one_mul]
  -- Equal factored polynomials have equal root multisets, hence equal sums of `‖· - b‖`
  have hroots_eq : (Finset.univ : Finset (Fin m)).val.map ζ =
      (Finset.univ : Finset (Fin m)).val.map (fun k => T k k) := by
    have hroots_prod : ∀ f : Fin m → ℂ,
        (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))).roots =
          (Finset.univ : Finset (Fin m)).val.map f := by
      intro f
      have hne : (∏ k : Fin m, (Polynomial.X - Polynomial.C (f k))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => Polynomial.X_sub_C_ne_zero (f k))
      rw [Polynomial.roots_prod _ _ hne]
      simp [Polynomial.roots_X_sub_C]
    rw [← hroots_prod ζ, ← hroots_prod (fun k => T k k), hprod_eq]
  have hsum_eq : (∑ k : Fin m, ‖ζ k - b‖) = ∑ k : Fin m, ‖T k k - b‖ := by
    change ((Finset.univ : Finset (Fin m)).val.map (fun k => ‖ζ k - b‖)).sum =
      ((Finset.univ : Finset (Fin m)).val.map (fun k => ‖T k k - b‖)).sum
    have h1 : (Finset.univ : Finset (Fin m)).val.map (fun k => ‖ζ k - b‖) =
        ((Finset.univ : Finset (Fin m)).val.map ζ).map (fun w => ‖w - b‖) := by
      rw [Multiset.map_map]; rfl
    have h2 : (Finset.univ : Finset (Fin m)).val.map (fun k => ‖T k k - b‖) =
        ((Finset.univ : Finset (Fin m)).val.map (fun k => T k k)).map (fun w => ‖w - b‖) := by
      rw [Multiset.map_map]; rfl
    rw [h1, h2, hroots_eq]
  -- Embed `Q` into a `(m + 1) × (m + 1)` block-diagonal unitary matrix `B = diag(Q, 1)`
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0))
      (fun i => Fin.lastCases 0 (fun j => Q i j))
  have hBll : B (Fin.last m) (Fin.last m) = 1 := by simp [B]
  have hBlc : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0 := fun _ => by simp [B]
  have hBcl : ∀ i : Fin m, B i.castSucc (Fin.last m) = 0 := fun _ => by simp [B]
  have hBcc : ∀ i j : Fin m, B i.castSucc j.castSucc = Q i j := fun _ _ => by simp [B]
  have hB1 : Bᴴ * B = 1 := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBcl]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBlc, hBcl, eq_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBlc, hBcl]
    · have h := congrFun (congrFun hQ1 i') j'
      simpa [Matrix.mul_apply, Fin.sum_univ_castSucc, hBlc, hBcc, Matrix.one_apply,
        Fin.castSucc_inj] using h
  have hB2 : B * Bᴴ = 1 := by
    ext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBlc]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBlc, hBcl, eq_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hBll, hBlc, hBcl]
    · have h := congrFun (congrFun hQ2 i') j'
      simpa [Matrix.mul_apply, Fin.sum_univ_castSucc, hBcl, hBcc, Matrix.one_apply,
        Fin.castSucc_inj] using h
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := U * B
  have hW1 : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U B,
      hU1, Matrix.one_mul, hB1]
  have hW2 : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ Uᴴ,
      hB2, Matrix.one_mul, hU2]
  have hWlast : ∀ j : Fin (m + 1), W j (Fin.last m) = e_vec j := by
    intro j
    dsimp [W]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [hBll, hBcl, hUlast j]
  have hT_diag : ∀ k : Fin m,
      T k k = ∑ j : Fin (m + 1), ((‖W j k.castSucc‖ ^ 2 : ℝ) : ℂ) * z j := by
    intro k
    have h1 : T k k = (Bᴴ * A * B) k.castSucc k.castSucc := by
      dsimp [T, C]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_castSucc,
        hBlc, hBcc, star_zero, zero_mul, mul_zero, add_zero]
      rfl
    have h2 : Bᴴ * A * B = Wᴴ * Matrix.diagonal z * W := by
      dsimp [W, A]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hnorm : star (W j k.castSucc) * W j k.castSucc = ((‖W j k.castSucc‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]
    linear_combination z j * hnorm
  -- Construct rectangular compression weights `A_wt k j = ‖W j k.castSucc‖ ^ 2`
  let A_wt : Fin m → Fin (m + 1) → ℝ := fun k j => ‖W j k.castSucc‖ ^ 2
  have hA_nn : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 ≤ A_wt k j := fun _ _ _ _ => sq_nonneg _
  have hA_row : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      ∑ j : Fin (m + 1), A_wt k j = 1 := by
    intro k _
    have h := congrFun (congrFun hW1 k.castSucc) k.castSucc
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (W j k.castSucc) * W j k.castSucc = ((‖W j k.castSucc‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]
    rw [hmul, Complex.ofReal_re]
  have hA_col : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      ∑ k : Fin m, A_wt k j = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    intro j _
    have h := congrFun (congrFun hW2 j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_castSucc] at h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
    have hterm : ∀ k : Fin m, (W j k.castSucc * star (W j k.castSucc)).re = A_wt k j := by
      intro k
      have hmul : W j k.castSucc * star (W j k.castSucc) = ((‖W j k.castSucc‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      rw [hmul, Complex.ofReal_re]
    have hlast_re : (W j (Fin.last m) * star (W j (Fin.last m))).re =
        (((m + 1 : ℕ) : ℝ))⁻¹ := by
      have hmul : W j (Fin.last m) * star (W j (Fin.last m)) =
          ((‖W j (Fin.last m)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
      rw [hmul, Complex.ofReal_re, hWlast j]
      dsimp [e_vec]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hm1_pos.le]
    simp_rw [hterm] at hre
    rw [hlast_re] at hre
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hgoal : (1 : ℝ) - (((m + 1 : ℕ) : ℝ))⁻¹ = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [hcast]
      field_simp [ne_of_gt (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
      ring
    linarith
  rw [hsum_eq]
  exact weighted_deviation_bound Finset.univ Finset.univ z (fun k => T k k) A_wt b
    ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) hA_nn hA_row hA_col (fun k _ => hT_diag k)

/-- **Lemma 2.1(a), second part**: Root centroid `∑ z_j = 0` and mean deviation
    `∑ ‖z_j - b‖ = n` imply `‖b‖ ≤ 1`. -/
theorem median_norm_le_one {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (b : ℂ)
    (hcent : ∑ j : Fin n, z j = 0)
    (hsum : ∑ j : Fin n, ‖z j - b‖ = (n : ℝ)) :
    ‖b‖ ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnb : (n : ℂ) * b = ∑ j : Fin n, (b - z j) := by
    rw [Finset.sum_sub_distrib, hcent, sub_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hle : (n : ℝ) * ‖b‖ ≤ (n : ℝ) := by
    calc (n : ℝ) * ‖b‖ = ‖(n : ℂ) * b‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ j : Fin n, (b - z j)‖ := by rw [hnb]
      _ ≤ ∑ j : Fin n, ‖b - z j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖z j - b‖ := Finset.sum_congr rfl fun j _ => norm_sub_rev b (z j)
      _ = (n : ℝ) := hsum
  nlinarith

end MalamudPereira

#print axioms matrix_unitary_schur
#print axioms compression_charpoly
#print axioms malamud_pereira_l1_majorization
#print axioms median_norm_le_one

/-! ### Section 2: Geometric Median Existence and Unconditional Lemma 2.1(b) Walsh Homotopy Bound

    Closes the existence of a global geometric median `b ∈ ℂ` by coercivity/compactness,
    and closes the full unconditional Walsh separated-root bound `r₁ ≤ (n + 1) / 2`
    via a homotopy connectedness + compactness argument without Rouché or contour integration. -/

section WalshHomotopyAndMedian

private lemma continuous_sum_finset {α ι M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : M)))
  | @insert a s ha ih =>
    have hsum : ∀ x, (∑ i ∈ insert a s, f i x) = f a x + ∑ i ∈ s, f i x :=
      fun x => Finset.sum_insert ha
    simp_rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every finite multiset of complex numbers admits a global geometric median `b ∈ ℂ`
    minimizing `w ↦ ∑ j ∈ S, ‖z j - w‖`. -/
theorem exists_geometric_median {ι : Type*} (S : Finset ι) (z : ι → ℂ) :
    ∃ b : ℂ, ∀ w : ℂ, (∑ j ∈ S, ‖z j - b‖) ≤ ∑ j ∈ S, ‖z j - w‖ := by
  classical
  by_cases hS : S.Nonempty
  · let f : ℂ → ℝ := fun w => ∑ j ∈ S, ‖z j - w‖
    have hf_cont : Continuous f :=
      continuous_sum_finset S (fun j w => ‖z j - w‖)
        fun _ _ => (continuous_const.sub continuous_id).norm
    have hf0_nn : 0 ≤ f 0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
    let R : ℝ := 2 * f 0
    have hR0 : 0 ≤ R := by dsimp [R]; linarith
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hne : (Metric.closedBall (0 : ℂ) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR0⟩
    obtain ⟨b, _, hb_min⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
    refine ⟨b, fun w => ?_⟩
    by_cases hw : ‖w‖ ≤ R
    · exact hb_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
    · push Not at hw
      have hfb0 : f b ≤ f 0 := hb_min (Metric.mem_closedBall_self hR0)
      have htri : ∀ j ∈ S, ‖w‖ - ‖z j‖ ≤ ‖z j - w‖ := fun j _ => by
        have h1 : ‖w‖ ≤ ‖w - z j‖ + ‖z j‖ := by
          calc ‖w‖ = ‖(w - z j) + z j‖ := by abel_nf
            _ ≤ ‖w - z j‖ + ‖z j‖ := norm_add_le _ _
        rw [norm_sub_rev] at h1
        linarith
      have hsum : (S.card : ℝ) * ‖w‖ - f 0 ≤ f w := by
        have h1 := Finset.sum_le_sum htri
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        have hf0_eq : ∑ j ∈ S, ‖z j‖ = f 0 := by
          dsimp [f]
          exact Finset.sum_congr rfl fun j _ => by simp
        linarith
      have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr hS
      have hmul : ‖w‖ ≤ (S.card : ℝ) * ‖w‖ := le_mul_of_one_le_left (norm_nonneg w) hcard
      dsimp [R] at hw
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨0, fun _ => by simp⟩

/-- Every monic complex polynomial of degree `m` factors into `m` linear factors. -/
private theorem exists_monic_prod_of_natDegree :
    ∀ (m : ℕ) (q : Polynomial ℂ), q.Monic → q.natDegree = m →
      ∃ ζ : Fin m → ℂ, q = ∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ k))
  | 0, q, hmon, hdeg => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hc : q.coeff 0 = 1 := by
      rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc, map_one]
  | m + 1, q, hmon, hdeg => by
    have hdeg_ne : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact fun h => Nat.succ_ne_zero m (WithBot.coe_inj.mp h)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hX : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
    have hq'_ne : q' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq'
      exact hmon.ne_zero hq'
    have hq'_mon : q'.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq'
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hX.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq'_deg : q'.natDegree = m := by
      have hnd := congrArg Polynomial.natDegree hq'
      rw [hdeg, Polynomial.natDegree_mul hX.ne_zero hq'_ne, Polynomial.natDegree_X_sub_C] at hnd
      omega
    obtain ⟨ζ', hζ'⟩ := exists_monic_prod_of_natDegree m q' hq'_mon hq'_deg
    refine ⟨Fin.cons r ζ', ?_⟩
    rw [Fin.prod_univ_succ, hq', hζ']
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma natDegree_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmon : (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))).Monic :=
      Polynomial.monic_prod_of_monic s _ fun j _ => Polynomial.monic_X_sub_C (f j)
    rw [Finset.prod_insert ha,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (f a)).ne_zero hmon.ne_zero,
      Polynomial.natDegree_X_sub_C, ih]
    simp [ha]
    omega

private lemma continuous_coeff_X_sub_C {α : Type*} [TopologicalSpace α]
    (g : α → ℂ) (hg : Continuous g) (k : ℕ) :
    Continuous (fun x => (Polynomial.X - Polynomial.C (g x)).coeff k) := by
  cases k with
  | zero => simpa using hg.neg
  | succ k =>
    cases k with
    | zero => simpa using (continuous_const : Continuous (fun _ : α => (1 : ℂ)))
    | succ k =>
      have hconst : ∀ x : α, (Polynomial.X - Polynomial.C (g x)).coeff (k + 2) = 0 := fun x => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      simp_rw [hconst]
      exact continuous_const

private lemma continuous_coeff_mul {α : Type*} [TopologicalSpace α]
    (p q : α → Polynomial ℂ)
    (hp : ∀ k : ℕ, Continuous (fun x => (p x).coeff k))
    (hq : ∀ k : ℕ, Continuous (fun x => (q x).coeff k)) (k : ℕ) :
    Continuous (fun x => (p x * q x).coeff k) := by
  simp_rw [Polynomial.coeff_mul]
  exact continuous_sum_finset _ (fun (ab : ℕ × ℕ) x => (p x).coeff ab.1 * (q x).coeff ab.2)
    fun ab _ => (hp ab.1).mul (hq ab.2)

private lemma continuous_coeff_prod {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (f : ι → α → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ k : ℕ, Continuous (fun x => (f i x).coeff k)) :
    ∀ k : ℕ, Continuous (fun x => (∏ i ∈ s, f i x).coeff k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using (continuous_const : Continuous (fun _ : α => (1 : Polynomial ℂ).coeff k))
  | @insert a s ha ih =>
    intro k
    have hprod : ∀ x, (∏ i ∈ insert a s, f i x) = f a x * ∏ i ∈ s, f i x :=
      fun x => Finset.prod_insert ha
    simp_rw [hprod]
    exact continuous_coeff_mul (f a) (fun x => ∏ i ∈ s, f i x)
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) k

private noncomputable def walshHomotopyPoly {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    Polynomial ℂ :=
  (Polynomial.X - Polynomial.C a) *
    ∏ j : Fin m, (Polynomial.X - Polynomial.C (b + (t : ℂ) * (z j - b)))

private lemma walshHomotopyPoly_monic {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    (walshHomotopyPoly a b z t).Monic :=
  (Polynomial.monic_X_sub_C a).mul
    (Polynomial.monic_prod_of_monic Finset.univ _ fun j _ =>
      Polynomial.monic_X_sub_C (b + (t : ℂ) * (z j - b)))

private lemma walshHomotopyPoly_natDegree {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    (walshHomotopyPoly a b z t).natDegree = m + 1 := by
  have hprod_mon :
      (∏ j : Fin m, (Polynomial.X - Polynomial.C (b + (t : ℂ) * (z j - b)))).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ => Polynomial.monic_X_sub_C _
  unfold walshHomotopyPoly
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hprod_mon.ne_zero,
    Polynomial.natDegree_X_sub_C, natDegree_prod_X_sub_C, Finset.card_univ, Fintype.card_fin]
  omega

private lemma walshHomotopyPoly_deriv_natDegree {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    (walshHomotopyPoly a b z t).derivative.natDegree = m := by
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Polynomial.coeff_derivative]
    have hlt : (walshHomotopyPoly a b z t).natDegree < k + 1 := by
      rw [walshHomotopyPoly_natDegree]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_derivative, ← walshHomotopyPoly_natDegree a b z t,
      Polynomial.coeff_natDegree, (walshHomotopyPoly_monic a b z t).leadingCoeff, one_mul]
    exact hm1_ne

private lemma walshHomotopyPoly_coeff_continuous {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (k : ℕ) :
    Continuous (fun t : ℝ => (walshHomotopyPoly a b z t).coeff k) := by
  unfold walshHomotopyPoly
  exact continuous_coeff_mul (fun _ : ℝ => Polynomial.X - Polynomial.C a)
    (fun t : ℝ => ∏ j : Fin m, (Polynomial.X - Polynomial.C (b + (t : ℂ) * (z j - b))))
    (continuous_coeff_X_sub_C (fun _ : ℝ => a) continuous_const)
    (continuous_coeff_prod Finset.univ
      (fun j (t : ℝ) => Polynomial.X - Polynomial.C (b + (t : ℂ) * (z j - b)))
      (fun j _ => continuous_coeff_X_sub_C (fun t : ℝ => b + (t : ℂ) * (z j - b))
        ((Complex.continuous_ofReal.mul_const (z j - b)).const_add b))) k

private lemma walshHomotopyPoly_root_dichotomy {m : ℕ} (hm : 0 < m)
    (a b : ℂ) (z : Fin m → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hz : ∀ j : Fin m, ‖z j - b‖ ≤ R) (ha_out : R < ‖a - b‖)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {w : ℂ}
    (hw : (walshHomotopyPoly a b z t).derivative.eval w = 0) :
    w ∈ Metric.closedBall b R ∨
      ‖((m : ℂ) + 1) * w - (m : ℂ) * a - b‖ ≤ R := by
  by_cases hw1 : w ∈ Metric.closedBall b R
  · exact Or.inl hw1
  · right
    rw [Metric.mem_closedBall, dist_eq_norm] at hw1
    push Not at hw1
    let zt : Fin m → ℂ := fun j => b + (t : ℂ) * (z j - b)
    have hzt_ball : ∀ j : Fin m, ‖zt j - b‖ ≤ R := fun j => by
      dsimp [zt]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z j - b‖ ≤ 1 * R := mul_le_mul ht.2 (hz j) (norm_nonneg _) zero_le_one
        _ = R := one_mul R
    have hne_z : ∀ j : Fin m, w ≠ zt j := fun j hEq => by
      have := hzt_ball j
      rw [← hEq] at this
      linarith
    have hderiv_eval : (walshHomotopyPoly a b z t).derivative.eval w =
        (∏ j : Fin m, (w - zt j)) +
        (w - a) * ∑ i : Fin m, ∏ j ∈ Finset.univ.erase i, (w - zt j) := by
      unfold walshHomotopyPoly
      rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one, one_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        eval_root_product, eval_derivative_root_product]
    have hne_a : w ≠ a := by
      intro hEq
      rw [hEq] at hw hderiv_eval
      rw [sub_self, zero_mul, add_zero] at hderiv_eval
      rw [hderiv_eval, Finset.prod_eq_zero_iff] at hw
      obtain ⟨j, _, hj⟩ := hw
      have hEqj : a = zt j := sub_eq_zero.mp hj
      have hle := hzt_ball j
      rw [← hEqj] at hle
      linarith
    let q : Fin m → ℂ := fun j => (w - zt j)⁻¹
    have hq_disk : ∀ j ∈ (Finset.univ : Finset (Fin m)), ‖1 - (w - b) * q j‖ ≤ R * ‖q j‖ := by
      intro j _
      have hne : w - zt j ≠ 0 := sub_ne_zero.mpr (hne_z j)
      have hid : (1 : ℂ) - (w - b) * q j = (b - zt j) * q j := by
        dsimp [q]
        field_simp [hne]
        ring
      rw [hid, norm_mul, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hzt_ball j) (norm_nonneg _)
    have hP_ne : (∏ j : Fin m, (w - zt j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hne_z j)
    have hcrit_eq : ∑ j : Fin m, q j = -1 / (w - a) := by
      have hterm : ∀ i : Fin m,
          (∏ j ∈ Finset.univ.erase i, (w - zt j)) = (∏ j : Fin m, (w - zt j)) * q i := by
        intro i
        have hmul := Finset.mul_prod_erase Finset.univ (fun j => w - zt j) (Finset.mem_univ i)
        have hne : w - zt i ≠ 0 := sub_ne_zero.mpr (hne_z i)
        dsimp [q]
        rw [← hmul]
        field_simp [hne]
      simp_rw [hterm, ← Finset.mul_sum] at hderiv_eval
      have hfac : (∏ j : Fin m, (w - zt j)) * (1 + (w - a) * ∑ i : Fin m, q i) = 0 := by
        linear_combination hw - hderiv_eval
      have h0 : 1 + (w - a) * ∑ i : Fin m, q i = 0 :=
        (mul_eq_zero.mp hfac).resolve_left hP_ne
      have hwa : w - a ≠ 0 := sub_ne_zero.mpr hne_a
      field_simp [hwa]
      linear_combination h0
    have hS_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hwalsh := walsh_disk_inclusion Finset.univ q a b w R hS_ne hR hw1 hne_a hq_disk hcrit_eq
    rwa [Finset.card_univ, Fintype.card_fin] at hwalsh

private lemma walshHomotopyPoly_S_in_closed {m : ℕ} (a b : ℂ) (z : Fin m → ℂ)
    (ζ₀ : ℂ) (r₂ : ℝ) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) 1 |
      ∃ w ∈ Metric.closedBall ζ₀ r₂, (walshHomotopyPoly a b z t).derivative.eval w = 0} := by
  have hcont_eval : Continuous (fun p : ℝ × ℂ => (walshHomotopyPoly a b z p.1).derivative.eval p.2) := by
    have heval : ∀ p : ℝ × ℂ,
        (walshHomotopyPoly a b z p.1).derivative.eval p.2 =
          ∑ k ∈ Finset.range (m + 1), (walshHomotopyPoly a b z p.1).derivative.coeff k * p.2 ^ k :=
      fun p => Polynomial.eval_eq_sum_range'
        (lt_of_eq_of_lt (walshHomotopyPoly_deriv_natDegree a b z p.1) (Nat.lt_succ_self m)) p.2
    simp_rw [heval, Polynomial.coeff_derivative]
    exact continuous_sum_finset (Finset.range (m + 1))
      (fun k (p : ℝ × ℂ) =>
        (walshHomotopyPoly a b z p.1).coeff (k + 1) * ((k : ℂ) + 1) * p.2 ^ k)
      fun k _ =>
        (((walshHomotopyPoly_coeff_continuous a b z (k + 1)).comp continuous_fst).mul_const
          ((k : ℂ) + 1)).mul (continuous_snd.pow k)
  let K_in : Set (ℝ × ℂ) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall ζ₀ r₂) ∩
      {p : ℝ × ℂ | (walshHomotopyPoly a b z p.1).derivative.eval p.2 = 0}
  have hK_closed : IsClosed K_in :=
    (isClosed_Icc.prod Metric.isClosed_closedBall).inter (isClosed_eq hcont_eval continuous_const)
  have hK_comp : IsCompact K_in :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset hK_closed
      Set.inter_subset_left
  have hEq : {t ∈ Set.Icc (0 : ℝ) 1 |
      ∃ w ∈ Metric.closedBall ζ₀ r₂, (walshHomotopyPoly a b z t).derivative.eval w = 0} =
      Prod.fst '' K_in := by
    ext t
    constructor
    · rintro ⟨ht, w, hw2, hzero⟩
      exact ⟨(t, w), ⟨⟨ht, hw2⟩, hzero⟩, rfl⟩
    · rintro ⟨⟨t', w⟩, ⟨⟨ht', hw2⟩, hzero⟩, rfl⟩
      exact ⟨ht', w, hw2, hzero⟩
  rw [hEq]
  exact (hK_comp.image continuous_fst).isClosed

private noncomputable def walshNormDeriv {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    Polynomial ℂ :=
  Polynomial.C (((m : ℂ) + 1)⁻¹) * (walshHomotopyPoly a b z t).derivative

private lemma walshNormDeriv_natDegree {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    (walshNormDeriv a b z t).natDegree = m := by
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold walshNormDeriv
    rw [Polynomial.coeff_C_mul]
    have hlt : (walshHomotopyPoly a b z t).derivative.natDegree < k := by
      rw [walshHomotopyPoly_deriv_natDegree]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    unfold walshNormDeriv
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      ← walshHomotopyPoly_natDegree a b z t, Polynomial.coeff_natDegree,
      (walshHomotopyPoly_monic a b z t).leadingCoeff, one_mul, inv_mul_cancel₀ hm1_ne]
    exact one_ne_zero

private lemma walshNormDeriv_monic {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (t : ℝ) :
    (walshNormDeriv a b z t).Monic := by
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  change (walshNormDeriv a b z t).coeff (walshNormDeriv a b z t).natDegree = 1
  rw [walshNormDeriv_natDegree a b z t]
  unfold walshNormDeriv
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
    ← walshHomotopyPoly_natDegree a b z t, Polynomial.coeff_natDegree,
    (walshHomotopyPoly_monic a b z t).leadingCoeff, one_mul, inv_mul_cancel₀ hm1_ne]

private lemma walshNormDeriv_coeff_continuous {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (k : ℕ) :
    Continuous (fun t : ℝ => (walshNormDeriv a b z t).coeff k) := by
  unfold walshNormDeriv
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
  exact ((walshHomotopyPoly_coeff_continuous a b z (k + 1)).mul_const
    ((k : ℂ) + 1)).const_mul (((m : ℂ) + 1)⁻¹)

private lemma monic_prod_coeff_continuous (m : ℕ) (k : ℕ) :
    Continuous (fun ζ : Fin m → ℂ =>
      (∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ j))).coeff k) :=
  continuous_coeff_prod Finset.univ
    (fun j (ζ : Fin m → ℂ) => Polynomial.X - Polynomial.C (ζ j))
    (fun j _ => continuous_coeff_X_sub_C (fun ζ : Fin m → ℂ => ζ j) (continuous_apply j)) k

private lemma walshHomotopyPoly_S_out_closed {m : ℕ} (a b : ℂ) (z : Fin m → ℂ) (R : ℝ)
    (hR : 0 ≤ R) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) 1 |
      ∀ w : ℂ, (walshHomotopyPoly a b z t).derivative.eval w = 0 →
        w ∈ Metric.closedBall b R} := by
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne'
  have hQt_deg := walshNormDeriv_natDegree a b z
  have hQt_mon := walshNormDeriv_monic a b z
  have hQt_eval_zero : ∀ t w, (walshNormDeriv a b z t).eval w = 0 ↔
      (walshHomotopyPoly a b z t).derivative.eval w = 0 := fun t w => by
    unfold walshNormDeriv
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (inv_ne_zero hm1_ne), fun h => Or.inr h⟩
  have hball_iff : ∀ ζ : Fin m → ℂ,
      ζ ∈ Metric.closedBall (fun _ : Fin m => b) R ↔ ∀ j : Fin m, ζ j ∈ Metric.closedBall b R := by
    intro ζ
    simp only [Metric.mem_closedBall, dist_eq_norm]
    exact pi_norm_le_iff_of_nonneg hR
  let K_out : Set (ℝ × (Fin m → ℂ)) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (fun _ : Fin m => b) R) ∩
      ⋂ d : Fin m, {p : ℝ × (Fin m → ℂ) |
        (walshNormDeriv a b z p.1).coeff d.val =
          (∏ j : Fin m, (Polynomial.X - Polynomial.C (p.2 j))).coeff d.val}
  have hK_closed : IsClosed K_out :=
    (isClosed_Icc.prod Metric.isClosed_closedBall).inter
      (isClosed_iInter fun d =>
        isClosed_eq ((walshNormDeriv_coeff_continuous a b z d.val).comp continuous_fst)
          ((monic_prod_coeff_continuous m d.val).comp continuous_snd))
  have hK_comp : IsCompact K_out :=
    (isCompact_Icc.prod (isCompact_closedBall (fun _ : Fin m => b) R)).of_isClosed_subset
      hK_closed Set.inter_subset_left
  have hEq : {t ∈ Set.Icc (0 : ℝ) 1 |
      ∀ w : ℂ, (walshHomotopyPoly a b z t).derivative.eval w = 0 →
        w ∈ Metric.closedBall b R} = Prod.fst '' K_out := by
    ext t
    constructor
    · rintro ⟨ht, hall⟩
      obtain ⟨ζ, hζ⟩ := exists_monic_prod_of_natDegree m (walshNormDeriv a b z t)
        (hQt_mon t) (hQt_deg t)
      refine ⟨(t, ζ), ⟨⟨ht, (hball_iff ζ).mpr fun j => ?_⟩, ?_⟩, rfl⟩
      · apply hall (ζ j)
        rw [← hQt_eval_zero, hζ, eval_root_product]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      · rw [Set.mem_iInter]
        intro d
        exact congrArg (fun p : Polynomial ℂ => p.coeff d.val) hζ
    · rintro ⟨⟨t', ζ⟩, ⟨⟨ht', hζ1⟩, hcoeff⟩, rfl⟩
      refine ⟨ht', fun w hw => ?_⟩
      let Rpoly : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (ζ j))
      have hR_mon : Rpoly.Monic :=
        Polynomial.monic_prod_of_monic Finset.univ _ fun j _ => Polynomial.monic_X_sub_C (ζ j)
      have hR_deg : Rpoly.natDegree = m := by
        dsimp [Rpoly]
        rw [natDegree_prod_X_sub_C, Finset.card_univ, Fintype.card_fin]
      have hpoly_eq : walshNormDeriv a b z t' = Rpoly := by
        ext k
        by_cases hk : k < m
        · exact Set.mem_iInter.mp hcoeff ⟨k, hk⟩
        · by_cases hkm : k = m
          · rw [hkm]
            calc (walshNormDeriv a b z t').coeff m
                = (walshNormDeriv a b z t').coeff (walshNormDeriv a b z t').natDegree := by
                  rw [hQt_deg t']
              _ = 1 := (hQt_mon t').leadingCoeff
              _ = Rpoly.coeff Rpoly.natDegree := hR_mon.leadingCoeff.symm
              _ = Rpoly.coeff m := by rw [hR_deg]
          · have hgt : m < k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQt_deg t']; exact hgt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hR_deg]; exact hgt)]
      have hReval : Rpoly.eval w = 0 := by
        rw [← hpoly_eq, hQt_eval_zero]
        exact hw
      rw [show Rpoly.eval w = ∏ j : Fin m, (w - ζ j) from eval_root_product _ _ _,
        Finset.prod_eq_zero_iff] at hReval
      obtain ⟨j, _, hj⟩ := hReval
      rw [sub_eq_zero.mp hj]
      exact (hball_iff ζ).mp hζ1 j
  rw [hEq]
  exact (hK_comp.image continuous_fst).isClosed

/-- **Walsh Two-Disk Critical Point Existence**:
    If `a` is separated from `m ≥ 1` roots `z₁, …, zₘ ∈ closedBall b R` by
    `(m + 2) * R < m * ‖a - b‖`, then `(X - a) ∏ (X - z_j)` has a critical point `ζ`
    inside the Walsh disk `‖(m + 1) * ζ - m * a - b‖ ≤ R`. -/
theorem walsh_two_disk_critical_point {m : ℕ} (hm : 0 < m)
    (a b : ℂ) (z : Fin m → ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hz : ∀ j : Fin m, ‖z j - b‖ ≤ R)
    (hsep : ((m : ℝ) + 2) * R < (m : ℝ) * ‖a - b‖) :
    ∃ ζ : ℂ,
      ((Polynomial.X - Polynomial.C a) *
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))).derivative.eval ζ = 0 ∧
      ‖((m : ℂ) + 1) * ζ - (m : ℂ) * a - b‖ ≤ R := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast ne_of_gt hm1_pos
  have ha_out : R < ‖a - b‖ := by nlinarith
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let D₁ : Set ℂ := Metric.closedBall b R
  let ζ₀ : ℂ := ((m : ℂ) * a + b) / ((m : ℂ) + 1)
  let D₂ : Set ℂ := Metric.closedBall ζ₀ (R / ((m : ℝ) + 1))
  have hD₂_iff : ∀ w : ℂ, w ∈ D₂ ↔ ‖((m : ℂ) + 1) * w - (m : ℂ) * a - b‖ ≤ R := by
    intro w
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : w - ζ₀ = (((m : ℂ) + 1) * w - (m : ℂ) * a - b) / ((m : ℂ) + 1) := by
      dsimp [ζ₀]
      field_simp [hm1_ne]
      ring
    rw [hsub, norm_div]
    have hnorm_m1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hm1_pos.le]
    rw [hnorm_m1, div_le_div_iff_of_pos_right hm1_pos]
  have hD_disj : ∀ w : ℂ, w ∈ D₁ → w ∈ D₂ → False := by
    intro w hw1 hw2
    rw [Metric.mem_closedBall, dist_eq_norm] at hw1 hw2
    have hdiff : ζ₀ - b = ((m : ℂ) * (a - b)) / ((m : ℂ) + 1) := by
      dsimp [ζ₀]
      field_simp [hm1_ne]
      ring
    have hnorm_diff : ‖ζ₀ - b‖ = (m : ℝ) * ‖a - b‖ / ((m : ℝ) + 1) := by
      rw [hdiff, norm_div, norm_mul, Complex.norm_natCast]
      have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hm1_pos.le]
    have htri : ‖ζ₀ - b‖ ≤ ‖w - ζ₀‖ + ‖w - b‖ := by
      calc ‖ζ₀ - b‖ = ‖(ζ₀ - w) + (w - b)‖ := by abel_nf
        _ ≤ ‖ζ₀ - w‖ + ‖w - b‖ := norm_add_le _ _
        _ = ‖w - ζ₀‖ + ‖w - b‖ := by rw [norm_sub_rev]
    have hle : (m : ℝ) * ‖a - b‖ / ((m : ℝ) + 1) ≤ R / ((m : ℝ) + 1) + R := by linarith
    have hle' : (m : ℝ) * ‖a - b‖ ≤ ((m : ℝ) + 2) * R := by
      have hmul := mul_le_mul_of_nonneg_right hle hm1_pos.le
      have hL : (m : ℝ) * ‖a - b‖ / ((m : ℝ) + 1) * ((m : ℝ) + 1) = (m : ℝ) * ‖a - b‖ :=
        div_mul_cancel₀ _ (ne_of_gt hm1_pos)
      have hR' : (R / ((m : ℝ) + 1) + R) * ((m : ℝ) + 1) = ((m : ℝ) + 2) * R := by
        field_simp [ne_of_gt hm1_pos]
        ring
      linarith
    linarith
  let S_in : Set ℝ := {t ∈ I | ∃ w ∈ D₂, (walshHomotopyPoly a b z t).derivative.eval w = 0}
  let S_out : Set ℝ := {t ∈ I | ∀ w : ℂ, (walshHomotopyPoly a b z t).derivative.eval w = 0 → w ∈ D₁}
  have hS_in_closed : IsClosed S_in := walshHomotopyPoly_S_in_closed a b z ζ₀ (R / ((m : ℝ) + 1))
  have hS_out_closed : IsClosed S_out := walshHomotopyPoly_S_out_closed a b z R hR
  have h0_in : (0 : ℝ) ∈ S_in := by
    refine ⟨⟨le_refl 0, zero_le_one⟩, ζ₀, Metric.mem_closedBall_self (by positivity), ?_⟩
    have hP0 : walshHomotopyPoly a b z 0 =
        (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ^ m := by
      unfold walshHomotopyPoly
      simp [Finset.prod_const]
    rw [hP0, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, mul_one]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (ζ₀ - b) ^ m = (ζ₀ - b) ^ (m - 1) * (ζ₀ - b) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hm), pow_succ]
    rw [hpow]
    have hlin : (ζ₀ - b) + (ζ₀ - a) * (m : ℂ) = 0 := by
      dsimp [ζ₀]
      field_simp [hm1_ne]
      ring
    linear_combination (ζ₀ - b) ^ (m - 1) * hlin
  have h1_in : (1 : ℝ) ∈ S_in := by
    by_contra h1_not
    have hconn : IsPreconnected I := (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
    have hdisj : ∀ t, t ∈ S_in → t ∈ S_out → False := fun t hin hout => by
      obtain ⟨_, w, hw2, hzero⟩ := hin
      exact hD_disj w (hout.2 w hzero) hw2
    have hsub_compl : I ⊆ S_inᶜ ∪ S_outᶜ := by
      intro t _
      by_cases ht : t ∈ S_in
      · exact Or.inr (fun hout => hdisj t ht hout)
      · exact Or.inl ht
    have hne1 : (I ∩ S_inᶜ).Nonempty := ⟨1, ⟨zero_le_one, le_refl 1⟩, h1_not⟩
    have hne2 : (I ∩ S_outᶜ).Nonempty :=
      ⟨0, ⟨le_refl 0, zero_le_one⟩, fun h0_out => hdisj 0 h0_in h0_out⟩
    obtain ⟨t, htI, ht_not_in, ht_not_out⟩ :=
      hconn S_inᶜ S_outᶜ hS_in_closed.isOpen_compl hS_out_closed.isOpen_compl
        hsub_compl hne1 hne2
    apply ht_not_out
    refine ⟨htI, fun w hw => ?_⟩
    rcases walshHomotopyPoly_root_dichotomy hm a b z R hR hz ha_out htI hw with hw1 | hw2
    · exact hw1
    · exact False.elim (ht_not_in ⟨htI, w, (hD₂_iff w).mpr hw2, hw⟩)
  obtain ⟨_, ζ, hζ2, hζ_zero⟩ := h1_in
  have hP1 : walshHomotopyPoly a b z 1 =
      (Polynomial.X - Polynomial.C a) * ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j)) := by
    unfold walshHomotopyPoly
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [add_sub_cancel]
  rw [hP1] at hζ_zero
  exact ⟨ζ, hζ_zero, (hD₂_iff ζ).mp hζ2⟩

/-- **Section 2 Lemma 2.1(b) (Unconditional Walsh Separated-Root Bound)**:
    If `a` and `z₁, …, zₘ` (`m ≥ 1`, degree `n = m + 1`) satisfy
    `‖a - b‖ + ∑ ‖z_j - b‖ = n` and every critical point `ζ` of
    `P(X) = (X - a) ∏ (X - z_j)` satisfies `‖ζ - a‖ > 1`, then `‖a - b‖ ≤ (n + 1) / 2`. -/
theorem walsh_separated_r_bound {m : ℕ} (hm : 0 < m)
    (a b : ℂ) (z : Fin m → ℂ)
    (hsum : ‖a - b‖ + ∑ j : Fin m, ‖z j - b‖ = (m : ℝ) + 1)
    (hcrit : ∀ ζ : ℂ,
      ((Polynomial.X - Polynomial.C a) *
        ∏ j : Fin m, (Polynomial.X - Polynomial.C (z j))).derivative.eval ζ = 0 →
      1 < ‖ζ - a‖) :
    ‖a - b‖ ≤ ((m : ℝ) + 2) / 2 := by
  by_contra! hgt
  let R : ℝ := ∑ j : Fin m, ‖z j - b‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hz : ∀ j : Fin m, ‖z j - b‖ ≤ R := fun j =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsep : ((m : ℝ) + 2) * R < (m : ℝ) * ‖a - b‖ := by
    have hReq : R = (m : ℝ) + 1 - ‖a - b‖ := by dsimp [R]; linarith
    rw [hReq]
    nlinarith
  obtain ⟨ζ, hζ_zero, hζ_disk⟩ := walsh_two_disk_critical_point hm a b z R hR hz hsep
  have hnorm_m1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg hm1_pos.le]
  have hdist : ((m : ℝ) + 1) * ‖ζ - a‖ ≤ (m : ℝ) + 1 := by
    have hEq : ((m : ℂ) + 1) * (ζ - a) =
        (((m : ℂ) + 1) * ζ - (m : ℂ) * a - b) + (b - a) := by ring
    calc ((m : ℝ) + 1) * ‖ζ - a‖
        = ‖((m : ℂ) + 1) * (ζ - a)‖ := by rw [norm_mul, hnorm_m1]
      _ = ‖(((m : ℂ) + 1) * ζ - (m : ℂ) * a - b) + (b - a)‖ := by rw [hEq]
      _ ≤ ‖((m : ℂ) + 1) * ζ - (m : ℂ) * a - b‖ + ‖b - a‖ := norm_add_le _ _
      _ = ‖((m : ℂ) + 1) * ζ - (m : ℂ) * a - b‖ + ‖a - b‖ := by rw [norm_sub_rev b a]
      _ ≤ R + ‖a - b‖ := by linarith
      _ = (m : ℝ) + 1 := by dsimp [R]; linarith
  have hle1 : ‖ζ - a‖ ≤ 1 := by nlinarith
  linarith [hcrit ζ hζ_zero]

end WalshHomotopyAndMedian

#print axioms exists_geometric_median
#print axioms walsh_two_disk_critical_point
#print axioms walsh_separated_r_bound

/-! ### Section 2: Mean Deviation, Affine Normalization, and Complete Lemma 2.1(a)–(f)

We define the $L^1$ mean deviation $\sigma_1(z)$ of a finite complex root tuple, prove
$\sigma_1 \le \sigma_p$ for all $1 \le p \le \infty$, construct the normalized counterexample
`NormalizedCounterexample` from any polynomial violating Borcea's $p = 1$ conjecture, and
package all parts of Lemma 2.1(a)–(f) unconditionally on `NormalizedCounterexample`.
-/

section NormalizationAndLemma21

/-- The $L^1$ mean deviation $\sigma_1$ of a root tuple `z : Fin n → ℂ`. -/
noncomputable def meanDeviation {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ⨅ w : ℂ, (∑ j : Fin n, ‖z j - w‖) / (n : ℝ)

/-- At any geometric median `b`, `meanDeviation z` equals `(∑ j, ‖z j - b‖) / n`. -/
theorem meanDeviation_eq_of_median {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (b : ℂ)
    (hb : ∀ w : ℂ, ∑ j : Fin n, ‖z j - b‖ ≤ ∑ j : Fin n, ‖z j - w‖) :
    meanDeviation z = (∑ j : Fin n, ‖z j - b‖) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · refine ciInf_le ⟨0, ?_⟩ b
    rintro _ ⟨w, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn_pos.le
  · refine le_ciInf fun w => div_le_div_of_nonneg_right (hb w) hn_pos.le

/-- Monotonicity of normalized $\ell^p$ norms ($1 \le p < \infty$):
    $\sigma_1(z) \le (\frac{1}{n} \sum_j \|z_j - w\|^p)^{1/p}$ for every $w \in \mathbb{C}$. -/
theorem meanDeviation_le_p_variance {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (w : ℂ) {p : ℝ} (hp : 1 ≤ p) :
    meanDeviation z ≤ ((∑ j : Fin n, ‖z j - w‖ ^ p) / (n : ℝ)) ^ (1 / p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp_pos : (0 : ℝ) < p := by linarith
  have hle_w : meanDeviation z ≤ (∑ j : Fin n, ‖z j - w‖) / (n : ℝ) := by
    refine ciInf_le ⟨0, ?_⟩ w
    rintro _ ⟨u, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn_pos.le
  refine hle_w.trans ?_
  set c : ℝ := (∑ j : Fin n, ‖z j - w‖) / (n : ℝ)
  have hc_nn : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn_pos.le
  by_cases hc0 : c = 0
  · rw [hc0]
    exact Real.rpow_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hn_pos.le) _
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hinv_le : 1 / p ≤ 1 := by
      rw [div_le_one hp_pos]
      exact hp
    have hq_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr hinv_le
    have hpoint : ∀ j : Fin n,
        ‖z j - w‖ / c ≤ (1 / p) * (‖z j - w‖ / c) ^ p + (1 - 1 / p) := by
      intro j
      set t : ℝ := ‖z j - w‖ / c
      have ht_nn : 0 ≤ t := div_nonneg (norm_nonneg _) hc_pos.le
      by_cases ht0 : t = 0
      · rw [ht0, Real.zero_rpow hp_pos.ne', mul_zero, zero_add]
        exact hq_nn
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        set A : ℝ := (1 / p) * t ^ p + (1 - 1 / p)
        have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
        have hA_pos : 0 < A := by
          have h1 : 0 < (1 / p) * t ^ p := mul_pos (div_pos one_pos hp_pos) htp_pos
          linarith
        have h1 : Real.log (t ^ p / A) ≤ t ^ p / A - 1 :=
          Real.log_le_sub_one_of_pos (div_pos htp_pos hA_pos)
        have h2 : Real.log (1 / A) ≤ 1 / A - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos hA_pos)
        have hcomb : (1 / p) * Real.log (t ^ p / A) + (1 - 1 / p) * Real.log (1 / A) ≤
            (1 / p) * (t ^ p / A - 1) + (1 - 1 / p) * (1 / A - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 hq_nn)
        have hLHS : (1 / p) * Real.log (t ^ p / A) + (1 - 1 / p) * Real.log (1 / A) =
            Real.log (t / A) := by
          rw [Real.log_div htp_pos.ne' hA_pos.ne', Real.log_div one_ne_zero hA_pos.ne',
            Real.log_div ht_pos.ne' hA_pos.ne', Real.log_rpow ht_pos, Real.log_one]
          field_simp [hp_pos.ne']
          ring
        have hRHS : (1 / p) * (t ^ p / A - 1) + (1 - 1 / p) * (1 / A - 1) = 0 := by
          field_simp [hA_pos.ne', hp_pos.ne']
          have hA_eq : t ^ p + (p - 1) = p * A := by
            dsimp [A]
            field_simp [hp_pos.ne']
          linarith
        rw [hLHS, hRHS] at hcomb
        have hexp := Real.exp_le_exp.mpr hcomb
        rw [Real.exp_log (div_pos ht_pos hA_pos), Real.exp_zero] at hexp
        exact (div_le_one hA_pos).mp hexp
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpoint j
    have hLHS_sum : ∑ j : Fin n, ‖z j - w‖ / c = (n : ℝ) := by
      rw [← Finset.sum_div]
      have hsc : ∑ j : Fin n, ‖z j - w‖ = (n : ℝ) * c := by
        dsimp [c]
        exact (mul_div_cancel₀ _ hn_pos.ne').symm
      rw [hsc, mul_div_cancel_right₀ _ hc_pos.ne']
    have hRHS_sum : ∑ j : Fin n, ((1 / p) * (‖z j - w‖ / c) ^ p + (1 - 1 / p)) =
        (1 / p) * ((∑ j : Fin n, ‖z j - w‖ ^ p) / c ^ p) + (n : ℝ) * (1 - 1 / p) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      congr 2
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => Real.div_rpow (norm_nonneg _) hc_pos.le p
    rw [hLHS_sum, hRHS_sum] at hsum_le
    have hstep : (1 / p) * (n : ℝ) ≤
        (1 / p) * ((∑ j : Fin n, ‖z j - w‖ ^ p) / c ^ p) := by linarith
    have hstep2 : (n : ℝ) ≤ (∑ j : Fin n, ‖z j - w‖ ^ p) / c ^ p :=
      le_of_mul_le_mul_left hstep (div_pos one_pos hp_pos)
    have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc_pos p
    have hcp_le : c ^ p ≤ (∑ j : Fin n, ‖z j - w‖ ^ p) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul := (le_div_iff₀ hcp_pos).mp hstep2
      linarith
    have hrpow := Real.rpow_le_rpow hcp_pos.le hcp_le (by positivity : (0 : ℝ) ≤ 1 / p)
    have hid : (c ^ p) ^ (1 / p) = c := by
      rw [one_div, Real.rpow_rpow_inv hc_nn hp_pos.ne']
    rwa [hid] at hrpow

/-- Monotonicity for $p = \infty$ (Sendov radius):
    if `∀ j, ‖z j - w‖ ≤ R`, then `meanDeviation z ≤ R`. -/
theorem meanDeviation_le_inf_variance {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (w : ℂ) {R : ℝ} (hR : ∀ j : Fin n, ‖z j - w‖ ≤ R) :
    meanDeviation z ≤ R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle_w : meanDeviation z ≤ (∑ j : Fin n, ‖z j - w‖) / (n : ℝ) := by
    refine ciInf_le ⟨0, ?_⟩ w
    rintro _ ⟨u, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn_pos.le
  refine hle_w.trans ?_
  rw [div_le_iff₀ hn_pos]
  calc ∑ j : Fin n, ‖z j - w‖ ≤ ∑ _j : Fin n, R := Finset.sum_le_sum fun j _ => hR j
    _ = (n : ℝ) * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = R * (n : ℝ) := mul_comm _ _

/-- Vieta's formula for the second-highest coefficient of `∏ i ∈ s, (X - C (f i))`. -/
private lemma coeff_sub_one_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) (hs : s.Nonempty) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff (s.card - 1) = -∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    by_cases hs' : s.Nonempty
    · set P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))
      have hP_mon : P.Monic :=
        Polynomial.monic_prod_of_monic s _ fun i _ => Polynomial.monic_X_sub_C (f i)
      have hP_deg : P.natDegree = s.card := natDegree_prod_X_sub_C s f
      have hP_lead : P.coeff s.card = 1 := by rw [← hP_deg]; exact hP_mon.leadingCoeff
      have hP_prev : P.coeff (s.card - 1) = -∑ i ∈ s, f i := ih hs'
      have hcard_pos : 0 < s.card := Finset.card_pos.mpr hs'
      have hmul : (Polynomial.X - Polynomial.C (f a)) * P =
          Polynomial.X * P - Polynomial.C (f a) * P := sub_mul _ _ _
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hP_lead, mul_one]
      have hXcoeff : (Polynomial.X * P).coeff s.card = P.coeff (s.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard_pos]
        exact Polynomial.coeff_X_mul P (s.card - 1)
      rw [hXcoeff, hP_prev]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simp [Polynomial.coeff_X, Polynomial.coeff_C]

/-- AM–GM product bound in squared-mean form:
    `∏ k : Fin m, a k ≤ ((∑ k : Fin m, (a k) ^ 2) / m) ^ ((m : ℝ) / 2)`. -/
private lemma prod_le_mean_sq_rpow {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (ha : ∀ k : Fin m, 0 ≤ a k) :
    ∏ k : Fin m, a k ≤ ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (m : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr hm_pos.le
  have hw_sum : ∑ _k ∈ (Finset.univ : Finset (Fin m)), (m : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_pos.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (m : ℝ)⁻¹)
    (fun k => (a k) ^ 2) hw_nn hw_sum (fun k _ => sq_nonneg (a k))
  have hRHS : ∑ k : Fin m, (m : ℝ)⁻¹ * (a k) ^ 2 = (∑ k : Fin m, (a k) ^ 2) / (m : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hRHS] at hgm
  have hgm_nn : 0 ≤ ∏ k : Fin m, ((a k) ^ 2) ^ ((m : ℝ)⁻¹) :=
    Finset.prod_nonneg fun k _ => Real.rpow_nonneg (sq_nonneg (a k)) _
  have hpow := pow_le_pow_left₀ hgm_nn hgm m
  have hLHS_pow : (∏ k : Fin m, ((a k) ^ 2) ^ ((m : ℝ)⁻¹)) ^ m = (∏ k : Fin m, a k) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg (a k)), inv_mul_cancel₀ hm_pos.ne',
      Real.rpow_one]
  rw [hLHS_pow] at hpow
  have hsqrt := Real.sqrt_le_sqrt hpow
  rw [Real.sqrt_sq (Finset.prod_nonneg fun k _ => ha k)] at hsqrt
  have hs_nn : 0 ≤ (∑ k : Fin m, (a k) ^ 2) / (m : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hRHS_eq : Real.sqrt (((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) ^ m) =
      ((∑ k : Fin m, (a k) ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs_nn]
    ring_nf
  rwa [hRHS_eq] at hsqrt

/-- A normalized counterexample to Borcea's $p = 1$ conjecture in degree $n = m + 1 \ge 2$,
    matching Section 2 of the manuscript verbatim:
    - centroid of zeros and critical points at $0$,
    - geometric median $b$ with $\sum_{j} \|z_j - b\| = n$,
    - offending zero $a = z_0 \in \mathbb{R}_{\ge 0}$,
    - every critical point $\zeta_k$ satisfies $\|a - \zeta_k\| > 1$. -/
structure NormalizedCounterexample (m : ℕ) where
  hm : 0 < m
  z : Fin (m + 1) → ℂ
  ζ : Fin m → ℂ
  b : ℂ
  hP_deriv : (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j))).derivative =
    Polynomial.C ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ k))
  hz_sum : ∑ j : Fin (m + 1), z j = 0
  hζ_sum : ∑ k : Fin m, ζ k = 0
  ha_im : (z 0).im = 0
  ha_re_nonneg : 0 ≤ (z 0).re
  hb_med : ∀ w : ℂ, ∑ j : Fin (m + 1), ‖z j - b‖ ≤ ∑ j : Fin (m + 1), ‖z j - w‖
  hnorm : ∑ j : Fin (m + 1), ‖z j - b‖ = ((m + 1 : ℕ) : ℝ)
  hcrit : ∀ k : Fin m, 1 < ‖z 0 - ζ k‖

/-- **Section 2 Normalization Reduction**:
    If a complex polynomial `P` of degree `m + 1` (`0 < m`) with root tuple `z` has a root
    `z i₀` whose distance to every critical point of `P` strictly exceeds `meanDeviation z`,
    then there exists a `NormalizedCounterexample m`. -/
theorem exists_normalized_counterexample {m : ℕ} (hm : 0 < m)
    (P : Polynomial ℂ) (z : Fin (m + 1) → ℂ) (_hP_ne : P ≠ 0)
    (hP_fac : P = Polynomial.C P.leadingCoeff *
      ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j)))
    (i₀ : Fin (m + 1))
    (hfail : ∀ ζ : ℂ, P.derivative.eval ζ = 0 → meanDeviation z < ‖z i₀ - ζ‖) :
    Nonempty (NormalizedCounterexample m) := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ne_c : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hm1_pos.ne'
  obtain ⟨b₀, hb₀_med⟩ := exists_geometric_median (Finset.univ : Finset (Fin (m + 1))) z
  let σ : ℝ := meanDeviation z
  have hσ_eq : σ = (∑ j : Fin (m + 1), ‖z j - b₀‖) / ((m + 1 : ℕ) : ℝ) :=
    meanDeviation_eq_of_median (Nat.succ_pos m) z b₀ hb₀_med
  have hσ_nonneg : 0 ≤ σ := by
    rw [hσ_eq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hm1_pos.le
  have hσ_pos : 0 < σ := by
    by_contra hle
    push Not at hle
    have hσ0 : σ = 0 := le_antisymm hle hσ_nonneg
    have hsum0 : ∑ j : Fin (m + 1), ‖z j - b₀‖ = 0 := by
      have := hσ_eq.symm.trans hσ0
      exact (div_eq_zero_iff.mp this).resolve_right hm1_pos.ne'
    have hall_eq : ∀ j : Fin (m + 1), z j = b₀ := fun j => by
      have h0 : ‖z j - b₀‖ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp hsum0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hderiv0 : P.derivative.eval (z i₀) = 0 := by
      rw [hP_fac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_derivative_root_product]
      have hsum_zero : ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (z i₀ - z j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hcard_gt : 1 < (Finset.univ : Finset (Fin (m + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard_gt i
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.2, Finset.mem_univ j⟩) ?_
        rw [hall_eq i₀, hall_eq j, sub_self]
      rw [hsum_zero, mul_zero]
    have hcontra := hfail (z i₀) hderiv0
    rw [sub_self, norm_zero] at hcontra
    linarith
  let μ₀ : ℂ := (∑ j : Fin (m + 1), z j) / ((m + 1 : ℕ) : ℂ)
  let a₁ : ℂ := (z i₀ - μ₀) / (σ : ℂ)
  let u : ℂ := if a₁ = 0 then 1 else ((‖a₁‖ : ℝ) : ℂ) / a₁
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    split_ifs with ha1
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a₁),
        div_self (norm_ne_zero_iff.mpr ha1)]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hσc_ne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
  let α : ℂ := u / (σ : ℂ)
  have hα_ne : α ≠ 0 := div_ne_zero hu_ne hσc_ne
  let φ : ℂ → ℂ := fun w => α * (w - μ₀)
  have hφ_sub : ∀ w₁ w₂ : ℂ, φ w₁ - φ w₂ = α * (w₁ - w₂) := fun w₁ w₂ => by dsimp [φ]; ring
  have hφ_dist : ∀ w₁ w₂ : ℂ, ‖φ w₁ - φ w₂‖ = ‖w₁ - w₂‖ / σ := fun w₁ w₂ => by
    rw [hφ_sub, norm_mul]
    dsimp [α]
    rw [norm_div, hu_norm, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, one_div,
      inv_mul_eq_div]
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  let z' : Fin (m + 1) → ℂ := fun j => φ (z (e j))
  let b' : ℂ := φ b₀
  have hz'_sum : ∑ j : Fin (m + 1), z' j = 0 := by
    calc ∑ j : Fin (m + 1), z' j
        = ∑ j : Fin (m + 1), φ (z j) := Equiv.sum_comp e (fun j => φ (z j))
      _ = α * ∑ j : Fin (m + 1), (z j - μ₀) := by simp only [φ, Finset.mul_sum]
      _ = α * ((∑ j : Fin (m + 1), z j) - ((m + 1 : ℕ) : ℂ) * μ₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = 0 := by
        dsimp [μ₀]
        rw [mul_div_cancel₀ _ hm1_ne_c, sub_self, mul_zero]
  have hz'0_eq : z' 0 = u * a₁ := by
    dsimp [z', e, φ, α, a₁]
    rw [Equiv.swap_apply_left]
    ring
  have ha'_im : (z' 0).im = 0 := by
    rw [hz'0_eq]
    dsimp [u]
    split_ifs with ha1
    · simp [ha1]
    · rw [div_mul_cancel₀ _ ha1, Complex.ofReal_im]
  have ha'_re : 0 ≤ (z' 0).re := by
    rw [hz'0_eq]
    dsimp [u]
    split_ifs with ha1
    · simp [ha1]
    · rw [div_mul_cancel₀ _ ha1, Complex.ofReal_re]
      exact norm_nonneg a₁
  have hb'_med : ∀ w : ℂ, ∑ j : Fin (m + 1), ‖z' j - b'‖ ≤ ∑ j : Fin (m + 1), ‖z' j - w‖ := by
    intro w
    let w₀ : ℂ := μ₀ + α⁻¹ * w
    have hφw₀ : φ w₀ = w := by
      dsimp [φ, w₀]
      rw [add_sub_cancel_left, mul_inv_cancel_left₀ hα_ne]
    rw [← hφw₀]
    calc ∑ j : Fin (m + 1), ‖z' j - b'‖
        = ∑ j : Fin (m + 1), ‖φ (z j) - φ b₀‖ := Equiv.sum_comp e (fun j => ‖φ (z j) - φ b₀‖)
      _ = (∑ j : Fin (m + 1), ‖z j - b₀‖) / σ := by
        simp_rw [hφ_dist, Finset.sum_div]
      _ ≤ (∑ j : Fin (m + 1), ‖z j - w₀‖) / σ :=
        div_le_div_of_nonneg_right (hb₀_med w₀) hσ_pos.le
      _ = ∑ j : Fin (m + 1), ‖φ (z j) - φ w₀‖ := by
        simp_rw [hφ_dist, Finset.sum_div]
      _ = ∑ j : Fin (m + 1), ‖z' j - φ w₀‖ := (Equiv.sum_comp e (fun j => ‖φ (z j) - φ w₀‖)).symm
  have hnorm' : ∑ j : Fin (m + 1), ‖z' j - b'‖ = ((m + 1 : ℕ) : ℝ) := by
    calc ∑ j : Fin (m + 1), ‖z' j - b'‖
        = ∑ j : Fin (m + 1), ‖φ (z j) - φ b₀‖ := Equiv.sum_comp e (fun j => ‖φ (z j) - φ b₀‖)
      _ = (∑ j : Fin (m + 1), ‖z j - b₀‖) / σ := by simp_rw [hφ_dist, Finset.sum_div]
      _ = ((m + 1 : ℕ) : ℝ) := by
        have hsum_eq : ∑ j : Fin (m + 1), ‖z j - b₀‖ = σ * ((m + 1 : ℕ) : ℝ) := by
          rw [hσ_eq, div_mul_cancel₀ _ hm1_pos.ne']
        rw [hsum_eq, mul_div_cancel_left₀ _ hσ_pos.ne']
  -- Factor the normalized derivative `P'.derivative = (m + 1) * ∏ (X - ζ' k)`
  let P' : Polynomial ℂ := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z' j))
  have hP'_mon : P'.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ => Polynomial.monic_X_sub_C (z' j)
  have hP'_deg : P'.natDegree = m + 1 := by
    dsimp [P']
    rw [natDegree_prod_X_sub_C, Finset.card_univ, Fintype.card_fin]
  let Q' : Polynomial ℂ := Polynomial.C (((m + 1 : ℕ) : ℂ)⁻¹) * P'.derivative
  have hQ'_deg : Q'.natDegree = m := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      dsimp [Q']
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have hlt : P'.natDegree < k + 1 := by rw [hP'_deg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, mul_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      dsimp [Q']
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have hcast : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, ← hP'_deg, Polynomial.coeff_natDegree, hP'_mon.leadingCoeff, one_mul,
        hP'_deg, inv_mul_cancel₀ hm1_ne_c]
      exact one_ne_zero
  have hQ'_mon : Q'.Monic := by
    change Q'.coeff Q'.natDegree = 1
    rw [hQ'_deg]
    dsimp [Q']
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
    have hcast : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast, ← hP'_deg, Polynomial.coeff_natDegree, hP'_mon.leadingCoeff, one_mul,
      hP'_deg, inv_mul_cancel₀ hm1_ne_c]
  obtain ⟨ζ', hζ'_fac⟩ := exists_monic_prod_of_natDegree m Q' hQ'_mon hQ'_deg
  have hP'_deriv : P'.derivative =
      Polynomial.C ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ' k)) := by
    rw [← hζ'_fac]
    dsimp [Q']
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hm1_ne_c, Polynomial.C_1, one_mul]
  -- Centroid of critical points `∑ k, ζ' k = 0` via Vieta on `coeff (m - 1)`
  have hζ'_sum : ∑ k : Fin m, ζ' k = 0 := by
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (m - 1)) hP'_deriv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at hcoeff
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.succ_le_of_lt hm)
    have hLHS_vieta : P'.coeff m = -∑ j : Fin (m + 1), z' j := by
      have h := coeff_sub_one_prod_X_sub_C (Finset.univ : Finset (Fin (m + 1))) z'
        ⟨0, Finset.mem_univ 0⟩
      simpa [P'] using h
    have hRHS_vieta : (∏ k : Fin m, (Polynomial.X - Polynomial.C (ζ' k))).coeff (m - 1) =
        -∑ k : Fin m, ζ' k := by
      have h := coeff_sub_one_prod_X_sub_C (Finset.univ : Finset (Fin m)) ζ'
        ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      simpa using h
    rw [hm_sub, hLHS_vieta, hz'_sum, neg_zero, zero_mul, hRHS_vieta] at hcoeff
    have hneg : -∑ k : Fin m, ζ' k = 0 := (mul_eq_zero.mp hcoeff.symm).resolve_left hm1_ne_c
    exact neg_eq_zero.mp hneg
  -- Every critical point `ζ' k` satisfies `1 < ‖z' 0 - ζ' k‖`
  have hcrit' : ∀ k : Fin m, 1 < ‖z' 0 - ζ' k‖ := by
    intro k
    have hP'_zero : P'.derivative.eval (ζ' k) = 0 := by
      rw [hP'_deriv, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero]
    let x : ℂ := μ₀ + α⁻¹ * ζ' k
    have hφx : φ x = ζ' k := by
      dsimp [φ, x]
      rw [add_sub_cancel_left, mul_inv_cancel_left₀ hα_ne]
    have hP_zero : P.derivative.eval x = 0 := by
      rw [hP_fac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        eval_derivative_root_product]
      have hscale : P'.derivative.eval (ζ' k) =
          α ^ m * ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (x - z j) := by
        dsimp [P']
        rw [eval_derivative_root_product]
        have hterm : ∀ i : Fin (m + 1),
            ∏ j ∈ Finset.univ.erase i, (ζ' k - z' j) =
              α ^ m * ∏ j ∈ Finset.univ.erase (e i), (x - z j) := by
          intro i
          have h1 : ∀ j ∈ Finset.univ.erase i, ζ' k - z' j = α * (x - z (e j)) := fun j _ => by
            rw [← hφx]; exact hφ_sub x (z (e j))
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
          have hcard : (Finset.univ.erase i : Finset (Fin (m + 1))).card = m := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
          rw [hcard]
          congr 1
          refine Finset.prod_equiv e (fun j => ?_) (fun _ _ => rfl)
          simp [Finset.mem_erase, e.apply_eq_iff_eq]
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp e (fun i => ∏ j ∈ Finset.univ.erase i, (x - z j))
      rw [hscale] at hP'_zero
      have hsum0 : ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (x - z j) = 0 :=
        (mul_eq_zero.mp hP'_zero).resolve_left (pow_ne_zero m hα_ne)
      rw [hsum0, mul_zero]
    have hgt := hfail x hP_zero
    have hdist_eq : ‖z' 0 - ζ' k‖ = ‖z i₀ - x‖ / σ := by
      rw [← hφx]
      have hz0 : z' 0 = φ (z i₀) := by dsimp [z', e]; rw [Equiv.swap_apply_left]
      rw [hz0, hφ_dist]
    rw [hdist_eq, one_lt_div hσ_pos]
    exact hgt
  exact ⟨⟨hm, z', ζ', b', hP'_deriv, hz'_sum, hζ'_sum, ha'_im, ha'_re, hb'_med, hnorm', hcrit'⟩⟩

namespace NormalizedCounterexample

variable {m : ℕ} (nc : NormalizedCounterexample m)

/-- **Lemma 2.1(a), part 1**: Malamud–Pereira $L^1$ majorization
    `∑ k, ‖ζ k - b‖ ≤ m`. -/
theorem majorization : ∑ k : Fin m, ‖nc.ζ k - nc.b‖ ≤ (m : ℝ) := by
  have h := malamud_pereira_l1_majorization nc.z nc.ζ nc.b nc.hP_deriv
  rw [nc.hnorm] at h
  have hcancel : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = (m : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  linarith

/-- **Lemma 2.1(a), part 2**: Geometric median norm bound `‖b‖ ≤ 1`. -/
theorem rho_le_one : ‖nc.b‖ ≤ 1 :=
  median_norm_le_one (Nat.succ_pos m) nc.z nc.b nc.hz_sum nc.hnorm

/-- The offending zero `a = z 0` is distinct from the geometric median `b`. -/
theorem c_ne_zero : nc.z 0 - nc.b ≠ 0 := by
  intro hc
  have hab : nc.z 0 = nc.b := sub_eq_zero.mp hc
  have hgt : (m : ℝ) < ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
    calc (m : ℝ) = ∑ _k : Fin m, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ < ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, nc.hm⟩, Finset.mem_univ _⟩ fun k _ => ?_
        rw [← hab, norm_sub_rev]
        exact nc.hcrit k
  linarith [nc.majorization]

/-- Positivity of the offset radius `r₁ = ‖a - b‖ > 0`. -/
theorem r_pos : 0 < ‖nc.z 0 - nc.b‖ := norm_pos_iff.mpr nc.c_ne_zero

/-- **Lemma 2.1(b)**: Separated Walsh two-circle upper bound `r₁ ≤ (n + 1) / 2`. -/
theorem r_le_half : ‖nc.z 0 - nc.b‖ ≤ ((m : ℝ) + 2) / 2 := by
  let z_rest : Fin m → ℂ := fun k => nc.z k.succ
  have hsum : ‖nc.z 0 - nc.b‖ + ∑ k : Fin m, ‖z_rest k - nc.b‖ = (m : ℝ) + 1 := by
    have h := nc.hnorm
    rw [Fin.sum_univ_succ] at h
    push_cast at h
    exact h
  have hP_split : (Polynomial.X - Polynomial.C (nc.z 0)) *
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (z_rest k)) =
      ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (nc.z j)) := by
    rw [Fin.prod_univ_succ]
  refine walsh_separated_r_bound nc.hm (nc.z 0) nc.b z_rest hsum fun w hw => ?_
  rw [hP_split, nc.hP_deriv, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product] at hw
  have hm1_ne : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hprod0 : ∏ k : Fin m, (w - nc.ζ k) = 0 := (mul_eq_zero.mp hw).resolve_left hm1_ne
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hwk : w = nc.ζ k := sub_eq_zero.mp hk
  rw [hwk, norm_sub_rev]
  exact nc.hcrit k

/-- **Lemma 2.1(c)**: Exact mean reciprocal bound `‖μ - a‖ ≤ 2 * r₁`. -/
theorem mean_reciprocal :
    ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ) - nc.z 0‖ ≤ 2 * ‖nc.z 0 - nc.b‖ := by
  have ha_star : starRingEnd ℂ (nc.z 0) = nc.z 0 := by
    apply Complex.ext
    · simp
    · simp [nc.ha_im]
  have havg : (∑ k ∈ (Finset.univ : Finset (Fin m)), (nc.z 0 - nc.ζ k)) /
      ((Finset.univ : Finset (Fin m)).card : ℂ) = nc.z 0 := by
    rw [Finset.sum_sub_distrib, nc.hζ_sum, sub_zero, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
    exact mul_div_cancel_left₀ (nc.z 0) hm_ne
  have h := mean_reciprocal_bound Finset.univ nc.ζ (nc.z 0) nc.b
    ⟨⟨0, nc.hm⟩, Finset.mem_univ _⟩ ha_star (fun k _ => nc.hcrit k) havg
    (by simpa using nc.majorization)
  simpa using h

/-- **Lemma 2.1(e) Identity (E7)**:
    `∫ t in 0..1, ∏ k, (1 - t * c / (a - ζ k)) = -P(b) / (c * P'(a))`. -/
theorem e7_integral_identity :
    (∫ t : ℝ in (0 : ℝ)..1,
        ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))) =
      -(∏ j : Fin (m + 1), (nc.b - nc.z j)) /
        ((nc.z 0 - nc.b) * (((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (nc.z 0 - nc.ζ k))) := by
  let P : Polynomial ℂ := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (nc.z j))
  have ha : P.eval (nc.z 0) = 0 := by
    dsimp [P]
    rw [eval_root_product]
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self _)
  have hne_crit : ∀ k ∈ (Finset.univ : Finset (Fin m)), nc.z 0 - nc.ζ k ≠ 0 := fun k _ =>
    norm_pos_iff.mp (lt_trans zero_lt_one (nc.hcrit k))
  have hm1_ne : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hd_eq : P.derivative.eval (nc.z 0) =
      ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (nc.z 0 - nc.ζ k) := by
    dsimp [P]
    rw [nc.hP_deriv, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product]
  have hd_ne : P.derivative.eval (nc.z 0) ≠ 0 := by
    rw [hd_eq]
    exact mul_ne_zero hm1_ne (Finset.prod_ne_zero_iff.mpr hne_crit)
  have hcrit_int := critical_product_integral Finset.univ nc.ζ P (nc.z 0) (nc.z 0 - nc.b)
    ((m + 1 : ℕ) : ℂ) ha nc.c_ne_zero hd_ne hm1_ne nc.hP_deriv hne_crit
  have hsub : nc.z 0 - (nc.z 0 - nc.b) = nc.b := by ring
  rw [hsub, hd_eq] at hcrit_int
  have hPb : P.eval nc.b = ∏ j : Fin (m + 1), (nc.b - nc.z j) := eval_root_product _ _ _
  rwa [hPb] at hcrit_int

/-- **Lemma 2.1(e) & (f) Sharp Integral Bound**:
    `‖∫₀¹ F(t) dt‖ ≤ n⁻¹ * exp(1 - r₁ - n * ρ² / 8) * s^(m/2)`. -/
theorem e7_integral_bound :
    ‖∫ t : ℝ in (0 : ℝ)..1,
        ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖ ≤
      (((m + 1 : ℕ) : ℝ)⁻¹) *
        Real.exp (1 - ‖nc.z 0 - nc.b‖ - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) *
        ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
  rw [nc.e7_integral_identity, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_natCast]
  have hprod_split : ∏ j : Fin (m + 1), (nc.b - nc.z j) =
      (nc.b - nc.z 0) * ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (nc.b - nc.z j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => nc.b - nc.z j) (Finset.mem_univ 0)).symm
  rw [hprod_split, norm_mul, norm_sub_rev nc.b (nc.z 0), Complex.norm_prod, Complex.norm_prod]
  have hr_ne : ‖nc.z 0 - nc.b‖ ≠ 0 := nc.r_pos.ne'
  have hprod_crit_pos : 0 < ∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖ :=
    Finset.prod_pos fun k _ => lt_trans zero_lt_one (nc.hcrit k)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  -- Cancel `‖z 0 - b‖` from numerator and denominator
  have hcancel :
      ‖nc.z 0 - nc.b‖ * (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.b - nc.z j‖) /
        (‖nc.z 0 - nc.b‖ * (((m + 1 : ℕ) : ℝ) * ∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖)) =
      (((m + 1 : ℕ) : ℝ)⁻¹) *
        (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.z j - nc.b‖) *
        (∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖) := by
    have hinv_prod : (∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖) =
        (∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖)⁻¹ := by
      simp_rw [norm_inv, Finset.prod_inv_distrib]
    have hrev : ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.b - nc.z j‖ =
        ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.z j - nc.b‖ :=
      Finset.prod_congr rfl fun j _ => norm_sub_rev nc.b (nc.z j)
    rw [hinv_prod, hrev]
    field_simp [hr_ne, hm1_pos.ne', hprod_crit_pos.ne']
  rw [hcancel]
  -- Bound the deleted root product via `median_root_deviation_bound` + `deletion_product_bound`
  have hdev := median_root_deviation_bound Finset.univ nc.z nc.b nc.hz_sum nc.hb_med
  have hdel := deletion_product_bound (Finset.univ : Finset (Fin (m + 1)))
    (fun j => ‖nc.z j - nc.b‖) (Finset.mem_univ 0) (norm_nonneg nc.b)
    (fun j _ => norm_nonneg _) (by simpa using nc.hnorm) hdev
  simp only [Finset.card_univ, Fintype.card_fin] at hdel
  -- Bound `∏ k, ‖q k‖` via AM–GM
  have hgm := prod_le_mean_sq_rpow nc.hm (fun k => ‖(nc.z 0 - nc.ζ k)⁻¹‖)
    (fun k => norm_nonneg _)
  have hdel_nn : 0 ≤ ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.z j - nc.b‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hgm_nn : 0 ≤ ∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hmul_le := mul_le_mul hdel hgm hgm_nn (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hm1_pos.le)
  linarith [mul_assoc (((m + 1 : ℕ) : ℝ)⁻¹)
    (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.z j - nc.b‖)
    (∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖),
    mul_assoc (((m + 1 : ℕ) : ℝ)⁻¹)
    (Real.exp (1 - ‖nc.z 0 - nc.b‖ - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8))
    (((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2))]

/-- **Lemma 2.1(f) Endpoint Bound**:
    `‖F(1)‖ ≤ exp(1 - n * ρ² / 8) * s^(m/2)`. -/
theorem F1_bound :
    ‖∏ k : Fin m, ((1 : ℂ) - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k))‖ ≤
      Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) *
        ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) := by
  let P : Polynomial ℂ := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (nc.z j))
  have hne_crit : ∀ k ∈ (Finset.univ : Finset (Fin m)), nc.z 0 - nc.ζ k ≠ 0 := fun k _ =>
    norm_pos_iff.mp (lt_trans zero_lt_one (nc.hcrit k))
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ne : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hm1_pos.ne'
  have hprod_eq : ∏ k : Fin m, ((1 : ℂ) - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) =
      P.derivative.eval nc.b / (((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (nc.z 0 - nc.ζ k)) := by
    have hb_eq : P.derivative.eval nc.b =
        ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (nc.b - nc.ζ k) := by
      dsimp [P]
      rw [nc.hP_deriv, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product]
    have hnorm_prod := normalized_root_product Finset.univ nc.ζ (nc.z 0) (nc.z 0 - nc.b) 1 hne_crit
    simp only [Complex.ofReal_one, mul_one, one_mul, sub_sub_cancel] at hnorm_prod
    rw [hb_eq, ← hnorm_prod]
    have hprod_ne : (∏ k : Fin m, (nc.z 0 - nc.ζ k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne_crit
    field_simp [hm1_ne, hprod_ne]
  rw [hprod_eq, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_prod]
  obtain ⟨u, hu_sum, hvec, hun⟩ := median_subgradient_certificate Finset.univ nc.z nc.b nc.hb_med
  have hderiv_bd := derivative_entropy_bound Finset.univ nc.z u nc.b nc.hz_sum hu_sum hvec hun
    (by simpa using nc.hnorm)
  simp only [Finset.card_univ, Fintype.card_fin] at hderiv_bd
  have hgm := prod_le_mean_sq_rpow nc.hm (fun k => ‖(nc.z 0 - nc.ζ k)⁻¹‖)
    (fun k => norm_nonneg _)
  have hprod_crit_pos : 0 < ∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖ :=
    Finset.prod_pos fun k _ => lt_trans zero_lt_one (nc.hcrit k)
  have hinv_prod : (∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖) =
      (∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖)⁻¹ := by
    simp_rw [norm_inv, Finset.prod_inv_distrib]
  have hrew : ‖P.derivative.eval nc.b‖ / (((m + 1 : ℕ) : ℝ) * ∏ k : Fin m, ‖nc.z 0 - nc.ζ k‖) =
      (‖P.derivative.eval nc.b‖ / ((m + 1 : ℕ) : ℝ)) * (∏ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖) := by
    rw [hinv_prod]
    field_simp [hm1_pos.ne', hprod_crit_pos.ne']
  rw [hrew]
  have h1 : ‖P.derivative.eval nc.b‖ / ((m + 1 : ℕ) : ℝ) ≤
      Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) := by
    rw [div_le_iff₀ hm1_pos]
    linarith [mul_comm (((m + 1 : ℕ) : ℝ)) (Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8))]
  exact mul_le_mul h1 hgm (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le

end NormalizedCounterexample

end NormalizationAndLemma21

#print axioms meanDeviation_eq_of_median
#print axioms meanDeviation_le_p_variance
#print axioms meanDeviation_le_inf_variance
#print axioms exists_normalized_counterexample
#print axioms NormalizedCounterexample.majorization
#print axioms NormalizedCounterexample.rho_le_one
#print axioms NormalizedCounterexample.c_ne_zero
#print axioms NormalizedCounterexample.r_pos
#print axioms NormalizedCounterexample.r_le_half
#print axioms NormalizedCounterexample.mean_reciprocal
#print axioms NormalizedCounterexample.e7_integral_identity
#print axioms NormalizedCounterexample.e7_integral_bound
#print axioms NormalizedCounterexample.F1_bound

/-! ## Section 5 End-to-End Closure (`thm:large`) on `NormalizedCounterexample`

    Wires `NormalizedCounterexample` (Section 2) directly into the Section 5.1
    small-scale (`thm_large_small_scale_closure`) and Section 5.2 finite-cluster
    (`thm_large_finite_cluster_closure`) engines, unconditionally proving Paper
    Theorem `thm:large`: no normalized counterexample exists with `10^20 ≤ r₁`
    and `10^3400 ≤ m` (in particular, `n ≥ 10^3500`). -/

section LargeOffsetClosureNormalized

/-- Elementary algebraic second-moment bound for large-offset normalized counterexamples:
    if `1 < d k`, `‖v k‖ = r / d k`, `r - d k ≤ e k`, `0 ≤ e k`, and `∑ e k ≤ m`,
    then `(∑ ‖v k‖ ^ 2) / m ≤ r + 2`. -/
theorem large_offset_second_moment_le {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 ≤ r)
    (v : Fin m → ℂ) (d e : Fin m → ℝ)
    (hd : ∀ k, 1 < d k)
    (hv_norm : ∀ k, ‖v k‖ = r / d k)
    (he_ge : ∀ k, r - d k ≤ e k)
    (he_nn : ∀ k, 0 ≤ e k)
    (he_sum : ∑ k : Fin m, e k ≤ (m : ℝ)) :
    (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) ≤ r + 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpt : ∀ k : Fin m, ‖v k‖ ^ 2 ≤ (r + 1) * e k + 1 := by
    intro k
    have hdk_pos : 0 < d k := lt_trans zero_lt_one (hd k)
    have hdk2_pos : 0 < d k ^ 2 := sq_pos_of_pos hdk_pos
    rw [hv_norm k, div_pow, div_le_iff₀ hdk2_pos]
    by_cases hrd : r ≤ d k
    · have hr2 : r ^ 2 ≤ d k ^ 2 := sq_le_sq' (by linarith) hrd
      have he_term : 0 ≤ (r + 1) * e k := mul_nonneg (by linarith) (he_nn k)
      nlinarith
    · push Not at hrd
      have hfac : ((r + 1) * (r - d k) + 1) * d k ^ 2 - r ^ 2 =
          (d k - 1) * (r - d k) * ((r + 1) * d k + r) := by ring
      have hfac_nn : 0 ≤ (d k - 1) * (r - d k) * ((r + 1) * d k + r) := by
        have h1 : 0 ≤ d k - 1 := by linarith [hd k]
        have h2 : 0 ≤ r - d k := by linarith
        have h3 : 0 ≤ (r + 1) * d k + r := by nlinarith
        exact mul_nonneg (mul_nonneg h1 h2) h3
      have hle1 : r ^ 2 ≤ ((r + 1) * (r - d k) + 1) * d k ^ 2 := by linarith
      have hle2 : ((r + 1) * (r - d k) + 1) * d k ^ 2 ≤ ((r + 1) * e k + 1) * d k ^ 2 := by
        have hsub : (r + 1) * (r - d k) + 1 ≤ (r + 1) * e k + 1 := by
          nlinarith [he_ge k]
        exact mul_le_mul_of_nonneg_right hsub hdk2_pos.le
      exact hle1.trans hle2
  have hsum : ∑ k : Fin m, ‖v k‖ ^ 2 ≤ (r + 1) * (∑ k : Fin m, e k) + (m : ℝ) := by
    calc ∑ k : Fin m, ‖v k‖ ^ 2
        ≤ ∑ k : Fin m, ((r + 1) * e k + 1) := Finset.sum_le_sum fun k _ => hpt k
      _ = (r + 1) * (∑ k : Fin m, e k) + (m : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [div_le_iff₀ hm_pos]
  nlinarith

/-- Logarithmic derivative rule for finite products `t ↦ ∏ k ∈ S, (1 - t * w k)`. -/
theorem hasDerivAt_prod_one_sub {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι → ℂ) (u : ℝ)
    (hne : ∀ k ∈ S, (1 : ℂ) - (u : ℂ) * w k ≠ 0) :
    HasDerivAt (fun t : ℝ => ∏ k ∈ S, ((1 : ℂ) - (t : ℂ) * w k))
      (-(∑ k ∈ S, w k / ((1 : ℂ) - (u : ℂ) * w k)) *
        ∏ k ∈ S, ((1 : ℂ) - (u : ℂ) * w k)) u := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, neg_zero, zero_mul]
    exact hasDerivAt_const u (1 : ℂ)
  | @insert a s ha ih =>
    have hfa : (1 : ℂ) - (u : ℂ) * w a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have ih' := ih (fun k hk => hne k (Finset.mem_insert_of_mem hk))
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) u
      exact Complex.ofRealCLM.hasDerivAt
    have hf : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * w a) (-w a) u := by
      have hmul : HasDerivAt (fun t : ℝ => (t : ℂ) * w a) (1 * w a) u := h1.mul_const (w a)
      have hsub := (hasDerivAt_const u (1 : ℂ)).fun_sub hmul
      convert hsub using 1
      ring
    have hprod := hf.fun_mul ih'
    have hfun : (fun t : ℝ => ∏ k ∈ insert a s, ((1 : ℂ) - (t : ℂ) * w k)) =
        (fun t : ℝ => ((1 : ℂ) - (t : ℂ) * w a) * ∏ k ∈ s, ((1 : ℂ) - (t : ℂ) * w k)) := by
      ext t
      exact Finset.prod_insert ha
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul_a : ((1 : ℂ) - (u : ℂ) * w a) * (w a / ((1 : ℂ) - (u : ℂ) * w a)) = w a :=
      mul_div_cancel₀ _ hfa
    calc -((w a / ((1 : ℂ) - (u : ℂ) * w a) + ∑ k ∈ s, w k / ((1 : ℂ) - (u : ℂ) * w k))) *
            (((1 : ℂ) - (u : ℂ) * w a) * ∏ k ∈ s, ((1 : ℂ) - (u : ℂ) * w k))
        = -(((1 : ℂ) - (u : ℂ) * w a) * (w a / ((1 : ℂ) - (u : ℂ) * w a))) *
            ∏ k ∈ s, ((1 : ℂ) - (u : ℂ) * w k) +
          ((1 : ℂ) - (u : ℂ) * w a) *
            (-(∑ k ∈ s, w k / ((1 : ℂ) - (u : ℂ) * w k)) *
              ∏ k ∈ s, ((1 : ℂ) - (u : ℂ) * w k)) := by ring
      _ = -w a * ∏ k ∈ s, ((1 : ℂ) - (u : ℂ) * w k) +
          ((1 : ℂ) - (u : ℂ) * w a) *
            (-(∑ k ∈ s, w k / ((1 : ℂ) - (u : ℂ) * w k)) *
              ∏ k ∈ s, ((1 : ℂ) - (u : ℂ) * w k)) := by rw [hmul_a]

/-- Unconditional quadratic-exponential upper envelope for `∏ k ∈ S, (1 - u * w k)`:
    `‖∏ k ∈ S, (1 - u * w k)‖ ≤ exp(-Re(∑ w k) * u + (∑ ‖w k‖ ^ 2) * u ^ 2 / 2)`. -/
theorem prod_one_sub_linear_exp_bound {ι : Type*} (S : Finset ι) (w : ι → ℂ) (u : ℝ) :
    ‖∏ k ∈ S, ((1 : ℂ) - (u : ℂ) * w k)‖ ≤
      Real.exp (-(∑ k ∈ S, w k).re * u + (∑ k ∈ S, ‖w k‖ ^ 2) * u ^ 2 / 2) := by
  have hfac : ∀ k ∈ S,
      ‖(1 : ℂ) - (u : ℂ) * w k‖ ≤ Real.exp (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2) := by
    intro k _
    have hsq_eq : ‖(1 : ℂ) - (u : ℂ) * w k‖ ^ 2 =
        1 - 2 * (w k).re * u + ‖w k‖ ^ 2 * u ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
        Complex.mul_im, zero_sub]
      ring
    have hexp_le : 1 - 2 * (w k).re * u + ‖w k‖ ^ 2 * u ^ 2 ≤
        Real.exp (-2 * (w k).re * u + ‖w k‖ ^ 2 * u ^ 2) := by
      have h := Real.add_one_le_exp (-2 * (w k).re * u + ‖w k‖ ^ 2 * u ^ 2)
      linarith
    have hexp_sq : Real.exp (-2 * (w k).re * u + ‖w k‖ ^ 2 * u ^ 2) =
        (Real.exp (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsq_le : ‖(1 : ℂ) - (u : ℂ) * w k‖ ^ 2 ≤
        (Real.exp (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2)) ^ 2 := by
      linarith
    nlinarith [norm_nonneg ((1 : ℂ) - (u : ℂ) * w k),
      Real.exp_pos (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2)]
  have hprod_le : ∏ k ∈ S, ‖(1 : ℂ) - (u : ℂ) * w k‖ ≤
      ∏ k ∈ S, Real.exp (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfac a (Finset.mem_insert_self a s))
        (ih (fun k hk => hfac k (Finset.mem_insert_of_mem hk)))
        (Finset.prod_nonneg fun k _ => norm_nonneg _)
        (Real.exp_pos _).le
  rw [norm_prod]
  calc ∏ k ∈ S, ‖(1 : ℂ) - (u : ℂ) * w k‖
      ≤ ∏ k ∈ S, Real.exp (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2) := hprod_le
    _ = Real.exp (∑ k ∈ S, (-(w k).re * u + ‖w k‖ ^ 2 * u ^ 2 / 2)) :=
        (Real.exp_sum S _).symm
    _ = Real.exp (-(∑ k ∈ S, w k).re * u + (∑ k ∈ S, ‖w k‖ ^ 2) * u ^ 2 / 2) := by
        congr 1
        rw [Finset.sum_add_distrib, Complex.re_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib,
          ← Finset.sum_div, ← Finset.sum_mul]

set_option maxHeartbeats 800000 in
/-- **Paper Theorem `thm:large` (Unconditional Large-Offset Closure)**:
    No `NormalizedCounterexample m` exists with `m ≥ 10^{3400}` (in particular `n ≥ 10^{3500}`)
    and offset radius `r₁ = ‖z 0 - b‖ ≥ 10^{20}`. -/
theorem thm_large_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_ge : (10 : ℝ) ^ 20 ≤ ‖nc.z 0 - nc.b‖) :
    False := by
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
  set v : Fin m → ℂ := fun k => c / (nc.z 0 - nc.ζ k)
  set d : Fin m → ℝ := fun k => ‖nc.z 0 - nc.ζ k‖
  set e : Fin m → ℝ := fun k => ‖nc.ζ k - nc.b‖
  set β : ℝ := r / (m : ℝ)
  have hβ_pos : 0 < β := div_pos hr_pos hm_pos_r
  have hd : ∀ k : Fin m, 1 < d k := nc.hcrit
  have hdk_pos : ∀ k : Fin m, 0 < d k := fun k => lt_trans zero_lt_one (hd k)
  have hdk_ne : ∀ k : Fin m, nc.z 0 - nc.ζ k ≠ 0 := fun k => norm_pos_iff.mp (hdk_pos k)
  have hv_norm : ∀ k : Fin m, ‖v k‖ = r / d k := fun k => norm_div c (nc.z 0 - nc.ζ k)
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    rw [hv_norm k, div_le_iff₀ (hdk_pos k)]
    nlinarith [hd k, hr_pos]
  have he_eq : ∀ k : Fin m, e k = d k * ‖(1 : ℂ) - v k‖ := by
    intro k
    have hsub : (1 : ℂ) - v k = (nc.b - nc.ζ k) / (nc.z 0 - nc.ζ k) := by
      dsimp [v, c]
      field_simp [hdk_ne k]
      ring
    rw [hsub, norm_div, mul_div_cancel₀ _ (hdk_pos k).ne', norm_sub_rev]
  have he_ge : ∀ k : Fin m, r - d k ≤ e k := by
    intro k
    have htri : ‖c‖ ≤ ‖nc.z 0 - nc.ζ k‖ + ‖nc.ζ k - nc.b‖ := by
      have heq : c = (nc.z 0 - nc.ζ k) + (nc.ζ k - nc.b) := by dsimp [c]; ring
      rw [heq]
      exact norm_add_le _ _
    linarith
  have he_nn : ∀ k : Fin m, 0 ≤ e k := fun k => norm_nonneg _
  have he_sum : ∑ k : Fin m, e k ≤ (m : ℝ) := nc.majorization
  have hβ_le_half : β ≤ 501 / 1000 := by
    have hr_half : r ≤ ((m : ℝ) + 2) / 2 := nc.r_le_half
    dsimp [β]
    rw [div_le_iff₀ hm_pos_r]
    have hm_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) := by
      have h1 : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
      rw [h1]
      exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hm_ge
    linarith only [hr_half, hm_ge_1000]
  -- Integral upper bound `‖∫₀^m G(u) du‖ ≤ exp(1 - r)` via change of variables `u = m * t`
  have hJ_upper : ‖∫ u in (0 : ℝ)..(m : ℝ),
      ∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)‖ ≤ Real.exp (1 - r) := by
    let f : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
    have hcomp := intervalIntegral.integral_comp_div
      (f := f) (a := (0 : ℝ)) (b := (m : ℝ)) hm_pos_r.ne'
    rw [zero_div, div_self hm_pos_r.ne'] at hcomp
    have hcongr : (∫ u in (0 : ℝ)..(m : ℝ),
        ∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)) =
        ∫ u in (0 : ℝ)..(m : ℝ), f (u / (m : ℝ)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp [f]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hcongr, hcomp, norm_smul, Real.norm_of_nonneg hm_pos_r.le]
    have he7 := nc.e7_integral_bound
    have hs_le_one : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ 1 := by
      refine Real.rpow_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos_r.le) ?_
        (by positivity)
      rw [div_le_one hm_pos_r]
      calc ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_inv, inv_pow]
            exact inv_le_one_of_one_le₀ (by nlinarith [hd k])
        _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hexp_le : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) ≤ Real.exp (1 - r) :=
      Real.exp_le_exp.mpr (by
        have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by positivity
        linarith)
    have he7' : ‖∫ t in (0 : ℝ)..1, f t‖ ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r) := by
      have h1 : (((m + 1 : ℕ) : ℝ)⁻¹) *
            Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) *
            ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤
          (((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          hs_le_one (Real.rpow_nonneg
            (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos_r.le) _)
          (by positivity)
      rw [mul_one] at h1
      exact he7.trans h1
    have hm_ratio : (m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      push_cast
      linarith
    calc (m : ℝ) * ‖∫ t in (0 : ℝ)..1, f t‖
        ≤ (m : ℝ) * ((((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r)) :=
          mul_le_mul_of_nonneg_left he7' hm_pos_r.le
      _ = ((m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) * Real.exp (1 - r) := by ring
      _ ≤ 1 * Real.exp (1 - r) := mul_le_mul_of_nonneg_right hm_ratio (Real.exp_pos _).le
      _ = Real.exp (1 - r) := one_mul _
  -- Split into finite-cluster (`β > 10⁻¹²`) vs small-scale (`β ≤ 10⁻¹²`)
  by_cases hβ_gt : (1 / 10 ^ 12 : ℝ) < β
  · exact thm_large_finite_cluster_closure hm_ge hβ_gt hβ_le_half v d e hd hv_norm
      he_eq he_ge he_sum hJ_upper
  · push Not at hβ_gt
    set w : Fin m → ℂ := fun k => v k / (m : ℂ)
    set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    set Q : ℝ := S / (m : ℝ)
    set p : ℂ := (∑ k : Fin m, v k) / (m : ℂ)
    set Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
    set γ : ℂ := Γ / ((m : ℂ) * (S : ℂ))
    set U₁ : ℝ := (1 / 1000 : ℝ) / β
    have hw_norm : ∀ k : Fin m, ‖w k‖ ≤ β := fun k => by
      dsimp [w, β]
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hv_le k) hm_pos_r.le
    have hw_sum : ∑ k : Fin m, w k = p := by
      dsimp [w, p]
      rw [← Finset.sum_div]
    have hw_sq_sum : ∑ k : Fin m, ‖w k‖ ^ 2 = Q := by
      dsimp [w, Q, S]
      simp_rw [norm_div, Complex.norm_natCast, div_pow]
      rw [← Finset.sum_div, div_div, sq]
    have hS_pos : 0 < S := by
      dsimp [S]
      refine div_pos ?_ hm_pos_r
      let k0 : Fin m := ⟨0, nc.hm⟩
      have hd0 : 0 < d k0 := hdk_pos k0
      have h0 : (0 : ℝ) < ‖v k0‖ ^ 2 := by
        rw [hv_norm k0]
        positivity
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ k0))
    have hQ_pos : 0 < Q := div_pos hS_pos hm_pos_r
    have hS_upper : S ≤ r + 2 :=
      large_offset_second_moment_le nc.hm (by linarith) v d e hd hv_norm he_ge he_nn he_sum
    have hQ_le : Q ≤ (1001 / 1000 : ℝ) * β := by
      dsimp [Q, β]
      rw [div_le_iff₀ hm_pos_r]
      have hr2 : r + 2 ≤ (1001 / 1000 : ℝ) * r := by linarith
      calc S ≤ r + 2 := hS_upper
        _ ≤ (1001 / 1000 : ℝ) * r := hr2
        _ = (1001 / 1000 : ℝ) * (r / (m : ℝ)) * (m : ℝ) := by
            field_simp [hm_pos_r.ne']
    -- `‖1 - p‖ ≤ 1`, hence `0 ≤ p.re` and `‖p‖ < 3`
    have h1_sub_p : ‖(1 : ℂ) - p‖ ≤ 1 := by
      have hdiff : (1 : ℂ) - p = (∑ k : Fin m, ((1 : ℂ) - v k)) / (m : ℂ) := by
        dsimp [p]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sub_div, div_self hm_ne_c]
      rw [hdiff, norm_div, Complex.norm_natCast, div_le_one hm_pos_r]
      calc ‖∑ k : Fin m, ((1 : ℂ) - v k)‖
          ≤ ∑ k : Fin m, ‖(1 : ℂ) - v k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, e k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [he_eq k]
            nlinarith [hd k, norm_nonneg ((1 : ℂ) - v k)]
        _ ≤ (m : ℝ) := he_sum
    have hp_re : 0 ≤ p.re := by
      have hre : 1 - p.re ≤ ‖(1 : ℂ) - p‖ := by
        calc 1 - p.re = ((1 : ℂ) - p).re := by simp
          _ ≤ ‖(1 : ℂ) - p‖ := Complex.re_le_norm _
      linarith
    have hp_lt3 : ‖p‖ < 3 := by
      have htri : ‖p‖ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - p‖ := by
        calc ‖p‖ = ‖(1 : ℂ) - ((1 : ℂ) - p)‖ := by congr 1; ring
          _ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) - p‖ := norm_sub_le (1 : ℂ) ((1 : ℂ) - p)
      rw [norm_one] at htri
      linarith
    let G : ℝ → ℂ := fun u => ∏ k : Fin m, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)
    let P₀ : ℝ → ℂ := fun u => ∑ k : Fin m, w k / ((1 : ℂ) - (u : ℂ) * w k)
    let P₀' : ℝ → ℂ := fun u => ∑ k : Fin m, w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2
    let E : ℝ → ℂ := fun u => ∑ k : Fin m,
      (Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k + ((u : ℂ) * w k) ^ 2 / 2)
    have hG_eq_w : ∀ u : ℝ, G u = ∏ k : Fin m, ((1 : ℂ) - (u : ℂ) * w k) := fun u => by
      dsimp [G, w]
      refine Finset.prod_congr rfl fun k _ => ?_
      ring
    have hG0 : G 0 = 1 := by simp [G]
    have hP0 : P₀ 0 = p := by simp [P₀, hw_sum]
    have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) (m : ℝ)) := by
      have hcont : ∀ S : Finset (Fin m),
          Continuous (fun u : ℝ => ∏ k ∈ S, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          have hfun : (fun u : ℝ => ∏ k ∈ insert a s, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k)) =
              fun u : ℝ => ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v a) *
                ∏ k ∈ s, ((1 : ℂ) - ((u : ℂ) / (m : ℂ)) * v k) := by
            ext u; exact Finset.prod_insert ha
          rw [hfun]
          exact (continuous_const.sub
            ((Complex.continuous_ofReal.div_const _).mul continuous_const)).mul ih
      exact (hcont Finset.univ).continuousOn
    have hGenv : ∀ u ∈ Set.Icc U₁ (m : ℝ),
        ‖G u‖ ≤ Real.exp ((-(1 - 2 / Real.sqrt r) * (β * u) +
          (1 + 2 / Real.sqrt r) * Real.log (1 + β * u)) / β) := by
      intro u hu
      have hU₁_nn : 0 ≤ U₁ := by positivity
      exact (large_offset_product_envelope nc.hm hr_ge v d e hd hv_norm he_eq he_ge he_sum
        (by linarith) (le_trans hU₁_nn hu.1) hu.2).2
    have hden_ge : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ∀ k : Fin m,
        (999 / 1000 : ℝ) ≤ ‖(1 : ℂ) - (u : ℂ) * w k‖ := by
      intro u hu k
      have huw : ‖(u : ℂ) * w k‖ ≤ 1 / 1000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        have hβu : u * β ≤ 1 / 1000 := by
          have h := mul_le_mul_of_nonneg_right hu.2 hβ_pos.le
          dsimp [U₁] at h
          rwa [div_mul_cancel₀ _ hβ_pos.ne'] at h
        nlinarith [hw_norm k, hu.1]
      have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - (u : ℂ) * w k‖ + ‖(u : ℂ) * w k‖ := by
        have h := norm_le_norm_sub_add (1 : ℂ) ((u : ℂ) * w k)
        rwa [norm_one] at h
      linarith
    have hden_ne : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ∀ k : Fin m,
        (1 : ℂ) - (u : ℂ) * w k ≠ 0 := fun u hu k h0 => by
      have h := hden_ge u hu k
      rw [h0, norm_zero] at h
      linarith
    have hU₁_nn : 0 ≤ U₁ := by positivity
    have huIcc_eq : Set.uIcc (0 : ℝ) U₁ = Set.Icc (0 : ℝ) U₁ := Set.uIcc_of_le hU₁_nn
    have hGderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt G (-P₀ u * G u) u := by
      intro u hu
      rw [huIcc_eq] at hu
      have h := hasDerivAt_prod_one_sub Finset.univ w u (fun k _ => hden_ne u hu k)
      have hfun : G = fun t : ℝ => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * w k) := funext hG_eq_w
      rw [hfun]
      exact h
    have hPderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U₁, HasDerivAt P₀ (P₀' u) u := by
      intro u hu
      rw [huIcc_eq] at hu
      have hβu : β * u ≤ 1 / 2 := by
        have h := mul_le_mul_of_nonneg_left hu.2 hβ_pos.le
        dsimp [U₁] at h
        rw [mul_div_cancel₀ _ hβ_pos.ne'] at h
        linarith
      exact (rational_log_deriv_bounds Finset.univ w β u hβ_pos.le hu.1 hβu
        (fun k _ => hw_norm k)).1
    have hPcont : ContinuousOn P₀ (Set.uIcc (0 : ℝ) U₁) :=
      fun u hu => (hPderiv u hu).continuousAt.continuousWithinAt
    have hP'cont : ContinuousOn P₀' (Set.uIcc (0 : ℝ) U₁) := by
      rw [huIcc_eq]
      have hcont : ∀ S : Finset (Fin m),
          ContinuousOn (fun u : ℝ => ∑ k ∈ S, w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2)
            (Set.Icc (0 : ℝ) U₁) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | @insert a s ha ih =>
          have hfun : (fun u : ℝ => ∑ k ∈ insert a s, w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2) =
              fun u : ℝ => w a ^ 2 / ((1 : ℂ) - (u : ℂ) * w a) ^ 2 +
                ∑ k ∈ s, w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2 := by
            ext u; exact Finset.sum_insert ha
          rw [hfun]
          refine (ContinuousOn.div continuousOn_const ?_
            (fun u hu => pow_ne_zero 2 (hden_ne u hu a))).add ih
          exact ((continuous_const.sub
            (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn
      exact hcont Finset.univ
    have hPbound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀ u - p‖ ≤ (1002 / 1000 : ℝ) * Q * u := by
      intro u hu
      dsimp [P₀]
      rw [← hw_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin m, (w k / ((1 : ℂ) - (u : ℂ) * w k) - w k)‖
          ≤ ∑ k : Fin m, ‖w k / ((1 : ℂ) - (u : ℂ) * w k) - w k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, (1002 / 1000 : ℝ) * ‖w k‖ ^ 2 * u := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hdne := hden_ne u hu k
            have hdge := hden_ge u hu k
            have heq : w k / ((1 : ℂ) - (u : ℂ) * w k) - w k =
                (u : ℂ) * w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) := by
              rw [eq_div_iff hdne, sub_mul, div_mul_cancel₀ _ hdne]
              ring
            rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1, norm_pow,
              div_le_iff₀ (by linarith : 0 < ‖(1 : ℂ) - (u : ℂ) * w k‖)]
            have hfac_ge : (1 : ℝ) ≤ (1002 / 1000 : ℝ) * ‖(1 : ℂ) - (u : ℂ) * w k‖ := by linarith
            have hmul := mul_le_mul_of_nonneg_left hfac_ge (mul_nonneg hu.1 (sq_nonneg ‖w k‖))
            linarith
        _ = (1002 / 1000 : ℝ) * Q * u := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hw_sq_sum]
    have hP'bound : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖P₀' u‖ ≤ (1003 / 1000 : ℝ) * Q := by
      intro u hu
      dsimp [P₀']
      calc ‖∑ k : Fin m, w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2‖
          ≤ ∑ k : Fin m, ‖w k ^ 2 / ((1 : ℂ) - (u : ℂ) * w k) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, (1003 / 1000 : ℝ) * ‖w k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hdge := hden_ge u hu k
            rw [norm_div, norm_pow, norm_pow,
              div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < ‖(1 : ℂ) - (u : ℂ) * w k‖))]
            have hd2 : (999 / 1000 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - (u : ℂ) * w k‖ ^ 2 :=
              sq_le_sq' (by linarith) hdge
            nlinarith [sq_nonneg ‖w k‖]
        _ = (1003 / 1000 : ℝ) * Q := by
            rw [← Finset.mul_sum, hw_sq_sum]
    have hGlin : ∀ u ∈ Set.Icc (0 : ℝ) U₁, ‖G u‖ ≤ Real.exp (-p.re * u + Q * u ^ 2 / 2) := by
      intro u _
      rw [hG_eq_w u]
      have h := prod_one_sub_linear_exp_bound Finset.univ w u
      rwa [hw_sum, hw_sq_sum] at h
    -- Cubic log expansion identity + bound for `0 ≤ u` with `β * u < 1`
    have hcubic : ∀ u : ℝ, 0 ≤ u → β * u < 1 →
        G u = Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u) ∧
          ‖E u‖ ≤ β * u ^ 3 / (3 * (1 - β * u)) * Q := by
      intro u hu0 hβu
      have hfac : ∀ k : Fin m,
          (1 : ℂ) - (u : ℂ) * w k =
            Complex.exp (-(u : ℂ) * w k - ((u : ℂ) * w k) ^ 2 / 2 +
              (Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                ((u : ℂ) * w k) ^ 2 / 2)) := by
        intro k
        have huw : ‖(u : ℂ) * w k‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
          nlinarith [hw_norm k]
        have h := (complex_log_one_sub_cubic huw).1
        convert h using 2
        ring
      have hγQ : ∑ k : Fin m, w k ^ 2 = γ * (Q : ℂ) := by
        have hSc_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
        have h1 : ∑ k : Fin m, w k ^ 2 = Γ / ((m : ℂ) ^ 2) := by
          dsimp [w, Γ]
          simp_rw [div_pow]
          rw [← Finset.sum_div]
        have hQ_c : (Q : ℂ) = (S : ℂ) / (m : ℂ) := by
          dsimp only [Q]
          rw [Complex.ofReal_div, Complex.ofReal_natCast]
        have h2 : γ * (Q : ℂ) = Γ / ((m : ℂ) ^ 2) := by
          rw [hQ_c]
          dsimp only [γ]
          rw [div_mul_div_comm]
          have hden : ((m : ℂ) * (S : ℂ)) * (m : ℂ) = (m : ℂ) ^ 2 * (S : ℂ) := by
            rw [sq, mul_right_comm]
          rw [hden]
          exact mul_div_mul_right Γ ((m : ℂ) ^ 2) hSc_ne
        rw [h1, h2]
      constructor
      · rw [hG_eq_w u]
        calc ∏ k : Fin m, ((1 : ℂ) - (u : ℂ) * w k)
            = ∏ k : Fin m, Complex.exp (-(u : ℂ) * w k - ((u : ℂ) * w k) ^ 2 / 2 +
                (Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                  ((u : ℂ) * w k) ^ 2 / 2)) := Finset.prod_congr rfl fun k _ => hfac k
          _ = Complex.exp (∑ k : Fin m, (-(u : ℂ) * w k - ((u : ℂ) * w k) ^ 2 / 2 +
                (Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                  ((u : ℂ) * w k) ^ 2 / 2))) := (Complex.exp_sum _ _).symm
          _ = Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u) := by
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              have hsum1 : ∑ k : Fin m, -(u : ℂ) * w k = -p * (u : ℂ) := by
                rw [← Finset.mul_sum, hw_sum]; ring
              have hsum2 : ∑ k : Fin m, ((u : ℂ) * w k) ^ 2 / 2 =
                  γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 := by
                simp_rw [mul_pow]
                rw [← Finset.sum_div, ← Finset.mul_sum, hγQ]
                ring
              change (∑ k : Fin m, -(u : ℂ) * w k) - (∑ k : Fin m, ((u : ℂ) * w k) ^ 2 / 2) +
                  E u = -p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u
              rw [hsum1, hsum2]
      · dsimp [E]
        calc ‖∑ k : Fin m, (Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                ((u : ℂ) * w k) ^ 2 / 2)‖
            ≤ ∑ k : Fin m, ‖Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                ((u : ℂ) * w k) ^ 2 / 2‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin m, β * u ^ 3 / (3 * (1 - β * u)) * ‖w k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have huw_le : ‖(u : ℂ) * w k‖ ≤ β * u := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
                nlinarith [hw_norm k]
              have huw_lt : ‖(u : ℂ) * w k‖ < 1 := lt_of_le_of_lt huw_le hβu
              have hterm := (complex_log_one_sub_cubic huw_lt).2
              have hnum : ‖(u : ℂ) * w k‖ ^ 3 ≤ β * u ^ 3 * ‖w k‖ ^ 2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0, mul_pow]
                have hmul := mul_le_mul_of_nonneg_right (hw_norm k)
                  (mul_nonneg (pow_nonneg hu0 3) (sq_nonneg ‖w k‖))
                linarith only [hmul,
                  show u ^ 3 * ‖w k‖ ^ 3 = ‖w k‖ * (u ^ 3 * ‖w k‖ ^ 2) by ring,
                  show β * u ^ 3 * ‖w k‖ ^ 2 = β * (u ^ 3 * ‖w k‖ ^ 2) by ring]
              have hden : 3 * (1 - β * u) ≤ 3 * (1 - ‖(u : ℂ) * w k‖) := by linarith
              calc ‖Complex.log ((1 : ℂ) - (u : ℂ) * w k) + (u : ℂ) * w k +
                      ((u : ℂ) * w k) ^ 2 / 2‖
                  ≤ ‖(u : ℂ) * w k‖ ^ 3 / (3 * (1 - ‖(u : ℂ) * w k‖)) := hterm
                _ ≤ (β * u ^ 3 * ‖w k‖ ^ 2) / (3 * (1 - β * u)) :=
                    div_le_div₀ (by positivity) hnum (by linarith) hden
                _ = β * u ^ 3 / (3 * (1 - β * u)) * ‖w k‖ ^ 2 := by ring
          _ = β * u ^ 3 / (3 * (1 - β * u)) * Q := by
              rw [← Finset.mul_sum, hw_sq_sum]
    have hparams : p.re < 1 / 100 →
        (97 / 100 : ℝ) * β < Q ∧ (95 / 100 : ℝ) ≤ γ.re ∧ ‖γ‖ ≤ 1 := by
      intro hpA
      have hp' := large_offset_small_A_params nc.hm hr_ge (by linarith) v d e hd hv_norm
        he_eq he_ge he_sum hS_upper hpA
      exact ⟨hp'.2.2.1, hp'.2.2.2.2.2.1.le, hp'.2.2.2.2.2.2⟩
    have hGquad : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) U₁,
        ‖G u‖ ≤ Real.exp (-(47 / 100 : ℝ) * Q * u ^ 2) := by
      intro hpA u hu
      have ⟨_, hγre, _⟩ := hparams hpA
      have hβu : β * u ≤ 1 / 1000 := by
        have h := mul_le_mul_of_nonneg_left hu.2 hβ_pos.le
        dsimp [U₁] at h
        rwa [mul_div_cancel₀ _ hβ_pos.ne'] at h
      have ⟨hGf, hEb⟩ := hcubic u hu.1 (by linarith)
      rw [hGf, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_split : (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u).re =
          -p.re * u - γ.re * Q * u ^ 2 / 2 + (E u).re := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]
      rw [hre_split]
      have hEre : (E u).re ≤ (1 / 2997 : ℝ) * Q * u ^ 2 := by
        have h1 : (E u).re ≤ ‖E u‖ := Complex.re_le_norm _
        have h2 : β * u ^ 3 / (3 * (1 - β * u)) * Q ≤ (1 / 2997 : ℝ) * Q * u ^ 2 := by
          have hnum : β * u ^ 3 = (β * u) * u ^ 2 := by ring
          rw [hnum]
          have hfrac : β * u / (3 * (1 - β * u)) ≤ 1 / 2997 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          have hmul := mul_le_mul_of_nonneg_right hfrac (mul_nonneg (sq_nonneg u) hQ_pos.le)
          convert hmul using 1 <;> ring
        exact h1.trans (hEb.trans h2)
      have hγ_term : (95 / 100 : ℝ) * (Q * u ^ 2 / 2) ≤ γ.re * (Q * u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hγre (by positivity)
      have hp_term : 0 ≤ p.re * u := mul_nonneg hp_re hu.1
      have hQu2_nn : 0 ≤ Q * u ^ 2 := mul_nonneg hQ_pos.le (sq_nonneg u)
      linarith only [hγ_term, hp_term, hEre, hQu2_nn,
        show γ.re * Q * u ^ 2 / 2 = γ.re * (Q * u ^ 2 / 2) by ring,
        show (95 / 100 : ℝ) * (Q * u ^ 2 / 2) = (95 / 200 : ℝ) * Q * u ^ 2 by ring]
    have hsmall_u : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
        β * u ≤ 1 / 10 ^ 5 := by
      intro hpA u hu
      have ⟨hQlow, _, _⟩ := hparams hpA
      have hsqQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
      have h1 : β * u ≤ 6 * β / Real.sqrt Q := by
        have h := mul_le_mul_of_nonneg_left hu.2 hβ_pos.le
        linarith only [h, show β * (6 / Real.sqrt Q) = 6 * β / Real.sqrt Q by ring]
      have h2 : 6 * β / Real.sqrt Q ≤ 1 / 10 ^ 5 := by
        rw [div_le_iff₀ hsqQ_pos]
        have hsq : (6 * β) ^ 2 ≤ ((1 / 10 ^ 5 : ℝ) * Real.sqrt Q) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hQ_pos.le]
          have hβ2 : β ^ 2 ≤ (1 / 10 ^ 12 : ℝ) * β := by nlinarith [hβ_pos, hβ_gt]
          linarith only [hβ2, hQlow, hβ_pos]
        nlinarith [hβ_pos, hsqQ_pos]
      exact h1.trans h2
    have hGform : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
        G u = Complex.exp (-p * (u : ℂ) - γ * (Q : ℂ) * (u : ℂ) ^ 2 / 2 + E u) := by
      intro hpA u hu
      exact (hcubic u hu.1 (lt_of_le_of_lt (hsmall_u hpA u hu) (by norm_num))).1
    have hEbound : p.re < 1 / 100 → ∀ u ∈ Set.Icc (0 : ℝ) (6 / Real.sqrt Q),
        ‖E u‖ ≤ (34 / 100000000 : ℝ) * (Real.sqrt Q * u) ^ 3 := by
      intro hpA u hu
      have ⟨hQlow, _, _⟩ := hparams hpA
      have hβu := hsmall_u hpA u hu
      have hEb := (hcubic u hu.1 (lt_of_le_of_lt hβu (by norm_num))).2
      have hsqQ_pos : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
      have hcoef : β / (3 * (1 - β * u)) ≤ (34 / 100000000 : ℝ) * Real.sqrt Q := by
        have h1 : β / (3 * (1 - β * u)) ≤ β / (3 * (99999 / 100000 : ℝ)) :=
          div_le_div_of_nonneg_left hβ_pos.le (by norm_num) (by linarith)
        have h2 : β / (3 * (99999 / 100000 : ℝ)) ≤ (34 / 100000000 : ℝ) * Real.sqrt Q := by
          have hsq : (β / (3 * (99999 / 100000 : ℝ))) ^ 2 ≤
              ((34 / 100000000 : ℝ) * Real.sqrt Q) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hQ_pos.le, div_pow]
            have hβ2 : β ^ 2 ≤ (1 / 10 ^ 12 : ℝ) * β := by nlinarith [hβ_pos, hβ_gt]
            have hconst : (1 / 10 ^ 12 : ℝ) / (3 * (99999 / 100000 : ℝ)) ^ 2 ≤
                (34 / 100000000 : ℝ) ^ 2 * (97 / 100 : ℝ) := by norm_num
            calc β ^ 2 / (3 * (99999 / 100000 : ℝ)) ^ 2
                ≤ ((1 / 10 ^ 12 : ℝ) * β) / (3 * (99999 / 100000 : ℝ)) ^ 2 :=
                  div_le_div_of_nonneg_right hβ2 (by positivity)
              _ = ((1 / 10 ^ 12 : ℝ) / (3 * (99999 / 100000 : ℝ)) ^ 2) * β := by ring
              _ ≤ ((34 / 100000000 : ℝ) ^ 2 * (97 / 100 : ℝ)) * β :=
                  mul_le_mul_of_nonneg_right hconst hβ_pos.le
              _ = (34 / 100000000 : ℝ) ^ 2 * ((97 / 100 : ℝ) * β) := by ring
              _ ≤ (34 / 100000000 : ℝ) ^ 2 * Q :=
                  mul_le_mul_of_nonneg_left hQlow.le (by positivity)
          nlinarith [hβ_pos, hsqQ_pos]
        exact h1.trans h2
      have hcube_eq : (Real.sqrt Q * u) ^ 3 = Real.sqrt Q * (u ^ 3 * Q) := by
        have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ_pos.le
        calc (Real.sqrt Q * u) ^ 3 = Real.sqrt Q * Real.sqrt Q ^ 2 * u ^ 3 := by ring
          _ = Real.sqrt Q * Q * u ^ 3 := by rw [hsq]
          _ = Real.sqrt Q * (u ^ 3 * Q) := by ring
      rw [hcube_eq]
      have hEb_eq : β * u ^ 3 / (3 * (1 - β * u)) * Q =
          (β / (3 * (1 - β * u))) * (u ^ 3 * Q) := by ring
      rw [hEb_eq] at hEb
      have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hu.1 3) hQ_pos.le)
      linarith
    exact thm_large_small_scale_closure hr_ge hm_ge hβ_gt hQ_pos hQ_le hp_re hp_lt3
      hG0 hP0 hGcont hGenv hGderiv hPderiv hPcont hP'cont hPbound hP'bound hGlin
      (fun hpA => (hparams hpA).1) (fun hpA => (hparams hpA).2.1) (fun hpA => (hparams hpA).2.2)
      hGquad hGform hEbound hJ_upper

end LargeOffsetClosureNormalized

#print axioms large_offset_second_moment_le
#print axioms hasDerivAt_prod_one_sub
#print axioms prod_one_sub_linear_exp_bound
#print axioms thm_large_normalized

/-! ## Section 4 End-to-End Closure (`thm:compact`) on `NormalizedCounterexample`

    Builds the Section 4 uniform chord envelope (`lem:chord-all`), the universal
    second-moment lower bound `S > 10^{-7}` on `0.0005 ≤ r`, the compact-range
    envelope `|F(t)| ≤ exp(-10^{-50} m min(t^2, t(1-t)))`, and the small-`A`
    parameter estimates. -/

section CompactRangeNormalized

/-- Pointwise chord exponential bound for `1 - t v`:
    for `‖v‖ ≤ r` (`0 ≤ r`), `L = ‖1 - v‖`, and `0 ≤ t ≤ 1`,
    `‖1 - t v‖ ≤ exp(t (L - 1) - (t² (L - 1)² + t (1 - t) (‖v‖² - (L - 1)²)) / (2 (1 + r)²))`. -/
theorem pointwise_chord_exp_bound {v : ℂ} {r t : ℝ} (hr : 0 ≤ r) (hv : ‖v‖ ≤ r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let L : ℝ := ‖(1 : ℂ) - v‖
    ‖(1 : ℂ) - (t : ℂ) * v‖ ≤
      Real.exp (t * (L - 1) -
        (t ^ 2 * (L - 1) ^ 2 + t * (1 - t) * (‖v‖ ^ 2 - (L - 1) ^ 2)) / (2 * (1 + r) ^ 2)) := by
  intro L
  set Q : ℝ := ‖(1 : ℂ) - (t : ℂ) * v‖
  by_cases hQ0 : Q = 0
  · rw [hQ0]
    exact (Real.exp_pos _).le
  · have hQpos : 0 < Q := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQ0)
    set X : ℝ := (1 - t) + t * L
    have hQX : Q ≤ X := by
      have hsplit : (1 : ℂ) - (t : ℂ) * v = ((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * ((1 : ℂ) - v) := by
        push_cast; ring
      calc Q = ‖((1 - t : ℝ) : ℂ) * 1 + (t : ℂ) * ((1 : ℂ) - v)‖ := by dsimp [Q]; rw [hsplit]
        _ ≤ ‖((1 - t : ℝ) : ℂ) * 1‖ + ‖(t : ℂ) * ((1 : ℂ) - v)‖ := norm_add_le _ _
        _ = (1 - t) + t * L := by
            rw [norm_mul, norm_mul, norm_one, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Real.norm_of_nonneg ht0]
    have hXpos : 0 < X := lt_of_lt_of_le hQpos hQX
    have hL_le : L ≤ 1 + r := by
      calc L = ‖(1 : ℂ) - v‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖v‖ := norm_sub_le _ _
        _ = 1 + ‖v‖ := by rw [norm_one]
        _ ≤ 1 + r := by linarith
    have hXM : X ≤ 1 + r := by
      dsimp [X]
      nlinarith
    have hQ2 : Q ^ 2 = (1 - t) + t * L ^ 2 - t * (1 - t) * ‖v‖ ^ 2 := by
      have hQsq : Q ^ 2 = 1 - 2 * t * v.re + t ^ 2 * (v.re ^ 2 + v.im ^ 2) := by
        dsimp [Q]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
          Complex.mul_im, zero_sub]
        ring
      have hLsq : L ^ 2 = 1 - 2 * v.re + (v.re ^ 2 + v.im ^ 2) := by
        dsimp [L]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        ring
      have hvsq : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hQsq, hLsq, hvsq]
      ring
    have hXsub : X - 1 = t * (L - 1) := by dsimp [X]; ring
    have hX2Q2 : X ^ 2 - Q ^ 2 = t * (1 - t) * (‖v‖ ^ 2 - (L - 1) ^ 2) := by
      rw [hQ2]; dsimp [X]; ring
    have hgap := log_chord_gap (by norm_num : (0 : ℝ) < 1) hXpos hQpos hQX
      (by linarith : (1 : ℝ) ≤ 1 + r) hXM
    simp only [div_one] at hgap
    rw [hXsub, hX2Q2, mul_pow] at hgap
    have hexp := Real.exp_le_exp.mpr hgap
    rwa [Real.exp_log hQpos] at hexp

/-- Section 4 (`lem:chord-all`): uniform chord envelope and moment relations
    `0 ≤ D ≤ A`, `V = S - 2 A + 2 D`, `0 ≤ V ≤ S`, and
    `‖∏ (1 - t v_k)‖ ≤ exp(-m D t - m / (2 (1 + r)²) * (t² V + t (1 - t) (S - V)))`. -/
theorem lem_chord_envelope {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r)
    (v : Fin m → ℂ) (hv : ∀ k, ‖v k‖ ≤ r)
    (hLsum : (∑ k : Fin m, ‖(1 : ℂ) - v k‖) ≤ (m : ℝ)) :
    let L : Fin m → ℝ := fun k => ‖(1 : ℂ) - v k‖
    let D : ℝ := 1 - (∑ k : Fin m, L k) / (m : ℝ)
    let A : ℝ := ((∑ k : Fin m, v k) / (m : ℂ)).re
    let S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    let V : ℝ := (∑ k : Fin m, (L k - 1) ^ 2) / (m : ℝ)
    0 ≤ D ∧ D ≤ A ∧ V = S - 2 * A + 2 * D ∧ 0 ≤ V ∧ V ≤ S ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
          Real.exp (-(m : ℝ) * D * t -
            (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V))) := by
  intro L D A S V
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA_eq : A = (∑ k : Fin m, (v k).re) / (m : ℝ) := by
    dsimp [A]
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
  have hD_nn : 0 ≤ D := by
    dsimp [D]
    have hdiv : (∑ k : Fin m, L k) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hLsum
    linarith
  have hD_le_A : D ≤ A := by
    rw [hA_eq]
    dsimp [D]
    have hsum : (m : ℝ) - ∑ k : Fin m, (v k).re ≤ ∑ k : Fin m, L k := by
      calc (m : ℝ) - ∑ k : Fin m, (v k).re
          = ∑ k : Fin m, (1 - (v k).re) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
        _ ≤ ∑ k : Fin m, L k := Finset.sum_le_sum fun k _ => by
            have hre : ((1 : ℂ) - v k).re = 1 - (v k).re := by simp
            rw [← hre]
            exact Complex.re_le_norm _
    have hdiv : 1 - (∑ k : Fin m, (v k).re) / (m : ℝ) ≤ (∑ k : Fin m, L k) / (m : ℝ) := by
      rw [one_sub_div hm_pos.ne']
      exact div_le_div_of_nonneg_right hsum hm_pos.le
    linarith
  have hV_eq : V = S - 2 * A + 2 * D := by
    rw [hA_eq]
    dsimp [V, S, D]
    have hpt : ∀ k : Fin m, (L k - 1) ^ 2 = ‖v k‖ ^ 2 - 2 * (v k).re + 2 * (1 - L k) := by
      intro k
      have hLsq : L k ^ 2 = 1 - 2 * (v k).re + ‖v k‖ ^ 2 := by
        dsimp [L]
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        ring
      linarith
    have hsum : ∑ k : Fin m, (L k - 1) ^ 2 =
        (∑ k : Fin m, ‖v k‖ ^ 2) - 2 * (∑ k : Fin m, (v k).re) +
          2 * ((m : ℝ) - ∑ k : Fin m, L k) := by
      calc ∑ k : Fin m, (L k - 1) ^ 2
          = ∑ k : Fin m, (‖v k‖ ^ 2 - 2 * (v k).re + 2 * (1 - L k)) :=
            Finset.sum_congr rfl fun k _ => hpt k
        _ = (∑ k : Fin m, ‖v k‖ ^ 2) - 2 * (∑ k : Fin m, (v k).re) +
              2 * ((m : ℝ) - ∑ k : Fin m, L k) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]
    field_simp [hm_pos.ne']
  have hV_nn : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hV_le_S : V ≤ S := by
    dsimp [V, S]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) hm_pos.le
    have habs : |L k - 1| ≤ ‖v k‖ := by
      have h1 := abs_norm_sub_norm_le ((1 : ℂ) - v k) (1 : ℂ)
      simpa [L] using h1
    have hsq : |L k - 1| ^ 2 ≤ ‖v k‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  refine ⟨hD_nn, hD_le_A, hV_eq, hV_nn, hV_le_S, fun t ht => ?_⟩
  rw [norm_prod]
  have hprod_le : ∏ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤
      ∏ k : Fin m, Real.exp (t * (L k - 1) -
        (t ^ 2 * (L k - 1) ^ 2 + t * (1 - t) * (‖v k‖ ^ 2 - (L k - 1) ^ 2)) /
          (2 * (1 + r) ^ 2)) := by
    have hpt : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤
          Real.exp (t * (L k - 1) -
            (t ^ 2 * (L k - 1) ^ 2 + t * (1 - t) * (‖v k‖ ^ 2 - (L k - 1) ^ 2)) /
              (2 * (1 + r) ^ 2)) := fun k _ => pointwise_chord_exp_bound hr (hv k) ht.1 ht.2
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpt a (Finset.mem_univ a)) ih
        (Finset.prod_nonneg fun k _ => norm_nonneg _)
        (Real.exp_pos _).le
  calc ∏ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖
      ≤ ∏ k : Fin m, Real.exp (t * (L k - 1) -
          (t ^ 2 * (L k - 1) ^ 2 + t * (1 - t) * (‖v k‖ ^ 2 - (L k - 1) ^ 2)) /
            (2 * (1 + r) ^ 2)) := hprod_le
    _ = Real.exp (∑ k : Fin m, (t * (L k - 1) -
          (t ^ 2 * (L k - 1) ^ 2 + t * (1 - t) * (‖v k‖ ^ 2 - (L k - 1) ^ 2)) /
            (2 * (1 + r) ^ 2))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(m : ℝ) * D * t -
          (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V))) := by
        congr 1
        have hsum1 : ∑ k : Fin m, t * (L k - 1) = -(m : ℝ) * D * t := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp [D]
          field_simp [hm_pos.ne']
          ring
        have hsum2 : ∑ k : Fin m, (t ^ 2 * (L k - 1) ^ 2 +
              t * (1 - t) * (‖v k‖ ^ 2 - (L k - 1) ^ 2)) / (2 * (1 + r) ^ 2) =
            (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V)) := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_sub_distrib]
          dsimp [V, S]
          have h1r : (2 * (1 + r) ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hm_pos.ne', h1r]
        rw [Finset.sum_sub_distrib, hsum1, hsum2]

/-- Universal lower bound on the normalized second moment `S = r² s` for any
    `NormalizedCounterexample m`: `S ≥ (r / (1 + r))²`, and in particular `S > 10^{-7}`
    whenever `r ≥ 1/2000`. -/
theorem compact_second_moment_lower {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖) :
    let r : ℝ := ‖nc.z 0 - nc.b‖
    let v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
    let S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    (r / (1 + r)) ^ 2 ≤ S ∧ (1 / (10 : ℝ) ^ 7) < S := by
  intro r v S
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set d : Fin m → ℝ := fun k => ‖nc.z 0 - nc.ζ k‖
  have hd_pos : ∀ k : Fin m, 0 < d k := fun k => lt_trans zero_lt_one (nc.hcrit k)
  have hd_sum : ∑ k : Fin m, d k ≤ (1 + r) * (m : ℝ) := by
    have hpt : ∀ k : Fin m, d k ≤ r + ‖nc.ζ k - nc.b‖ := fun k => by
      have heq : nc.z 0 - nc.ζ k = (nc.z 0 - nc.b) - (nc.ζ k - nc.b) := by ring
      calc d k = ‖(nc.z 0 - nc.b) - (nc.ζ k - nc.b)‖ := by dsimp [d]; rw [heq]
        _ ≤ ‖nc.z 0 - nc.b‖ + ‖nc.ζ k - nc.b‖ := norm_sub_le _ _
    calc ∑ k : Fin m, d k
        ≤ ∑ k : Fin m, (r + ‖nc.ζ k - nc.b‖) := Finset.sum_le_sum fun k _ => hpt k
      _ = (m : ℝ) * r + ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (m : ℝ) * r + (m : ℝ) := by linarith [nc.majorization]
      _ = (1 + r) * (m : ℝ) := by ring
  have hcs1 : (m : ℝ) ^ 2 ≤ (∑ k : Fin m, d k) * (∑ k : Fin m, (d k)⁻¹) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun k => Real.sqrt (d k)) (fun k => (Real.sqrt (d k))⁻¹)
    have hlhs : ∑ k : Fin m, Real.sqrt (d k) * (Real.sqrt (d k))⁻¹ = (m : ℝ) := by
      have h1 : ∀ k : Fin m, Real.sqrt (d k) * (Real.sqrt (d k))⁻¹ = 1 := fun k =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos k)).ne'
      simp [h1]
    have hr1 : ∑ k : Fin m, Real.sqrt (d k) ^ 2 = ∑ k : Fin m, d k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hd_pos k).le
    have hr2 : ∑ k : Fin m, ((Real.sqrt (d k))⁻¹) ^ 2 = ∑ k : Fin m, (d k)⁻¹ :=
      Finset.sum_congr rfl fun k _ => by rw [inv_pow, Real.sq_sqrt (hd_pos k).le]
    rwa [hlhs, hr1, hr2] at h
  have hcs2 : (∑ k : Fin m, (d k)⁻¹) ^ 2 ≤ (∑ k : Fin m, ((d k)⁻¹) ^ 2) * (m : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun k => (d k)⁻¹) (fun _ => (1 : ℝ))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hsum_inv_nn : 0 ≤ ∑ k : Fin m, (d k)⁻¹ :=
    Finset.sum_nonneg fun k _ => inv_nonneg.mpr (hd_pos k).le
  have hsum_d_nn : 0 ≤ ∑ k : Fin m, d k := Finset.sum_nonneg fun k _ => (hd_pos k).le
  have hstep1 : (m : ℝ) ^ 2 ≤ (1 + r) * (m : ℝ) * (∑ k : Fin m, (d k)⁻¹) := by
    calc (m : ℝ) ^ 2 ≤ (∑ k : Fin m, d k) * (∑ k : Fin m, (d k)⁻¹) := hcs1
      _ ≤ ((1 + r) * (m : ℝ)) * (∑ k : Fin m, (d k)⁻¹) :=
          mul_le_mul_of_nonneg_right hd_sum hsum_inv_nn
  have hstep2 : (m : ℝ) ≤ (1 + r) * (∑ k : Fin m, (d k)⁻¹) := by
    nlinarith [hm_pos]
  have hstep3 : (m : ℝ) ^ 2 ≤ (1 + r) ^ 2 * ((∑ k : Fin m, ((d k)⁻¹) ^ 2) * (m : ℝ)) := by
    calc (m : ℝ) ^ 2 ≤ ((1 + r) * (∑ k : Fin m, (d k)⁻¹)) ^ 2 :=
          pow_le_pow_left₀ hm_pos.le hstep2 2
      _ = (1 + r) ^ 2 * (∑ k : Fin m, (d k)⁻¹) ^ 2 := by ring
      _ ≤ (1 + r) ^ 2 * ((∑ k : Fin m, ((d k)⁻¹) ^ 2) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  have hs_lower : (1 + r)⁻¹ ^ 2 ≤ (∑ k : Fin m, ((d k)⁻¹) ^ 2) / (m : ℝ) := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + r)) hm_pos]
    nlinarith [hm_pos]
  have hS_eq : S = r ^ 2 * ((∑ k : Fin m, ((d k)⁻¹) ^ 2) / (m : ℝ)) := by
    dsimp [S, v, d, r]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_div, div_pow, div_eq_mul_inv, inv_pow]
  have hS_ge : (r / (1 + r)) ^ 2 ≤ S := by
    rw [hS_eq, div_pow, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hs_lower (sq_nonneg r)
  have hS_gt : (1 / (10 : ℝ) ^ 7) < S := by
    have hfrac : (1 / 2001 : ℝ) ≤ r / (1 + r) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith : 0 < 1 + r)]
      linarith
    have hsq : (1 / 2001 : ℝ) ^ 2 ≤ (r / (1 + r)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hfrac 2
    have hnum : (1 / (10 : ℝ) ^ 7) < (1 / 2001 : ℝ) ^ 2 := by norm_num
    linarith
  exact ⟨hS_ge, hS_gt⟩

/-- Section 4 (`eq:compact-envelope`): for `1/2000 ≤ r ≤ 10^{20}` and `t ∈ [0, 1]`,
    `‖∏ k, (1 - t v_k)‖ ≤ exp(-10^{-50} * m * min(t², t (1 - t)))`. -/
theorem compact_envelope_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖ ≤
      Real.exp (-(1 / (10 : ℝ) ^ 50) * (m : ℝ) * min (t ^ 2) (t * (1 - t))) := by
  set r : ℝ := ‖nc.z 0 - nc.b‖
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v, r]
    rw [norm_div, div_le_iff₀ (lt_trans zero_lt_one (nc.hcrit k))]
    nlinarith [nc.hcrit k, hr_pos]
  have hLsum : (∑ k : Fin m, ‖(1 : ℂ) - v k‖) ≤ (m : ℝ) := by
    calc ∑ k : Fin m, ‖(1 : ℂ) - v k‖
        ≤ ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdk : 1 < ‖nc.z 0 - nc.ζ k‖ := nc.hcrit k
          have hdk_pos : 0 < ‖nc.z 0 - nc.ζ k‖ := lt_trans zero_lt_one hdk
          have hdk_ne : nc.z 0 - nc.ζ k ≠ 0 := norm_pos_iff.mp hdk_pos
          have hsub : (1 : ℂ) - v k = (nc.b - nc.ζ k) / (nc.z 0 - nc.ζ k) := by
            dsimp [v]; field_simp [hdk_ne]; ring
          rw [hsub, norm_div, norm_sub_rev, div_le_iff₀ hdk_pos]
          nlinarith [norm_nonneg (nc.ζ k - nc.b)]
      _ ≤ (m : ℝ) := nc.majorization
  have henv := lem_chord_envelope nc.hm hr_pos.le v hv_le hLsum
  obtain ⟨hD_nn, _, _, hV_nn, hV_le_S, hF_le⟩ := henv
  have hS_gt := (compact_second_moment_lower nc hr_lo).2
  set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
  set V : ℝ := (∑ k : Fin m, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (m : ℝ)
  set D : ℝ := 1 - (∑ k : Fin m, ‖(1 : ℂ) - v k‖) / (m : ℝ)
  have hF_t := hF_le t ht
  refine hF_t.trans (Real.exp_le_exp.mpr ?_)
  have hmin_le : min (t ^ 2) (t * (1 - t)) * S ≤ t ^ 2 * V + t * (1 - t) * (S - V) := by
    have h1 : min (t ^ 2) (t * (1 - t)) * V ≤ t ^ 2 * V :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hV_nn
    have h2 : min (t ^ 2) (t * (1 - t)) * (S - V) ≤ t * (1 - t) * (S - V) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    linarith
  have hmin_nn : 0 ≤ min (t ^ 2) (t * (1 - t)) := le_min (sq_nonneg t) (mul_nonneg ht.1 (by linarith [ht.2]))
  have hcoef : (1 / (10 : ℝ) ^ 50) ≤ S / (2 * (1 + r) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1r2 : (1 + r) ^ 2 ≤ (1 + (10 : ℝ) ^ 20) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hnum : (2 : ℝ) * (1 + (10 : ℝ) ^ 20) ^ 2 ≤ (10 : ℝ) ^ 50 * (1 / (10 : ℝ) ^ 7) := by
      norm_num
    have hS_mul : (10 : ℝ) ^ 50 * (1 / (10 : ℝ) ^ 7) ≤ (10 : ℝ) ^ 50 * S :=
      mul_le_mul_of_nonneg_left hS_gt.le (by positivity)
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hD_term : 0 ≤ (m : ℝ) * D * t := mul_nonneg (mul_nonneg hm_nn hD_nn) ht.1
  have hpen : (1 / (10 : ℝ) ^ 50) * (m : ℝ) * min (t ^ 2) (t * (1 - t)) ≤
      (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V)) := by
    calc (1 / (10 : ℝ) ^ 50) * (m : ℝ) * min (t ^ 2) (t * (1 - t))
        ≤ (S / (2 * (1 + r) ^ 2)) * (m : ℝ) * min (t ^ 2) (t * (1 - t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hm_nn) hmin_nn
      _ = (m : ℝ) / (2 * (1 + r) ^ 2) * (min (t ^ 2) (t * (1 - t)) * S) := by ring
      _ ≤ (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V)) :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)
  linarith

/-- Section 4 (`lem:compact-smallA`) parameter bridge: when `A ≤ S / (100 (1 + r))`
    and `0 < r ≤ 10^{20}`, one gets `V ≥ 0.98 S`, `Re Γ ≥ 0.96 R²`,
    `‖p‖² ≤ 0.0201 S`, and the Gaussian envelope `‖F(t)‖ ≤ exp(-10^{-42} R² t²)`
    for all `t ∈ [0, 1]`. -/
theorem compact_smallA_params {m : ℕ} (hm : 0 < m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_hi : r ≤ (10 : ℝ) ^ 20)
    (v : Fin m → ℂ) (hv : ∀ k, ‖v k‖ ≤ r)
    (hLsum : (∑ k : Fin m, ‖(1 : ℂ) - v k‖) ≤ (m : ℝ))
    (hA_le : ((∑ k : Fin m, v k) / (m : ℂ)).re ≤
      ((∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)) / (100 * (1 + r))) :
    let p : ℂ := (∑ k : Fin m, v k) / (m : ℂ)
    let S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
    let Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
    let R2 : ℝ := (m : ℝ) * S
    (96 / 100 : ℝ) * R2 ≤ Γ.re ∧
      ‖p‖ ^ 2 ≤ (201 / 10000 : ℝ) * S ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
          Real.exp (-(1 / (10 : ℝ) ^ 42) * R2 * t ^ 2) := by
  intro p S Γ R2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1r_ge1 : (1 : ℝ) ≤ 1 + r := by linarith
  have hS_nn : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hS_le_r2 : S ≤ r ^ 2 := by
    dsimp [S]
    rw [div_le_iff₀ hm_pos]
    calc ∑ k : Fin m, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin m, r ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hv k) 2
      _ = r ^ 2 * (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hchord := lem_chord_gamma_lower hm hr0 v hv hLsum
  obtain ⟨hA_nn, him_le, hΓ_le⟩ := hchord
  have henv := lem_chord_envelope hm hr0 v hv hLsum
  obtain ⟨hD_nn, _, hV_eq, hV_nn, hV_le_S, hF_le⟩ := henv
  have h1rA_le : (1 + r) * p.re ≤ S / 100 := by
    have hmul := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 1 + r)
    have heq : (1 + r) * (S / (100 * (1 + r))) = S / 100 := by
      field_simp [(by positivity : (1 + r : ℝ) ≠ 0)]
    linarith
  have hΓ_re : (96 / 100 : ℝ) * R2 ≤ Γ.re := by
    have hdiv : (Γ / (m : ℂ)).re = Γ.re / (m : ℝ) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
    rw [hdiv] at hΓ_le
    have h1 : (96 / 100 : ℝ) * S ≤ Γ.re / (m : ℝ) := by linarith
    rw [le_div_iff₀ hm_pos] at h1
    dsimp [R2]; linarith
  have hp_norm_sq : ‖p‖ ^ 2 ≤ (201 / 10000 : ℝ) * S := by
    have hp_im_sq : p.im ^ 2 ≤ (2 / 100 : ℝ) * S := by
      have hpim : p.im = (∑ k : Fin m, (v k).im) / (m : ℝ) := by
        dsimp [p]
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_im, Complex.im_sum]
      have hcs : (∑ k : Fin m, (v k).im) ^ 2 ≤ (∑ k : Fin m, (v k).im ^ 2) * (m : ℝ) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun k => (v k).im) (fun _ => (1 : ℝ))
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
      have h1 : p.im ^ 2 ≤ (∑ k : Fin m, (v k).im ^ 2) / (m : ℝ) := by
        rw [hpim, div_pow, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
        nlinarith [hcs, hm_pos]
      linarith [him_le, h1rA_le]
    have hp_re_sq : p.re ^ 2 ≤ (1 / 10000 : ℝ) * S := by
      have h1 : p.re ^ 2 ≤ (S / (100 * (1 + r))) ^ 2 :=
        pow_le_pow_left₀ hA_nn hA_le 2
      have h2 : S ≤ (1 + r) ^ 2 := by nlinarith [hS_le_r2, hr0]
      have h3 : (S / (100 * (1 + r))) ^ 2 ≤ (1 / 10000 : ℝ) * S := by
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (100 * (1 + r)) ^ 2)]
        nlinarith [h2, hS_nn]
      exact h1.trans h3
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith
  refine ⟨hΓ_re, hp_norm_sq, fun t ht => ?_⟩
  set V : ℝ := (∑ k : Fin m, (‖(1 : ℂ) - v k‖ - 1) ^ 2) / (m : ℝ)
  set D : ℝ := 1 - (∑ k : Fin m, ‖(1 : ℂ) - v k‖) / (m : ℝ)
  have hV_ge : (98 / 100 : ℝ) * S ≤ V := by
    have hA_le_S100 : p.re ≤ S / 100 := by nlinarith [h1rA_le, hA_nn, hr0]
    linarith [hV_eq, hD_nn]
  refine (hF_le t ht).trans (Real.exp_le_exp.mpr ?_)
  have hD_term : 0 ≤ (m : ℝ) * D * t := mul_nonneg (mul_nonneg hm_pos.le hD_nn) ht.1
  have hSV_term : 0 ≤ t * (1 - t) * (S - V) :=
    mul_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by linarith)
  have hcoef : (1 / (10 : ℝ) ^ 42) ≤ (98 / 100 : ℝ) / (2 * (1 + r) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1r2 : (1 + r) ^ 2 ≤ (1 + (10 : ℝ) ^ 20) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at h1r2 ⊢
    linarith
  have hpen : (1 / (10 : ℝ) ^ 42) * R2 * t ^ 2 ≤
      (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V)) := by
    calc (1 / (10 : ℝ) ^ 42) * R2 * t ^ 2
        ≤ ((98 / 100 : ℝ) / (2 * (1 + r) ^ 2)) * R2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (mul_nonneg hm_pos.le hS_nn)) (sq_nonneg t)
      _ = (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * ((98 / 100 : ℝ) * S)) := by dsimp [R2]; ring
      _ ≤ (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V + t * (1 - t) * (S - V)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htV : t ^ 2 * ((98 / 100 : ℝ) * S) ≤ t ^ 2 * V :=
            mul_le_mul_of_nonneg_left hV_ge (sq_nonneg t)
          linarith
  linarith

set_option maxRecDepth 32768

set_option maxHeartbeats 400000 in
private lemma compact_smallA_branch1 {m : ℕ} (v : Fin m → ℂ) (r S R2 R : ℝ)
    (hr_pos : 0 < r) (hr_hi : r ≤ (10 : ℝ) ^ 20)
    (hv_le : ∀ k : Fin m, ‖v k‖ ≤ r)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hS_gt : 1 / (10 : ℝ) ^ 7 < S)
    (hR2_eq : R2 = (m : ℝ) * S)
    (hR2_eq_sum : R2 = ∑ k : Fin m, ‖v k‖ ^ 2)
    (hR2_gt : (10 : ℝ) ^ 3393 < R2)
    (hR2_pos : 0 < R2)
    (hR_sq : R ^ 2 = R2)
    (hR_ge : (10 : ℝ) ^ 1696 ≤ R)
    (hF_cont : Continuous (fun t : ℝ => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)))
    (hF_gauss : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
        Real.exp (-(1 / (10 : ℝ) ^ 42) * R2 * t ^ 2))
    (hZI_le : ‖(∑ k : Fin m, v k) *
      (∫ t in (0 : ℝ)..1, ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k))‖ ≤ (142 / 1000 : ℝ))
    (hZ_large : (10 : ℝ) ^ 66 * R ≤ ‖∑ k : Fin m, v k‖) :
    False := by
  set Z : ℂ := ∑ k : Fin m, v k
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set I : ℂ := ∫ t in (0 : ℝ)..1, F t
  set b0 : ℝ := 1 / (2 * (10 : ℝ) ^ 20)
  have hb0_pos : 0 < b0 := by positivity
  have hb0_le1 : b0 ≤ 1 := by dsimp [b0]; norm_num
  have huIcc_eq : Set.uIcc (0 : ℝ) b0 = Set.Icc (0 : ℝ) b0 := Set.uIcc_of_le hb0_pos.le
  let W : ℝ → ℂ := fun t => ∑ k : Fin m, v k / ((1 : ℂ) - (t : ℂ) * v k)
  let W' : ℝ → ℂ := fun t => ∑ k : Fin m, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2
  have hden_ge : ∀ t ∈ Set.Icc (0 : ℝ) b0, ∀ k : Fin m,
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ := by
    intro t ht k
    have htv : ‖(t : ℂ) * v k‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * ‖v k‖ ≤ b0 * (10 : ℝ) ^ 20 :=
        mul_le_mul ht.2 ((hv_le k).trans hr_hi) (norm_nonneg _) hb0_pos.le
      have h2 : b0 * (10 : ℝ) ^ 20 = 1 / 2 := by dsimp [b0]; field_simp
      exact h1.trans_eq h2
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ := by
      have h := norm_le_norm_sub_add (1 : ℂ) ((t : ℂ) * v k)
      rwa [norm_one] at h
    linarith only [htv, htri]
  have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) b0, ∀ k : Fin m,
      (1 : ℂ) - (t : ℂ) * v k ≠ 0 := fun t ht k h0 => by
    have h := hden_ge t ht k; rw [h0, norm_zero] at h; linarith
  have hFderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b0, HasDerivAt F (-W t * F t) t := by
    intro t ht
    rw [huIcc_eq] at ht
    exact hasDerivAt_prod_one_sub Finset.univ v t (fun k _ => hden_ne t ht k)
  have hWderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b0, HasDerivAt W (W' t) t := by
    intro t ht
    rw [huIcc_eq] at ht
    have hrt : r * t ≤ 1 / 2 := by
      have h1 : r * t ≤ (10 : ℝ) ^ 20 * b0 :=
        mul_le_mul hr_hi ht.2 ht.1 (by positivity)
      have h2 : (10 : ℝ) ^ 20 * b0 = 1 / 2 := by dsimp [b0]; field_simp
      exact h1.trans_eq h2
    exact (rational_log_deriv_bounds Finset.univ v r t hr_pos.le ht.1 hrt
      (fun k _ => hv_le k)).1
  have hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) b0) :=
    fun t ht => (hWderiv t ht).continuousAt.continuousWithinAt
  have hW'cont : ContinuousOn W' (Set.uIcc (0 : ℝ) b0) := by
    rw [huIcc_eq]
    have hcont : ∀ T : Finset (Fin m),
        ContinuousOn (fun t : ℝ => ∑ k ∈ T, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2)
          (Set.Icc (0 : ℝ) b0) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert a s ha ih =>
        have hfun : (fun t : ℝ => ∑ k ∈ insert a s, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2) =
            fun t : ℝ => v a ^ 2 / ((1 : ℂ) - (t : ℂ) * v a) ^ 2 +
              ∑ k ∈ s, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2 := by
          ext t; exact Finset.sum_insert ha
        rw [hfun]
        refine (ContinuousOn.div continuousOn_const ?_
          (fun t ht => pow_ne_zero 2 (hden_ne t ht a))).add ih
        exact ((continuous_const.sub
          (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn
    exact hcont Finset.univ
  have hWbound : ∀ t ∈ Set.Icc (0 : ℝ) b0, ‖W t - Z‖ ≤ 2 * R ^ 2 * t := by
    intro t ht
    have hrt : r * t ≤ 1 / 2 := by
      have h1 : r * t ≤ (10 : ℝ) ^ 20 * b0 :=
        mul_le_mul hr_hi ht.2 ht.1 (by positivity)
      have h2 : (10 : ℝ) ^ 20 * b0 = 1 / 2 := by dsimp [b0]; field_simp
      exact h1.trans_eq h2
    have h := (rational_log_deriv_bounds Finset.univ v r t hr_pos.le ht.1 hrt
      (fun k _ => hv_le k)).2.1
    rw [hR_sq, hR2_eq_sum]
    exact h
  have hW'bound : ∀ t ∈ Set.Icc (0 : ℝ) b0, ‖W' t‖ ≤ 4 * R ^ 2 := by
    intro t ht
    have hrt : r * t ≤ 1 / 2 := by
      have h1 : r * t ≤ (10 : ℝ) ^ 20 * b0 :=
        mul_le_mul hr_hi ht.2 ht.1 (by positivity)
      have h2 : (10 : ℝ) ^ 20 * b0 = 1 / 2 := by dsimp [b0]; field_simp
      exact h1.trans_eq h2
    have h := (rational_log_deriv_bounds Finset.univ v r t hr_pos.le ht.1 hrt
      (fun k _ => hv_le k)).2.2
    rw [hR_sq, hR2_eq_sum]
    exact h
  have hFbound : ∀ t ∈ Set.Icc (0 : ℝ) b0,
      ‖F t‖ ≤ Real.exp (-(1 / (10 : ℝ) ^ 42) * R ^ 2 * t ^ 2) := by
    intro t ht
    rw [hR_sq]
    exact hF_gauss t ⟨ht.1, ht.2.trans hb0_le1⟩
  have hR100 : (10 : ℝ) ^ 100 ≤ R :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans hR_ge
  have hmain := compact_smallA_large_z hR100 hZ_large (by simp [F]) (by simp [W, Z])
    hFderiv hWderiv hF_cont.continuousOn hWcont hW'cont hWbound hW'bound hFbound
  have htail : ‖Z‖ * ‖∫ t in b0..1, F t‖ ≤ (1 / 1000 : ℝ) := by
    set x : ℝ := R2 / (4 * (10 : ℝ) ^ 82)
    have hx_pos : 0 < x := by positivity
    have hF_tail : ∀ t ∈ Set.Icc b0 1, ‖F t‖ ≤ Real.exp (-x) := by
      intro t ht
      refine (hF_gauss t ⟨hb0_pos.le.trans ht.1, ht.2⟩).trans (Real.exp_le_exp.mpr ?_)
      have ht2 : b0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hb0_pos.le ht.1 2
      have harg : (1 / (10 : ℝ) ^ 42) * R2 * b0 ^ 2 = x := by dsimp [b0, x]; ring
      have hmul := mul_le_mul_of_nonneg_left ht2
        (by positivity : 0 ≤ (1 / (10 : ℝ) ^ 42) * R2)
      linarith
    have hint_tail : ‖∫ t in b0..1, F t‖ ≤ Real.exp (-x) := by
      have h1 : ‖∫ t in b0..1, F t‖ ≤ ∫ t in b0..1, ‖F t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hb0_le1
      have h2 : ∫ t in b0..1, ‖F t‖ ≤ ∫ _t in b0..1, Real.exp (-x) :=
        intervalIntegral.integral_mono_on hb0_le1
          (hF_cont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hF_tail
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have hlen : (1 - b0) * Real.exp (-x) ≤ Real.exp (-x) := by
        nlinarith [Real.exp_pos (-x), hb0_pos]
      linarith
    have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hexp_inv : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      have heq : (2 / x ^ 2)⁻¹ = x ^ 2 / 2 := by field_simp [hx_pos.ne']
      rwa [heq]
    have hZ_upper : ‖Z‖ ≤ (10 : ℝ) ^ 27 * R2 := by
      have hZ_mr : ‖Z‖ ≤ (m : ℝ) * r := by
        calc ‖Z‖ ≤ ∑ k : Fin m, ‖v k‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin m, r := Finset.sum_le_sum fun k _ => hv_le k
          _ = (m : ℝ) * r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_le_R2 : (m : ℝ) ≤ (10 : ℝ) ^ 7 * R2 := by
        rw [hR2_eq]
        have h1 : (1 / (10 : ℝ) ^ 7) * (m : ℝ) ≤ S * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hS_gt.le hm_pos.le
        nlinarith [show (10 : ℝ) ^ 7 * ((1 / (10 : ℝ) ^ 7) * (m : ℝ)) = (m : ℝ) by
          field_simp [(by positivity : (10 : ℝ) ^ 7 ≠ 0)]]
      calc ‖Z‖ ≤ (m : ℝ) * r := hZ_mr
        _ ≤ ((10 : ℝ) ^ 7 * R2) * (10 : ℝ) ^ 20 :=
            mul_le_mul hm_le_R2 hr_hi hr_pos.le (by positivity)
        _ = (10 : ℝ) ^ 27 * R2 := by ring
    have hprod : ((10 : ℝ) ^ 27 * R2) * (2 / x ^ 2) ≤ (1 / 1000 : ℝ) := by
      have heq : ((10 : ℝ) ^ 27 * R2) * (2 / x ^ 2) = 32 * (10 : ℝ) ^ 191 / R2 := by
        dsimp [x]; field_simp [hR2_pos.ne']; ring
      rw [heq, div_le_iff₀ hR2_pos]
      calc (32 : ℝ) * (10 : ℝ) ^ 191
          ≤ (1 / 1000 : ℝ) * (10 : ℝ) ^ 197 := by norm_num
        _ ≤ (1 / 1000 : ℝ) * (10 : ℝ) ^ 3393 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        _ ≤ (1 / 1000 : ℝ) * R2 := mul_le_mul_of_nonneg_left hR2_gt.le (by norm_num)
    calc ‖Z‖ * ‖∫ t in b0..1, F t‖
        ≤ ‖Z‖ * (2 / x ^ 2) := mul_le_mul_of_nonneg_left (hint_tail.trans hexp_inv) (norm_nonneg _)
      _ ≤ ((10 : ℝ) ^ 27 * R2) * (2 / x ^ 2) := mul_le_mul_of_nonneg_right hZ_upper (by positivity)
      _ ≤ 1 / 1000 := hprod
  have hI_split : I = (∫ t in (0 : ℝ)..b0, F t) + (∫ t in b0..1, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 b0) (hF_cont.intervalIntegrable b0 1)).symm
  have hZI_diff : ‖Z * I - 1‖ < (12 / 1000 : ℝ) := by
    have heq : Z * I - 1 = (Z * (∫ t in (0 : ℝ)..b0, F t) - 1) + Z * (∫ t in b0..1, F t) := by
      rw [hI_split]; ring
    rw [heq]
    have htri := norm_add_le (Z * (∫ t in (0 : ℝ)..b0, F t) - 1) (Z * (∫ t in b0..1, F t))
    rw [norm_mul] at htri
    change ‖Z * (∫ t in (0 : ℝ)..b0, F t) - 1‖ < (11 / 1000 : ℝ) at hmain
    calc ‖(Z * (∫ t in (0 : ℝ)..b0, F t) - 1) + Z * (∫ t in b0..1, F t)‖
        ≤ ‖Z * (∫ t in (0 : ℝ)..b0, F t) - 1‖ + ‖Z‖ * ‖∫ t in b0..1, F t‖ := htri
      _ < (11 / 1000 : ℝ) + (1 / 1000 : ℝ) := add_lt_add_of_lt_of_le hmain htail
      _ = 12 / 1000 := by norm_num
  have h1_le : (1 : ℝ) ≤ ‖Z * I‖ + ‖Z * I - 1‖ := by
    have h := norm_le_norm_sub_add (1 : ℂ) (Z * I)
    rw [norm_one, norm_sub_rev, add_comm] at h
    exact h
  linarith only [h1_le, hZI_le, hZI_diff]

set_option maxHeartbeats 400000 in
private lemma compact_smallA_branch2_model_lower (z γ : ℂ) (U : ℝ)
    (hU_eq : U = (10 : ℝ) ^ 24)
    (hz_re : 0 ≤ z.re)
    (hz_lt : ‖z‖ < (10 : ℝ) ^ 66)
    (hγ_re : (96 / 100 : ℝ) ≤ γ.re)
    (hγ_norm : ‖γ‖ ≤ 1) :
    (6 / (10 : ℝ) ^ 67) ≤
      ‖∫ u in (0 : ℝ)..U, Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)‖ := by
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  let Mf : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)
  have hMf_cont : Continuous Mf :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).sub
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))
  by_cases hz10 : ‖z‖ ≤ 10
  · have hgauss := lem_gaussian_complete hz_re hz10 (by linarith : (599 / 1000 : ℝ) ≤ γ.re) hγ_norm
    have h6_le_U : (6 : ℝ) ≤ U := by rw [hU_eq]; norm_num
    have hsplit_M : (∫ u in (0 : ℝ)..U, Mf u) =
        (∫ u in (0 : ℝ)..6, Mf u) + (∫ u in (6 : ℝ)..U, Mf u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hMf_cont.intervalIntegrable 0 6) (hMf_cont.intervalIntegrable 6 U)).symm
    have htail_M : ‖∫ u in (6 : ℝ)..U, Mf u‖ ≤ (1 / 100000 : ℝ) := by
      have hftc_M : ∫ u in (6 : ℝ)..U, u * Real.exp (-(48 / 100 : ℝ) * u ^ 2) ≤
          Real.exp (-(48 / 100 : ℝ) * 6 ^ 2) / (96 / 100 : ℝ) := by
        let G : ℝ → ℝ := fun u => -Real.exp (-(48 / 100 : ℝ) * u ^ 2) / (96 / 100 : ℝ)
        have hG : ∀ u ∈ Set.uIcc (6 : ℝ) U,
            HasDerivAt G (u * Real.exp (-(48 / 100 : ℝ) * u ^ 2)) u := by
          intro u _
          have h1 : HasDerivAt (fun s : ℝ => -(48 / 100 : ℝ) * s ^ 2) (-(96 / 100 : ℝ) * u) u := by
            have h := ((hasDerivAt_id u).pow 2).const_mul (-(48 / 100 : ℝ))
            refine h.congr_deriv ?_; simp only [id_eq]; ring
          have h2 := (h1.exp.neg).div_const (96 / 100 : ℝ)
          refine h2.congr_deriv ?_
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          ((continuous_id.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable _ _)
        rw [hftc]
        dsimp [G]
        have hnn : 0 ≤ Real.exp (-(48 / 100 : ℝ) * U ^ 2) / (96 / 100 : ℝ) := by positivity
        linarith
      have hdom_M : Continuous (fun u : ℝ => (1 / 6 : ℝ) * (u * Real.exp (-(48 / 100 : ℝ) * u ^ 2))) :=
        continuous_const.mul (continuous_id.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
      have h1 : ‖∫ u in (6 : ℝ)..U, Mf u‖ ≤
          (1 / 6 : ℝ) * (Real.exp (-(48 / 100 : ℝ) * 6 ^ 2) / (96 / 100 : ℝ)) := by
        calc ‖∫ u in (6 : ℝ)..U, Mf u‖
            ≤ ∫ u in (6 : ℝ)..U, ‖Mf u‖ :=
              intervalIntegral.norm_integral_le_integral_norm h6_le_U
          _ ≤ ∫ u in (6 : ℝ)..U, (1 / 6 : ℝ) * (u * Real.exp (-(48 / 100 : ℝ) * u ^ 2)) := by
              refine intervalIntegral.integral_mono_on h6_le_U
                (hMf_cont.norm.intervalIntegrable _ _) (hdom_M.intervalIntegrable _ _) fun u hu => ?_
              dsimp [Mf]
              rw [Complex.norm_exp]
              have hre : (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2).re =
                  -z.re * u - γ.re * u ^ 2 / 2 := by
                simp [Complex.sub_re, Complex.mul_re, sq]
              rw [hre]
              have hexp : Real.exp (-z.re * u - γ.re * u ^ 2 / 2) ≤
                  Real.exp (-(48 / 100 : ℝ) * u ^ 2) :=
                Real.exp_le_exp.mpr (by nlinarith [hz_re, hγ_re, hu.1, sq_nonneg u])
              have hu6 : (1 : ℝ) ≤ (1 / 6 : ℝ) * u := by linarith [hu.1]
              nlinarith [Real.exp_pos (-(48 / 100 : ℝ) * u ^ 2)]
          _ = (1 / 6 : ℝ) * ∫ u in (6 : ℝ)..U, u * Real.exp (-(48 / 100 : ℝ) * u ^ 2) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (1 / 6 : ℝ) * (Real.exp (-(48 / 100 : ℝ) * 6 ^ 2) / (96 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hftc_M (by norm_num)
      have hexp_17 : (20000 : ℝ) ≤ Real.exp ((48 / 100 : ℝ) * 6 ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (48 / 100 : ℝ) * 6 ^ 2) 7
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hinv : Real.exp (-(48 / 100 : ℝ) * 6 ^ 2) ≤ 1 / 20000 := by
        rw [show -(48 / 100 : ℝ) * 6 ^ 2 = -((48 / 100 : ℝ) * 6 ^ 2) by ring,
          Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp_17
      linarith
    have htri : ‖∫ u in (0 : ℝ)..6, Mf u‖ ≤
        ‖∫ u in (0 : ℝ)..U, Mf u‖ + ‖∫ u in (6 : ℝ)..U, Mf u‖ := by
      have hsub : (∫ u in (0 : ℝ)..U, Mf u) - (∫ u in (0 : ℝ)..6, Mf u) =
          ∫ u in (6 : ℝ)..U, Mf u := by rw [hsplit_M]; ring
      have h2 : ‖∫ u in (0 : ℝ)..6, Mf u‖ ≤
          ‖∫ u in (0 : ℝ)..U, Mf u‖ + ‖(∫ u in (0 : ℝ)..U, Mf u) - (∫ u in (0 : ℝ)..6, Mf u)‖ := by
        have := norm_sub_le (∫ u in (0 : ℝ)..U, Mf u)
          ((∫ u in (0 : ℝ)..U, Mf u) - (∫ u in (0 : ℝ)..6, Mf u))
        simpa using this
      rw [hsub] at h2
      exact h2
    have hsmall : (6 / (10 : ℝ) ^ 67) ≤ (15 / 100000 : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos h10_pos 67) (by norm_num)]
      have h1 : (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 67 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    linarith
  · push Not at hz10
    have hmid := compact_smallA_mid_z_model hz_re hz10.le hz_lt.le hγ_re hγ_norm hU_eq.ge
    have h4 : 4 / ‖z‖ ≤ (4 / 10 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have h1_le : (1 : ℝ) ≤ ‖z * (∫ u in (0 : ℝ)..U, Mf u)‖ +
        ‖z * (∫ u in (0 : ℝ)..U, Mf u) - 1‖ := by
      have h := norm_le_norm_sub_add (1 : ℂ) (z * (∫ u in (0 : ℝ)..U, Mf u))
      rw [norm_one, norm_sub_rev] at h
      linarith
    rw [norm_mul] at h1_le
    have h610 : (6 / 10 : ℝ) ≤ ‖z‖ * ‖∫ u in (0 : ℝ)..U, Mf u‖ := by linarith
    have hmul : ‖z‖ * ‖∫ u in (0 : ℝ)..U, Mf u‖ ≤
        (10 : ℝ) ^ 66 * ‖∫ u in (0 : ℝ)..U, Mf u‖ :=
      mul_le_mul_of_nonneg_right hz_lt.le (norm_nonneg _)
    rw [div_le_iff₀ (pow_pos h10_pos 67)]
    have h67 : (10 : ℝ) ^ 67 = 10 * (10 : ℝ) ^ 66 := by ring
    rw [h67]
    linarith

set_option maxHeartbeats 600000 in
private lemma compact_smallA_branch2 {m : ℕ} (v : Fin m → ℂ) (r R2 R : ℝ)
    (hr_pos : 0 < r) (hr_hi : r ≤ (10 : ℝ) ^ 20)
    (hv_le : ∀ k : Fin m, ‖v k‖ ≤ r)
    (hR2_eq_sum : R2 = ∑ k : Fin m, ‖v k‖ ^ 2)
    (hR2_pos : 0 < R2)
    (hR_pos : 0 < R)
    (hR_sq : R ^ 2 = R2)
    (hR_ge : (10 : ℝ) ^ 1696 ≤ R)
    (hΓ_re : (96 / 100 : ℝ) * R2 ≤ (∑ k : Fin m, (v k) ^ 2).re)
    (hZ_re_nn : 0 ≤ (∑ k : Fin m, v k).re)
    (hF_cont : Continuous (fun t : ℝ => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)))
    (hF_gauss : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
        Real.exp (-(1 / (10 : ℝ) ^ 42) * R2 * t ^ 2))
    (hRI_le : R * ‖∫ t in (0 : ℝ)..1, ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
      1 / (10 : ℝ) ^ 1000)
    (hZ_small : ‖∑ k : Fin m, v k‖ < (10 : ℝ) ^ 66 * R) :
    False := by
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  set Γ : ℂ := ∑ k : Fin m, (v k) ^ 2
  set Z : ℂ := ∑ k : Fin m, v k
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set I : ℂ := ∫ t in (0 : ℝ)..1, F t
  set z : ℂ := Z / (R : ℂ)
  set γ : ℂ := Γ / (R2 : ℂ)
  set U : ℝ := (10 : ℝ) ^ 24
  have hU_pos : 0 < U := pow_pos h10_pos 24
  have hU_div_R_lt1 : U / R < 1 := by
    rw [div_lt_one hR_pos]
    have h1 : (10 : ℝ) ^ 24 < (10 : ℝ) ^ 1696 :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_lt_of_le h1 hR_ge
  have hz_re : 0 ≤ z.re := by
    dsimp [z]
    rw [Complex.div_ofReal_re]
    exact div_nonneg hZ_re_nn hR_pos.le
  have hz_lt : ‖z‖ < (10 : ℝ) ^ 66 := by
    dsimp [z]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_lt_iff₀ hR_pos]
    exact hZ_small
  have hγ_re : (96 / 100 : ℝ) ≤ γ.re := by
    dsimp [γ]
    rw [Complex.div_ofReal_re, le_div_iff₀ hR2_pos]
    exact hΓ_re
  have hγ_norm : ‖γ‖ ≤ 1 := by
    dsimp [γ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR2_pos.le, div_le_one hR2_pos]
    calc ‖Γ‖ ≤ ∑ k : Fin m, ‖(v k) ^ 2‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖v k‖ ^ 2 := Finset.sum_congr rfl fun k _ => norm_pow _ 2
      _ = R2 := hR2_eq_sum.symm
  let Mf : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)
  have hMf_cont : Continuous Mf :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).sub
        ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).div_const 2))
  have htail_R : R * ‖∫ t in (U / R)..1, F t‖ ≤ 1 / (10 : ℝ) ^ 1000 := by
    set a : ℝ := (1 / (10 : ℝ) ^ 42) * R2
    have ha_pos : 0 < a := by positivity
    have hdom_cont : Continuous (fun t : ℝ => (R / U) * (t * Real.exp (-a * t ^ 2))) :=
      continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))))
    have hftc_le : ∫ t in (U / R)..1, t * Real.exp (-a * t ^ 2) ≤
        Real.exp (-a * (U / R) ^ 2) / (2 * a) := by
      let G : ℝ → ℝ := fun t => -Real.exp (-a * t ^ 2) / (2 * a)
      have hG : ∀ t ∈ Set.uIcc (U / R) 1, HasDerivAt G (t * Real.exp (-a * t ^ 2)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * t) t := by
          have h := ((hasDerivAt_id t).pow 2).const_mul (-a)
          refine h.congr_deriv ?_; simp only [id_eq]; ring
        have h2 := (h1.exp.neg).div_const (2 * a)
        refine h2.congr_deriv ?_
        field_simp [ha_pos.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        ((continuous_id.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable _ _)
      rw [hftc]
      dsimp [G]
      have hnn : 0 ≤ Real.exp (-a * 1 ^ 2) / (2 * a) := by positivity
      simp only [neg_div]
      linarith only [hnn]
    have hmono : ‖∫ t in (U / R)..1, F t‖ ≤
        (R / U) * (Real.exp (-a * (U / R) ^ 2) / (2 * a)) := by
      calc ‖∫ t in (U / R)..1, F t‖
          ≤ ∫ t in (U / R)..1, ‖F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hU_div_R_lt1.le
        _ ≤ ∫ t in (U / R)..1, (R / U) * (t * Real.exp (-a * t ^ 2)) := by
            refine intervalIntegral.integral_mono_on hU_div_R_lt1.le
              (hF_cont.norm.intervalIntegrable _ _) (hdom_cont.intervalIntegrable _ _) fun t ht => ?_
            have hF_t := hF_gauss t ⟨(div_pos hU_pos hR_pos).le.trans ht.1, ht.2⟩
            have h1 : 1 ≤ (R / U) * t := by
              have hmul := mul_le_mul_of_nonneg_left ht.1 (div_pos hR_pos hU_pos).le
              have heq1 : R / U * (U / R) = 1 := by field_simp [hR_pos.ne', hU_pos.ne']
              rwa [heq1] at hmul
            have h2 : Real.exp (-a * t ^ 2) ≤ (R / U) * t * Real.exp (-a * t ^ 2) := by
              nlinarith [Real.exp_pos (-a * t ^ 2)]
            have harg : -(1 / (10 : ℝ) ^ 42) * R2 * t ^ 2 = -a * t ^ 2 := by dsimp [a]; ring
            rw [harg] at hF_t
            linarith only [hF_t, h2]
        _ = (R / U) * ∫ t in (U / R)..1, t * Real.exp (-a * t ^ 2) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (R / U) * (Real.exp (-a * (U / R) ^ 2) / (2 * a)) :=
            mul_le_mul_of_nonneg_left hftc_le (by positivity)
    have harg_eq : -a * (U / R) ^ 2 = -((10 : ℝ) ^ 6) := by
      dsimp [a, U]
      rw [div_pow, hR_sq]
      field_simp [hR2_pos.ne']
    have hcoef_eq : R * ((R / U) * (Real.exp (-a * (U / R) ^ 2) / (2 * a))) =
        ((10 : ℝ) ^ 18 / 2) * Real.exp (-((10 : ℝ) ^ 6)) := by
      rw [harg_eq]
      dsimp [a, U]
      field_simp [hR2_pos.ne']
      exact hR_sq
    have hexp_big : (10 : ℝ) ^ 3000 ≤ Real.exp ((10 : ℝ) ^ 6) := by
      have h1 : (1000 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
      have h2 : (1000 : ℝ) ^ (1000 : ℕ) ≤ (Real.exp 1000) ^ (1000 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h1 1000
      rw [← Real.exp_nat_mul] at h2
      have h3 : (1000 : ℝ) ^ (1000 : ℕ) = (10 : ℝ) ^ 3000 := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul,
          show (3 : ℕ) * 1000 = 3000 by norm_num]
      have h4 : ((1000 : ℕ) : ℝ) * (1000 : ℝ) = (10 : ℝ) ^ 6 := by norm_num
      rwa [h3, h4] at h2
    have hexp_inv : Real.exp (-((10 : ℝ) ^ 6)) ≤ 1 / (10 : ℝ) ^ 3000 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (pow_pos h10_pos 3000) hexp_big
    have hfinal : ((10 : ℝ) ^ 18 / 2) * (1 / (10 : ℝ) ^ 3000) ≤ 1 / (10 : ℝ) ^ 1000 := by
      rw [mul_one_div, div_le_div_iff₀ (pow_pos h10_pos 3000) (pow_pos h10_pos 1000)]
      have h1 : (10 : ℝ) ^ 18 * (10 : ℝ) ^ 1000 = (10 : ℝ) ^ 1018 := by
        rw [← pow_add, show (18 : ℕ) + 1000 = 1018 by norm_num]
      have h2 : (10 : ℝ) ^ 1018 ≤ (10 : ℝ) ^ 3000 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (10 : ℝ) ^ 18 / 2 * (10 : ℝ) ^ 1000
          ≤ (10 : ℝ) ^ 18 * (10 : ℝ) ^ 1000 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h10_pos.le 1000)
        _ = (10 : ℝ) ^ 1018 := h1
        _ ≤ (10 : ℝ) ^ 3000 := h2
        _ = 1 * (10 : ℝ) ^ 3000 := (one_mul _).symm
    calc R * ‖∫ t in (U / R)..1, F t‖
        ≤ R * ((R / U) * (Real.exp (-a * (U / R) ^ 2) / (2 * a))) :=
          mul_le_mul_of_nonneg_left hmono hR_pos.le
      _ = ((10 : ℝ) ^ 18 / 2) * Real.exp (-((10 : ℝ) ^ 6)) := hcoef_eq
      _ ≤ ((10 : ℝ) ^ 18 / 2) * (1 / (10 : ℝ) ^ 3000) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ 1 / (10 : ℝ) ^ 1000 := hfinal
  have hcomp_main :
      ‖(R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) - ∫ u in (0 : ℝ)..U, Mf u‖ ≤
        1 / (10 : ℝ) ^ 1000 := by
    have hcov : (R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) = ∫ u in (0 : ℝ)..U, F (u / R) := by
      have h := intervalIntegral.integral_comp_div (f := F) (a := (0 : ℝ)) (b := U) hR_pos.ne'
      rw [zero_div, Complex.real_smul] at h
      exact h.symm
    have hFi : IntervalIntegrable (fun u : ℝ => F (u / R)) MeasureTheory.volume 0 U :=
      (hF_cont.comp (continuous_id.div_const R)).intervalIntegrable 0 U
    rw [hcov, ← intervalIntegral.integral_sub hFi (hMf_cont.intervalIntegrable _ _)]
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) U,
        ‖F (u / R) - Mf u‖ ≤ 2 * r * U ^ 3 / R := by
      intro u hu
      have huR_r : (u / R) * r ≤ 1 / 2 := by
        have h1 : (u / R) * r ≤ (U / R) * (10 : ℝ) ^ 20 :=
          mul_le_mul (div_le_div_of_nonneg_right hu.2 hR_pos.le) hr_hi hr_pos.le (by positivity)
        have h2 : (U / R) * (10 : ℝ) ^ 20 ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
          calc U * (10 : ℝ) ^ 20
              ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 45 := by dsimp [U]; norm_num
            _ ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 1696 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
            _ ≤ (1 / 2 : ℝ) * R := mul_le_mul_of_nonneg_left hR_ge (by norm_num)
        exact h1.trans h2
      let Eu : ℂ := ∑ k : Fin m, (Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
        ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2)
      have hF_eq : F (u / R) = Mf u * Complex.exp Eu := by
        have hfac : ∀ k : Fin m,
            (1 : ℂ) - ((u / R : ℝ) : ℂ) * v k =
              Complex.exp (-((u / R : ℝ) : ℂ) * v k - (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2 +
                (Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                  ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2)) := by
          intro k
          have hlt : ‖((u / R : ℝ) : ℂ) * v k‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu.1 hR_pos.le)]
            have := mul_le_mul_of_nonneg_left (hv_le k) (div_nonneg hu.1 hR_pos.le)
            linarith
          have hc := (complex_log_one_sub_cubic hlt).1
          convert hc using 2; ring
        have hsum_eq : ∑ k : Fin m, (-((u / R : ℝ) : ℂ) * v k -
              (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2 +
              (Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2)) =
            (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) + Eu := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hs1 : ∑ k : Fin m, -((u / R : ℝ) : ℂ) * v k = -z * (u : ℂ) := by
            rw [← Finset.mul_sum]
            dsimp [z, Z]
            rw [Complex.ofReal_div]
            ring
          have hs2 : ∑ k : Fin m, (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2 =
              γ * (u : ℂ) ^ 2 / 2 := by
            simp_rw [mul_pow]
            rw [← Finset.sum_div, ← Finset.mul_sum]
            dsimp [γ, Γ]
            rw [Complex.ofReal_div, div_pow, ← Complex.ofReal_pow R 2, hR_sq]
            ring
          change (∑ k : Fin m, -((u / R : ℝ) : ℂ) * v k) -
              (∑ k : Fin m, (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2) + Eu =
            (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) + Eu
          rw [hs1, hs2]
        dsimp [F, Mf]
        calc ∏ k : Fin m, ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k)
            = ∏ k : Fin m, Complex.exp (-((u / R : ℝ) : ℂ) * v k -
                (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2 +
                (Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                  ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2)) :=
              Finset.prod_congr rfl fun k _ => hfac k
          _ = Complex.exp (∑ k : Fin m, (-((u / R : ℝ) : ℂ) * v k -
                (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2 +
                (Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                  ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2))) :=
              (Complex.exp_sum _ _).symm
          _ = Complex.exp ((-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) + Eu) := by rw [hsum_eq]
          _ = Complex.exp (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2) * Complex.exp Eu :=
              Complex.exp_add _ _
      have hEu_le : ‖Eu‖ ≤ (2 / 3 : ℝ) * r * U ^ 3 / R := by
        calc ‖Eu‖
            ≤ ∑ k : Fin m, ‖Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : Fin m, (2 / 3 : ℝ) * (U / R) ^ 3 * r * ‖v k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hw_le : ‖((u / R : ℝ) : ℂ) * v k‖ ≤ 1 / 2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu.1 hR_pos.le)]
                have := mul_le_mul_of_nonneg_left (hv_le k) (div_nonneg hu.1 hR_pos.le)
                linarith
              have hc := (complex_log_one_sub_cubic (lt_of_le_of_lt hw_le (by norm_num))).2
              have hnum : ‖((u / R : ℝ) : ℂ) * v k‖ ^ 3 ≤ (U / R) ^ 3 * r * ‖v k‖ ^ 2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu.1 hR_pos.le),
                  mul_pow]
                have hu_pow : (u / R) ^ 3 ≤ (U / R) ^ 3 :=
                  pow_le_pow_left₀ (div_nonneg hu.1 hR_pos.le)
                    (div_le_div_of_nonneg_right hu.2 hR_pos.le) 3
                have hv_pow : ‖v k‖ ^ 3 ≤ r * ‖v k‖ ^ 2 := by
                  calc ‖v k‖ ^ 3 = ‖v k‖ * ‖v k‖ ^ 2 := by ring
                    _ ≤ r * ‖v k‖ ^ 2 := mul_le_mul_of_nonneg_right (hv_le k) (sq_nonneg _)
                have hmul := mul_le_mul hu_pow hv_pow (pow_nonneg (norm_nonneg _) 3) (by positivity)
                linarith [show (U / R) ^ 3 * (r * ‖v k‖ ^ 2) = (U / R) ^ 3 * r * ‖v k‖ ^ 2 by ring]
              calc ‖Complex.log ((1 : ℂ) - ((u / R : ℝ) : ℂ) * v k) +
                      ((u / R : ℝ) : ℂ) * v k + (((u / R : ℝ) : ℂ) * v k) ^ 2 / 2‖
                  ≤ ‖((u / R : ℝ) : ℂ) * v k‖ ^ 3 / (3 * (1 - ‖((u / R : ℝ) : ℂ) * v k‖)) := hc
                _ ≤ ((U / R) ^ 3 * r * ‖v k‖ ^ 2) / (3 * (1 / 2)) :=
                    div_le_div₀ (by positivity) hnum (by norm_num) (by linarith)
                _ = (2 / 3 : ℝ) * (U / R) ^ 3 * r * ‖v k‖ ^ 2 := by ring
          _ = (2 / 3 : ℝ) * (U / R) ^ 3 * r * R2 := by
              rw [← Finset.mul_sum, ← hR2_eq_sum]
          _ = (2 / 3 : ℝ) * r * U ^ 3 / R := by
              rw [div_pow, ← hR_sq]
              field_simp [hR_pos.ne']
      have hEu_le1 : ‖Eu‖ ≤ 1 := by
        have h1 : (2 / 3 : ℝ) * r * U ^ 3 / R ≤ 1 := by
          rw [div_le_one hR_pos]
          calc (2 / 3 : ℝ) * r * U ^ 3
              ≤ (2 / 3 : ℝ) * (10 : ℝ) ^ 20 * U ^ 3 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr_hi (by norm_num)) (pow_nonneg hU_pos.le 3)
            _ ≤ (10 : ℝ) ^ 93 := by dsimp [U]; norm_num
            _ ≤ (10 : ℝ) ^ 1696 := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ R := hR_ge
        exact hEu_le.trans h1
      have hMf_le1 : ‖Mf u‖ ≤ 1 := by
        dsimp [Mf]
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (-z * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2).re =
            -z.re * u - γ.re * u ^ 2 / 2 := by
          simp [Complex.sub_re, Complex.mul_re, sq]
        rw [hre]
        nlinarith [hz_re, hγ_re, hu.1, sq_nonneg u]
      have hdiff_eq : F (u / R) - Mf u = Mf u * (Complex.exp Eu - 1) := by
        rw [hF_eq]; ring
      rw [hdiff_eq, norm_mul]
      have hexp_lip := complex_norm_exp_sub_one_le Eu
      have hexp_Eu : Real.exp ‖Eu‖ ≤ 3 := by
        have h1 : Real.exp ‖Eu‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr hEu_le1
        linarith [Real.exp_one_lt_d9]
      have hlip3 : ‖Complex.exp Eu - 1‖ ≤ 3 * ‖Eu‖ := by nlinarith [norm_nonneg Eu]
      have h3Eu : 3 * ‖Eu‖ ≤ 2 * r * U ^ 3 / R := by
        calc 3 * ‖Eu‖ ≤ 3 * ((2 / 3 : ℝ) * r * U ^ 3 / R) :=
              mul_le_mul_of_nonneg_left hEu_le (by norm_num)
          _ = 2 * r * U ^ 3 / R := by ring
      have hmul := mul_le_mul hMf_le1 (hlip3.trans h3Eu) (norm_nonneg _) (by norm_num)
      linarith only [hmul]
    calc ‖∫ u in (0 : ℝ)..U, (F (u / R) - Mf u)‖
        ≤ ∫ u in (0 : ℝ)..U, ‖F (u / R) - Mf u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hU_pos.le
      _ ≤ ∫ _u in (0 : ℝ)..U, (2 * r * U ^ 3 / R) :=
          intervalIntegral.integral_mono_on hU_pos.le
            (((hF_cont.comp (continuous_id.div_const R)).sub hMf_cont).norm.intervalIntegrable 0 U)
            (continuous_const.intervalIntegrable _ _) hpt
      _ = U * (2 * r * U ^ 3 / R) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ 1 / (10 : ℝ) ^ 1000 := by
          rw [show U * (2 * r * U ^ 3 / R) = 2 * r * U ^ 4 / R by ring,
            div_le_div_iff₀ hR_pos (pow_pos h10_pos 1000)]
          have h1 : (10 : ℝ) ^ 1117 ≤ (10 : ℝ) ^ 1696 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h2 : 2 * (10 : ℝ) ^ 20 * U ^ 4 * (10 : ℝ) ^ 1000 ≤ (10 : ℝ) ^ 1117 := by
            have hU4 : U ^ 4 = (10 : ℝ) ^ 96 := by
              dsimp [U]; rw [← pow_mul, show (24 : ℕ) * 4 = 96 by norm_num]
            have hpow : (10 : ℝ) ^ 20 * (10 : ℝ) ^ 96 * (10 : ℝ) ^ 1000 = (10 : ℝ) ^ 1116 := by
              rw [← pow_add, ← pow_add, show (20 : ℕ) + 96 + 1000 = 1116 by norm_num]
            have h1117 : (10 : ℝ) ^ 1117 = 10 * (10 : ℝ) ^ 1116 := by
              rw [show (1117 : ℕ) = 1 + 1116 by norm_num, pow_add, pow_one]
            calc 2 * (10 : ℝ) ^ 20 * U ^ 4 * (10 : ℝ) ^ 1000
                = 2 * ((10 : ℝ) ^ 20 * (10 : ℝ) ^ 96 * (10 : ℝ) ^ 1000) := by
                  rw [hU4, mul_assoc 2, mul_assoc 2]
              _ = 2 * (10 : ℝ) ^ 1116 := by rw [hpow]
              _ ≤ 10 * (10 : ℝ) ^ 1116 :=
                  mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h10_pos.le 1116)
              _ = (10 : ℝ) ^ 1117 := h1117.symm
          calc 2 * r * U ^ 4 * (10 : ℝ) ^ 1000
              ≤ 2 * (10 : ℝ) ^ 20 * U ^ 4 * (10 : ℝ) ^ 1000 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hr_hi (by norm_num)) (pow_nonneg hU_pos.le 4))
                  (pow_nonneg h10_pos.le 1000)
            _ ≤ (10 : ℝ) ^ 1117 := h2
            _ ≤ (10 : ℝ) ^ 1696 := h1
            _ ≤ R := hR_ge
            _ = 1 * R := (one_mul R).symm
  have hM_lower : (6 / (10 : ℝ) ^ 67) ≤ ‖∫ u in (0 : ℝ)..U, Mf u‖ :=
    compact_smallA_branch2_model_lower z γ U rfl hz_re hz_lt hγ_re hγ_norm
  have hI_split : I = (∫ t in (0 : ℝ)..(U / R), F t) + (∫ t in (U / R)..1, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 (U / R)) (hF_cont.intervalIntegrable (U / R) 1)).symm
  have hRI_diff : ‖(R : ℂ) * I - ∫ u in (0 : ℝ)..U, Mf u‖ ≤ 2 / (10 : ℝ) ^ 1000 := by
    have heq : (R : ℂ) * I - ∫ u in (0 : ℝ)..U, Mf u =
        ((R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) - ∫ u in (0 : ℝ)..U, Mf u) +
          (R : ℂ) * (∫ t in (U / R)..1, F t) := by
      rw [hI_split]; ring
    rw [heq]
    have htri := norm_add_le
      ((R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) - ∫ u in (0 : ℝ)..U, Mf u)
      ((R : ℂ) * (∫ t in (U / R)..1, F t))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at htri
    calc ‖((R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) - ∫ u in (0 : ℝ)..U, Mf u) +
            (R : ℂ) * (∫ t in (U / R)..1, F t)‖
        ≤ ‖(R : ℂ) * (∫ t in (0 : ℝ)..(U / R), F t) - ∫ u in (0 : ℝ)..U, Mf u‖ +
            R * ‖∫ t in (U / R)..1, F t‖ := htri
      _ ≤ 1 / (10 : ℝ) ^ 1000 + 1 / (10 : ℝ) ^ 1000 := add_le_add hcomp_main htail_R
      _ = 2 / (10 : ℝ) ^ 1000 := by rw [← add_div]; norm_num
  have hRI_lower : (6 / (10 : ℝ) ^ 67) ≤ R * ‖I‖ + 2 / (10 : ℝ) ^ 1000 := by
    have h := norm_le_norm_sub_add (∫ u in (0 : ℝ)..U, Mf u) ((R : ℂ) * I)
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at h
    calc (6 / (10 : ℝ) ^ 67)
        ≤ ‖∫ u in (0 : ℝ)..U, Mf u‖ := hM_lower
      _ ≤ ‖(R : ℂ) * I - ∫ u in (0 : ℝ)..U, Mf u‖ + R * ‖I‖ := h
      _ ≤ 2 / (10 : ℝ) ^ 1000 + R * ‖I‖ := add_le_add hRI_diff le_rfl
      _ = R * ‖I‖ + 2 / (10 : ℝ) ^ 1000 := add_comm _ _
  have h1000 : (3 / (10 : ℝ) ^ 1000) < (6 / (10 : ℝ) ^ 67) := by
    rw [div_lt_div_iff₀ (pow_pos h10_pos 1000) (pow_pos h10_pos 67)]
    have h1 : (10 : ℝ) ^ 67 < (10 : ℝ) ^ 1000 :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    calc (3 : ℝ) * (10 : ℝ) ^ 67
        < 3 * (10 : ℝ) ^ 1000 := mul_lt_mul_of_pos_left h1 (by norm_num)
      _ ≤ 6 * (10 : ℝ) ^ 1000 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h10_pos.le 1000)
  have hsum : R * ‖I‖ + 2 / (10 : ℝ) ^ 1000 ≤ 3 / (10 : ℝ) ^ 1000 := by
    calc R * ‖I‖ + 2 / (10 : ℝ) ^ 1000
        ≤ 1 / (10 : ℝ) ^ 1000 + 2 / (10 : ℝ) ^ 1000 := add_le_add hRI_le le_rfl
      _ = 3 / (10 : ℝ) ^ 1000 := by rw [← add_div]; norm_num
  exact not_lt_of_ge (hRI_lower.trans hsum) h1000

set_option maxHeartbeats 400000 in
/-- **Paper Lemma `lem:compact-smallA` (Unconditional Small Mean Projection on Compact Range)**:
    No `NormalizedCounterexample m` with `m ≥ 10^{3400}` and `1/2000 ≤ r₁ ≤ 10^{20}` can
    satisfy `A ≤ S / (100 * (1 + r₁))`. -/
theorem compact_smallA_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    (hA_le : ((∑ k : Fin m, (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) / (m : ℂ)).re ≤
      ((∑ k : Fin m, ‖(nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)‖ ^ 2) / (m : ℝ)) /
        (100 * (1 + ‖nc.z 0 - nc.b‖))) :
    False := by
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set p : ℂ := (∑ k : Fin m, v k) / (m : ℂ)
  set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
  set Z : ℂ := ∑ k : Fin m, v k
  set R2 : ℝ := (m : ℝ) * S
  set R : ℝ := Real.sqrt R2
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set I : ℂ := ∫ t in (0 : ℝ)..1, F t
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v, r]
    rw [norm_div, div_le_iff₀ (lt_trans zero_lt_one (nc.hcrit k))]
    nlinarith [nc.hcrit k, hr_pos]
  have hLsum : (∑ k : Fin m, ‖(1 : ℂ) - v k‖) ≤ (m : ℝ) := by
    calc ∑ k : Fin m, ‖(1 : ℂ) - v k‖
        ≤ ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdk : 1 < ‖nc.z 0 - nc.ζ k‖ := nc.hcrit k
          have hdk_pos : 0 < ‖nc.z 0 - nc.ζ k‖ := lt_trans zero_lt_one hdk
          have hdk_ne : nc.z 0 - nc.ζ k ≠ 0 := norm_pos_iff.mp hdk_pos
          have hsub : (1 : ℂ) - v k = (nc.b - nc.ζ k) / (nc.z 0 - nc.ζ k) := by
            dsimp [v]; field_simp [hdk_ne]; ring
          rw [hsub, norm_div, norm_sub_rev, div_le_iff₀ hdk_pos]
          nlinarith [norm_nonneg (nc.ζ k - nc.b)]
      _ ≤ (m : ℝ) := nc.majorization
  have hS_gt : (1 / (10 : ℝ) ^ 7) < S := (compact_second_moment_lower nc hr_lo).2
  have hS_le_r2 : S ≤ r ^ 2 := by
    dsimp [S]
    rw [div_le_iff₀ hm_pos]
    calc ∑ k : Fin m, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hv_le k) 2
      _ = r ^ 2 * (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hR2_gt : (10 : ℝ) ^ 3393 < R2 := by
    have h1 : (10 : ℝ) ^ 3400 * (1 / (10 : ℝ) ^ 7) ≤ (m : ℝ) * (1 / (10 : ℝ) ^ 7) :=
      mul_le_mul_of_nonneg_right hm_ge (div_nonneg zero_le_one (pow_nonneg h10_pos.le 7))
    have h2 : (m : ℝ) * (1 / (10 : ℝ) ^ 7) < R2 :=
      mul_lt_mul_of_pos_left hS_gt hm_pos
    have heq : (10 : ℝ) ^ 3400 * (1 / (10 : ℝ) ^ 7) = (10 : ℝ) ^ 3393 := by
      rw [mul_one_div, div_eq_iff (pow_ne_zero 7 h10_pos.ne'), ← pow_add,
        show (3393 : ℕ) + 7 = 3400 by norm_num]
    exact lt_of_le_of_lt (heq.symm.trans_le h1) h2
  have hR2_pos : 0 < R2 := lt_trans (pow_pos h10_pos 3393) hR2_gt
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = R2 := Real.sq_sqrt hR2_pos.le
  have hR_ge : (10 : ℝ) ^ 1696 ≤ R := by
    have hsq : ((10 : ℝ) ^ 1696) ^ 2 ≤ R2 := by
      have h1 : ((10 : ℝ) ^ 1696) ^ 2 = (10 : ℝ) ^ 3392 := by
        rw [← pow_mul, show (1696 : ℕ) * 2 = 3392 by norm_num]
      have h2 : (10 : ℝ) ^ 3392 ≤ (10 : ℝ) ^ 3393 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans_le (h2.trans hR2_gt.le)
    calc (10 : ℝ) ^ 1696 = Real.sqrt (((10 : ℝ) ^ 1696) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg h10_pos.le 1696)).symm
      _ ≤ Real.sqrt R2 := Real.sqrt_le_sqrt hsq
  have hR2_eq_sum : R2 = ∑ k : Fin m, ‖v k‖ ^ 2 := by
    dsimp [R2, S]
    exact mul_div_cancel₀ _ hm_pos.ne'
  have hparams := compact_smallA_params nc.hm hr_pos.le hr_hi v hv_le hLsum hA_le
  obtain ⟨hΓ_re, hp_norm_sq, hF_gauss⟩ := hparams
  have hp_re_nn : 0 ≤ p.re := (lem_chord_gamma_lower nc.hm hr_pos.le v hv_le hLsum).1
  have hZ_eq : Z = (m : ℂ) * p := by
    dsimp [Z, p]
    exact (mul_div_cancel₀ _ hm_ne_c).symm
  have hZ_re_nn : 0 ≤ Z.re := by
    rw [hZ_eq, show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
    exact mul_nonneg hm_pos.le hp_re_nn
  have hF_cont : Continuous F := by
    have hcont : ∀ T : Finset (Fin m),
        Continuous (fun t : ℝ => ∏ k ∈ T, ((1 : ℂ) - (t : ℂ) * v k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hfun : (fun t : ℝ => ∏ k ∈ insert a s, ((1 : ℂ) - (t : ℂ) * v k)) =
            fun t : ℝ => ((1 : ℂ) - (t : ℂ) * v a) *
              ∏ k ∈ s, ((1 : ℂ) - (t : ℂ) * v k) := by
          ext t; exact Finset.prod_insert ha
        rw [hfun]
        exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).mul ih
    exact hcont Finset.univ
  have hr_exp_le : r * Real.exp (1 - r) ≤ 1 := by
    have h := Real.add_one_le_exp (r - 1)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : r ≤ Real.exp (r - 1))
      (Real.exp_pos (1 - r)).le
    rw [← Real.exp_add] at hmul
    have h0 : (r - 1) + (1 - r) = 0 := by ring
    rwa [h0, Real.exp_zero] at hmul
  have hI_le : ‖I‖ ≤ (((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r) := by
    have he7 := nc.e7_integral_bound
    have hs_le_one : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ 1 := by
      refine Real.rpow_le_one
        (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le) ?_ (by positivity)
      rw [div_le_one hm_pos]
      calc ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_inv, inv_pow]
            exact inv_le_one_of_one_le₀ (by nlinarith [nc.hcrit k])
        _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hexp_le : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) ≤ Real.exp (1 - r) :=
      Real.exp_le_exp.mpr (by
        have hnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by positivity
        linarith)
    have h1 : (((m + 1 : ℕ) : ℝ)⁻¹) *
          Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) *
          ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤
        (((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        hs_le_one (Real.rpow_nonneg
          (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le) _)
        (by positivity)
    rw [mul_one] at h1
    exact he7.trans h1
  have hZI_le : ‖Z * I‖ ≤ (142 / 1000 : ℝ) := by
    have hp_le : ‖p‖ ≤ (142 / 1000 : ℝ) * r := by
      have hsq : ‖p‖ ^ 2 ≤ ((142 / 1000 : ℝ) * r) ^ 2 := by
        have h1 : (201 / 10000 : ℝ) * S ≤ (201 / 10000 : ℝ) * r ^ 2 :=
          mul_le_mul_of_nonneg_left hS_le_r2 (by norm_num)
        have h2 : (201 / 10000 : ℝ) * r ^ 2 ≤ ((142 / 1000 : ℝ) * r) ^ 2 := by
          nlinarith [sq_nonneg r]
        linarith
      nlinarith [norm_nonneg p, hr_pos]
    have hZ_norm : ‖Z‖ ≤ (m : ℝ) * ((142 / 1000 : ℝ) * r) := by
      rw [hZ_eq, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hp_le hm_pos.le
    have hm_ratio : (m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      push_cast; linarith
    rw [norm_mul]
    calc ‖Z‖ * ‖I‖
        ≤ ((m : ℝ) * ((142 / 1000 : ℝ) * r)) * ((((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r)) :=
          mul_le_mul hZ_norm hI_le (norm_nonneg I) (by positivity)
      _ = (142 / 1000 : ℝ) * ((m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) * (r * Real.exp (1 - r)) := by ring
      _ ≤ (142 / 1000 : ℝ) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hm_ratio (by norm_num))
            hr_exp_le (by positivity) (by norm_num)
      _ = 142 / 1000 := by ring
  have hRI_le : R * ‖I‖ ≤ 1 / (10 : ℝ) ^ 1000 := by
    have hR_le : R ≤ Real.sqrt (m : ℝ) * r := by
      calc R = Real.sqrt ((m : ℝ) * S) := rfl
        _ ≤ Real.sqrt ((m : ℝ) * r ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS_le_r2 hm_pos.le)
        _ = Real.sqrt (m : ℝ) * Real.sqrt (r ^ 2) := Real.sqrt_mul hm_pos.le _
        _ = Real.sqrt (m : ℝ) * r := by rw [Real.sqrt_sq hr_pos.le]
    have hsqrt_m_ge : (10 : ℝ) ^ 1700 ≤ Real.sqrt (m : ℝ) := by
      have h1 : ((10 : ℝ) ^ 1700) ^ 2 = (10 : ℝ) ^ 3400 := by
        rw [← pow_mul, show (1700 : ℕ) * 2 = 3400 by norm_num]
      calc (10 : ℝ) ^ 1700 = Real.sqrt (((10 : ℝ) ^ 1700) ^ 2) :=
            (Real.sqrt_sq (pow_nonneg h10_pos.le 1700)).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (h1.trans_le hm_ge)
    have hsqrt_ratio : Real.sqrt (m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 / (10 : ℝ) ^ 1000 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (pow_pos h10_pos 1000)]
      have hm_eq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        (Real.mul_self_sqrt hm_pos.le).symm
      have h10 : (10 : ℝ) ^ 1000 ≤ (10 : ℝ) ^ 1700 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : Real.sqrt (m : ℝ) * (10 : ℝ) ^ 1000 ≤
          Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left (h10.trans hsqrt_m_ge) (Real.sqrt_nonneg _)
      push_cast
      rw [one_mul]
      calc Real.sqrt (m : ℝ) * (10 : ℝ) ^ 1000
          ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := hmul
        _ = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        _ ≤ (m : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    calc R * ‖I‖
        ≤ (Real.sqrt (m : ℝ) * r) * ((((m + 1 : ℕ) : ℝ)⁻¹) * Real.exp (1 - r)) :=
          mul_le_mul hR_le hI_le (norm_nonneg I) (by positivity)
      _ = (Real.sqrt (m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) * (r * Real.exp (1 - r)) := by ring
      _ ≤ (1 / (10 : ℝ) ^ 1000) * 1 :=
          mul_le_mul hsqrt_ratio hr_exp_le (by positivity)
            (div_nonneg zero_le_one (pow_nonneg h10_pos.le 1000))
      _ = 1 / (10 : ℝ) ^ 1000 := mul_one _
  by_cases hZ_large : (10 : ℝ) ^ 66 * R ≤ ‖Z‖
  · exact compact_smallA_branch1 v r S R2 R hr_pos hr_hi hv_le hm_pos hS_gt rfl hR2_eq_sum
      hR2_gt hR2_pos hR_sq hR_ge hF_cont hF_gauss hZI_le hZ_large
  · push Not at hZ_large
    exact compact_smallA_branch2 v r R2 R hr_pos hr_hi hv_le hR2_eq_sum hR2_pos hR_pos hR_sq
      hR_ge hΓ_re hZ_re_nn hF_cont hF_gauss hRI_le hZ_large

private lemma compact_largeA_rho_lower {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    (hD_lt : 1 - (∑ k : Fin m, ‖(1 : ℂ) - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)‖) / (m : ℝ) <
      1 / (10 : ℝ) ^ 60)
    (hV_lt : (∑ k : Fin m, (‖(1 : ℂ) - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)‖ - 1) ^ 2) / (m : ℝ) <
      1 / (10 : ℝ) ^ 60) :
    (1 / 6000 : ℝ) ≤ ‖nc.b‖ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set w : Fin m → ℂ := fun k => nc.z 0 - nc.ζ k
  set d : Fin m → ℝ := fun k => ‖w k‖
  set v : Fin m → ℂ := fun k => c / w k
  set L : Fin m → ℝ := fun k => ‖(1 : ℂ) - v k‖
  set D : ℝ := 1 - (∑ k : Fin m, L k) / (m : ℝ)
  set V : ℝ := (∑ k : Fin m, (L k - 1) ^ 2) / (m : ℝ)
  set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
  set μ : ℂ := (∑ k : Fin m, (w k)⁻¹) / (m : ℂ)
  set p : ℂ := (∑ k : Fin m, v k) / (m : ℂ)
  set A : ℝ := p.re
  set Bd : ℝ := (∑ k : Fin m, (d k - 1)) / (m : ℝ)
  set s : ℝ := (∑ k : Fin m, (d k)⁻¹ ^ 2) / (m : ℝ)
  set α : ℝ := (c * nc.z 0).re / r
  have hdk_gt1 : ∀ k : Fin m, 1 < d k := fun k => nc.hcrit k
  have hdk_pos : ∀ k : Fin m, 0 < d k := fun k => lt_trans zero_lt_one (hdk_gt1 k)
  have hwk_ne : ∀ k : Fin m, w k ≠ 0 := fun k => norm_pos_iff.mp (hdk_pos k)
  have hdk_L_eq : ∀ k : Fin m, d k * L k = ‖nc.ζ k - nc.b‖ := fun k => by
    have hne : nc.z 0 - nc.ζ k ≠ 0 := hwk_ne k
    have hsub : (1 : ℂ) - v k = (nc.b - nc.ζ k) / w k := by
      dsimp [v, c, w]; field_simp [hne]; ring
    dsimp [L, d]
    rw [hsub, norm_div, norm_sub_rev nc.b (nc.ζ k), mul_div_cancel₀ _ (hdk_pos k).ne']
  have hL_sum_le : ∑ k : Fin m, L k ≤ (m : ℝ) := by
    calc ∑ k : Fin m, L k
        ≤ ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← hdk_L_eq k]
          nlinarith [hdk_gt1 k, norm_nonneg ((1 : ℂ) - v k)]
      _ ≤ (m : ℝ) := nc.majorization
  have hD_nn : 0 ≤ D := by
    dsimp [D]
    have h1 : (∑ k : Fin m, L k) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hL_sum_le
    linarith
  have hV_nn : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hBd_nn : 0 ≤ Bd :=
    div_nonneg (Finset.sum_nonneg fun k _ => by linarith [hdk_gt1 k]) hm_pos.le
  have hBd_le : Bd ≤ 2 * D + 8 * r * V := by
    have hsum_dL : ∑ k : Fin m, (d k - 1) * L k ≤ (m : ℝ) * D := by
      have h1 : ∑ k : Fin m, (d k - 1) * L k =
          (∑ k : Fin m, ‖nc.ζ k - nc.b‖) - ∑ k : Fin m, L k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hdk_L_eq k]; ring
      rw [h1]
      have hmD : (m : ℝ) * D = (m : ℝ) - ∑ k : Fin m, L k := by
        dsimp [D]; field_simp [hm_pos.ne']
      linarith [nc.majorization]
    have hpt : ∀ k : Fin m, d k - 1 ≤ 2 * ((d k - 1) * L k) + 8 * r * (L k - 1) ^ 2 := by
      intro k
      by_cases hL : (1 / 2 : ℝ) ≤ L k
      · have h1 : d k - 1 ≤ 2 * ((d k - 1) * L k) := by nlinarith [hdk_gt1 k]
        have h2 : 0 ≤ 8 * r * (L k - 1) ^ 2 := by positivity
        linarith
      · push Not at hL
        have hv_ge : (1 / 2 : ℝ) < ‖v k‖ := by
          have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - v k‖ + ‖v k‖ := by
            have h := norm_le_norm_sub_add (1 : ℂ) (v k)
            rwa [norm_one] at h
          dsimp [L] at hL; linarith
        have hv_eq : ‖v k‖ = r / d k := by dsimp [v, r, d]; rw [norm_div]
        have hd_lt : d k < 2 * r := by
          rw [hv_eq, lt_div_iff₀ (hdk_pos k)] at hv_ge
          linarith
        have hsq : (1 / 4 : ℝ) ≤ (L k - 1) ^ 2 := by nlinarith
        have h1 : d k - 1 ≤ 8 * r * (L k - 1) ^ 2 := by nlinarith [hr_pos]
        have h2 : 0 ≤ 2 * ((d k - 1) * L k) :=
          mul_nonneg (by norm_num) (mul_nonneg (by linarith [hdk_gt1 k]) (norm_nonneg _))
        linarith
    have hsum : ∑ k : Fin m, (d k - 1) ≤
        2 * (∑ k : Fin m, (d k - 1) * L k) + 8 * r * (∑ k : Fin m, (L k - 1) ^ 2) := by
      calc ∑ k : Fin m, (d k - 1)
          ≤ ∑ k : Fin m, (2 * ((d k - 1) * L k) + 8 * r * (L k - 1) ^ 2) :=
            Finset.sum_le_sum fun k _ => hpt k
        _ = 2 * (∑ k : Fin m, (d k - 1) * L k) + 8 * r * (∑ k : Fin m, (L k - 1) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [Bd, V]
    rw [div_le_iff₀ hm_pos]
    have hmul : (2 * D + 8 * r * ((∑ k : Fin m, (L k - 1) ^ 2) / (m : ℝ))) * (m : ℝ) =
        2 * ((m : ℝ) * D) + 8 * r * (∑ k : Fin m, (L k - 1) ^ 2) := by
      field_simp [hm_pos.ne']
    linarith
  -- Reciprocal identity `‖μ - z 0‖ ≤ 2 * Bd`
  have hμ_diff : ‖μ - nc.z 0‖ ≤ 2 * Bd := by
    have ha_star : starRingEnd ℂ (nc.z 0) = nc.z 0 := by
      apply Complex.ext
      · simp
      · simp [nc.ha_im]
    have hsum_star : ∑ k : Fin m, starRingEnd ℂ (w k) = (m : ℂ) * nc.z 0 := by
      calc ∑ k : Fin m, starRingEnd ℂ (w k)
          = starRingEnd ℂ (∑ k : Fin m, w k) := (map_sum (starRingEnd ℂ) _ _).symm
        _ = starRingEnd ℂ ((m : ℂ) * nc.z 0) := by
            congr 1
            dsimp [w]
            rw [Finset.sum_sub_distrib, nc.hζ_sum, sub_zero, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (m : ℂ) * nc.z 0 := by rw [map_mul, map_natCast, ha_star]
    have hdiff_eq : μ - nc.z 0 =
        (∑ k : Fin m, ((w k)⁻¹ - starRingEnd ℂ (w k))) / (m : ℂ) := by
      dsimp [μ]
      rw [Finset.sum_sub_distrib, hsum_star, sub_div, mul_div_cancel_left₀ _ hm_ne_c]
    rw [hdiff_eq, norm_div, Complex.norm_natCast]
    dsimp [Bd]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hm_pos]
    calc ‖∑ k : Fin m, ((w k)⁻¹ - starRingEnd ℂ (w k))‖
        ≤ ∑ k : Fin m, ‖(w k)⁻¹ - starRingEnd ℂ (w k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m, (2 * (d k - 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hterm : (w k)⁻¹ - starRingEnd ℂ (w k) =
              ((1 - (d k) ^ 2 : ℝ) : ℂ) / w k := by
            have hmul : w k * starRingEnd ℂ (w k) = ((d k ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj]
              dsimp [d]
              rw [Complex.sq_norm]
            field_simp [hwk_ne k]
            push_cast
            rw [hmul, Complex.ofReal_pow]
          rw [hterm, norm_div, Complex.norm_real, Real.norm_eq_abs]
          have hneg : 1 - d k ^ 2 < 0 := by nlinarith [hdk_gt1 k]
          rw [abs_of_neg hneg]
          dsimp [d]
          rw [div_le_iff₀ (hdk_pos k)]
          nlinarith [hdk_gt1 k]
      _ = 2 * ∑ k : Fin m, (d k - 1) := (Finset.mul_sum _ _ _).symm
  -- `|A - r * α| ≤ 2 * r * Bd`
  have hA_rα : |A - r * α| ≤ 2 * r * Bd := by
    have hp_eq : p = c * μ := by
      dsimp [p, μ, v]
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
    have hrα : r * α = (c * nc.z 0).re := mul_div_cancel₀ _ hr_pos.ne'
    have hsub : A - r * α = (c * (μ - nc.z 0)).re := by
      dsimp [A]; rw [hp_eq, hrα, mul_sub, Complex.sub_re]
    rw [hsub]
    calc |(c * (μ - nc.z 0)).re|
        ≤ ‖c * (μ - nc.z 0)‖ := Complex.abs_re_le_norm _
      _ = r * ‖μ - nc.z 0‖ := by rw [norm_mul]
      _ ≤ r * (2 * Bd) := mul_le_mul_of_nonneg_left hμ_diff hr_pos.le
      _ = 2 * r * Bd := by ring
  -- `0 ≤ 1 - s ≤ 2 * Bd` and `S = r ^ 2 * s`
  have hs_le1 : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one hm_pos]
    calc ∑ k : Fin m, (d k)⁻¹ ^ 2
        ≤ ∑ _k : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [inv_pow]
          exact inv_le_one_of_one_le₀ (by nlinarith [hdk_gt1 k])
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1_sub_s : 1 - s ≤ 2 * Bd := by
    have h1 : 1 - s = (∑ k : Fin m, (1 - (d k)⁻¹ ^ 2)) / (m : ℝ) := by
      dsimp [s]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sub_div, div_self hm_pos.ne']
    rw [h1]
    dsimp [Bd]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hm_pos]
    calc ∑ k : Fin m, (1 - (d k)⁻¹ ^ 2)
        ≤ ∑ k : Fin m, (2 * (d k - 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [inv_pow]
          have hpos : 0 < d k ^ 2 := sq_pos_of_pos (hdk_pos k)
          have hmul : (1 - (d k ^ 2)⁻¹) * d k ^ 2 ≤ (2 * (d k - 1)) * d k ^ 2 := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
            have hfac : 2 * (d k - 1) * d k ^ 2 - (d k ^ 2 - 1) =
                (d k - 1) ^ 2 * (2 * d k + 1) := by ring
            nlinarith [hdk_gt1 k, sq_nonneg (d k - 1)]
          exact le_of_mul_le_mul_right hmul hpos
      _ = 2 * ∑ k : Fin m, (d k - 1) := (Finset.mul_sum _ _ _).symm
  have hS_eq : S = r ^ 2 * s := by
    dsimp [S, s, v, r, d]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_div, div_pow, div_eq_mul_inv, inv_pow]
  -- Exact identity `A = S / 2 + D - V / 2`
  have hA_id : A = S / 2 + D - V / 2 := by
    have hpt : ∀ k : Fin m, 2 * (v k).re = ‖v k‖ ^ 2 + 2 * (1 - L k) - (L k - 1) ^ 2 := by
      intro k
      have hsq : L k ^ 2 = 1 - 2 * (v k).re + ‖v k‖ ^ 2 := by
        dsimp [L]
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp [Complex.sub_re, Complex.sub_im]
        ring
      linarith
    have hA_sum : A = (∑ k : Fin m, (v k).re) / (m : ℝ) := by
      dsimp [A, p]
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
    have h2A : 2 * (∑ k : Fin m, (v k).re) =
        (∑ k : Fin m, ‖v k‖ ^ 2) + 2 * ((m : ℝ) - ∑ k : Fin m, L k) -
          ∑ k : Fin m, (L k - 1) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin m, 2 * (v k).re
          = ∑ k : Fin m, (‖v k‖ ^ 2 + 2 * (1 - L k) - (L k - 1) ^ 2) :=
            Finset.sum_congr rfl fun k _ => hpt k
        _ = (∑ k : Fin m, ‖v k‖ ^ 2) + 2 * ((m : ℝ) - ∑ k : Fin m, L k) -
              ∑ k : Fin m, (L k - 1) ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    rw [hA_sum]
    dsimp [S, D, V]
    field_simp [hm_pos.ne']
    linarith
  -- Bound `|α - r / 2| < 10^{-18}`
  have hBd_small : Bd ≤ 1 / (10 : ℝ) ^ 38 := by
    have h1 : 8 * r * V ≤ 8 * (10 : ℝ) ^ 20 * (1 / (10 : ℝ) ^ 60) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr_hi (by norm_num)) hV_lt.le hV_nn (by positivity)
    have hnum : 2 * (1 / (10 : ℝ) ^ 60) + 8 * (10 : ℝ) ^ 20 * (1 / (10 : ℝ) ^ 60) ≤
        1 / (10 : ℝ) ^ 38 := by norm_num
    linarith
  have hα_upper : α ≤ (2 / 3 : ℝ) * r := by
    have hdiff : |r * α - r ^ 2 / 2| ≤ (2 * r + r ^ 2) * Bd + D + V / 2 := by
      have hdecomp : r * α - r ^ 2 / 2 =
          (r * α - A) + (S / 2 - r ^ 2 / 2) + (D - V / 2) := by linarith [hA_id]
      rw [hdecomp]
      have h1 : |r * α - A| ≤ 2 * r * Bd := by rw [abs_sub_comm]; exact hA_rα
      have h2 : |S / 2 - r ^ 2 / 2| ≤ r ^ 2 * Bd := by
        have heq : S / 2 - r ^ 2 / 2 = -(r ^ 2 * (1 - s) / 2) := by rw [hS_eq]; ring
        rw [heq, abs_neg, abs_of_nonneg (by nlinarith [hs_le1, sq_nonneg r])]
        nlinarith [h1_sub_s, sq_nonneg r]
      have h3 : |D - V / 2| ≤ D + V / 2 := by
        have := abs_sub D (V / 2)
        rw [abs_of_nonneg hD_nn, abs_of_nonneg (div_nonneg hV_nn (by norm_num))] at this
        exact this
      calc |(r * α - A) + (S / 2 - r ^ 2 / 2) + (D - V / 2)|
          ≤ |(r * α - A) + (S / 2 - r ^ 2 / 2)| + |D - V / 2| := abs_add_le _ _
        _ ≤ |r * α - A| + |S / 2 - r ^ 2 / 2| + |D - V / 2| := by
            linarith [abs_add_le (r * α - A) (S / 2 - r ^ 2 / 2)]
        _ ≤ 2 * r * Bd + r ^ 2 * Bd + (D + V / 2) := by linarith
        _ = (2 * r + r ^ 2) * Bd + D + V / 2 := by ring
    have hα_le : r * α - r ^ 2 / 2 ≤ (2 * r + r ^ 2) * Bd + D + V / 2 :=
      (le_abs_self _).trans hdiff
    have hsmall : (2 + r) * Bd + (D + V / 2) / r ≤ r / 6 := by
      have h1 : (2 + r) * Bd ≤ (2 + (10 : ℝ) ^ 20) * (1 / (10 : ℝ) ^ 38) :=
        mul_le_mul (by linarith) hBd_small hBd_nn (by positivity)
      have h2 : (D + V / 2) / r ≤ (1 / (10 : ℝ) ^ 60 + (1 / (10 : ℝ) ^ 60) / 2) / (1 / 2000 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hr_lo
      have hnum : (2 + (10 : ℝ) ^ 20) * (1 / (10 : ℝ) ^ 38) +
          (1 / (10 : ℝ) ^ 60 + (1 / (10 : ℝ) ^ 60) / 2) / (1 / 2000 : ℝ) ≤ (1 / 2000 : ℝ) / 6 := by
        norm_num
      linarith
    have hdiv : α - r / 2 ≤ (2 + r) * Bd + (D + V / 2) / r := by
      have hmul : r * (α - r / 2) ≤ r * ((2 + r) * Bd + (D + V / 2) / r) := by
        have hrhs : r * ((2 + r) * Bd + (D + V / 2) / r) = (2 * r + r ^ 2) * Bd + D + V / 2 := by
          field_simp [hr_pos.ne']; ring
        rw [hrhs]
        linarith
      exact le_of_mul_le_mul_left hmul hr_pos
    linarith
  -- Relate `r - α ≤ ‖nc.b‖` via `c * z 0` and `(nc.z 0).im = 0`
  have hρ_ge : r - α ≤ ‖nc.b‖ := by
    have hre_eq : (c * nc.z 0).re = (starRingEnd ℂ c * nc.z 0).re := by
      simp [Complex.mul_re, nc.ha_im]
    have hdecomp : starRingEnd ℂ c * nc.z 0 =
        ((r ^ 2 : ℝ) : ℂ) + starRingEnd ℂ c * nc.b := by
      have hz0 : nc.z 0 = c + nc.b := by dsimp [c]; ring
      rw [hz0, mul_add]
      congr 1
      rw [mul_comm, Complex.mul_conj]
      dsimp [r]; rw [Complex.sq_norm]
    have hrα : r * α = r ^ 2 + (starRingEnd ℂ c * nc.b).re := by
      rw [mul_div_cancel₀ _ hr_pos.ne', hre_eq, hdecomp, Complex.add_re, Complex.ofReal_re]
    have hmul : r * (r - α) ≤ r * ‖nc.b‖ := by
      have h1 : r * (r - α) = (-(starRingEnd ℂ c * nc.b)).re := by
        rw [Complex.neg_re]; linarith
      rw [h1]
      calc (-(starRingEnd ℂ c * nc.b)).re
          ≤ ‖-(starRingEnd ℂ c * nc.b)‖ := Complex.re_le_norm _
        _ = r * ‖nc.b‖ := by rw [norm_neg, norm_mul, Complex.norm_conj]
    exact le_of_mul_le_mul_left hmul hr_pos
  linarith

set_option maxHeartbeats 400000 in
private lemma compact_largeA_tail_right {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_240 : (10 : ℝ) ^ 240 ≤ (m : ℝ))
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    (hF_cont : Continuous (fun t : ℝ =>
      ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k))))) :
    ‖∑ k : Fin m, (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)‖ *
      ‖∫ t in (1 / 2 : ℝ)..1,
        ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖ ≤
      (2 / (10 : ℝ) ^ 10) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set Z : ℂ := ∑ k : Fin m, v k
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set L : Fin m → ℝ := fun k => ‖(1 : ℂ) - v k‖
  set D : ℝ := 1 - (∑ k : Fin m, L k) / (m : ℝ)
  set V : ℝ := (∑ k : Fin m, (L k - 1) ^ 2) / (m : ℝ)
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v, r]
    rw [norm_div, div_le_iff₀ (lt_trans zero_lt_one (nc.hcrit k))]
    nlinarith [nc.hcrit k, hr_pos]
  have hZ_le : ‖Z‖ ≤ (m : ℝ) * r := by
    calc ‖Z‖ ≤ ∑ k : Fin m, ‖v k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin m, r := Finset.sum_le_sum fun k _ => hv_le k
      _ = (m : ℝ) * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZ_le_B : ‖Z‖ ≤ (m : ℝ) * (10 : ℝ) ^ 20 :=
    hZ_le.trans (mul_le_mul_of_nonneg_left hr_hi hm_pos.le)
  have hLsum : (∑ k : Fin m, L k) ≤ (m : ℝ) := by
    calc ∑ k : Fin m, L k
        ≤ ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hdk : 1 < ‖nc.z 0 - nc.ζ k‖ := nc.hcrit k
          have hdk_pos : 0 < ‖nc.z 0 - nc.ζ k‖ := lt_trans zero_lt_one hdk
          have hdk_ne : nc.z 0 - nc.ζ k ≠ 0 := norm_pos_iff.mp hdk_pos
          have hsub : (1 : ℂ) - v k = (nc.b - nc.ζ k) / (nc.z 0 - nc.ζ k) := by
            dsimp [v]; field_simp [hdk_ne]; ring
          dsimp [L]
          rw [hsub, norm_div, norm_sub_rev, div_le_iff₀ hdk_pos]
          nlinarith [norm_nonneg (nc.ζ k - nc.b)]
      _ ≤ (m : ℝ) := nc.majorization
  by_cases hDV : (1 / (10 : ℝ) ^ 60) ≤ D ∨ (1 / (10 : ℝ) ^ 60) ≤ V
  · -- Case 3a: `D ≥ 10^{-60}` or `V ≥ 10^{-60}` gives uniform exponential decay on `[1/2, 1]`
    have henv := lem_chord_envelope nc.hm hr_pos.le v hv_le hLsum
    obtain ⟨hD_nn, _, _, hV_nn, hV_le_S, hF_le⟩ := henv
    set x : ℝ := (m : ℝ) / (10 : ℝ) ^ 103
    have hx_pos : 0 < x := by positivity
    have hF_unif : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ‖F t‖ ≤ Real.exp (-x) := by
      intro t ht
      refine (hF_le t ⟨by linarith [ht.1], ht.2⟩).trans (Real.exp_le_exp.mpr ?_)
      have hSV_nn : 0 ≤ t * (1 - t) *
          ((∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) - V) :=
        mul_nonneg (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (by linarith)
      have hD_term : 0 ≤ (m : ℝ) * D * t :=
        mul_nonneg (mul_nonneg hm_pos.le hD_nn) (by linarith [ht.1])
      have hV_term : 0 ≤ (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V) := by positivity
      rcases hDV with hD_ge | hV_ge
      · have h1 : x ≤ (m : ℝ) * D * t := by
          have hcoef : (1 / (10 : ℝ) ^ 103) ≤ D * t := by nlinarith [ht.1]
          calc x = (m : ℝ) * (1 / (10 : ℝ) ^ 103) := by dsimp [x]; ring
            _ ≤ (m : ℝ) * (D * t) := mul_le_mul_of_nonneg_left hcoef hm_pos.le
            _ = (m : ℝ) * D * t := by ring
        have h2 : 0 ≤ (m : ℝ) / (2 * (1 + r) ^ 2) *
            (t ^ 2 * V + t * (1 - t) * ((∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) - V)) :=
          mul_nonneg (by positivity) (by linarith [mul_nonneg (sq_nonneg t) hV_nn])
        linarith
      · have h1r2 : (1 + r) ^ 2 ≤ (1 + (10 : ℝ) ^ 20) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hcoef : (1 / (10 : ℝ) ^ 103) ≤ (1 / 4 : ℝ) * (1 / (10 : ℝ) ^ 60) / (2 * (1 + r) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num at h1r2 ⊢
          linarith
        have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by nlinarith [ht.1]
        have ht2V : (1 / 4 : ℝ) * (1 / (10 : ℝ) ^ 60) ≤ t ^ 2 * V :=
          mul_le_mul ht2 hV_ge (by positivity) (sq_nonneg t)
        have h1 : x ≤ (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V) := by
          calc x = (m : ℝ) * (1 / (10 : ℝ) ^ 103) := by dsimp [x]; ring
            _ ≤ (m : ℝ) * ((1 / 4 : ℝ) * (1 / (10 : ℝ) ^ 60) / (2 * (1 + r) ^ 2)) :=
                mul_le_mul_of_nonneg_left hcoef hm_pos.le
            _ = (m : ℝ) / (2 * (1 + r) ^ 2) * ((1 / 4 : ℝ) * (1 / (10 : ℝ) ^ 60)) := by ring
            _ ≤ (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V) :=
                mul_le_mul_of_nonneg_left ht2V (by positivity)
        have h2 : (m : ℝ) / (2 * (1 + r) ^ 2) * (t ^ 2 * V) ≤
            (m : ℝ) / (2 * (1 + r) ^ 2) *
              (t ^ 2 * V + t * (1 - t) * ((∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ) - V)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    have hint : ‖∫ t in (1 / 2 : ℝ)..1, F t‖ ≤ Real.exp (-x) := by
      have h1 : ‖∫ t in (1 / 2 : ℝ)..1, F t‖ ≤ ∫ t in (1 / 2 : ℝ)..1, ‖F t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      have h2 : ∫ t in (1 / 2 : ℝ)..1, ‖F t‖ ≤ ∫ _t in (1 / 2 : ℝ)..1, Real.exp (-x) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hF_cont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hF_unif
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      nlinarith [Real.exp_pos (-x)]
    have hexp_le : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx_pos)]
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hprod : ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) ≤ 2 / (10 : ℝ) ^ 10 := by
      have heq : ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) = 2 * (10 : ℝ) ^ 226 / (m : ℝ) := by
        dsimp [x]; field_simp [hm_pos.ne']
      rw [heq, div_le_div_iff₀ hm_pos (by positivity)]
      have hnum : (2 : ℝ) * (10 : ℝ) ^ 226 * (10 : ℝ) ^ 10 ≤ 2 * (10 : ℝ) ^ 240 := by norm_num
      linarith
    calc ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..1, F t‖
        ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * Real.exp (-x) :=
          mul_le_mul hZ_le_B hint (norm_nonneg _) (by positivity)
      _ ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 2 / (10 : ℝ) ^ 10 := hprod
  · -- Case 3b: `D < 10^{-60}` and `V < 10^{-60}`
    push Not at hDV
    obtain ⟨hD_lt, hV_lt⟩ := hDV
    have hρ_ge : (1 / 6000 : ℝ) ≤ ‖nc.b‖ :=
      compact_largeA_rho_lower nc hr_lo hr_hi hD_lt hV_lt
    set H : ℝ := (10 : ℝ) ^ 54
    set ε : ℝ := 1 / (10 : ℝ) ^ 90
    set t1 : ℝ := 1 - H / (m : ℝ)
    have hHm_pos : 0 < H / (m : ℝ) := by positivity
    have hHm_le_half : H / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]; dsimp [H]; linarith
    have ht1_ge_half : (1 / 2 : ℝ) ≤ t1 := by dsimp [t1]; linarith
    have ht1_le1 : t1 ≤ 1 := by dsimp [t1]; linarith
    have hsplit : (∫ t in (1 / 2 : ℝ)..1, F t) =
        (∫ t in (1 / 2 : ℝ)..t1, F t) + (∫ t in t1..1, F t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (1 / 2) t1) (hF_cont.intervalIntegrable t1 1)).symm
    -- Part 3b-A: `[1/2, 1 - H/m]` via `compact_envelope_bound`
    have hpartA : ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..t1, F t‖ ≤ 1 / (10 : ℝ) ^ 10 := by
      set c1 : ℝ := (1 / (2 * (10 : ℝ) ^ 50)) * (m : ℝ)
      have hc1_pos : 0 < c1 := by positivity
      have hF_dom : ∀ t ∈ Set.Icc (1 / 2 : ℝ) t1, ‖F t‖ ≤ Real.exp (-c1 * (1 - t)) := by
        intro t ht
        have henv := compact_envelope_bound nc hr_lo hr_hi
          ⟨by linarith [ht.1], ht.2.trans ht1_le1⟩
        refine henv.trans (Real.exp_le_exp.mpr ?_)
        have hmin_ge : (1 / 2 : ℝ) * (1 - t) ≤ min (t ^ 2) (t * (1 - t)) := by
          refine le_min ?_ ?_
          · nlinarith [ht.1]
          · nlinarith [ht.1, ht.2.trans ht1_le1]
        have hmul := mul_le_mul_of_nonneg_left hmin_ge
          (by positivity : 0 ≤ (1 / (10 : ℝ) ^ 50) * (m : ℝ))
        have heq : (1 / (10 : ℝ) ^ 50) * (m : ℝ) * ((1 / 2 : ℝ) * (1 - t)) = c1 * (1 - t) := by
          dsimp [c1]; ring
        linarith
      have hint_dom : ∫ t in (1 / 2 : ℝ)..t1, Real.exp (-c1 * (1 - t)) ≤
          (1 / c1) * Real.exp (-5000) := by
        let G1 : ℝ → ℝ := fun t => (1 / c1) * Real.exp (-c1 * (1 - t))
        have hG1 : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) t1,
            HasDerivAt G1 (Real.exp (-c1 * (1 - t))) t := by
          intro t _
          have hlin : HasDerivAt (fun s : ℝ => -c1 * (1 - s)) c1 t := by
            have h1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (-c1)
            refine h1.congr_deriv ?_; ring
          have h2 := hlin.exp.const_mul (1 / c1)
          refine h2.congr_deriv ?_
          field_simp [hc1_pos.ne']
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG1
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
        rw [hftc]
        dsimp [G1]
        have hnn : 0 ≤ (1 / c1) * Real.exp (-c1 * (1 - (1 / 2 : ℝ))) := by positivity
        have harg : -c1 * (1 - t1) = -5000 := by
          dsimp [c1, t1, H]; field_simp [hm_pos.ne']; ring
        rw [harg]
        linarith
      have hint_A : ‖∫ t in (1 / 2 : ℝ)..t1, F t‖ ≤ (1 / c1) * Real.exp (-5000) := by
        have h1 : ‖∫ t in (1 / 2 : ℝ)..t1, F t‖ ≤ ∫ t in (1 / 2 : ℝ)..t1, ‖F t‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht1_ge_half
        have h2 : ∫ t in (1 / 2 : ℝ)..t1, ‖F t‖ ≤
            ∫ t in (1 / 2 : ℝ)..t1, Real.exp (-c1 * (1 - t)) :=
          intervalIntegral.integral_mono_on ht1_ge_half
            (hF_cont.norm.intervalIntegrable _ _)
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)
            hF_dom
        exact (h1.trans h2).trans hint_dom
      have hexp5000 : Real.exp (-5000) ≤ 1 / (10 : ℝ) ^ 100 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have h50 : (5000 : ℝ) = ((50 : ℕ) : ℝ) * 100 := by norm_num
        rw [h50, Real.exp_nat_mul]
        have h100 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
        have hpow : (100 : ℝ) ^ 50 ≤ Real.exp 100 ^ 50 := pow_le_pow_left₀ (by norm_num) h100 50
        have heq : (10 : ℝ) ^ 100 = (100 : ℝ) ^ 50 := by norm_num
        linarith
      calc ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..t1, F t‖
          ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * ((1 / c1) * Real.exp (-5000)) :=
            mul_le_mul hZ_le_B hint_A (norm_nonneg _) (by positivity)
        _ = (2 * (10 : ℝ) ^ 70) * Real.exp (-5000) := by
            dsimp [c1]; field_simp [hm_pos.ne']
        _ ≤ (2 * (10 : ℝ) ^ 70) * (1 / (10 : ℝ) ^ 100) :=
            mul_le_mul_of_nonneg_left hexp5000 (by positivity)
        _ ≤ 1 / (10 : ℝ) ^ 10 := by norm_num
    -- Part 3b-B: `[1 - H/m, 1]` split on whether some `L j ≤ ε`
    have hpartB : ‖Z‖ * ‖∫ t in t1..1, F t‖ ≤ 1 / (10 : ℝ) ^ 10 := by
      by_cases hex : ∃ j : Fin m, L j ≤ ε
      · -- Subcase 3b(i): some `L j ≤ ε`
        obtain ⟨j, hj⟩ := hex
        have hF_bd : ∀ t ∈ Set.Icc t1 1, ‖F t‖ ≤ Real.exp 1 * (ε + (10 : ℝ) ^ 20 * (H / (m : ℝ))) := by
          intro t ht
          have ht0 : 0 ≤ t := by linarith [ht.1, ht1_ge_half]
          have hu_nn : 0 ≤ 1 - t := by linarith [ht.2]
          have hu_le : 1 - t ≤ H / (m : ℝ) := by dsimp [t1] at ht; linarith [ht.1]
          have hsum_t_le : ∑ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤ (m : ℝ) := by
            calc ∑ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖
                ≤ ∑ k : Fin m, ((1 - t) + t * L k) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hlin : (1 : ℂ) - (t : ℂ) * v k =
                      ((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 : ℂ) - v k) := by push_cast; ring
                  rw [hlin]
                  calc ‖((1 - t : ℝ) : ℂ) + (t : ℂ) * ((1 : ℂ) - v k)‖
                      ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖(t : ℂ) * ((1 : ℂ) - v k)‖ := norm_add_le _ _
                    _ = (1 - t) + t * L k := by
                        rw [norm_mul, Complex.norm_real, Complex.norm_real,
                          Real.norm_of_nonneg hu_nn, Real.norm_of_nonneg ht0]
              _ = (1 - t) * (m : ℝ) + t * ∑ k : Fin m, L k := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ℝ), ← Finset.mul_sum]
              _ ≤ (1 - t) * (m : ℝ) + t * (m : ℝ) := by
                  linarith [mul_le_mul_of_nonneg_left hLsum ht0]
              _ = (m : ℝ) := by ring
          have hfj : ‖(1 : ℂ) - (t : ℂ) * v j‖ ≤ ε + (10 : ℝ) ^ 20 * (H / (m : ℝ)) := by
            have hlin : (1 : ℂ) - (t : ℂ) * v j =
                ((1 : ℂ) - v j) + ((1 - t : ℝ) : ℂ) * v j := by push_cast; ring
            rw [hlin]
            calc ‖((1 : ℂ) - v j) + ((1 - t : ℝ) : ℂ) * v j‖
                ≤ ‖(1 : ℂ) - v j‖ + ‖((1 - t : ℝ) : ℂ) * v j‖ := norm_add_le _ _
              _ = L j + (1 - t) * ‖v j‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_nn]
              _ ≤ ε + (H / (m : ℝ)) * (10 : ℝ) ^ 20 := by
                  have h1 : (1 - t) * ‖v j‖ ≤ (H / (m : ℝ)) * (10 : ℝ) ^ 20 :=
                    mul_le_mul hu_le ((hv_le j).trans hr_hi) (norm_nonneg _) hHm_pos.le
                  exact add_le_add hj h1
              _ = ε + (10 : ℝ) ^ 20 * (H / (m : ℝ)) := by ring
          have hother : ∏ k ∈ Finset.univ.erase j, ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤ Real.exp 1 := by
            calc ∏ k ∈ Finset.univ.erase j, ‖(1 : ℂ) - (t : ℂ) * v k‖
                ≤ ∏ k ∈ Finset.univ.erase j, Real.exp (‖(1 : ℂ) - (t : ℂ) * v k‖ - 1) := by
                  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
                  linarith [Real.add_one_le_exp (‖(1 : ℂ) - (t : ℂ) * v k‖ - 1)]
              _ = Real.exp (∑ k ∈ Finset.univ.erase j, (‖(1 : ℂ) - (t : ℂ) * v k‖ - 1)) :=
                  (Real.exp_sum _ _).symm
              _ ≤ Real.exp 1 := by
                  refine Real.exp_le_exp.mpr ?_
                  rw [Finset.sum_sub_distrib, Finset.sum_const,
                    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, mul_one]
                  have hsub : ∑ k ∈ Finset.univ.erase j, ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤
                      ∑ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖ :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
                      (fun _ _ _ => norm_nonneg _)
                  have hcard : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                    rw [Nat.cast_sub (Nat.succ_le_of_lt nc.hm), Nat.cast_one]
                  rw [hcard]; linarith
          dsimp [F]
          rw [Complex.norm_prod,
            ← Finset.mul_prod_erase Finset.univ (fun k => ‖(1 : ℂ) - (t : ℂ) * v k‖)
              (Finset.mem_univ j), mul_comm]
          exact mul_le_mul hother hfj (norm_nonneg _) (Real.exp_pos 1).le
        have hint_B : ‖∫ t in t1..1, F t‖ ≤
            (H / (m : ℝ)) * (Real.exp 1 * (ε + (10 : ℝ) ^ 20 * (H / (m : ℝ)))) := by
          have h1 : ‖∫ t in t1..1, F t‖ ≤ ∫ t in t1..1, ‖F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht1_le1
          have h2 : ∫ t in t1..1, ‖F t‖ ≤
              ∫ _t in t1..1, (Real.exp 1 * (ε + (10 : ℝ) ^ 20 * (H / (m : ℝ)))) :=
            intervalIntegral.integral_mono_on ht1_le1
              (hF_cont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hF_bd
          rw [intervalIntegral.integral_const, smul_eq_mul, show (1 : ℝ) - t1 = H / (m : ℝ) by
            dsimp [t1]; ring] at h2
          exact h1.trans h2
        have hterm2 : (10 : ℝ) ^ 20 * (H / (m : ℝ)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hm_pos]
          dsimp [H, ε]
          linarith
        have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        calc ‖Z‖ * ‖∫ t in t1..1, F t‖
            ≤ ((m : ℝ) * (10 : ℝ) ^ 20) *
                ((H / (m : ℝ)) * (Real.exp 1 * (ε + (10 : ℝ) ^ 20 * (H / (m : ℝ))))) :=
              mul_le_mul hZ_le_B hint_B (norm_nonneg _) (by positivity)
          _ = ((10 : ℝ) ^ 20 * H) * (Real.exp 1 * (ε + (10 : ℝ) ^ 20 * (H / (m : ℝ)))) := by
              field_simp [hm_pos.ne']
          _ ≤ ((10 : ℝ) ^ 20 * H) * (3 * (2 * ε)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul he_le3 (by linarith) (by positivity) (by norm_num)
          _ ≤ 1 / (10 : ℝ) ^ 10 := by dsimp [H, ε]; norm_num
      · -- Subcase 3b(ii): every `L k > ε`
        push Not at hex
        have hF1_le : ‖F 1‖ ≤ Real.exp (1 - (m : ℝ) / (3 * (10 : ℝ) ^ 8)) := by
          have hf1 := nc.F1_bound
          have hs_le1 : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ^ ((m : ℝ) / 2) ≤ 1 := by
            refine Real.rpow_le_one
              (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le) ?_ (by positivity)
            rw [div_le_one hm_pos]
            calc ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2
                ≤ ∑ _k : Fin m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [norm_inv, inv_pow]
                  exact inv_le_one_of_one_le₀ (by nlinarith [nc.hcrit k])
              _ = (m : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hexp_le : Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) ≤
              Real.exp (1 - (m : ℝ) / (3 * (10 : ℝ) ^ 8)) := by
            refine Real.exp_le_exp.mpr ?_
            have hρ2 : (1 / 6000 : ℝ) ^ 2 ≤ ‖nc.b‖ ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hρ_ge 2
            have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            have hmul : (m : ℝ) * (1 / 6000 : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 :=
              mul_le_mul hm1 hρ2 (by positivity) (by positivity)
            linarith
          have hF1_eq : F 1 = ∏ k : Fin m, ((1 : ℂ) - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) := by
            dsimp [F, v]; simp
          rw [hF1_eq]
          have hstep := mul_le_mul hexp_le hs_le1
            (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le) _)
            (Real.exp_pos _).le
          rw [mul_one] at hstep
          exact hf1.trans hstep
        have hF_bd : ∀ t ∈ Set.Icc t1 1, ‖F t‖ ≤ Real.exp (-(10 : ℝ) ^ 100) := by
          intro t ht
          have hu_nn : 0 ≤ 1 - t := by linarith [ht.2]
          have hu_le : 1 - t ≤ H / (m : ℝ) := by dsimp [t1] at ht; linarith [ht.1]
          have hε_pos : 0 < ε := by positivity
          have hF_ratio : ‖F t‖ ≤ ‖F 1‖ * Real.exp ((10 : ℝ) ^ 20 * H / ε) := by
            have hF1_prod : ‖F 1‖ = ∏ k : Fin m, L k := by
              dsimp [F, L]; simp
            rw [hF1_prod]
            dsimp [F]
            rw [Complex.norm_prod]
            calc ∏ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖
                ≤ ∏ k : Fin m, (L k * Real.exp ((1 - t) * (10 : ℝ) ^ 20 / ε)) := by
                  refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
                  have hLk_pos : 0 < L k := lt_trans hε_pos (hex k)
                  have hlin : (1 : ℂ) - (t : ℂ) * v k =
                      ((1 : ℂ) - v k) + ((1 - t : ℝ) : ℂ) * v k := by push_cast; ring
                  have h1 : ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤ L k + (1 - t) * (10 : ℝ) ^ 20 := by
                    rw [hlin]
                    calc ‖((1 : ℂ) - v k) + ((1 - t : ℝ) : ℂ) * v k‖
                        ≤ ‖(1 : ℂ) - v k‖ + ‖((1 - t : ℝ) : ℂ) * v k‖ := norm_add_le _ _
                      _ = L k + (1 - t) * ‖v k‖ := by
                          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_nn]
                      _ ≤ L k + (1 - t) * (10 : ℝ) ^ 20 := by
                          linarith [mul_le_mul_of_nonneg_left ((hv_le k).trans hr_hi) hu_nn]
                  have h2 : L k + (1 - t) * (10 : ℝ) ^ 20 ≤
                      L k * (1 + (1 - t) * (10 : ℝ) ^ 20 / ε) := by
                    have hmul : (1 - t) * (10 : ℝ) ^ 20 ≤ L k * ((1 - t) * (10 : ℝ) ^ 20 / ε) := by
                      rw [mul_div_assoc', le_div_iff₀ hε_pos,
                        mul_comm ((1 - t) * (10 : ℝ) ^ 20) ε]
                      exact mul_le_mul_of_nonneg_right (hex k).le (by positivity)
                    linarith
                  have h3 : 1 + (1 - t) * (10 : ℝ) ^ 20 / ε ≤
                      Real.exp ((1 - t) * (10 : ℝ) ^ 20 / ε) := by
                    linarith [Real.add_one_le_exp ((1 - t) * (10 : ℝ) ^ 20 / ε)]
                  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hLk_pos.le)
              _ = (∏ k : Fin m, L k) *
                    ∏ _k : Fin m, Real.exp ((1 - t) * (10 : ℝ) ^ 20 / ε) :=
                  Finset.prod_mul_distrib
              _ = (∏ k : Fin m, L k) *
                    Real.exp ((m : ℝ) * ((1 - t) * (10 : ℝ) ^ 20 / ε)) := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
              _ ≤ (∏ k : Fin m, L k) * Real.exp ((10 : ℝ) ^ 20 * H / ε) := by
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                  have h1 : (m : ℝ) * (1 - t) ≤ H := by
                    have := mul_le_mul_of_nonneg_left hu_le hm_pos.le
                    rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
                  have h2 : (m : ℝ) * ((1 - t) * (10 : ℝ) ^ 20 / ε) =
                      ((m : ℝ) * (1 - t)) * ((10 : ℝ) ^ 20 / ε) := by ring
                  rw [h2, mul_div_assoc', mul_comm ((10 : ℝ) ^ 20) H, ← mul_div_assoc',
                    mul_div_assoc H ((10 : ℝ) ^ 20) ε]
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
          calc ‖F t‖ ≤ ‖F 1‖ * Real.exp ((10 : ℝ) ^ 20 * H / ε) := hF_ratio
            _ ≤ Real.exp (1 - (m : ℝ) / (3 * (10 : ℝ) ^ 8)) * Real.exp ((10 : ℝ) ^ 20 * H / ε) :=
                mul_le_mul_of_nonneg_right hF1_le (Real.exp_pos _).le
            _ = Real.exp (1 - (m : ℝ) / (3 * (10 : ℝ) ^ 8) + (10 : ℝ) ^ 20 * H / ε) :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(10 : ℝ) ^ 100) := by
                refine Real.exp_le_exp.mpr ?_
                have hHe : (10 : ℝ) ^ 20 * H / ε = (10 : ℝ) ^ 164 := by dsimp [H, ε]; norm_num
                rw [hHe]
                linarith
        have hint_B : ‖∫ t in t1..1, F t‖ ≤ (H / (m : ℝ)) * Real.exp (-(10 : ℝ) ^ 100) := by
          have h1 : ‖∫ t in t1..1, F t‖ ≤ ∫ t in t1..1, ‖F t‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht1_le1
          have h2 : ∫ t in t1..1, ‖F t‖ ≤ ∫ _t in t1..1, Real.exp (-(10 : ℝ) ^ 100) :=
            intervalIntegral.integral_mono_on ht1_le1
              (hF_cont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hF_bd
          rw [intervalIntegral.integral_const, smul_eq_mul, show (1 : ℝ) - t1 = H / (m : ℝ) by
            dsimp [t1]; ring] at h2
          exact h1.trans h2
        have hexp100 : Real.exp (-(10 : ℝ) ^ 100) ≤ 1 / (10 : ℝ) ^ 100 := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith [Real.add_one_le_exp ((10 : ℝ) ^ 100)]
        calc ‖Z‖ * ‖∫ t in t1..1, F t‖
            ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * ((H / (m : ℝ)) * Real.exp (-(10 : ℝ) ^ 100)) :=
              mul_le_mul hZ_le_B hint_B (norm_nonneg _) (by positivity)
          _ = ((10 : ℝ) ^ 20 * H) * Real.exp (-(10 : ℝ) ^ 100) := by field_simp [hm_pos.ne']
          _ ≤ ((10 : ℝ) ^ 20 * H) * (1 / (10 : ℝ) ^ 100) :=
              mul_le_mul_of_nonneg_left hexp100 (by positivity)
          _ ≤ 1 / (10 : ℝ) ^ 10 := by dsimp [H]; norm_num
    rw [hsplit]
    calc ‖Z‖ * ‖(∫ t in (1 / 2 : ℝ)..t1, F t) + ∫ t in t1..1, F t‖
        ≤ ‖Z‖ * (‖∫ t in (1 / 2 : ℝ)..t1, F t‖ + ‖∫ t in t1..1, F t‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg Z)
      _ = ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..t1, F t‖ + ‖Z‖ * ‖∫ t in t1..1, F t‖ := mul_add _ _ _
      _ ≤ 1 / (10 : ℝ) ^ 10 + 1 / (10 : ℝ) ^ 10 := add_le_add hpartA hpartB
      _ = 2 / (10 : ℝ) ^ 10 := by ring

set_option maxHeartbeats 400000 in
/-- **Section 4 (`lem:compact-largeA`)**: in the compact range `1/2000 ≤ r ≤ 10^{20}`
    with `m ≥ 10^{3400}` and `A ≥ S / (100 (1 + r))`, the integral satisfies
    `‖(∑ k, v_k) * (∫ t in 0..1, ∏ k, (1 - t v_k)) - 1‖ < 2 / 10^9`. -/
theorem compact_largeA_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    (hA_ge : ((∑ k : Fin m, ‖(nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)‖ ^ 2) / (m : ℝ)) /
        (100 * (1 + ‖nc.z 0 - nc.b‖)) ≤
      ((∑ k : Fin m, (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) / (m : ℂ)).re) :
    ‖(∑ k : Fin m, (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) *
      (∫ t in (0 : ℝ)..1, ∏ k : Fin m,
        ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))) - 1‖ <
      (2 / (10 : ℝ) ^ 9) := by
  have hm_240 : (10 : ℝ) ^ 240 ≤ (m : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm_ge
  have hm_200 : (10 : ℝ) ^ 200 ≤ (m : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set p : ℂ := (∑ k : Fin m, v k) / (m : ℂ)
  set A : ℝ := p.re
  set S : ℝ := (∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)
  set Z : ℂ := ∑ k : Fin m, v k
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set τ : ℝ := 1 / (10 : ℝ) ^ 23
  have hτ_pos : 0 < τ := by positivity
  have hτ_le_half : τ ≤ 1 / 2 := by dsimp [τ]; norm_num
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v, r]
    rw [norm_div, div_le_iff₀ (lt_trans zero_lt_one (nc.hcrit k))]
    nlinarith [nc.hcrit k, hr_pos]
  have hS_gt : (1 / (10 : ℝ) ^ 7) < S := (compact_second_moment_lower nc hr_lo).2
  have hS_nn : 0 ≤ S := le_of_lt (lt_trans (by positivity) hS_gt)
  have hS_le_r2 : S ≤ r ^ 2 := by
    dsimp [S]
    rw [div_le_iff₀ hm_pos]
    calc ∑ k : Fin m, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hv_le k) 2
      _ = r ^ 2 * (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hS_le : S ≤ (10 : ℝ) ^ 40 := by
    have hr2 : r ^ 2 ≤ ((10 : ℝ) ^ 20) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_hi 2
    norm_num at hr2
    linarith
  have hA_lo : (1 / (10 : ℝ) ^ 30) ≤ A := by
    have hden : 100 * (1 + r) ≤ (10 : ℝ) ^ 23 := by linarith
    have h1 : (1 / (10 : ℝ) ^ 7) / (10 : ℝ) ^ 23 ≤ S / (100 * (1 + r)) :=
      div_le_div₀ hS_nn hS_gt.le (by positivity) hden
    have hnum : (1 / (10 : ℝ) ^ 30) = (1 / (10 : ℝ) ^ 7) / (10 : ℝ) ^ 23 := by norm_num
    linarith
  have hF_cont : Continuous F := by
    have hcont : ∀ T : Finset (Fin m),
        Continuous (fun t : ℝ => ∏ k ∈ T, ((1 : ℂ) - (t : ℂ) * v k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hfun : (fun t : ℝ => ∏ k ∈ insert a s, ((1 : ℂ) - (t : ℂ) * v k)) =
            fun t : ℝ => ((1 : ℂ) - (t : ℂ) * v a) *
              ∏ k ∈ s, ((1 : ℂ) - (t : ℂ) * v k) := by
          ext t; exact Finset.prod_insert ha
        rw [hfun]
        exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).mul ih
    exact hcont Finset.univ
  let W : ℝ → ℂ := fun t => ∑ k : Fin m, v k / ((1 : ℂ) - (t : ℂ) * v k)
  have huIcc_eq : Set.uIcc (0 : ℝ) τ = Set.Icc (0 : ℝ) τ := Set.uIcc_of_le hτ_pos.le
  have hrt_le : ∀ t ∈ Set.Icc (0 : ℝ) τ, r * t ≤ 1 / 2 := fun t ht => by
    have h1 : r * t ≤ (10 : ℝ) ^ 20 * τ := mul_le_mul hr_hi ht.2 ht.1 (by positivity)
    have h2 : (10 : ℝ) ^ 20 * τ ≤ 1 / 2 := by dsimp [τ]; norm_num
    exact h1.trans h2
  have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∀ k : Fin m, (1 : ℂ) - (t : ℂ) * v k ≠ 0 := by
    intro t ht k h0
    have htv : ‖(t : ℂ) * v k‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have h1 : t * ‖v k‖ ≤ r * t := by nlinarith [hv_le k, ht.1]
      exact h1.trans (hrt_le t ht)
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ := by
      have h := norm_le_norm_sub_add (1 : ℂ) ((t : ℂ) * v k)
      rwa [norm_one] at h
    rw [h0, norm_zero] at htri
    linarith
  have hFderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ, HasDerivAt F (-W t * F t) t := by
    intro t ht
    rw [huIcc_eq] at ht
    exact hasDerivAt_prod_one_sub Finset.univ v t (fun k _ => hden_ne t ht k)
  have hWcont : ContinuousOn W (Set.uIcc (0 : ℝ) τ) := by
    intro t ht
    rw [huIcc_eq] at ht
    exact (rational_log_deriv_bounds Finset.univ v r t hr_pos.le ht.1 (hrt_le t ht)
      (fun k _ => hv_le k)).1.continuousAt.continuousWithinAt
  have hWbound : ∀ t ∈ Set.Icc (0 : ℝ) τ, ‖W t - Z‖ ≤ 2 * (m : ℝ) * S * t := by
    intro t ht
    have h := (rational_log_deriv_bounds Finset.univ v r t hr_pos.le ht.1 (hrt_le t ht)
      (fun k _ => hv_le k)).2.1
    have hsum_eq : ∑ k : Fin m, ‖v k‖ ^ 2 = (m : ℝ) * S := by
      dsimp [S]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
    rw [hsum_eq] at h
    linarith
  have hFbound : ∀ t ∈ Set.Icc (0 : ℝ) τ, ‖F t‖ ≤ Real.exp (-((m : ℝ) * A * t / 2)) := by
    intro t ht
    have hsq : ‖F t‖ ^ 2 ≤ (Real.exp (-((m : ℝ) * A * t / 2))) ^ 2 := by
      have hprod : ‖F t‖ ^ 2 ≤
          Real.exp (∑ k : Fin m, (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2)) := by
        dsimp [F]
        rw [Complex.norm_prod, ← Finset.prod_pow, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun k _ => sq_nonneg _) fun k _ => ?_
        have hid : ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 = 1 + (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2) := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
          simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
          ring
        rw [hid]
        linarith [Real.add_one_le_exp (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2)]
      refine hprod.trans ?_
      rw [sq (Real.exp _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_sum : ∑ k : Fin m, (v k).re = (m : ℝ) * A := by
        have hA_eq : A = (∑ k : Fin m, (v k).re) / (m : ℝ) := by
          dsimp [A, p]
          rw [show (m : ℂ) = ((m : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.re_sum]
        rw [hA_eq, mul_div_cancel₀ _ hm_pos.ne']
      have hsq_sum : ∑ k : Fin m, ‖v k‖ ^ 2 = (m : ℝ) * S := by
        dsimp [S]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
      have hsum_val : ∑ k : Fin m, (-2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2) =
          (m : ℝ) * t * (-2 * A + t * S) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hre_sum, hsq_sum]
        ring
      rw [hsum_val]
      have hS_le_A : S ≤ (10 : ℝ) ^ 23 * A := by
        have h1 : S ≤ 100 * (1 + r) * A := by
          rwa [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * (1 + r)), mul_comm] at hA_ge
        have h2 : 100 * (1 + r) ≤ (10 : ℝ) ^ 23 := by linarith
        have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lo
        nlinarith
      have htS_le_A : t * S ≤ A := by
        have h1 : t * S ≤ τ * ((10 : ℝ) ^ 23 * A) :=
          mul_le_mul ht.2 hS_le_A hS_nn hτ_pos.le
        have h2 : τ * ((10 : ℝ) ^ 23 * A) = A := by dsimp [τ]; field_simp
        exact h1.trans_eq h2
      have hmul : (m : ℝ) * t * (-2 * A + t * S) ≤ (m : ℝ) * t * (-A) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hm_pos.le ht.1)
      linarith
    nlinarith [norm_nonneg (F t), Real.exp_pos (-((m : ℝ) * A * t / 2))]
  -- Main interval `[0, τ]` via `compact_largeA_main`
  have hmain : ‖Z * (∫ t in (0 : ℝ)..τ, F t) - 1‖ < (1 / (10 : ℝ) ^ 9) :=
    compact_largeA_main hm_200 hA_lo hS_nn hS_le (by simp [F])
      hFderiv hF_cont.continuousOn hWcont hWbound hFbound
  -- Middle interval `[τ, 1/2]` via `compact_envelope_bound`
  have hmid : ‖Z‖ * ‖∫ t in τ..(1 / 2 : ℝ), F t‖ ≤ 1 / (10 : ℝ) ^ 10 := by
    have hZ_le_B : ‖Z‖ ≤ (m : ℝ) * (10 : ℝ) ^ 20 := by
      calc ‖Z‖ ≤ ∑ k : Fin m, ‖v k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin m, (10 : ℝ) ^ 20 := Finset.sum_le_sum fun k _ => (hv_le k).trans hr_hi
        _ = (m : ℝ) * (10 : ℝ) ^ 20 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set x : ℝ := (m : ℝ) / (10 : ℝ) ^ 96
    have hx_pos : 0 < x := by positivity
    have hF_mid : ∀ t ∈ Set.Icc τ (1 / 2 : ℝ), ‖F t‖ ≤ Real.exp (-x) := by
      intro t ht
      have henv := compact_envelope_bound nc hr_lo hr_hi
        ⟨hτ_pos.le.trans ht.1, by linarith [ht.2]⟩
      refine henv.trans (Real.exp_le_exp.mpr ?_)
      have hmin_ge : τ ^ 2 ≤ min (t ^ 2) (t * (1 - t)) := by
        refine le_min (pow_le_pow_left₀ hτ_pos.le ht.1 2) ?_
        have ht2 : τ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hτ_pos.le ht.1 2
        nlinarith [ht.2, hτ_pos.le.trans ht.1]
      have hmul := mul_le_mul_of_nonneg_left hmin_ge
        (by positivity : 0 ≤ (1 / (10 : ℝ) ^ 50) * (m : ℝ))
      have heq : (1 / (10 : ℝ) ^ 50) * (m : ℝ) * τ ^ 2 = x := by
        dsimp [τ, x]; ring
      linarith
    have hint_mid : ‖∫ t in τ..(1 / 2 : ℝ), F t‖ ≤ Real.exp (-x) := by
      have h1 : ‖∫ t in τ..(1 / 2 : ℝ), F t‖ ≤ ∫ t in τ..(1 / 2 : ℝ), ‖F t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hτ_le_half
      have h2 : ∫ t in τ..(1 / 2 : ℝ), ‖F t‖ ≤ ∫ _t in τ..(1 / 2 : ℝ), Real.exp (-x) :=
        intervalIntegral.integral_mono_on hτ_le_half
          (hF_cont.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hF_mid
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      nlinarith [Real.exp_pos (-x), hτ_pos]
    have hexp_le : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx_pos)]
      have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hprod : ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) ≤ 1 / (10 : ℝ) ^ 10 := by
      have heq : ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) = 2 * (10 : ℝ) ^ 212 / (m : ℝ) := by
        dsimp [x]; field_simp [hm_pos.ne']
      rw [heq, div_le_div_iff₀ hm_pos (by positivity)]
      have hnum : (2 : ℝ) * (10 : ℝ) ^ 212 * (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 240 := by norm_num
      rw [one_mul]
      exact hnum.trans hm_240
    calc ‖Z‖ * ‖∫ t in τ..(1 / 2 : ℝ), F t‖
        ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * Real.exp (-x) :=
          mul_le_mul hZ_le_B hint_mid (norm_nonneg _) (by positivity)
      _ ≤ ((m : ℝ) * (10 : ℝ) ^ 20) * (2 / x ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 1 / (10 : ℝ) ^ 10 := hprod
  -- Right half `[1/2, 1]` via `compact_largeA_tail_right`
  have hright : ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..1, F t‖ ≤ 2 / (10 : ℝ) ^ 10 :=
    compact_largeA_tail_right nc hm_240 hr_lo hr_hi hF_cont
  -- Combine `[0, τ] + [τ, 1/2] + [1/2, 1]`
  have hsplit1 : (∫ t in (0 : ℝ)..1, F t) =
      (∫ t in (0 : ℝ)..τ, F t) + (∫ t in τ..1, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 τ) (hF_cont.intervalIntegrable τ 1)).symm
  have hsplit2 : (∫ t in τ..1, F t) =
      (∫ t in τ..(1 / 2 : ℝ), F t) + (∫ t in (1 / 2 : ℝ)..1, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable τ (1 / 2)) (hF_cont.intervalIntegrable (1 / 2) 1)).symm
  have hdecomp : Z * (∫ t in (0 : ℝ)..1, F t) - 1 =
      (Z * (∫ t in (0 : ℝ)..τ, F t) - 1) +
        (Z * (∫ t in τ..(1 / 2 : ℝ), F t) + Z * (∫ t in (1 / 2 : ℝ)..1, F t)) := by
    rw [hsplit1, hsplit2]; ring
  calc ‖Z * (∫ t in (0 : ℝ)..1, F t) - 1‖
      = ‖(Z * (∫ t in (0 : ℝ)..τ, F t) - 1) +
          (Z * (∫ t in τ..(1 / 2 : ℝ), F t) + Z * (∫ t in (1 / 2 : ℝ)..1, F t))‖ := by
        rw [hdecomp]
    _ ≤ ‖Z * (∫ t in (0 : ℝ)..τ, F t) - 1‖ +
          ‖Z * (∫ t in τ..(1 / 2 : ℝ), F t) + Z * (∫ t in (1 / 2 : ℝ)..1, F t)‖ :=
        norm_add_le _ _
    _ ≤ ‖Z * (∫ t in (0 : ℝ)..τ, F t) - 1‖ +
          (‖Z‖ * ‖∫ t in τ..(1 / 2 : ℝ), F t‖ + ‖Z‖ * ‖∫ t in (1 / 2 : ℝ)..1, F t‖) := by
        have h := norm_add_le (Z * (∫ t in τ..(1 / 2 : ℝ), F t)) (Z * (∫ t in (1 / 2 : ℝ)..1, F t))
        rw [norm_mul, norm_mul] at h
        linarith
    _ < (1 / (10 : ℝ) ^ 9) + (1 / (10 : ℝ) ^ 10 + 2 / (10 : ℝ) ^ 10) := by linarith
    _ < 2 / (10 : ℝ) ^ 9 := by norm_num

set_option maxHeartbeats 400000 in
/-- **Section 4 (`thm:compact`, outside the local box)**: no `NormalizedCounterexample m`
    with `m ≥ 10^{3400}` and `1/2000 ≤ r ≤ 10^{20}` can lie outside the local box
    `(0.99 ≤ r ≤ 1.01, s ≥ 0.9999, ν ≤ 10^{-4}, ρ ≤ 0.001)`. -/
theorem compact_outside_local_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20)
    (hout : ¬ ((99 / 100 : ℝ) ≤ ‖nc.z 0 - nc.b‖ ∧ ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ) ∧
      (9999 / 10000 : ℝ) ≤ ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) ∧
      ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2 ≤ (1 / 10000 : ℝ) ∧
      ‖nc.b‖ ≤ (1 / 1000 : ℝ))) :
    False := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set q : Fin m → ℂ := fun k => (nc.z 0 - nc.ζ k)⁻¹
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  set ρ : ℝ := ‖nc.b‖
  set Z : ℂ := ∑ k : Fin m, v k
  set I : ℂ := ∫ t in (0 : ℝ)..1, ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  by_cases hA_le : ((∑ k : Fin m, v k) / (m : ℂ)).re ≤
      ((∑ k : Fin m, ‖v k‖ ^ 2) / (m : ℝ)) / (100 * (1 + r))
  · exact compact_smallA_normalized nc hm_ge hr_lo hr_hi hA_le
  · push Not at hA_le
    have hlarge := compact_largeA_normalized nc hm_ge hr_lo hr_hi hA_le.le
    have hZI_lower : 1 - (2 / (10 : ℝ) ^ 9) < ‖Z * I‖ := by
      have htri : (1 : ℝ) ≤ ‖Z * I - 1‖ + ‖Z * I‖ := by
        have h := norm_le_norm_sub_add (1 : ℂ) (Z * I)
        rw [norm_one, norm_sub_rev] at h
        exact h
      linarith
    have hn_ge : 10 ^ 6 ≤ m + 1 := by
      have hm6 : (10 : ℝ) ^ 6 ≤ (m : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm_ge
      have hm6_nat : 10 ^ 6 ≤ m := by exact_mod_cast hm6
      omega
    have hs0 : 0 < s := by
      dsimp [s]
      refine div_pos ?_ hm_pos
      let k0 : Fin m := ⟨0, nc.hm⟩
      have h0 : 0 < ‖q k0‖ ^ 2 := by
        dsimp [q]
        have hpos : 0 < ‖nc.z 0 - nc.ζ k0‖ := lt_trans zero_lt_one (nc.hcrit k0)
        rw [norm_inv]
        positivity
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖q k‖) (Finset.mem_univ k0))
    have hs1 : s ≤ 1 := by
      dsimp [s]
      rw [div_le_one hm_pos]
      calc ∑ k : Fin m, ‖q k‖ ^ 2
          ≤ ∑ _k : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            dsimp [q]; rw [norm_inv, inv_pow]
            exact inv_le_one_of_one_le₀ (by nlinarith only [nc.hcrit k])
        _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hν0 : 0 ≤ ν := by
      clear hm_ge hr_lo hr_hi hout hlarge hZI_lower hn_ge hA_le
      have hμ_norm : ‖μ‖ = ‖∑ k : Fin m, q k‖ / (m : ℝ) := by
        rw [show μ = (∑ k : Fin m, q k) / (m : ℂ) from rfl, norm_div, Complex.norm_natCast]
      have hμ_sq : ‖μ‖ ^ 2 = ‖∑ k : Fin m, q k‖ ^ 2 / (m : ℝ) ^ 2 := by
        rw [hμ_norm, div_pow]
      have hcs : (∑ k : Fin m, ‖q k‖) ^ 2 ≤ (∑ k : Fin m, ‖q k‖ ^ 2) * (m : ℝ) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun k => ‖q k‖) (fun _ => (1 : ℝ))
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
      have htri : ‖∑ k : Fin m, q k‖ ^ 2 ≤ (∑ k : Fin m, ‖q k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have hle : ‖μ‖ ^ 2 ≤ s := by
        rw [hμ_sq, show s = (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ) from rfl,
          div_le_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]
        nlinarith only [hcs, htri, hm_pos]
      exact sub_nonneg.mpr hle
    have hνs : ν ≤ s := sub_le_self s (sq_nonneg ‖μ‖)
    have hupper := thm_compact_outside_local_upper hn_ge hr_pos hs0 hs1 hν0 hνs
      (norm_nonneg nc.b) hout
    have hZ_norm : ‖Z‖ = (m : ℝ) * r * (Real.sqrt s * Real.sqrt (1 - ν / s)) := by
      clear hm_ge hr_lo hr_hi hout hlarge hZI_lower hn_ge hA_le hupper
      have hZ_eq : Z = (nc.z 0 - nc.b) * ((m : ℂ) * μ) := by
        have hmμ : (m : ℂ) * μ = ∑ k : Fin m, q k := by
          rw [show μ = (∑ k : Fin m, q k) / (m : ℂ) from rfl,
            mul_comm (m : ℂ), div_mul_cancel₀ _ hm_ne_c]
        rw [hmμ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact div_eq_mul_inv (nc.z 0 - nc.b) (nc.z 0 - nc.ζ k)
      have hμ_eq : ‖μ‖ = Real.sqrt s * Real.sqrt (1 - ν / s) := by
        have h1 : ‖μ‖ = Real.sqrt (s - ν) := by
          rw [show s - ν = ‖μ‖ ^ 2 from by dsimp [ν]; ring, Real.sqrt_sq (norm_nonneg μ)]
        have h2 : s - ν = s * (1 - ν / s) := by field_simp [hs0.ne']
        rw [h1, h2, Real.sqrt_mul hs0.le]
      rw [hZ_eq, norm_mul, norm_mul, Complex.norm_natCast, hμ_eq]
      ring
    have hs_pow : Real.sqrt s * s ^ ((m : ℝ) / 2) ≤ s ^ ((m + 1) / 2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hs0 hs1 ?_
      have hnat : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
      have hreal : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hm_ratio : (m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      push_cast; linarith
    have he7 := nc.e7_integral_bound
    have hZI_upper : ‖Z * I‖ ≤ 1 - 1 / 1000000 := by
      rw [norm_mul, hZ_norm]
      have hexp_split : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8) =
          Real.exp (1 - r) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have h1 : ((m : ℝ) * r * (Real.sqrt s * Real.sqrt (1 - ν / s))) * ‖I‖ ≤
          ((m : ℝ) * r * (Real.sqrt s * Real.sqrt (1 - ν / s))) *
            ((((m + 1 : ℕ) : ℝ)⁻¹) *
              (Real.exp (1 - r) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) *
              s ^ ((m : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hexp_split]
        exact he7
      have h2 : ((m : ℝ) * r * (Real.sqrt s * Real.sqrt (1 - ν / s))) *
            ((((m + 1 : ℕ) : ℝ)⁻¹) *
              (Real.exp (1 - r) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) *
              s ^ ((m : ℝ) / 2)) =
          ((m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) *
            (r * Real.exp (1 - r) * (Real.sqrt s * s ^ ((m : ℝ) / 2)) *
              Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) := by ring
      have h3 : r * Real.exp (1 - r) * (Real.sqrt s * s ^ ((m : ℝ) / 2)) *
            Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) ≤
          r * Real.exp (1 - r) * s ^ ((m + 1) / 2 : ℕ) *
            Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
          (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hs_pow (by positivity)
      have h4 : ((m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) *
            (r * Real.exp (1 - r) * s ^ ((m + 1) / 2 : ℕ) *
              Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) ≤
          1 * (r * Real.exp (1 - r) * s ^ ((m + 1) / 2 : ℕ) *
            Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) :=
        mul_le_mul_of_nonneg_right hm_ratio (by positivity)
      have h5 : ((m : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹)) *
            (r * Real.exp (1 - r) * (Real.sqrt s * s ^ ((m : ℝ) / 2)) *
              Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) ≤
          1 * (r * Real.exp (1 - r) * s ^ ((m + 1) / 2 : ℕ) *
            Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h4
      rw [h2] at h1
      rw [one_mul] at h5
      exact (h1.trans h5).trans hupper
    linarith

/-- Variance identity for a finite complex family:
    `∑ k : Fin m, ‖q k - μ‖ ^ 2 = m * (s - ‖μ‖ ^ 2)`. -/
private theorem fin_complex_variance_eq {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ) :
    ∑ k : Fin m, ‖q k - (∑ j : Fin m, q j) / (m : ℂ)‖ ^ 2 =
      (m : ℝ) * (((∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)) -
        ‖(∑ j : Fin m, q j) / (m : ℂ)‖ ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set μ : ℂ := (∑ j : Fin m, q j) / (m : ℂ)
  have hsum_q : ∑ k : Fin m, q k = (m : ℂ) * μ := by
    dsimp [μ]
    rw [mul_comm (m : ℂ), div_mul_cancel₀ _ hm_ne_c]
  have hsum_re : ∑ k : Fin m, (q k).re = (m : ℝ) * μ.re := by
    have h := congrArg Complex.re hsum_q
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hsum_im : ∑ k : Fin m, (q k).im = (m : ℝ) * μ.im := by
    have h := congrArg Complex.im hsum_q
    simpa [Complex.im_sum, Complex.mul_im] using h
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hexpand : ∑ k : Fin m, ‖q k - μ‖ ^ 2 =
      (∑ k : Fin m, ‖q k‖ ^ 2) -
        2 * μ.re * (∑ k : Fin m, (q k).re) -
        2 * μ.im * (∑ k : Fin m, (q k).im) +
        (m : ℝ) * ‖μ‖ ^ 2 := by
    have hterm : ∀ k : Fin m, ‖q k - μ‖ ^ 2 =
        ‖q k‖ ^ 2 - 2 * μ.re * (q k).re - 2 * μ.im * (q k).im + ‖μ‖ ^ 2 := fun k => by
      rw [hnorm_sq (q k - μ), hnorm_sq (q k), hnorm_sq μ, Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hexpand, hsum_re, hsum_im, hnorm_sq μ]
  field_simp [hm_pos.ne']
  ring

set_option maxHeartbeats 400000 in
/-- Section 4 (`lem:compact-local`, Step 1): Chebyshev + Cauchy–Schwarz + Malamud–Pereira
    majorization yields `‖1 - p‖ ≤ 52/100` in the local box. -/
private theorem compact_local_p_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hs_lo : (9999 / 10000 : ℝ) ≤ (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ))
    (hν_hi : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2 ≤ (1 / 10000 : ℝ))
    (hρ_hi : ‖nc.b‖ ≤ (1 / 1000 : ℝ)) :
    ‖(1 : ℂ) - (nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))‖ ≤
      (52 / 100 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  set c : ℂ := nc.z 0 - nc.b
  set q : Fin m → ℂ := fun k => (nc.z 0 - nc.ζ k)⁻¹
  set w : Fin m → ℂ := fun k => nc.z 0 - nc.ζ k
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  have hs1 : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one hm_pos]
    calc ∑ k : Fin m, ‖q k‖ ^ 2
        ≤ ∑ _k : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [q]; rw [norm_inv, inv_pow]
          exact inv_le_one_of_one_le₀ (by nlinarith only [nc.hcrit k])
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hμ_sq_lo : (9998 / 10000 : ℝ) ≤ ‖μ‖ ^ 2 := by
    have : ‖μ‖ ^ 2 = s - ν := by dsimp [ν]; ring
    linarith only [this, hs_lo, hν_hi]
  have hμ_lo : (99 / 100 : ℝ) ≤ ‖μ‖ := by
    nlinarith only [hμ_sq_lo, norm_nonneg μ]
  have hμ_le_one : ‖μ‖ ≤ 1 := by
    have hvar_nn : 0 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar := fin_complex_variance_eq nc.hm q
    have hν0 : 0 ≤ ν := by nlinarith only [hvar_nn, hvar, hm_pos]
    have hμ_sq_le : ‖μ‖ ^ 2 ≤ 1 := by
      have : ‖μ‖ ^ 2 = s - ν := by dsimp [ν]; ring
      linarith only [this, hs1, hν0]
    nlinarith only [hμ_sq_le, norm_nonneg μ]
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (by linarith only [hμ_lo])
  have hvar : ∑ k : Fin m, ‖q k - μ‖ ^ 2 = (m : ℝ) * ν := fin_complex_variance_eq nc.hm q
  have hvar_le : ∑ k : Fin m, ‖q k - μ‖ ^ 2 ≤ (m : ℝ) / 10000 := by
    rw [hvar]
    nlinarith only [hm_pos, hν_hi]
  -- Good/bad split at radius 1/10
  let G : Finset (Fin m) := Finset.univ.filter (fun k => ‖q k - μ‖ ≤ (1 / 10 : ℝ))
  let Bset : Finset (Fin m) := Finset.univ.filter (fun k => ¬ (‖q k - μ‖ ≤ (1 / 10 : ℝ)))
  have hcard_sum : (G.card : ℝ) + (Bset.card : ℝ) = (m : ℝ) := by
    have hnat : G.card + Bset.card = m := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun k => ‖q k - μ‖ ≤ (1 / 10 : ℝ)) (fun _ => (1 : ℕ))
      simpa [G, Bset] using h
    exact_mod_cast hnat
  have hB_card : (Bset.card : ℝ) ≤ (m : ℝ) / 100 := by
    have h1 : (Bset.card : ℝ) * (1 / 100 : ℝ) ≤ ∑ k ∈ Bset, ‖q k - μ‖ ^ 2 := by
      calc (Bset.card : ℝ) * (1 / 100 : ℝ)
          = ∑ _k ∈ Bset, (1 / 100 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Bset, ‖q k - μ‖ ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hgt : (1 / 10 : ℝ) < ‖q k - μ‖ := not_le.mp (Finset.mem_filter.mp hk).2
            nlinarith only [hgt]
    have h2 : ∑ k ∈ Bset, ‖q k - μ‖ ^ 2 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    linarith only [h1, h2, hvar_le]
  have hG_card : (99 / 100 : ℝ) * (m : ℝ) ≤ (G.card : ℝ) := by
    linarith only [hcard_sum, hB_card]
  -- Pointwise Lipschitz bound on `w k - μ⁻¹` for `k ∈ G`
  set w0 : ℂ := μ⁻¹
  have hw_diff : ∀ k ∈ G, ‖w k - w0‖ ≤ (114 / 100 : ℝ) * ‖q k - μ‖ := by
    intro k hk
    have hqk_near : ‖q k - μ‖ ≤ (1 / 10 : ℝ) := (Finset.mem_filter.mp hk).2
    have hqk_lo : (89 / 100 : ℝ) ≤ ‖q k‖ := by
      have htri : ‖μ‖ ≤ ‖q k - μ‖ + ‖q k‖ := by
        have h := norm_le_norm_sub_add μ (q k)
        rwa [norm_sub_rev] at h
      linarith only [htri, hμ_lo, hqk_near]
    have hqk_ne : q k ≠ 0 := norm_pos_iff.mp (by linarith only [hqk_lo])
    have hw_eq : w k = (q k)⁻¹ := by dsimp [w, q]; rw [inv_inv]
    have hsub : w k - w0 = (μ - q k) / (q k * μ) := by
      rw [hw_eq]
      dsimp [w0]
      field_simp [hqk_ne, hμ_ne]
    rw [hsub, norm_div, norm_mul, norm_sub_rev]
    have hprod_lo : (8811 / 10000 : ℝ) ≤ ‖q k‖ * ‖μ‖ := by
      nlinarith only [hqk_lo, hμ_lo]
    rw [div_le_iff₀ (by linarith only [hprod_lo])]
    nlinarith only [hprod_lo, norm_nonneg (q k - μ)]
  -- Cauchy–Schwarz on `G`
  have hsum_q_G : ∑ k ∈ G, ‖q k - μ‖ ≤ (m : ℝ) / 100 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq G (fun k => ‖q k - μ‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    have hG_le_m : (G.card : ℝ) ≤ (m : ℝ) := by
      have hnat : G.card ≤ m := by
        simpa using (Finset.card_le_univ G)
      exact_mod_cast hnat
    have hsum_sq_G : ∑ k ∈ G, ‖q k - μ‖ ^ 2 ≤ (m : ℝ) / 10000 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hvar_le
    have hsq : (∑ k ∈ G, ‖q k - μ‖) ^ 2 ≤ ((m : ℝ) / 100) ^ 2 := by
      calc (∑ k ∈ G, ‖q k - μ‖) ^ 2
          ≤ (∑ k ∈ G, ‖q k - μ‖ ^ 2) * (G.card : ℝ) := hcs
        _ ≤ ((m : ℝ) / 10000) * (m : ℝ) := by
            refine mul_le_mul hsum_sq_G hG_le_m (Nat.cast_nonneg _) (by positivity)
        _ = ((m : ℝ) / 100) ^ 2 := by ring
    have hnn : 0 ≤ ∑ k ∈ G, ‖q k - μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith only [hsq, hnn, hm_pos]
  have hsum_w_G : ∑ k ∈ G, ‖w k - w0‖ ≤ (114 / 10000 : ℝ) * (m : ℝ) := by
    calc ∑ k ∈ G, ‖w k - w0‖
        ≤ ∑ k ∈ G, (114 / 100 : ℝ) * ‖q k - μ‖ := Finset.sum_le_sum hw_diff
      _ = (114 / 100 : ℝ) * ∑ k ∈ G, ‖q k - μ‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (114 / 100 : ℝ) * ((m : ℝ) / 100) := by nlinarith only [hsum_q_G]
      _ = (114 / 10000 : ℝ) * (m : ℝ) := by ring
  -- Combine with `∑ ‖w k - c‖ ≤ m` and `∑ (w k - c) = m * b`
  set u : ℂ := w0 - c
  have hwc_eq : ∀ k : Fin m, w k - c = nc.b - nc.ζ k := fun k => by dsimp [w, c]; ring
  have hwc_sum_norm : ∑ k : Fin m, ‖w k - c‖ ≤ (m : ℝ) := by
    calc ∑ k : Fin m, ‖w k - c‖
        = ∑ k : Fin m, ‖nc.ζ k - nc.b‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hwc_eq k, norm_sub_rev]
      _ ≤ (m : ℝ) := nc.majorization
  have hwc_sum_val : ∑ k : Fin m, (w k - c) = (m : ℂ) * nc.b := by
    calc ∑ k : Fin m, (w k - c)
        = ∑ k : Fin m, (nc.b - nc.ζ k) := Finset.sum_congr rfl fun k _ => hwc_eq k
      _ = (∑ _k : Fin m, nc.b) - ∑ k : Fin m, nc.ζ k := Finset.sum_sub_distrib _ _
      _ = (m : ℂ) * nc.b := by
          rw [nc.hζ_sum, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hineq1 : (G.card : ℝ) * ‖u‖ ≤ (∑ k ∈ G, ‖w k - c‖) + ∑ k ∈ G, ‖w k - w0‖ := by
    calc (G.card : ℝ) * ‖u‖
        = ∑ _k ∈ G, ‖u‖ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ G, (‖w k - c‖ + ‖w k - w0‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h : u = (w k - c) - (w k - w0) := by dsimp [u]; ring
          rw [h]
          exact norm_sub_le (w k - c) (w k - w0)
      _ = (∑ k ∈ G, ‖w k - c‖) + ∑ k ∈ G, ‖w k - w0‖ := Finset.sum_add_distrib
  have hineq2 : (G.card : ℝ) * ‖u‖ ≤
      (m : ℝ) * ‖nc.b‖ + (∑ k ∈ Bset, ‖w k - c‖) + ∑ k ∈ G, ‖w k - w0‖ := by
    have hsum_G_split : ∑ k ∈ G, (w k - c) = (m : ℂ) * nc.b - ∑ k ∈ Bset, (w k - c) := by
      have htot : (∑ k ∈ G, (w k - c)) + ∑ k ∈ Bset, (w k - c) = ∑ k : Fin m, (w k - c) :=
        Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k => ‖q k - μ‖ ≤ (1 / 10 : ℝ)) (fun k => w k - c)
      rw [hwc_sum_val] at htot
      exact eq_sub_of_add_eq htot
    have hGu : (G.card : ℝ) * ‖u‖ = ‖∑ _k ∈ G, u‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    have hGu_eq : ∑ _k ∈ G, u = (∑ k ∈ G, (w k - c)) - ∑ k ∈ G, (w k - w0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [u]; ring
    calc (G.card : ℝ) * ‖u‖
        = ‖(∑ k ∈ G, (w k - c)) - ∑ k ∈ G, (w k - w0)‖ := by rw [hGu, hGu_eq]
      _ ≤ ‖∑ k ∈ G, (w k - c)‖ + ‖∑ k ∈ G, (w k - w0)‖ := norm_sub_le _ _
      _ ≤ (‖(m : ℂ) * nc.b‖ + ‖∑ k ∈ Bset, (w k - c)‖) + ∑ k ∈ G, ‖w k - w0‖ := by
          refine add_le_add ?_ (norm_sum_le _ _)
          rw [hsum_G_split]
          exact norm_sub_le _ _
      _ ≤ (m : ℝ) * ‖nc.b‖ + (∑ k ∈ Bset, ‖w k - c‖) + ∑ k ∈ G, ‖w k - w0‖ := by
          rw [norm_mul, Complex.norm_natCast]
          linarith only [norm_sum_le Bset (fun k => w k - c)]
  have hsum_wc_split : (∑ k ∈ G, ‖w k - c‖) + ∑ k ∈ Bset, ‖w k - c‖ = ∑ k : Fin m, ‖w k - c‖ :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k => ‖q k - μ‖ ≤ (1 / 10 : ℝ)) (fun k => ‖w k - c‖)
  have hu_le : ‖u‖ ≤ (52 / 100 : ℝ) := by
    have h2Gu : 2 * (G.card : ℝ) * ‖u‖ ≤ (10238 / 10000 : ℝ) * (m : ℝ) := by
      have hmb : (m : ℝ) * ‖nc.b‖ ≤ (1 / 1000 : ℝ) * (m : ℝ) := by
        nlinarith only [hm_pos, hρ_hi]
      linarith only [hineq1, hineq2, hsum_wc_split, hwc_sum_norm, hsum_w_G, hmb]
    have hlo : 2 * ((99 / 100 : ℝ) * (m : ℝ)) * ‖u‖ ≤ 2 * (G.card : ℝ) * ‖u‖ := by
      nlinarith only [hG_card, norm_nonneg u]
    nlinarith only [h2Gu, hlo, hm_pos]
  have h1p : (1 : ℂ) - c * μ = μ * u := by
    dsimp [u, w0]
    rw [mul_sub, mul_inv_cancel₀ hμ_ne]
    ring
  rw [h1p, norm_mul]
  nlinarith only [hμ_le_one, hu_le, norm_nonneg μ, norm_nonneg u]

set_option maxHeartbeats 600000 in
/-- Section 4 (`lem:compact-local`, Step 2): Finite centered integral approximation
    `‖(m+1) * p * I - (1 - (1 - p)^(m+1))‖ ≤ 1000 * ν / m`. -/
private theorem compact_local_centered_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ))
    (hν_hi : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2 ≤ (1 / 10000 : ℝ))
    (hp : ‖(1 : ℂ) - (nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))‖ ≤
      (52 / 100 : ℝ)) :
    ‖((m + 1 : ℕ) : ℂ) *
        ((nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))) *
        (∫ t : ℝ in (0 : ℝ)..1,
          ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))) -
        (1 - (1 - (nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))) ^ (m + 1))‖ ≤
      1000 * (((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2) / (m : ℝ) := by
  have hm18 : (10 : ℝ) ^ 18 ≤ (m : ℝ) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm_ge
  clear hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  have hm_ge3 : 3 ≤ m := by
    have h3 : (3 : ℝ) ≤ (m : ℝ) := by linarith only [hm18]
    exact_mod_cast h3
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set q : Fin m → ℂ := fun k => (nc.z 0 - nc.ζ k)⁻¹
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set p : ℂ := c * μ
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  set δ : Fin m → ℂ := fun k => v k - p
  have hv_eq : ∀ k : Fin m, v k = c * q k := fun k => by
    dsimp [v, c, q]; exact div_eq_mul_inv _ _
  have hcenter : ∑ k : Fin m, δ k = 0 := by
    dsimp [δ, p, μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hsum_v : ∑ k : Fin m, v k = c * ∑ k : Fin m, q k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hv_eq k
    rw [hsum_v]
    field_simp [hm_ne_c]
    ring
  have hvar_q : ∑ k : Fin m, ‖q k - μ‖ ^ 2 = (m : ℝ) * ν := fin_complex_variance_eq nc.hm q
  have hν0 : 0 ≤ ν := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [hnn, hvar_q, hm_pos]
  have hvar_v : ∑ k : Fin m, ‖δ k‖ ^ 2 = r ^ 2 * ((m : ℝ) * ν) := by
    calc ∑ k : Fin m, ‖δ k‖ ^ 2
        = ∑ k : Fin m, r ^ 2 * ‖q k - μ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [δ, p, r]
          rw [hv_eq k, ← mul_sub, norm_mul, mul_pow]
      _ = r ^ 2 * ∑ k : Fin m, ‖q k - μ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = r ^ 2 * ((m : ℝ) * ν) := by rw [hvar_q]
  have hvar_v_le : ∑ k : Fin m, ‖δ k‖ ^ 2 ≤ (103 / 100 : ℝ) * (m : ℝ) * ν := by
    rw [hvar_v]
    have hr2 : r ^ 2 ≤ (103 / 100 : ℝ) := by nlinarith only [hr_hi, norm_nonneg c]
    have hmnv : 0 ≤ (m : ℝ) * ν := mul_nonneg hm_pos.le hν0
    nlinarith only [hr2, hmnv]
  have hq_le1 : ∀ k : Fin m, ‖q k‖ ≤ 1 := fun k => by
    dsimp [q]; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (nc.hcrit k).le
  have hμ_le1 : ‖μ‖ ≤ 1 := by
    dsimp [μ]
    rw [norm_div, Complex.norm_natCast, div_le_one hm_pos]
    calc ‖∑ k : Fin m, q k‖
        ≤ ∑ k : Fin m, ‖q k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ => hq_le1 k
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hp_norm_le : ‖p‖ ≤ (101 / 100 : ℝ) := by
    dsimp [p]; rw [norm_mul]
    nlinarith only [hr_hi, hμ_le1, norm_nonneg c, norm_nonneg μ]
  -- Exact FTC integral of `(1 - t * p)^m`
  have hexact : ((m + 1 : ℕ) : ℂ) * p *
      (∫ t : ℝ in (0 : ℝ)..1, ((1 : ℂ) - (t : ℂ) * p) ^ m) =
      1 - (1 - p) ^ (m + 1) := by
    let g : ℝ → ℂ := fun t => -(((1 : ℂ) - (t : ℂ) * p) ^ (m + 1))
    let g' : ℝ → ℂ := fun t => ((m + 1 : ℕ) : ℂ) * p * ((1 : ℂ) - (t : ℂ) * p) ^ m
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℂ => (1 : ℂ) - u * p) (-p) (t : ℂ) := by
        have h := ((hasDerivAt_id' (t : ℂ)).mul_const p).const_sub (1 : ℂ)
        exact h.congr_deriv (by ring)
      have h2 : HasDerivAt (fun u : ℂ => ((1 : ℂ) - u * p) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * ((1 : ℂ) - (t : ℂ) * p) ^ m * (-p)) (t : ℂ) := by
        have hpow := hasDerivAt_pow (m + 1) ((1 : ℂ) - (t : ℂ) * p)
        simpa [Function.comp_def, Nat.add_sub_cancel] using hpow.comp (t : ℂ) h1
      have h3 := h2.neg.comp_ofReal
      exact h3.congr_deriv (by dsimp [g']; ring)
    have hcont : Continuous g' := by
      dsimp [g']
      exact continuous_const.mul
        ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow m)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    have hg0 : g 0 = -1 := by dsimp [g]; simp
    have hg1 : g 1 = -((1 - p) ^ (m + 1)) := by dsimp [g]; simp
    rw [hg0, hg1] at hftc
    have hpull : (∫ t : ℝ in (0 : ℝ)..1, g' t) =
        ((m + 1 : ℕ) : ℂ) * p * ∫ t : ℝ in (0 : ℝ)..1, ((1 : ℂ) - (t : ℂ) * p) ^ m := by
      dsimp [g']
      exact intervalIntegral.integral_const_mul _ _
    rw [hpull] at hftc
    rw [hftc]
    ring
  -- Express difference as `(m+1) * p * ∫₀¹ diff(t) dt` and split at `1/20`
  let diff : ℝ → ℂ := fun t =>
    (∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)) - ((1 : ℂ) - (t : ℂ) * p) ^ m
  have hcont_prod : Continuous (fun t : ℝ => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)) := by
    have hcont : ∀ T : Finset (Fin m),
        Continuous (fun t : ℝ => ∏ k ∈ T, ((1 : ℂ) - (t : ℂ) * v k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hfun : (fun t : ℝ => ∏ k ∈ insert a s, ((1 : ℂ) - (t : ℂ) * v k)) =
            fun t : ℝ => ((1 : ℂ) - (t : ℂ) * v a) *
              ∏ k ∈ s, ((1 : ℂ) - (t : ℂ) * v k) := by
          ext t; exact Finset.prod_insert ha
        rw [hfun]
        exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).mul ih
    exact hcont Finset.univ
  have hcont_pow : Continuous (fun t : ℝ => ((1 : ℂ) - (t : ℂ) * p) ^ m) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow m
  have hcont_diff : Continuous diff := hcont_prod.sub hcont_pow
  have hrew : ((m + 1 : ℕ) : ℂ) * p *
        (∫ t : ℝ in (0 : ℝ)..1, ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)) -
      (1 - (1 - p) ^ (m + 1)) =
      ((m + 1 : ℕ) : ℂ) * p * (∫ t : ℝ in (0 : ℝ)..1, diff t) := by
    rw [← hexact, ← mul_sub, ← intervalIntegral.integral_sub
      (hcont_prod.intervalIntegrable 0 1) (hcont_pow.intervalIntegrable 0 1)]
  rw [hrew, norm_mul, norm_mul, Complex.norm_natCast]
  have hsplit_int : (∫ t : ℝ in (0 : ℝ)..1, diff t) =
      (∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), diff t) +
        (∫ t : ℝ in (1 / 20 : ℝ)..1, diff t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_diff.intervalIntegrable 0 (1 / 20))
      (hcont_diff.intervalIntegrable (1 / 20) 1)).symm
  -- Helper: `‖1 - t * p‖ ≤ 1 - (48/100) * t` for `t ∈ [0, 1]`
  have h1tp_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖(1 : ℂ) - (t : ℂ) * p‖ ≤ 1 - (48 / 100 : ℝ) * t := fun t ht0 ht1 => by
    have hdecomp : (1 : ℂ) - (t : ℂ) * p = (((1 - t : ℝ) : ℂ)) + (t : ℂ) * (1 - p) := by
      push_cast; ring
    rw [hdecomp]
    calc ‖(((1 - t : ℝ) : ℂ)) + (t : ℂ) * (1 - p)‖
        ≤ ‖(((1 - t : ℝ) : ℂ))‖ + ‖(t : ℂ) * (1 - p)‖ := norm_add_le _ _
      _ = (1 - t) + t * ‖1 - p‖ := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg ht0]
      _ ≤ (1 - t) + t * (52 / 100 : ℝ) := by nlinarith only [ht0, hp]
      _ = 1 - (48 / 100 : ℝ) * t := by ring
  -- Sub-integral A: `t ∈ [0, 1/20]`
  set α : ℝ := (2 / 5 : ℝ) * (m : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hbound_A : ‖∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), diff t‖ ≤
      (125 / 4 : ℝ) * ν / (m : ℝ) ^ 2 := by
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 20 : ℝ),
        ‖diff t‖ ≤ (m : ℝ) * ν * (t ^ 2 * Real.exp (-α * t)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht20 : t ≤ 1 / 20 := ht.2
      have h1tp_lo : (94 / 100 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * p‖ := by
        have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * p‖ + ‖(t : ℂ) * p‖ := by
          have h := norm_le_norm_sub_add (1 : ℂ) ((t : ℂ) * p)
          rwa [norm_one] at h
        have htp : ‖(t : ℂ) * p‖ ≤ (101 / 2000 : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
          nlinarith only [ht0, ht20, hp_norm_le, norm_nonneg p]
        linarith only [htri, htp]
      have h1tp_ne : (1 : ℂ) - (t : ℂ) * p ≠ 0 := norm_pos_iff.mp (by linarith only [h1tp_lo])
      have hw_le : ∀ k ∈ (Finset.univ : Finset (Fin m)),
          ‖(t : ℂ) * (v k - p) / ((1 : ℂ) - (t : ℂ) * p)‖ ≤ (11 / 100 : ℝ) := by
        intro k _
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
        have hvk : ‖v k‖ ≤ (101 / 100 : ℝ) := by
          rw [hv_eq k, norm_mul]
          nlinarith only [hr_hi, hq_le1 k, norm_nonneg c, norm_nonneg (q k)]
        have hvkp : ‖v k - p‖ ≤ (202 / 100 : ℝ) :=
          (norm_sub_le (v k) p).trans (by linarith only [hvk, hp_norm_le])
        rw [div_le_iff₀ (by linarith only [h1tp_lo])]
        nlinarith only [ht0, ht20, hvkp, h1tp_lo]
      obtain ⟨E, hprod_E, hE_le⟩ := centered_product_small_t_bound Finset.univ v p t (11 / 100)
        ht0 (by norm_num) h1tp_ne hcenter hw_le
      simp only [Finset.card_univ, Fintype.card_fin] at hprod_E
      have hE_bound : ‖E‖ ≤ (m : ℝ) * ν * t ^ 2 := by
        have hden : (3 / 2 : ℝ) ≤ 2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - 11 / 100) := by
          nlinarith only [h1tp_lo]
        have hnum : t ^ 2 * (∑ k : Fin m, ‖δ k‖ ^ 2) ≤ t ^ 2 * ((103 / 100 : ℝ) * (m : ℝ) * ν) :=
          mul_le_mul_of_nonneg_left hvar_v_le (sq_nonneg t)
        have hdiv : t ^ 2 * (∑ k : Fin m, ‖δ k‖ ^ 2) /
            (2 * ‖(1 : ℂ) - (t : ℂ) * p‖ ^ 2 * (1 - 11 / 100)) ≤
            (m : ℝ) * ν * t ^ 2 := by
          rw [div_le_iff₀ (by linarith only [hden])]
          have hmnvt2 : 0 ≤ (m : ℝ) * ν * t ^ 2 := by positivity
          nlinarith only [hden, hnum, hmnvt2]
        exact hE_le.trans hdiv
      have hE_lin : ‖E‖ ≤ (8 / 100 : ℝ) * (m : ℝ) * t := by
        have h1 : ν * t ≤ (8 / 100 : ℝ) := by nlinarith only [hν0, hν_hi, ht0, ht20]
        calc ‖E‖ ≤ (m : ℝ) * ν * t ^ 2 := hE_bound
          _ = ((m : ℝ) * t) * (ν * t) := by ring
          _ ≤ ((m : ℝ) * t) * (8 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hm_pos.le ht0)
          _ = (8 / 100 : ℝ) * (m : ℝ) * t := by ring
      have hpow_le : ‖((1 : ℂ) - (t : ℂ) * p) ^ m‖ ≤ Real.exp (-(48 / 100 : ℝ) * (m : ℝ) * t) := by
        rw [norm_pow]
        have h1 : ‖(1 : ℂ) - (t : ℂ) * p‖ ≤ Real.exp (-(48 / 100 : ℝ) * t) := by
          calc ‖(1 : ℂ) - (t : ℂ) * p‖
              ≤ 1 - (48 / 100 : ℝ) * t := h1tp_le t ht0 (by linarith only [ht20])
            _ ≤ Real.exp (-(48 / 100 : ℝ) * t) := by
                have h := Real.add_one_le_exp (-(48 / 100 : ℝ) * t)
                linarith only [h]
        calc ‖(1 : ℂ) - (t : ℂ) * p‖ ^ m
            ≤ (Real.exp (-(48 / 100 : ℝ) * t)) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
          _ = Real.exp (-(48 / 100 : ℝ) * (m : ℝ) * t) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have hdiff_eq : diff t = ((1 : ℂ) - (t : ℂ) * p) ^ m * (Complex.exp E - 1) := by
        dsimp [diff]; rw [hprod_E]; ring
      rw [hdiff_eq, norm_mul]
      have hexp_lip := complex_norm_exp_sub_one_le E
      have hexpE_le : Real.exp ‖E‖ ≤ Real.exp ((8 / 100 : ℝ) * (m : ℝ) * t) :=
        Real.exp_le_exp.mpr hE_lin
      calc ‖((1 : ℂ) - (t : ℂ) * p) ^ m‖ * ‖Complex.exp E - 1‖
          ≤ Real.exp (-(48 / 100 : ℝ) * (m : ℝ) * t) *
              (((m : ℝ) * ν * t ^ 2) * Real.exp ((8 / 100 : ℝ) * (m : ℝ) * t)) := by
            refine mul_le_mul hpow_le ?_ (norm_nonneg _) (Real.exp_pos _).le
            exact hexp_lip.trans (mul_le_mul hE_bound hexpE_le (Real.exp_pos _).le (by positivity))
        _ = (m : ℝ) * ν * (t ^ 2 *
              (Real.exp (-(48 / 100 : ℝ) * (m : ℝ) * t) *
                Real.exp ((8 / 100 : ℝ) * (m : ℝ) * t))) := by ring
        _ = (m : ℝ) * ν * (t ^ 2 * Real.exp (-α * t)) := by
            rw [← Real.exp_add]
            congr 2; congr 1; dsimp [α]; ring
    have hcont_g : Continuous (fun t : ℝ => (m : ℝ) * ν * (t ^ 2 * Real.exp (-α * t))) :=
      continuous_const.mul ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hint_le : ‖∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), diff t‖ ≤
        (m : ℝ) * ν * ∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), t ^ 2 * Real.exp (-α * t) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1 / 20)
        (Filter.Eventually.of_forall hpt)
        (hcont_g.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 20))
      rwa [intervalIntegral.integral_const_mul] at h
    -- Evaluate `∫₀^(1/20) t² exp(-αt) dt ≤ 2 / α³` via FTC
    have hint_exp : (∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), t ^ 2 * Real.exp (-α * t)) ≤ 2 / α ^ 3 := by
      let F : ℝ → ℝ := fun t => -(t ^ 2 / α + 2 * t / α ^ 2 + 2 / α ^ 3) * Real.exp (-α * t)
      have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 20 : ℝ),
          HasDerivAt F (t ^ 2 * Real.exp (-α * t)) t := by
        intro t _
        have ha := (hasDerivAt_pow 2 t).div_const α
        have hb := ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const (α ^ 2)
        have h1 := ((ha.add hb).add_const (2 / α ^ 3)).neg
        have h2 := ((hasDerivAt_id t).const_mul (-α)).exp
        exact (h1.mul h2).congr_deriv
          (by simp only [Pi.neg_apply, Pi.add_apply, id_eq]; field_simp [hα_pos.ne']; ring)
      have hcont_t2 : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-α * t)) :=
        (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hcont_t2.intervalIntegrable 0 (1 / 20))
      rw [hftc]
      have hF0 : F 0 = -(2 / α ^ 3) := by dsimp [F]; simp
      have hF20 : F (1 / 20) ≤ 0 := by
        dsimp [F]
        have hpos1 : 0 ≤ (1 / 20 : ℝ) ^ 2 / α + 2 * (1 / 20) / α ^ 2 + 2 / α ^ 3 := by positivity
        have hpos2 : 0 ≤ Real.exp (-α * (1 / 20)) := (Real.exp_pos _).le
        nlinarith only [hpos1, hpos2]
      linarith only [hF0, hF20]
    calc ‖∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), diff t‖
        ≤ (m : ℝ) * ν * (2 / α ^ 3) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hint_exp (mul_nonneg hm_pos.le hν0))
      _ = (125 / 4 : ℝ) * ν / (m : ℝ) ^ 2 := by
          dsimp [α]
          field_simp [hm_pos.ne']
          ring
  -- Sub-integral B: `t ∈ [1/20, 1]`
  have hbound_B : ‖∫ t : ℝ in (1 / 20 : ℝ)..1, diff t‖ ≤ 450 * ν / (m : ℝ) ^ 2 := by
    have hsum_δ_le : ∑ k : Fin m, ‖δ k‖ ≤ (2 / 100 : ℝ) * (m : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun k => ‖δ k‖) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hcs
      have hsq : (∑ k : Fin m, ‖δ k‖) ^ 2 ≤ ((2 / 100 : ℝ) * (m : ℝ)) ^ 2 := by
        have h1 : ∑ k : Fin m, ‖δ k‖ ^ 2 ≤ (103 / 1000000 : ℝ) * (m : ℝ) := by
          nlinarith only [hvar_v_le, hν_hi, hm_pos]
        nlinarith only [hcs, h1, hm_pos]
      have hnn : 0 ≤ ∑ k : Fin m, ‖δ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith only [hsq, hnn, hm_pos]
    set C : ℝ := (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * ((103 / 100 : ℝ) * (m : ℝ) * ν) *
      (49 / 50 : ℝ) ^ (m - 2)
    have hpt_B : ∀ t ∈ Set.uIoc (1 / 20 : ℝ) 1, ‖diff t‖ ≤ C := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 20 : ℝ) ≤ 1)] at ht
      have ht20 : (1 / 20 : ℝ) ≤ t := ht.1.le
      have ht0 : 0 ≤ t := by linarith only [ht20]
      have ht1 : t ≤ 1 := ht.2
      set M : ℝ := 1 - (4 / 10 : ℝ) * t
      have hM0 : 0 ≤ M := by dsimp [M]; linarith only [ht1]
      have hM_le : M ≤ (49 / 50 : ℝ) := by dsimp [M]; linarith only [ht20]
      have havg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (∑ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * p - (θ : ℂ) * ((t : ℂ) * δ k)‖) ≤
            ((Finset.univ : Finset (Fin m)).card : ℝ) * M := by
        intro θ hθ
        simp only [Finset.card_univ, Fintype.card_fin]
        calc ∑ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * p - (θ : ℂ) * ((t : ℂ) * δ k)‖
            ≤ ∑ k : Fin m, ((1 - (48 / 100 : ℝ) * t) + t * ‖δ k‖) := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc ‖(1 : ℂ) - (t : ℂ) * p - (θ : ℂ) * ((t : ℂ) * δ k)‖
                  ≤ ‖(1 : ℂ) - (t : ℂ) * p‖ + ‖(θ : ℂ) * ((t : ℂ) * δ k)‖ := norm_sub_le _ _
                _ ≤ (1 - (48 / 100 : ℝ) * t) + t * ‖δ k‖ := by
                    have hθt : ‖(θ : ℂ) * ((t : ℂ) * δ k)‖ ≤ t * ‖δ k‖ := by
                      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_eq_abs, Real.norm_eq_abs,
                        abs_of_nonneg hθ.1, abs_of_nonneg ht0]
                      exact mul_le_of_le_one_left (mul_nonneg ht0 (norm_nonneg (δ k))) hθ.2
                    linarith only [h1tp_le t ht0 ht1, hθt]
          _ = (m : ℝ) * (1 - (48 / 100 : ℝ) * t) + t * ∑ k : Fin m, ‖δ k‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ (m : ℝ) * M := by
              dsimp [M]; nlinarith only [hsum_δ_le, ht0]
      have hinterp := centered_product_interpolation_bound (Finset.univ : Finset (Fin m))
        p δ t M (by simpa using hm_ge3) hM0 hcenter havg
      simp only [Finset.card_univ, Fintype.card_fin] at hinterp
      have hdiff_eq : diff t =
          (∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * p - (t : ℂ) * δ k)) -
            ((1 : ℂ) - (t : ℂ) * p) ^ m := by
        dsimp [diff, δ]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        ring
      rw [hdiff_eq]
      have ht2_le : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      have hMpow : M ^ (m - 2) ≤ (49 / 50 : ℝ) ^ (m - 2) :=
        pow_le_pow_left₀ hM0 hM_le (m - 2)
      have hfac1 : (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * (∑ k : Fin m, ‖δ k‖ ^ 2) ≤
          (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * ((103 / 100 : ℝ) * (m : ℝ) * ν) :=
        mul_le_mul_of_nonneg_left hvar_v_le (by positivity)
      have hfac2 : (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * (∑ k : Fin m, ‖δ k‖ ^ 2) * t ^ 2 ≤
          (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * ((103 / 100 : ℝ) * (m : ℝ) * ν) := by
        have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp 2 * (m : ℝ) * (∑ k : Fin m, ‖δ k‖ ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        nlinarith only [hfac1, ht2_le, hnn]
      exact hinterp.trans (mul_le_mul hfac2 hMpow (pow_nonneg hM0 _) (by positivity))
    have hint_B := intervalIntegral.norm_integral_le_of_norm_le_const hpt_B
    have hlen : |1 - (1 / 20 : ℝ)| ≤ 1 := by norm_num
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hC_le : C ≤ 450 * ν / (m : ℝ) ^ 2 := by
      -- Bound `(49/50)^(m-2) ≤ 3125 / ((m-2)/50)^5` via `exp(y/5) ≥ y/5`
      set k : ℕ := m - 2
      set y : ℝ := (k : ℝ) / 50
      have hk_eq : (k : ℝ) = (m : ℝ) - 2 := by
        dsimp [k]; exact Nat.cast_sub (by omega)
      have hy_lo : (m : ℝ) / 100 ≤ y := by
        dsimp [y]; linarith only [hk_eq, hm18]
      have hy_pos : 0 < y := by linarith only [hy_lo, hm18]
      have hpow49 : (49 / 50 : ℝ) ^ k ≤ 3125 / y ^ 5 := by
        have hbase : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
          have h := Real.add_one_le_exp (-(1 / 50 : ℝ))
          linarith only [h]
        have h1 : (49 / 50 : ℝ) ^ k ≤ Real.exp (-y) := by
          calc (49 / 50 : ℝ) ^ k
              ≤ (Real.exp (-(1 / 50 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) hbase k
            _ = Real.exp (-y) := by
                rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; ring
        have h2 : y ^ 5 / 3125 ≤ Real.exp y := by
          have hlin : y / 5 ≤ Real.exp (y / 5) := by
            have h := Real.add_one_le_exp (y / 5)
            linarith only [h]
          calc y ^ 5 / 3125
              = (y / 5) ^ 5 := by ring
            _ ≤ (Real.exp (y / 5)) ^ 5 := pow_le_pow_left₀ (by positivity) hlin 5
            _ = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (-y) ≤ 3125 / y ^ 5 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos 5),
            inv_mul_le_iff₀ (Real.exp_pos y)]
          linarith only [h2]
        exact h1.trans h3
      have hm4_pow : (m : ℝ) ^ 4 * (49 / 50 : ℝ) ^ k ≤ 1 := by
        have hy5 : ((m : ℝ) / 100) ^ 5 ≤ y ^ 5 := pow_le_pow_left₀ (by positivity) hy_lo 5
        have hfrac : 3125 / y ^ 5 ≤ 3125 * (10 : ℝ) ^ 10 / (m : ℝ) ^ 5 := by
          rw [div_le_div_iff₀ (pow_pos hy_pos 5) (pow_pos hm_pos 5)]
          have hpow100 : ((m : ℝ) / 100) ^ 5 = (m : ℝ) ^ 5 / (10 : ℝ) ^ 10 := by ring
          rw [hpow100] at hy5
          have h10 : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
          have hy5' : (m : ℝ) ^ 5 ≤ y ^ 5 * (10 : ℝ) ^ 10 := (div_le_iff₀ h10).mp hy5
          nlinarith only [hy5']
        calc (m : ℝ) ^ 4 * (49 / 50 : ℝ) ^ k
            ≤ (m : ℝ) ^ 4 * (3125 * (10 : ℝ) ^ 10 / (m : ℝ) ^ 5) :=
              mul_le_mul_of_nonneg_left (hpow49.trans hfrac) (pow_nonneg hm_pos.le 4)
          _ = 3125 * (10 : ℝ) ^ 10 / (m : ℝ) := by field_simp [hm_pos.ne']
          _ ≤ 1 := by
              rw [div_le_one hm_pos]
              linarith only [hm18]
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [Real.exp_pos 1, Real.exp_one_lt_d9]
      rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
      calc C * (m : ℝ) ^ 2
          = ((1 / 2 : ℝ) * (103 / 100 : ℝ)) * Real.exp 2 * ν *
              ((m : ℝ) ^ 4 * (49 / 50 : ℝ) ^ k) := by dsimp [C, k]; ring
        _ ≤ ((1 / 2 : ℝ) * (103 / 100 : ℝ)) * 9 * ν * 1 := by
            have h1 : ((1 / 2 : ℝ) * (103 / 100 : ℝ)) * Real.exp 2 * ν ≤
                ((1 / 2 : ℝ) * (103 / 100 : ℝ)) * 9 * ν := by
              nlinarith only [hexp2, hν0]
            exact mul_le_mul h1 hm4_pow (by positivity) (by positivity)
        _ ≤ 450 * ν := by nlinarith only [hν0]
    exact hint_B.trans ((mul_le_of_le_one_right hC_nn hlen).trans hC_le)
  -- Combine Sub-integrals A and B
  have hint_total : ‖∫ t : ℝ in (0 : ℝ)..1, diff t‖ ≤ (500 : ℝ) * ν / (m : ℝ) ^ 2 := by
    rw [hsplit_int]
    have htri := norm_add_le (∫ t : ℝ in (0 : ℝ)..(1 / 20 : ℝ), diff t)
      (∫ t : ℝ in (1 / 20 : ℝ)..1, diff t)
    have hsum : (125 / 4 : ℝ) * ν / (m : ℝ) ^ 2 + 450 * ν / (m : ℝ) ^ 2 ≤
        500 * ν / (m : ℝ) ^ 2 := by
      rw [← add_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hm_pos)]
      nlinarith only [hν0]
    exact htri.trans ((add_le_add hbound_A hbound_B).trans hsum)
  have hmp_le : ((m + 1 : ℕ) : ℝ) * ‖p‖ ≤ (2 : ℝ) * (m : ℝ) := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hm1]
    nlinarith only [hp_norm_le, hm18, norm_nonneg p]
  calc ((m + 1 : ℕ) : ℝ) * ‖p‖ * ‖∫ t : ℝ in (0 : ℝ)..1, diff t‖
      ≤ ((2 : ℝ) * (m : ℝ)) * (500 * ν / (m : ℝ) ^ 2) :=
        mul_le_mul hmp_le hint_total (norm_nonneg _) (by positivity)
    _ = 1000 * ν / (m : ℝ) := by field_simp [hm_pos.ne']; ring

/-- Section 4 (`lem:compact-local`, Step 3): Upper bound `(m+1) * ‖p‖ * ‖I‖ ≤ exp(-B)`. -/
private theorem compact_local_upper_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_lo : (99 / 100 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ)) :
    ((m + 1 : ℕ) : ℝ) *
        ‖(nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))‖ *
        ‖∫ t : ℝ in (0 : ℝ)..1,
          ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖ ≤
      Real.exp (-((49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 +
        ((m + 1 : ℕ) : ℝ) * (1 - (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) / 2 +
        (((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
          ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2) / 2 +
        ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := by linarith only [hr_lo]
  set q : Fin m → ℂ := fun k => (nc.z 0 - nc.ζ k)⁻¹
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  set ρ : ℝ := ‖nc.b‖
  have hs0 : 0 < s := by
    dsimp [s]
    refine div_pos ?_ hm_pos
    let k0 : Fin m := ⟨0, nc.hm⟩
    have h0 : 0 < ‖q k0‖ ^ 2 := by
      dsimp [q]; rw [norm_inv]
      have hpos : 0 < ‖nc.z 0 - nc.ζ k0‖ := lt_trans zero_lt_one (nc.hcrit k0)
      positivity
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖q k‖) (Finset.mem_univ k0))
  have hs1 : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one hm_pos]
    calc ∑ k : Fin m, ‖q k‖ ^ 2
        ≤ ∑ _k : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [q]; rw [norm_inv, inv_pow]
          exact inv_le_one_of_one_le₀ (by nlinarith only [nc.hcrit k])
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hν0 : 0 ≤ ν := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar := fin_complex_variance_eq nc.hm q
    nlinarith only [hnn, hvar, hm_pos]
  have hμ_eq : ‖μ‖ = Real.sqrt s * Real.sqrt (1 - ν / s) := by
    have h1 : ‖μ‖ = Real.sqrt (s - ν) := by
      rw [show s - ν = ‖μ‖ ^ 2 from by dsimp [ν]; ring, Real.sqrt_sq (norm_nonneg μ)]
    have h2 : s - ν = s * (1 - ν / s) := by field_simp [hs0.ne']
    rw [h1, h2, Real.sqrt_mul hs0.le]
  have hp_norm : ‖(nc.z 0 - nc.b) * μ‖ = r * (Real.sqrt s * Real.sqrt (1 - ν / s)) := by
    rw [norm_mul, hμ_eq]
  -- Factor 1: `r * exp(1 - r) ≤ exp(-0.49 * (r - 1)^2)`
  have hfac_r : r * Real.exp (1 - r) ≤ Real.exp (-((49 / 100 : ℝ) * (r - 1) ^ 2)) := by
    have heq : r * Real.exp (1 - r) = Real.exp (-(r - 1 - Real.log r)) := by
      rw [show -(r - 1 - Real.log r) = Real.log r + (1 - r) by ring, Real.exp_add,
        Real.exp_log hr_pos]
    rw [heq]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rcases le_total 1 r with hge | hle
    · have h := entropy_above hge
      have h2 : (49 / 100 : ℝ) * (r - 1) ^ 2 ≤ (r - 1) ^ 2 / (2 * r) := by
        rw [le_div_iff₀ (by linarith only [hr_pos])]
        nlinarith only [hr_hi, sq_nonneg (r - 1)]
      exact h2.trans h
    · have h := entropy_below hr_pos hle
      nlinarith only [h, sq_nonneg (r - 1)]
  -- Factor 2: `sqrt s * s^(m/2) ≤ exp(-((m+1)*(1-s)/2))`
  have hfac_s : Real.sqrt s * s ^ ((m : ℝ) / 2) ≤
      Real.exp (-(((m + 1 : ℕ) : ℝ) * (1 - s) / 2)) := by
    have hpow : Real.sqrt s * s ^ ((m : ℝ) / 2) = s ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
      congr 1; push_cast; ring
    rw [hpow]
    have hs_exp : s ≤ Real.exp (-(1 - s)) := by
      have h := Real.add_one_le_exp (-(1 - s))
      linarith only [h]
    calc s ^ (((m + 1 : ℕ) : ℝ) / 2)
        ≤ (Real.exp (-(1 - s))) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
          Real.rpow_le_rpow hs0.le hs_exp (by positivity)
      _ = Real.exp (-(((m + 1 : ℕ) : ℝ) * (1 - s) / 2)) := by
          rw [← Real.exp_mul]; congr 1; ring
  -- Factor 3: `sqrt(1 - ν/s) ≤ exp(-ν/2)`
  have hfac_ν : Real.sqrt (1 - ν / s) ≤ Real.exp (-(ν / 2)) := by
    have h1 : 1 - ν / s ≤ Real.exp (-ν) := by
      have hνs : ν ≤ ν / s := by
        rw [le_div_iff₀ hs0]
        nlinarith only [hν0, hs1]
      have h := Real.add_one_le_exp (-ν)
      linarith only [h, hνs]
    calc Real.sqrt (1 - ν / s)
        ≤ Real.sqrt (Real.exp (-ν)) := Real.sqrt_le_sqrt h1
      _ = Real.exp (-(ν / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
          congr 1; ring
  -- Combine with `nc.e7_integral_bound`
  have he7 := nc.e7_integral_bound
  have hexp_split : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8) =
      Real.exp (1 - r) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [hp_norm]
  calc ((m + 1 : ℕ) : ℝ) * (r * (Real.sqrt s * Real.sqrt (1 - ν / s))) *
        ‖∫ t : ℝ in (0 : ℝ)..1,
          ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖
      ≤ ((m + 1 : ℕ) : ℝ) * (r * (Real.sqrt s * Real.sqrt (1 - ν / s))) *
          ((((m + 1 : ℕ) : ℝ)⁻¹) *
            (Real.exp (1 - r) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8))) *
            s ^ ((m : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hexp_split]
        exact he7
    _ = (r * Real.exp (1 - r)) * (Real.sqrt s * s ^ ((m : ℝ) / 2)) *
          Real.sqrt (1 - ν / s) * Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
        field_simp [hm1_pos.ne']
    _ ≤ Real.exp (-((49 / 100 : ℝ) * (r - 1) ^ 2)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * (1 - s) / 2)) *
          Real.exp (-(ν / 2)) *
          Real.exp (-(((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine mul_le_mul ?_ hfac_ν (Real.sqrt_nonneg _) (by positivity)
        exact mul_le_mul hfac_r hfac_s (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-((49 / 100 : ℝ) * (r - 1) ^ 2 +
          ((m + 1 : ℕ) : ℝ) * (1 - s) / 2 + ν / 2 +
          ((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring

/-- Section 4 (`lem:compact-local`, Step 4): When `B < 1/1000`, the exact reciprocal identity
    gives `‖μ - a‖ ≤ 2 * (1 - s)` and `‖1 - p‖^2 ≤ 100 * B`. -/
private theorem compact_local_small_B_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ))
    (hB_lt : (49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 +
        ((m + 1 : ℕ) : ℝ) * (1 - (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) / 2 +
        (((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
          ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2) / 2 +
        ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 < (1 / 1000 : ℝ)) :
    ‖(1 : ℂ) - (nc.z 0 - nc.b) * ((∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ))‖ ^ 2 ≤
      100 * ((49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 +
        ((m + 1 : ℕ) : ℝ) * (1 - (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) / 2 +
        (((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
          ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2) / 2 +
        ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne_c : (m : ℂ) ≠ 0 := by exact_mod_cast nc.hm.ne'
  set a : ℂ := nc.z 0
  set c : ℂ := a - nc.b
  set r : ℝ := ‖c‖
  set q : Fin m → ℂ := fun k => (a - nc.ζ k)⁻¹
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  set ρ : ℝ := ‖nc.b‖
  set δ : ℝ := 1 - s
  have hν0 : 0 ≤ ν := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar := fin_complex_variance_eq nc.hm q
    nlinarith only [hnn, hvar, hm_pos]
  have hq_sq_lt1 : ∀ k : Fin m, ‖q k‖ ^ 2 < 1 := fun k => by
    dsimp [q]; rw [norm_inv, inv_pow]
    exact inv_lt_one_of_one_lt₀ (by nlinarith only [nc.hcrit k])
  have hs_lt1 : s < 1 := by
    dsimp [s]
    rw [div_lt_one hm_pos]
    calc ∑ k : Fin m, ‖q k‖ ^ 2
        < ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, nc.hm⟩, Finset.mem_univ _⟩ fun k _ => hq_sq_lt1 k
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hδ0 : 0 < δ := sub_pos.mpr hs_lt1
  have hδ_le1 : δ ≤ 1 := by
    have hs_nn : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
    linarith only [hs_nn]
  have hmδ_lt : (m : ℝ) * δ < (1 / 500 : ℝ) := by
    have hm1_ge : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hterm : ((m + 1 : ℕ) : ℝ) * δ / 2 < (1 / 1000 : ℝ) := by
      have h1 : 0 ≤ (49 / 100 : ℝ) * (r - 1) ^ 2 := by positivity
      have h2 : 0 ≤ ν / 2 := by linarith only [hν0]
      have h3 : 0 ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ 2 / 8 := by positivity
      linarith only [hB_lt, h1, h2, h3]
    nlinarith only [hm1_ge, hδ0, hterm]
  -- Every `‖a - ζ k‖ ≤ 2`
  have hd_le2 : ∀ k : Fin m, ‖a - nc.ζ k‖ ≤ 2 := fun k => by
    have hsum_δ : ∑ j : Fin m, (1 - ‖q j‖ ^ 2) = (m : ℝ) * δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      dsimp [δ, s]
      field_simp [hm_pos.ne']
    have hsingle : 1 - ‖q k‖ ^ 2 ≤ (m : ℝ) * δ := by
      rw [← hsum_δ]
      exact Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hq_sq_lt1 j).le) (Finset.mem_univ k)
    have hq_sq_lo : (1 / 4 : ℝ) ≤ ‖q k‖ ^ 2 := by linarith only [hsingle, hmδ_lt]
    have hq_lo : (1 / 2 : ℝ) ≤ ‖q k‖ := by nlinarith only [hq_sq_lo, norm_nonneg (q k)]
    dsimp [q] at hq_lo
    rw [norm_inv] at hq_lo
    have hd_pos : 0 < ‖a - nc.ζ k‖ := lt_trans zero_lt_one (nc.hcrit k)
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hd_pos] at hq_lo
    linarith only [hq_lo]
  -- Sharp reciprocal identity: `‖μ - a‖ ≤ 2 * δ`
  have hμa : ‖μ - a‖ ≤ 2 * δ := by
    have ha_star : starRingEnd ℂ a = a := by
      apply Complex.ext
      · simp
      · simp [a, nc.ha_im]
    have havg : (∑ k : Fin m, (a - nc.ζ k)) / (m : ℂ) = a := by
      rw [Finset.sum_sub_distrib, nc.hζ_sum, sub_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ a hm_ne_c
    have hconj_avg : (∑ k : Fin m, starRingEnd ℂ (a - nc.ζ k)) / (m : ℂ) = a := by
      have h := congrArg (starRingEnd ℂ) havg
      rw [map_div₀, map_sum, map_natCast, ha_star] at h
      exact h
    have hdiff : μ - a = (∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))) / (m : ℂ) := by
      calc μ - a
          = (∑ k : Fin m, q k) / (m : ℂ) -
              (∑ k : Fin m, starRingEnd ℂ (a - nc.ζ k)) / (m : ℂ) := by rw [hconj_avg]
        _ = (∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))) / (m : ℂ) := by
            rw [← sub_div, ← Finset.sum_sub_distrib]
    rw [hdiff, norm_div, Complex.norm_natCast, div_le_iff₀ hm_pos]
    have hterm : ∀ k : Fin m, ‖q k - starRingEnd ℂ (a - nc.ζ k)‖ ≤ 2 * (1 - ‖q k‖ ^ 2) := by
      intro k
      set w : ℂ := a - nc.ζ k
      have hw1 : 1 < ‖w‖ := nc.hcrit k
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith only [hw1])
      have hnorm0 : (‖w‖ ^ 2 : ℝ) ≠ 0 := by positivity
      have hmul : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      have hinv : w⁻¹ = (((‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ w := by
        apply mul_left_cancel₀ hw0
        rw [mul_inv_cancel₀ hw0, ← mul_assoc, mul_comm w, mul_assoc, hmul]
        have hnc : (((‖w‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hnorm0
        rw [Complex.ofReal_inv, inv_mul_cancel₀ hnc]
      have hsub : w⁻¹ - starRingEnd ℂ w =
          ((((‖w‖ ^ 2)⁻¹ - 1 : ℝ) : ℂ)) * starRingEnd ℂ w := by
        rw [hinv]; push_cast; ring
      have hn : ‖w⁻¹ - starRingEnd ℂ w‖ = ‖w‖ * (1 - ‖q k‖ ^ 2) := by
        rw [hsub, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
        have hle : (‖w‖ ^ 2)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (by positivity)]
          nlinarith only [hw1]
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        dsimp [q, w]
        rw [norm_inv, inv_pow]
        ring
      rw [show q k = w⁻¹ from rfl, hn]
      nlinarith only [hd_le2 k, hq_sq_lt1 k]
    calc ‖∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))‖
        ≤ ∑ k : Fin m, ‖q k - starRingEnd ℂ (a - nc.ζ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m, 2 * (1 - ‖q k‖ ^ 2) := Finset.sum_le_sum fun k _ => hterm k
      _ = 2 * ((m : ℝ) * δ) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          dsimp [δ, s]
          field_simp [hm_pos.ne']
      _ = 2 * δ * (m : ℝ) := by ring
  -- `‖c * a - r^2‖ = r * ρ` since `a` is real
  have hca : ‖c * a - ((r ^ 2 : ℝ) : ℂ)‖ = r * ρ := by
    have ha_star : starRingEnd ℂ a = a := by
      apply Complex.ext
      · simp
      · simp [a, nc.ha_im]
    have hmul : c * starRingEnd ℂ c = ((r ^ 2 : ℝ) : ℂ) := by
      dsimp [r]; rw [Complex.mul_conj, Complex.sq_norm]
    have heq : c * a - ((r ^ 2 : ℝ) : ℂ) = c * starRingEnd ℂ nc.b := by
      rw [← hmul, ← ha_star]
      have h1 : a = c + nc.b := by dsimp [c]; ring
      rw [h1, map_add, mul_add]
      ring
    rw [heq, norm_mul, Complex.norm_conj]
  -- Combine into `‖1 - c * μ‖ ≤ 3 * |r - 1| + 2 * ρ + 3 * δ`
  have h1p_lin : ‖(1 : ℂ) - c * μ‖ ≤ 3 * |r - 1| + 2 * ρ + 3 * δ := by
    have hdecomp : (1 : ℂ) - c * μ =
        (((1 - r ^ 2 : ℝ) : ℂ) - (c * a - ((r ^ 2 : ℝ) : ℂ))) - c * (μ - a) := by
      push_cast; ring
    rw [hdecomp]
    have htri1 := norm_sub_le (((1 - r ^ 2 : ℝ) : ℂ) - (c * a - ((r ^ 2 : ℝ) : ℂ))) (c * (μ - a))
    have htri2 := norm_sub_le ((1 - r ^ 2 : ℝ) : ℂ) (c * a - ((r ^ 2 : ℝ) : ℂ))
    have h1r2 : ‖((1 - r ^ 2 : ℝ) : ℂ)‖ ≤ 3 * |r - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs, show 1 - r ^ 2 = -(r - 1) * (r + 1) by ring,
        abs_mul, abs_neg, abs_of_nonneg (a := r + 1) (by linarith only [norm_nonneg c])]
      nlinarith only [hr_hi, abs_nonneg (r - 1)]
    have hcm : ‖c * (μ - a)‖ ≤ 3 * δ := by
      rw [norm_mul]
      nlinarith only [hr_hi, hμa, norm_nonneg c, hδ0]
    have hrρ : r * ρ ≤ 2 * ρ := by nlinarith only [hr_hi, norm_nonneg nc.b]
    linarith only [htri1, htri2, h1r2, hca, hrρ, hcm]
  have hsq : ‖(1 : ℂ) - c * μ‖ ^ 2 ≤ 27 * (r - 1) ^ 2 + 12 * ρ ^ 2 + 27 * δ ^ 2 := by
    have h1 : ‖(1 : ℂ) - c * μ‖ ^ 2 ≤ (3 * |r - 1| + 2 * ρ + 3 * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1p_lin 2
    have h2 : (3 * |r - 1| + 2 * ρ + 3 * δ) ^ 2 ≤
        3 * ((3 * |r - 1|) ^ 2 + (2 * ρ) ^ 2 + (3 * δ) ^ 2) := by
      nlinarith only [sq_nonneg (3 * |r - 1| - 2 * ρ), sq_nonneg (2 * ρ - 3 * δ),
        sq_nonneg (3 * δ - 3 * |r - 1|)]
    have habs : |r - 1| ^ 2 = (r - 1) ^ 2 := sq_abs (r - 1)
    nlinarith only [h1, h2, habs]
  have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith only [hm_pos]
  have hδ_sq : δ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * δ := by nlinarith only [hδ0, hδ_le1, hm1_ge1]
  have hρ_sq : ρ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ 2 := by nlinarith only [hm1_ge1, sq_nonneg ρ]
  nlinarith only [hsq, hδ_sq, hρ_sq, hν0, sq_nonneg (r - 1)]

/-- **Paper Lemma `lem:compact-local` (Normalized Local Contradiction)**:
    No `NormalizedCounterexample` with `m ≥ 10^3400` lies in the local box
    `0.99 ≤ r ≤ 1.01`, `s ≥ 0.9999`, `ν ≤ 10^{-4}`, `ρ ≤ 0.001`. -/
theorem compact_local_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_lo : (99 / 100 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ))
    (hs_lo : (9999 / 10000 : ℝ) ≤ (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ))
    (hν_hi : ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2 ≤ (1 / 10000 : ℝ))
    (hρ_hi : ‖nc.b‖ ≤ (1 / 1000 : ℝ)) :
    False := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hn_ge : 10 ^ 6 ≤ m + 1 := by
    have hm6 : (10 : ℝ) ^ 6 ≤ (m : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hm_ge
    have hm6_nat : 10 ^ 6 ≤ m := by exact_mod_cast hm6
    omega
  set q : Fin m → ℂ := fun k => (nc.z 0 - nc.ζ k)⁻¹
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set p : ℂ := (nc.z 0 - nc.b) * μ
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set ν : ℝ := s - ‖μ‖ ^ 2
  set B : ℝ := (49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 +
    ((m + 1 : ℕ) : ℝ) * (1 - s) / 2 + ν / 2 +
    ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8
  have hν0 : 0 ≤ ν := by
    have hnn : 0 ≤ ∑ k : Fin m, ‖q k - μ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hvar := fin_complex_variance_eq nc.hm q
    nlinarith only [hnn, hvar, hm_pos]
  have hs_lt1 : s < 1 := by
    dsimp [s]
    rw [div_lt_one hm_pos]
    calc ∑ k : Fin m, ‖q k‖ ^ 2
        < ∑ _k : Fin m, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, nc.hm⟩, Finset.mem_univ _⟩ fun k _ => by
            dsimp [q]; rw [norm_inv, inv_pow]
            exact inv_lt_one_of_one_lt₀ (by nlinarith only [nc.hcrit k])
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hBpos : 0 < B := by
    dsimp [B]
    have h1 : 0 ≤ (49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 := by positivity
    have h2 : 0 < ((m + 1 : ℕ) : ℝ) * (1 - s) / 2 := by
      have : 0 < 1 - s := sub_pos.mpr hs_lt1
      positivity
    have h3 : 0 ≤ ν / 2 := by linarith only [hν0]
    have h4 : 0 ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by positivity
    linarith only [h1, h2, h3, h4]
  have hν_B : ν ≤ 2 * B := by
    dsimp [B]
    have h1 : 0 ≤ (49 / 100 : ℝ) * (‖nc.z 0 - nc.b‖ - 1) ^ 2 := by positivity
    have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (1 - s) / 2 := by
      have : 0 ≤ 1 - s := sub_nonneg.mpr hs_lt1.le
      positivity
    have h4 : 0 ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by positivity
    linarith only [h1, h2, h4]
  have hp := compact_local_p_bound nc hs_lo hν_hi hρ_hi
  have hcentered := compact_local_centered_bound nc hm_ge hr_hi hν_hi hp
  have hupper := compact_local_upper_bound nc hr_lo hr_hi
  have hp_small : B < (1 / 1000 : ℝ) → ‖(1 : ℂ) - p‖ ^ 2 ≤ 100 * B :=
    fun hB_lt => compact_local_small_B_bound nc hr_hi hB_lt
  have hsub1 : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
  exact compact_local_contradiction (n := m + 1) (p := p)
    (I := ∫ t : ℝ in (0 : ℝ)..1,
      ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k))))
    (B := B) (ν := ν) hn_ge hBpos hν0 hν_hi hν_B
    (by rw [hsub1]; exact hcentered) hupper hp hp_small

/-- **Paper Theorem `thm:compact` (Analytic Closure of the Intermediate Range)**:
    No `NormalizedCounterexample` exists with `0.0005 ≤ r ≤ 10^20` and `m ≥ 10^3400`. -/
theorem thm_compact_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3400 ≤ (m : ℝ))
    (hr_lo : (1 / 2000 : ℝ) ≤ ‖nc.z 0 - nc.b‖)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20) :
    False := by
  by_cases hloc :
      (99 / 100 : ℝ) ≤ ‖nc.z 0 - nc.b‖ ∧ ‖nc.z 0 - nc.b‖ ≤ (101 / 100 : ℝ) ∧
      (9999 / 10000 : ℝ) ≤ (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ) ∧
      ((∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ)) -
        ‖(∑ k : Fin m, (nc.z 0 - nc.ζ k)⁻¹) / (m : ℂ)‖ ^ 2 ≤ (1 / 10000 : ℝ) ∧
      ‖nc.b‖ ≤ (1 / 1000 : ℝ)
  · exact compact_local_normalized nc hm_ge hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2.1 hloc.2.2.2.2
  · exact compact_outside_local_normalized nc hm_ge hr_lo hr_hi hloc

end CompactRangeNormalized

#print axioms pointwise_chord_exp_bound
#print axioms lem_chord_envelope
#print axioms compact_second_moment_lower
#print axioms compact_envelope_bound
#print axioms compact_smallA_params
#print axioms compact_smallA_normalized
#print axioms compact_largeA_normalized
#print axioms compact_outside_local_normalized
#print axioms compact_local_normalized
#print axioms thm_compact_normalized

/-! ## Section 4 End-to-End Closure (`thm:t54`) on `NormalizedCounterexample` — Part 1

    Establishes the four normalized small-offset (`r₁ ≤ 1/2000`) prerequisites on
    `NormalizedCounterexample`:
    1. `small_offset_geom_and_proj` (`lem:small-proj` & `geometric_feasibility_small`),
    2. `small_offset_t53` (`lem:t53`, exact `eq:t53` bound),
    3. `small_offset_21g` (`lem:21g`, pointwise chord product bound),
    4. `small_offset_W_bounds` (derivative and Taylor/Lipschitz bounds for `F` and `W`). -/

section SmallOffsetNormalized

/-- **Paper Lemma `lem:small-proj` + Geometric Feasibility (`r₁ ≤ 1/2000`)**:
    For any `NormalizedCounterexample m` with `r₁ = ‖z 0 - b‖ ≤ 1/2000`, setting
    `α = ((z 0 - b) * z 0).re / r₁`, we obtain:
    - `0 < α`,
    - `r₁ - ‖b‖ ≤ α`,
    - `1 - s ≤ 2 * r₁ * α / (1 - r₁)`,
    - `‖μ - z 0‖ ≤ 2 * r₁ * α / (1 - r₁)`,
    - `(9989 / 10000) * m * r₁ * α ≤ Z.re`. -/
theorem small_offset_geom_and_proj {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    let a : ℂ := nc.z 0
    let c : ℂ := nc.z 0 - nc.b
    let r : ℝ := ‖c‖
    let α : ℝ := (c * a).re / r
    let q : Fin m → ℂ := fun k => (a - nc.ζ k)⁻¹
    let s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
    let μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
    let Z : ℂ := ∑ k : Fin m, c * q k
    0 < α ∧
      r - ‖nc.b‖ ≤ α ∧
      1 - s ≤ 2 * r * α / (1 - r) ∧
      ‖μ - a‖ ≤ 2 * r * α / (1 - r) ∧
      (9989 / 10000 : ℝ) * (m : ℝ) * r * α ≤ Z.re := by
  dsimp only
  set a : ℂ := nc.z 0
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set α : ℝ := (c * a).re / r
  set q : Fin m → ℂ := fun k => (a - nc.ζ k)⁻¹
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set Z : ℂ := ∑ k : Fin m, c * q k
  have hr_pos : 0 < r := nc.r_pos
  have ha_im : a.im = 0 := nc.ha_im
  have hr_lt1 : r < 1 := by linarith only [hr_hi]
  have h1mr_pos : 0 < 1 - r := by linarith only [hr_lt1]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  set chat : ℂ := c / (r : ℂ)
  have hchat_norm : ‖chat‖ = 1 := by
    dsimp [chat]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hchat_ne : chat ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hchat_norm; norm_num at hchat_norm
  have hchat_inv_norm : ‖chat⁻¹‖ = 1 := by rw [norm_inv, hchat_norm, inv_one]
  have hchat_inv_eq : chat⁻¹ = (starRingEnd ℂ c) / (r : ℂ) := by
    have hmul : chat * ((starRingEnd ℂ c) / (r : ℂ)) = 1 := by
      dsimp [chat]
      have hcc : c * starRingEnd ℂ c = ((r : ℂ) ^ 2) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      have hr_ne_c : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      calc (c / (r : ℂ)) * (starRingEnd ℂ c / (r : ℂ))
          = (c * starRingEnd ℂ c) / ((r : ℂ) ^ 2) := by ring
        _ = ((r : ℂ) ^ 2) / ((r : ℂ) ^ 2) := by rw [hcc]
        _ = 1 := div_self (pow_ne_zero 2 hr_ne_c)
    exact inv_eq_of_mul_eq_one_right hmul
  let u : Fin m → ℂ := fun k => chat⁻¹ * (nc.ζ k - a)
  have hu_norm : ∀ k ∈ (Finset.univ : Finset (Fin m)), 1 < ‖u k‖ := by
    intro k _
    dsimp [u]
    rw [norm_mul, hchat_inv_norm, one_mul, norm_sub_rev]
    exact nc.hcrit k
  have hu_shift : ∀ k : Fin m, ‖u k + (r : ℂ)‖ = ‖nc.ζ k - nc.b‖ := by
    intro k
    have heq : u k + (r : ℂ) = chat⁻¹ * (nc.ζ k - nc.b) := by
      dsimp [u]
      have hc_eq : chat * (r : ℂ) = c := by
        dsimp [chat]
        exact div_mul_cancel₀ c (by exact_mod_cast hr_pos.ne')
      have hchat_r : chat⁻¹ * c = (r : ℂ) := by
        rw [← hc_eq, inv_mul_cancel_left₀ hchat_ne]
      have hdiff : nc.ζ k - nc.b = (nc.ζ k - a) + c := by dsimp [a, c]; ring
      rw [hdiff, mul_add, hchat_r]
    rw [heq, norm_mul, hchat_inv_norm, one_mul]
  have hmaj : (∑ k ∈ (Finset.univ : Finset (Fin m)), ‖u k + (r : ℂ)‖) ≤
      ((Finset.univ : Finset (Fin m)).card : ℝ) := by
    simp_rw [hu_shift]
    simpa only [Finset.card_univ, Fintype.card_fin] using nc.majorization
  have hgeo := geometric_feasibility_small (Finset.univ : Finset (Fin m)) u r
    ⟨⟨0, nc.hm⟩, Finset.mem_univ _⟩ hr_pos hr_lt1 hu_norm hmaj
  have hα_eq : -(∑ k ∈ (Finset.univ : Finset (Fin m)), (u k).re) /
      ((Finset.univ : Finset (Fin m)).card : ℝ) = α := by
    have hsum_u : ∑ k : Fin m, u k = -((m : ℂ) * (chat⁻¹ * a)) := by
      dsimp [u]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, nc.hζ_sum, zero_sub, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum_re : ∑ k : Fin m, (u k).re = -(m : ℝ) * (chat⁻¹ * a).re := by
      have h1 : (∑ k : Fin m, u k).re = ∑ k : Fin m, (u k).re := by simp
      rw [← h1, hsum_u]
      simp [Complex.mul_re]
    have hca_re : (chat⁻¹ * a).re = α := by
      rw [hchat_inv_eq]
      dsimp [α]
      have hre1 : ((starRingEnd ℂ c / (r : ℂ)) * a).re =
          ((starRingEnd ℂ c * a) / (r : ℂ)).re := by ring_nf
      rw [hre1, Complex.div_ofReal_re]
      congr 1
      simp [Complex.mul_re, ha_im]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [hsum_re, hca_re]
    field_simp [hm_pos.ne']
  rw [hα_eq] at hgeo
  obtain ⟨hα_pos, hsum_d1, hs_bd⟩ := hgeo
  -- (2) r - ‖b‖ ≤ α
  have hrb_le : r - ‖nc.b‖ ≤ α := by
    by_cases hbr : r ≤ ‖nc.b‖
    · linarith only [hbr, hα_pos]
    · push Not at hbr
      have htri : r - ‖nc.b‖ ≤ ‖a‖ := by
        have h1 : r ≤ ‖a‖ + ‖nc.b‖ := by
          calc r = ‖a - nc.b‖ := rfl
            _ ≤ ‖a‖ + ‖nc.b‖ := norm_sub_le a nc.b
        linarith only [h1]
      have hnorm_b_sq : ‖nc.b‖ ^ 2 = ‖a‖ ^ 2 - 2 * r * α + r ^ 2 := by
        have hb_eq : nc.b = a - c := by dsimp [a, c]; ring
        have hca_mul : r * α = c.re * a.re := by
          dsimp [α]
          rw [mul_div_cancel₀ _ hr_pos.ne']
          simp [Complex.mul_re, ha_im]
        rw [hb_eq]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ha_im]
        have hr2 : r ^ 2 = c.re * c.re + c.im * c.im := by
          dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith only [hca_mul, hr2]
      have ha_sq : (r - ‖nc.b‖) ^ 2 ≤ ‖a‖ ^ 2 := by
        nlinarith only [htri, hbr]
      have h2r : 2 * r * (r - ‖nc.b‖) ≤ 2 * r * α := by
        nlinarith only [hnorm_b_sq, ha_sq]
      nlinarith only [h2r, hr_pos]
  -- (3) 1 - s ≤ 2 * r * α / (1 - r)
  have hs_eq : (∑ k ∈ (Finset.univ : Finset (Fin m)), ‖u k‖⁻¹ ^ 2) /
      ((Finset.univ : Finset (Fin m)).card : ℝ) = s := by
    dsimp [s, q, u]
    simp only [Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, hchat_inv_norm, one_mul, norm_sub_rev, norm_inv]
  rw [hs_eq] at hs_bd
  -- (4) ‖μ - a‖ ≤ 2 * r * α / (1 - r)
  have hμ_bd : ‖μ - a‖ ≤ 2 * r * α / (1 - r) := by
    have ha_star : starRingEnd ℂ a = a := by
      apply Complex.ext
      · simp
      · simp [ha_im]
    have hsum_star : ∑ k : Fin m, starRingEnd ℂ (a - nc.ζ k) = (m : ℂ) * a := by
      rw [← map_sum, Finset.sum_sub_distrib, nc.hζ_sum, sub_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, map_mul, map_natCast, ha_star]
    have hμ_diff : μ - a =
        (∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))) / (m : ℂ) := by
      dsimp [μ]
      rw [Finset.sum_sub_distrib, hsum_star, sub_div, mul_div_cancel_left₀ a hm_ne]
    rw [hμ_diff, norm_div, Complex.norm_natCast]
    have hpt_term : ∀ k : Fin m, ‖q k - starRingEnd ℂ (a - nc.ζ k)‖ ≤
        2 * (‖a - nc.ζ k‖ - 1) := by
      intro k
      set w : ℂ := a - nc.ζ k
      have hw : 1 < ‖w‖ := nc.hcrit k
      have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      have hinv : w⁻¹ = starRingEnd ℂ w / ((‖w‖ : ℂ) ^ 2) := by
        have hwc : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        have hden : ((‖w‖ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hw_pos.ne')
        exact inv_eq_of_mul_eq_one_right (by rw [mul_div_assoc', hwc, div_self hden])
      have hfac : q k - starRingEnd ℂ w =
          starRingEnd ℂ w * (((‖w‖ : ℂ) ^ 2)⁻¹ - 1) := by
        dsimp [q]
        rw [hinv]
        ring
      rw [hfac, norm_mul, Complex.norm_conj]
      have hreal_diff : (((‖w‖ : ℂ) ^ 2)⁻¹ - 1) = (((‖w‖ ^ 2)⁻¹ - 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal_diff, Complex.norm_real, Real.norm_eq_abs]
      have hneg : (‖w‖ ^ 2)⁻¹ - 1 ≤ 0 := by
        have h1 : (1 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith only [hw]
        have h2 : (‖w‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith only [h2]
      rw [abs_of_nonpos hneg]
      have hmul_eq : ‖w‖ * -((‖w‖ ^ 2)⁻¹ - 1) = ‖w‖ - ‖w‖⁻¹ := by
        field_simp [hw_pos.ne']; ring
      rw [hmul_eq]
      have hsq_nn : 0 ≤ (‖w‖ - 1) ^ 2 / ‖w‖ := by positivity
      have halg : 2 * (‖w‖ - 1) - (‖w‖ - ‖w‖⁻¹) = (‖w‖ - 1) ^ 2 / ‖w‖ := by
        field_simp [hw_pos.ne']; ring
      linarith only [hsq_nn, halg]
    have hsum_bd : ‖∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))‖ ≤
        2 * ∑ k : Fin m, (‖a - nc.ζ k‖ - 1) := by
      calc ‖∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))‖
          ≤ ∑ k : Fin m, ‖q k - starRingEnd ℂ (a - nc.ζ k)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, (2 * (‖a - nc.ζ k‖ - 1)) := Finset.sum_le_sum fun k _ => hpt_term k
        _ = 2 * ∑ k : Fin m, (‖a - nc.ζ k‖ - 1) := by rw [← Finset.mul_sum]
    have hsum_d1' : (1 - r) * (∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ) ≤ r * α := by
      have heq : ∑ k ∈ (Finset.univ : Finset (Fin m)), (‖u k‖ - 1) =
          ∑ k : Fin m, (‖a - nc.ζ k‖ - 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [u]
        rw [norm_mul, hchat_inv_norm, one_mul, norm_sub_rev]
      simpa only [Finset.card_univ, Fintype.card_fin, heq] using hsum_d1
    have hdiv_d1 : (∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ) ≤ r * α / (1 - r) := by
      rw [le_div_iff₀ h1mr_pos]
      have h1 : (∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ) * (1 - r) =
          (1 - r) * (∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ) := by ring
      linarith only [h1, hsum_d1']
    calc ‖∑ k : Fin m, (q k - starRingEnd ℂ (a - nc.ζ k))‖ / (m : ℝ)
        ≤ (2 * ∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsum_bd hm_pos.le
      _ = 2 * ((∑ k : Fin m, (‖a - nc.ζ k‖ - 1)) / (m : ℝ)) := by ring
      _ ≤ 2 * (r * α / (1 - r)) := by linarith only [hdiv_d1]
      _ = 2 * r * α / (1 - r) := by ring
  -- (5) (9989/10000) * m * r * α ≤ Z.re
  have hZ_re : (9989 / 10000 : ℝ) * (m : ℝ) * r * α ≤ Z.re := by
    have hZ_eq : Z = (m : ℂ) * (c * μ) := by
      dsimp [Z, μ]
      rw [← Finset.mul_sum]
      field_simp [hm_ne]
    have hZ_diff : Z - (m : ℂ) * (c * a) = (m : ℂ) * (c * (μ - a)) := by
      rw [hZ_eq]; ring
    have hZ_norm : ‖Z - (m : ℂ) * (c * a)‖ ≤ 2 * (m : ℝ) * r ^ 2 * α / (1 - r) := by
      rw [hZ_diff, norm_mul, Complex.norm_natCast, norm_mul]
      have h1 : (m : ℝ) * r * ‖μ - a‖ ≤ (m : ℝ) * r * (2 * r * α / (1 - r)) :=
        mul_le_mul_of_nonneg_left hμ_bd (by positivity)
      calc (m : ℝ) * (‖c‖ * ‖μ - a‖)
          = (m : ℝ) * r * ‖μ - a‖ := by dsimp [r]; ring
        _ ≤ (m : ℝ) * r * (2 * r * α / (1 - r)) := h1
        _ = 2 * (m : ℝ) * r ^ 2 * α / (1 - r) := by ring
    have hbase_re : ((m : ℂ) * (c * a)).re = (m : ℝ) * r * α := by
      have hca : (c * a).re = r * α := by
        dsimp [α]; rw [mul_div_cancel₀ _ hr_pos.ne']
      simp [Complex.mul_re, hca]
      ring
    have hre_diff : (m : ℝ) * r * α - Z.re ≤ ‖Z - (m : ℂ) * (c * a)‖ := by
      have h1 : ((m : ℂ) * (c * a) - Z).re ≤ ‖(m : ℂ) * (c * a) - Z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, hbase_re, norm_sub_rev] at h1
      exact h1
    have hfrac : 2 * r / (1 - r) ≤ (11 / 10000 : ℝ) := by
      rw [div_le_iff₀ h1mr_pos]
      linarith only [hr_hi]
    have hmrα_pos : 0 < (m : ℝ) * r * α := by positivity
    have hmul_frac : 2 * (m : ℝ) * r ^ 2 * α / (1 - r) ≤ (11 / 10000 : ℝ) * ((m : ℝ) * r * α) := by
      have h1 : 2 * (m : ℝ) * r ^ 2 * α / (1 - r) = (2 * r / (1 - r)) * ((m : ℝ) * r * α) := by
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hfrac hmrα_pos.le
    linarith only [hre_diff, hZ_norm, hmul_frac]
  exact ⟨hα_pos, hrb_le, hs_bd, hμ_bd, hZ_re⟩

/-- **Paper Lemma `lem:t53` (`eq:t53`)**:
    For any `NormalizedCounterexample m` with `r₁ = ‖z 0 - b‖ ≤ 1/2000`,
    `log (m + 1) ≤ 1 - r₁ + (m + 1) * r₁ * α + 0.51 * m * r₁^2`. -/
theorem small_offset_t53 {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    let r : ℝ := ‖nc.z 0 - nc.b‖
    let α : ℝ := ((nc.z 0 - nc.b) * nc.z 0).re / r
    Real.log ((m + 1 : ℕ) : ℝ) ≤
      1 - r + ((m + 1 : ℕ) : ℝ) * r * α + (51 / 100 : ℝ) * (m : ℝ) * r ^ 2 := by
  dsimp only
  set a : ℂ := nc.z 0
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set α : ℝ := (c * a).re / r
  have hr_pos : 0 < r := nc.r_pos
  have hr_lt1 : r < 1 := by linarith only [hr_hi]
  have h1mr_pos : 0 < 1 - r := by linarith only [hr_lt1]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  -- Step 1: `P'(a) = ∏_{j ≠ 0} (a - z j) = (m + 1) * ∏ k, (a - ζ k)`
  let P : Polynomial ℂ := ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (nc.z j))
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      (Polynomial.X - Polynomial.C (nc.z j))
  have hP_split : P = (Polynomial.X - Polynomial.C a) * Q := by
    dsimp [P, Q, a]
    exact (Finset.mul_prod_erase Finset.univ
      (fun j : Fin (m + 1) => Polynomial.X - Polynomial.C (nc.z j)) (Finset.mem_univ 0)).symm
  have hPd_eval_Q : P.derivative.eval a = Q.eval a := by
    rw [hP_split, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  have hPd_eval_crit : P.derivative.eval a =
      ((m + 1 : ℕ) : ℂ) * ∏ k : Fin m, (a - nc.ζ k) := by
    dsimp [P]
    rw [nc.hP_deriv, Polynomial.eval_mul, Polynomial.eval_C, eval_root_product]
  have hQ_eval : Q.eval a = ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (a - nc.z j) :=
    eval_root_product _ _ _
  have hnorm_eq : ((m + 1 : ℕ) : ℝ) * ∏ k : Fin m, ‖a - nc.ζ k‖ =
      ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖a - nc.z j‖ := by
    have h1 := congrArg norm (hPd_eval_crit.symm.trans (hPd_eval_Q.trans hQ_eval))
    simpa only [norm_mul, Complex.norm_natCast, Complex.norm_prod] using h1
  have hcrit_prod_ge1 : (1 : ℝ) ≤ ∏ k : Fin m, ‖a - nc.ζ k‖ :=
    Finset.prod_induction (fun k : Fin m => ‖a - nc.ζ k‖) (fun x : ℝ => (1 : ℝ) ≤ x)
      (fun x y hx hy => by nlinarith only [hx, hy]) le_rfl (fun k _ => (nc.hcrit k).le)
  have hm1_le_prod : ((m + 1 : ℕ) : ℝ) ≤
      ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖a - nc.z j‖ := by
    calc ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((m + 1 : ℕ) : ℝ) * ∏ k : Fin m, ‖a - nc.ζ k‖ :=
        mul_le_mul_of_nonneg_left hcrit_prod_ge1 hm1_pos.le
      _ = ∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖a - nc.z j‖ := hnorm_eq
  have hy_pos : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)), 0 < ‖a - nc.z j‖ := by
    intro j hj
    by_contra hle
    have h0 : ‖a - nc.z j‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hprod0 : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖a - nc.z i‖ = 0 :=
      Finset.prod_eq_zero hj h0
    linarith only [hm1_pos, hm1_le_prod, hprod0]
  have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), Real.log ‖a - nc.z j‖ := by
    calc Real.log ((m + 1 : ℕ) : ℝ)
        ≤ Real.log (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖a - nc.z j‖) :=
          Real.log_le_log hm1_pos hm1_le_prod
      _ = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), Real.log ‖a - nc.z j‖ :=
          Real.log_prod fun j hj => (hy_pos j hj).ne'
  -- Step 2: Pointwise `scalar_log_bound_exact` for each `j ≠ 0`
  set chat : ℂ := c / (r : ℂ)
  have hchat_norm : ‖chat‖ = 1 := by
    dsimp [chat]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  have hchat_mul : (r : ℂ) * chat = c := by
    dsimp [chat]; exact mul_div_cancel₀ c (by exact_mod_cast hr_pos.ne')
  have hchat_conj_norm : ‖starRingEnd ℂ chat‖ = 1 := by rw [Complex.norm_conj, hchat_norm]
  let x : Fin (m + 1) → ℝ := fun j => (starRingEnd ℂ chat * (nc.z j - nc.b)).re
  have hconst_bd : -Real.log (1 - r) - r * (1 - r) ≤ (151 / 100 : ℝ) * r ^ 2 := by
    set u : ℝ := r + (51 / 100 : ℝ) * r ^ 2
    have hu_nn : 0 ≤ u := by positivity
    have hexp := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hexp
    norm_num at hexp
    have hpoly : (1 : ℝ) ≤ (1 - r) * (1 + u + u ^ 2 / 2) := by
      dsimp [u]
      have hfac : (1 - r) * (1 + (r + (51 / 100 : ℝ) * r ^ 2) +
          (r + (51 / 100 : ℝ) * r ^ 2) ^ 2 / 2) - 1 =
          r ^ 2 * ((1 / 100 : ℝ) - (1 / 2 : ℝ) * r - (37995 / 100000 : ℝ) * r ^ 2 -
            (13005 / 100000 : ℝ) * r ^ 3) := by ring
      have hinner : (0 : ℝ) ≤ (1 / 100 : ℝ) - (1 / 2 : ℝ) * r -
          (37995 / 100000 : ℝ) * r ^ 2 - (13005 / 100000 : ℝ) * r ^ 3 := by
        have hr2 : r ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by nlinarith only [hr_pos, hr_hi]
        have hr3 : r ^ 3 ≤ (1 / 2000 : ℝ) ^ 3 := by nlinarith only [hr_pos, hr_hi, hr2]
        linarith only [hr_hi, hr2, hr3]
      have hprod_nn : 0 ≤ r ^ 2 * ((1 / 100 : ℝ) - (1 / 2 : ℝ) * r -
          (37995 / 100000 : ℝ) * r ^ 2 - (13005 / 100000 : ℝ) * r ^ 3) :=
        mul_nonneg (sq_nonneg r) hinner
      linarith only [hfac, hprod_nn]
    have h1_le : (1 : ℝ) ≤ (1 - r) * Real.exp u :=
      hpoly.trans (mul_le_mul_of_nonneg_left hexp h1mr_pos.le)
    have hdiv_le : 1 / (1 - r) ≤ Real.exp u := by
      rw [div_le_iff₀ h1mr_pos]; linarith only [h1_le]
    have hlog_u : -Real.log (1 - r) ≤ u := by
      have h1 : Real.log (1 / (1 - r)) ≤ Real.log (Real.exp u) :=
        Real.log_le_log (by positivity) hdiv_le
      rw [Real.log_div one_ne_zero h1mr_pos.ne', Real.log_one, zero_sub, Real.log_exp] at h1
      exact h1
    dsimp [u] at hlog_u
    nlinarith only [hlog_u]
  have hpt : ∀ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
      Real.log ‖a - nc.z j‖ ≤ (‖nc.z j - nc.b‖ - 1) - r * x j + (151 / 100 : ℝ) * r ^ 2 := by
    intro j hj
    set d : ℝ := ‖nc.z j - nc.b‖
    set y : ℝ := ‖a - nc.z j‖
    have hlo : d - r ≤ y := by
      have h1 : d ≤ y + r := by
        calc d = ‖(nc.z j - a) + (a - nc.b)‖ := by dsimp [d]; congr 1; ring
          _ ≤ ‖nc.z j - a‖ + ‖a - nc.b‖ := norm_add_le _ _
          _ = y + r := by rw [norm_sub_rev]
      linarith only [h1]
    have hhi : y ≤ d + r := by
      calc y = ‖(a - nc.b) - (nc.z j - nc.b)‖ := by dsimp [y]; congr 1; ring
        _ ≤ ‖a - nc.b‖ + ‖nc.z j - nc.b‖ := norm_sub_le _ _
        _ = r + d := rfl
        _ = d + r := add_comm r d
    have hgeom : 2 * r * x j = d ^ 2 + r ^ 2 - y ^ 2 := by
      set w : ℂ := starRingEnd ℂ chat * (nc.z j - nc.b)
      have hw_norm : ‖w‖ = d := by
        dsimp [w, d]; rw [norm_mul, hchat_conj_norm, one_mul]
      have hy_eq : y = ‖(r : ℂ) - w‖ := by
        have hcc : starRingEnd ℂ chat * chat = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hchat_norm]
          norm_num
        have hmul : starRingEnd ℂ chat * (a - nc.z j) = (r : ℂ) - w := by
          have h1 : a - nc.z j = c - (nc.z j - nc.b) := by dsimp [a, c]; ring
          rw [h1, mul_sub, ← hchat_mul]
          calc starRingEnd ℂ chat * ((r : ℂ) * chat) - starRingEnd ℂ chat * (nc.z j - nc.b)
              = (r : ℂ) * (starRingEnd ℂ chat * chat) - w := by dsimp [w]; ring
            _ = (r : ℂ) - w := by rw [hcc, mul_one]
        calc y = ‖starRingEnd ℂ chat‖ * ‖a - nc.z j‖ := by rw [hchat_conj_norm, one_mul]
          _ = ‖starRingEnd ℂ chat * (a - nc.z j)‖ := (norm_mul _ _).symm
          _ = ‖(r : ℂ) - w‖ := by rw [hmul]
      have hy2 : y ^ 2 = r ^ 2 - 2 * r * w.re + d ^ 2 := by
        rw [hy_eq]
        have hd2 : d ^ 2 = w.re * w.re + w.im * w.im := by
          rw [← hw_norm, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im]
        linarith only [hd2]
      change 2 * r * w.re = d ^ 2 + r ^ 2 - y ^ 2
      linarith only [hy2]
    have hsc := scalar_log_bound_exact hr_pos hr_lt1 (norm_nonneg _) (hy_pos j hj) hlo hhi hgeom
    linarith only [hsc, hconst_bd]
  -- Step 3: Sum pointwise bounds over `j ≠ 0`
  have hsum_d : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (‖nc.z j - nc.b‖ - 1) = 1 - r := by
    have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    have hsplit : ‖nc.z 0 - nc.b‖ + ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), ‖nc.z j - nc.b‖ =
        ((m + 1 : ℕ) : ℝ) := by
      rw [Finset.add_sum_erase Finset.univ (fun j => ‖nc.z j - nc.b‖) (Finset.mem_univ 0)]
      exact nc.hnorm
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    linarith only [hsplit, hm1_cast]
  have hsum_x : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), x j =
      (m : ℝ) * r - ((m + 1 : ℕ) : ℝ) * α := by
    have hx0 : x 0 = r := by
      dsimp [x]
      have hcc : starRingEnd ℂ chat * chat = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hchat_norm]; norm_num
      have h1 : starRingEnd ℂ chat * (nc.z 0 - nc.b) = (r : ℂ) := by
        change starRingEnd ℂ chat * c = (r : ℂ)
        rw [← hchat_mul]
        calc starRingEnd ℂ chat * ((r : ℂ) * chat) = (r : ℂ) * (starRingEnd ℂ chat * chat) := by
              ring
          _ = (r : ℂ) := by rw [hcc, mul_one]
      rw [h1, Complex.ofReal_re]
    have hx_all : ∑ j : Fin (m + 1), x j = ((m + 1 : ℕ) : ℝ) * (r - α) := by
      have h1 : ∑ j : Fin (m + 1), x j =
          (starRingEnd ℂ chat * ∑ j : Fin (m + 1), (nc.z j - nc.b)).re := by
        dsimp [x]
        rw [Finset.mul_sum]
        simp
      rw [h1, Finset.sum_sub_distrib, nc.hz_sum, zero_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hb_eq : nc.b = a - (r : ℂ) * chat := by rw [hchat_mul]; dsimp [a, c]; ring
      have hcc : starRingEnd ℂ chat * chat = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hchat_norm]; norm_num
      have hprod : starRingEnd ℂ chat * -(((m + 1 : ℕ) : ℂ) * nc.b) =
          ((m + 1 : ℕ) : ℂ) * ((r : ℂ) - starRingEnd ℂ chat * a) := by
        rw [hb_eq]
        calc starRingEnd ℂ chat * -(((m + 1 : ℕ) : ℂ) * (a - (r : ℂ) * chat))
            = ((m + 1 : ℕ) : ℂ) * ((r : ℂ) * (starRingEnd ℂ chat * chat) -
                starRingEnd ℂ chat * a) := by ring
          _ = ((m + 1 : ℕ) : ℂ) * ((r : ℂ) - starRingEnd ℂ chat * a) := by rw [hcc, mul_one]
      rw [hprod]
      have hchat_a : (starRingEnd ℂ chat * a).re = α := by
        dsimp [chat, α]
        rw [map_div₀, Complex.conj_ofReal]
        have h2 : (starRingEnd ℂ c / (r : ℂ) * a).re = ((starRingEnd ℂ c * a) / (r : ℂ)).re := by
          ring_nf
        rw [h2, Complex.div_ofReal_re]
        congr 1
        dsimp [a]
        simp [Complex.mul_re, nc.ha_im]
      simp [Complex.mul_re, hchat_a]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0)
    have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hsub : ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), x j =
        ((m + 1 : ℕ) : ℝ) * (r - α) - r := by
      linarith only [hsplit, hx0, hx_all]
    rw [hsub, hm1_cast]
    ring
  have hcard : ((Finset.univ.erase (0 : Fin (m + 1))).card : ℝ) = (m : ℝ) := by
    have h1 : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      omega
    exact_mod_cast h1
  calc Real.log ((m + 1 : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), Real.log ‖a - nc.z j‖ := hlog_le
    _ ≤ ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
          ((‖nc.z j - nc.b‖ - 1) - r * x j + (151 / 100 : ℝ) * r ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), (‖nc.z j - nc.b‖ - 1)) -
          r * (∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)), x j) +
          (m : ℝ) * ((151 / 100 : ℝ) * r ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, hcard]
    _ = 1 - r + ((m + 1 : ℕ) : ℝ) * r * α + (51 / 100 : ℝ) * (m : ℝ) * r ^ 2 := by
        rw [hsum_d, hsum_x]; ring

/-- **Paper Lemma `lem:21g`**:
    For any `NormalizedCounterexample m` with `r₁ = ‖z 0 - b‖ ≤ 1/2000` and `t ∈ [0, 1]`,
    `‖∏ k, (1 - t * (z 0 - b) / (z 0 - ζ k))‖ ≤ exp (-0.49 * m * r₁^2 * min (t^2) (t * (1 - t)))`. -/
theorem small_offset_21g {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * ((nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)))‖ ≤
      Real.exp (-(49 / 100 : ℝ) * ((m : ℝ) * ‖nc.z 0 - nc.b‖ ^ 2) *
        min (t ^ 2) (t * (1 - t))) := by
  set a : ℂ := nc.z 0
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  have hr_pos : 0 < r := nc.r_pos
  have hfactor : ∀ k : Fin m,
      ‖(1 : ℂ) - (t : ℂ) * (c / (a - nc.ζ k))‖ =
        ‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖ := by
    intro k
    have hne : a - nc.ζ k ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (nc.hcrit k))
    have h1 : (1 : ℂ) - (t : ℂ) * (c / (a - nc.ζ k)) =
        ((a - nc.ζ k) - (t : ℂ) * c) / (a - nc.ζ k) := by
      field_simp [hne]
    rw [h1, norm_div]
  have hQ_pos : ∀ k : Fin m, 0 < ‖(a - nc.ζ k) - (t : ℂ) * c‖ := by
    intro k
    have htri : ‖a - nc.ζ k‖ ≤ ‖(a - nc.ζ k) - (t : ℂ) * c‖ + ‖(t : ℂ) * c‖ :=
      norm_le_norm_sub_add _ _
    have htc : ‖(t : ℂ) * c‖ ≤ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith only [ht1, hr_pos]
    linarith only [htri, htc, nc.hcrit k, hr_hi]
  have hpt : ∀ k : Fin m,
      Real.log (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖) ≤
        t * (‖nc.ζ k - nc.b‖ - 1) - (49 / 100 : ℝ) * r ^ 2 * min (t ^ 2) (t * (1 - t)) := by
    intro k
    set d : ℝ := ‖a - nc.ζ k‖
    set e : ℝ := ‖nc.ζ k - nc.b‖
    set Q : ℝ := ‖(a - nc.ζ k) - (t : ℂ) * c‖
    have hd : 1 < d := nc.hcrit k
    have hlo : d - r ≤ e := by
      have h1 : d ≤ e + r := by
        calc d = ‖(a - nc.b) - (nc.ζ k - nc.b)‖ := by dsimp [d]; congr 1; ring
          _ ≤ ‖a - nc.b‖ + ‖nc.ζ k - nc.b‖ := norm_sub_le _ _
          _ = r + e := rfl
          _ = e + r := add_comm r e
      linarith only [h1]
    have hhi : e ≤ d + r := by
      calc e = ‖(nc.ζ k - a) + (a - nc.b)‖ := by dsimp [e]; congr 1; ring
        _ ≤ ‖nc.ζ k - a‖ + ‖a - nc.b‖ := norm_add_le _ _
        _ = d + r := by rw [norm_sub_rev]
    have hgeom : Q ^ 2 = (1 - t) * d ^ 2 + t * e ^ 2 - t * (1 - t) * r ^ 2 := by
      have he_eq : e = ‖(a - nc.ζ k) - c‖ := by
        dsimp [e, a, c]
        rw [norm_sub_rev]
        congr 1; ring
      dsimp [Q, d, r]
      rw [he_eq]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    exact small_offset_log_chord hr_pos hr_hi hd (norm_nonneg _) (hQ_pos k) ht0 ht1 hlo hhi hgeom
  rw [Complex.norm_prod]
  simp_rw [hfactor]
  have hprod_pos : ∀ k : Fin m, 0 < ‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖ := fun k =>
    div_pos (hQ_pos k) (lt_trans zero_lt_one (nc.hcrit k))
  have hlog_prod : Real.log (∏ k : Fin m, (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖)) ≤
      -(49 / 100 : ℝ) * ((m : ℝ) * r ^ 2) * min (t ^ 2) (t * (1 - t)) := by
    rw [Real.log_prod fun k _ => (hprod_pos k).ne']
    calc ∑ k : Fin m, Real.log (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖)
        ≤ ∑ k : Fin m, (t * (‖nc.ζ k - nc.b‖ - 1) -
            (49 / 100 : ℝ) * r ^ 2 * min (t ^ 2) (t * (1 - t))) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = t * ((∑ k : Fin m, ‖nc.ζ k - nc.b‖) - (m : ℝ)) -
            (49 / 100 : ℝ) * ((m : ℝ) * r ^ 2) * min (t ^ 2) (t * (1 - t)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
            mul_one]
          ring
      _ ≤ -(49 / 100 : ℝ) * ((m : ℝ) * r ^ 2) * min (t ^ 2) (t * (1 - t)) := by
          have h1 : t * ((∑ k : Fin m, ‖nc.ζ k - nc.b‖) - (m : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr nc.majorization)
          linarith only [h1]
  have hprod_tot_pos : 0 < ∏ k : Fin m, (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖) :=
    Finset.prod_pos fun k _ => hprod_pos k
  calc ∏ k : Fin m, (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖)
      = Real.exp (Real.log (∏ k : Fin m, (‖(a - nc.ζ k) - (t : ℂ) * c‖ / ‖a - nc.ζ k‖))) :=
        (Real.exp_log hprod_tot_pos).symm
    _ ≤ Real.exp (-(49 / 100 : ℝ) * ((m : ℝ) * r ^ 2) * min (t ^ 2) (t * (1 - t))) :=
        Real.exp_le_exp.mpr hlog_prod

/-- Derivative, Lipschitz, and quadratic Taylor bounds for the rational logarithmic
    derivative `W(t)` and product `F(t)` on `[0, 1]` when `r₁ ≤ 1/2000`. -/
theorem small_offset_W_bounds {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    let v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
    let F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
    let W : ℝ → ℂ := fun t => ∑ k : Fin m, v k / ((1 : ℂ) - (t : ℂ) * v k)
    let W' : ℝ → ℂ := fun t => ∑ k : Fin m, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2
    let Z : ℂ := ∑ k : Fin m, v k
    let Γ : ℂ := ∑ k : Fin m, v k ^ 2
    let R2 : ℝ := ∑ k : Fin m, ‖v k‖ ^ 2
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      HasDerivAt F (-W t * F t) t ∧
      HasDerivAt W (W' t) t ∧
      ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R2 * t ∧
      ‖W' t‖ ≤ (1002 / 1000 : ℝ) * R2 ∧
      ‖W 1 - W t‖ ≤ (1002 / 1000 : ℝ) * R2 * (1 - t)) ∧
    ‖W 1 - Z - Γ‖ ≤ (501 / 1000000 : ℝ) * R2 := by
  dsimp only
  set v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set W : ℝ → ℂ := fun t => ∑ k : Fin m, v k / ((1 : ℂ) - (t : ℂ) * v k)
  set W' : ℝ → ℂ := fun t => ∑ k : Fin m, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2
  set Z : ℂ := ∑ k : Fin m, v k
  set Γ : ℂ := ∑ k : Fin m, v k ^ 2
  set R2 : ℝ := ∑ k : Fin m, ‖v k‖ ^ 2
  have hr_pos : 0 < ‖nc.z 0 - nc.b‖ := nc.r_pos
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ ‖nc.z 0 - nc.b‖ := by
    intro k
    dsimp [v]
    rw [norm_div]
    exact div_le_self hr_pos.le (nc.hcrit k).le
  have hv_small : ∀ k : Fin m, ‖v k‖ ≤ (1 / 2000 : ℝ) := fun k => (hv_le k).trans hr_hi
  have hden_ge : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k : Fin m,
      (1999 / 2000 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ := by
    intro t ht0 ht1 k
    have htv : ‖(t : ℂ) * v k‖ ≤ (1 / 2000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith only [ht1, hv_small k, norm_nonneg (v k)]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ :=
      norm_le_norm_sub_add _ _
    rw [norm_one] at htri
    linarith only [htri, htv]
  have hden_ne : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ k : Fin m,
      (1 : ℂ) - (t : ℂ) * v k ≠ 0 := by
    intro t ht0 ht1 k h0
    have h := hden_ge t ht0 ht1 k
    rw [h0, norm_zero] at h
    norm_num at h
  have hden1_ge : ∀ k : Fin m, (1999 / 2000 : ℝ) ≤ ‖(1 : ℂ) - v k‖ := by
    intro k
    simpa only [Complex.ofReal_one, one_mul] using hden_ge 1 zero_le_one le_rfl k
  have hden1_ne : ∀ k : Fin m, (1 : ℂ) - v k ≠ 0 := by
    intro k
    simpa only [Complex.ofReal_one, one_mul] using hden_ne 1 zero_le_one le_rfl k
  refine ⟨fun t ht0 ht1 => ?_, ?_⟩
  · have hF_deriv : HasDerivAt F (-W t * F t) t :=
      hasDerivAt_prod_one_sub Finset.univ v t (fun k _ => hden_ne t ht0 ht1 k)
    have hrt : ‖nc.z 0 - nc.b‖ * t ≤ (1 / 2 : ℝ) := by nlinarith only [hr_pos, hr_hi, ht0, ht1]
    have hW_deriv : HasDerivAt W (W' t) t :=
      (rational_log_deriv_bounds Finset.univ v ‖nc.z 0 - nc.b‖ t hr_pos.le ht0 hrt
        (fun k _ => hv_le k)).1
    have hWtZ : ‖W t - Z‖ ≤ (1001 / 1000 : ℝ) * R2 * t := by
      have hdiff : W t - Z = ∑ k : Fin m, (t : ℂ) * v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) := by
        dsimp [W, Z]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne := hden_ne t ht0 ht1 k
        rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
      rw [hdiff]
      calc ‖∑ k : Fin m, (t : ℂ) * v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k)‖
          ≤ ∑ k : Fin m, ‖(t : ℂ) * v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, ((1001 / 1000 : ℝ) * ‖v k‖ ^ 2 * t) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow]
            have hdg := hden_ge t ht0 ht1 k
            rw [div_le_iff₀ (by linarith only [hdg])]
            have hnn : 0 ≤ ‖v k‖ ^ 2 * t := by positivity
            nlinarith only [hdg, hnn]
        _ = (1001 / 1000 : ℝ) * R2 * t := by
            dsimp [R2]
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hW'_bd : ‖W' t‖ ≤ (1002 / 1000 : ℝ) * R2 := by
      dsimp [W']
      calc ‖∑ k : Fin m, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2‖
          ≤ ∑ k : Fin m, ‖v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin m, ((1002 / 1000 : ℝ) * ‖v k‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_div, norm_pow, norm_pow]
            have hdg := hden_ge t ht0 ht1 k
            have hdg2 : (1999 / 2000 : ℝ) ^ 2 ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 := by
              nlinarith only [hdg]
            rw [div_le_iff₀ (by linarith only [hdg2])]
            nlinarith only [hdg2, sq_nonneg ‖v k‖]
        _ = (1002 / 1000 : ℝ) * R2 := by dsimp [R2]; rw [← Finset.mul_sum]
    have hW1t : ‖W 1 - W t‖ ≤ (1002 / 1000 : ℝ) * R2 * (1 - t) := by
      have hdiff : W 1 - W t = ∑ k : Fin m,
          ((1 - t : ℝ) : ℂ) * v k ^ 2 / (((1 : ℂ) - v k) * ((1 : ℂ) - (t : ℂ) * v k)) := by
        dsimp [W]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne1 := hden1_ne k
        have hnet := hden_ne t ht0 ht1 k
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_sub]
        rw [div_sub_div _ _ hne1 hnet]
        congr 1; ring
      rw [hdiff]
      calc ‖∑ k : Fin m,
              ((1 - t : ℝ) : ℂ) * v k ^ 2 / (((1 : ℂ) - v k) * ((1 : ℂ) - (t : ℂ) * v k))‖
          ≤ ∑ k : Fin m,
              ‖((1 - t : ℝ) : ℂ) * v k ^ 2 / (((1 : ℂ) - v k) * ((1 : ℂ) - (t : ℂ) * v k))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k : Fin m, ((1002 / 1000 : ℝ) * ‖v k‖ ^ 2 * (1 - t)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_div, norm_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr ht1), norm_pow]
            have hdg1 := hden1_ge k
            have hdgt := hden_ge t ht0 ht1 k
            have hprod_ge : (1999 / 2000 : ℝ) ^ 2 ≤
                ‖(1 : ℂ) - v k‖ * ‖(1 : ℂ) - (t : ℂ) * v k‖ := by
              nlinarith only [hdg1, hdgt]
            rw [div_le_iff₀ (by linarith only [hprod_ge])]
            have hnn : 0 ≤ ‖v k‖ ^ 2 * (1 - t) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht1)
            nlinarith only [hprod_ge, hnn]
        _ = (1002 / 1000 : ℝ) * R2 * (1 - t) := by
            dsimp [R2]; rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact ⟨hF_deriv, hW_deriv, hWtZ, hW'_bd, hW1t⟩
  · have hdiff : W 1 - Z - Γ = ∑ k : Fin m, v k ^ 3 / ((1 : ℂ) - v k) := by
      dsimp [W, Z, Γ]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne1 := hden1_ne k
      simp only [one_mul]
      rw [eq_div_iff hne1, sub_mul, sub_mul, div_mul_cancel₀ _ hne1]; ring
    rw [hdiff]
    calc ‖∑ k : Fin m, v k ^ 3 / ((1 : ℂ) - v k)‖
        ≤ ∑ k : Fin m, ‖v k ^ 3 / ((1 : ℂ) - v k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin m, ((501 / 1000000 : ℝ) * ‖v k‖ ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_div, norm_pow]
          have hdg1 := hden1_ge k
          rw [div_le_iff₀ (by linarith only [hdg1])]
          have hv3 : ‖v k‖ ^ 3 ≤ (1 / 2000 : ℝ) * ‖v k‖ ^ 2 := by
            have h1 : ‖v k‖ ^ 3 = ‖v k‖ * ‖v k‖ ^ 2 := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right (hv_small k) (sq_nonneg _)
          nlinarith only [hdg1, hv3, sq_nonneg ‖v k‖]
      _ = (501 / 1000000 : ℝ) * R2 := by dsimp [R2]; rw [← Finset.mul_sum]

end SmallOffsetNormalized

#print axioms small_offset_geom_and_proj
#print axioms small_offset_t53
#print axioms small_offset_21g
#print axioms small_offset_W_bounds

/-! ## Section 4 End-to-End Closure (`thm:t54`) and Unconditional Main Theorem (`thm:main`) -/

section SmallOffsetClosureAndMain

/-- Elementary quadratic log-product bound for `F(t) = ∏ (1 - t v_k)` on `[0, 1]`
    when `r₁ ≤ 1/2000`: `‖F(t)‖ ≤ exp(-Re(Z) * t + R² * t² / 2)` where `R² = m * r₁²`. -/
theorem small_offset_log_quad_bound {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
    let Z : ℂ := ∑ k : Fin m, v k
    ‖∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)‖ ≤
      Real.exp (-Z.re * t + ((m : ℝ) * ‖nc.z 0 - nc.b‖ ^ 2) * t ^ 2 / 2) := by
  dsimp only
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set v : Fin m → ℂ := fun k => c / (nc.z 0 - nc.ζ k)
  set Z : ℂ := ∑ k : Fin m, v k
  have hr_pos : 0 < r := nc.r_pos
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v]
    rw [norm_div]
    exact div_le_self hr_pos.le (nc.hcrit k).le
  have hfac_pos : ∀ k : Fin m, 0 < ‖(1 : ℂ) - (t : ℂ) * v k‖ := fun k => by
    have htv : ‖(t : ℂ) * v k‖ ≤ (1 / 2000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      nlinarith only [ht1, hv_le k, hr_hi, norm_nonneg (v k)]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ :=
      norm_le_norm_sub_add _ _
    rw [norm_one] at htri
    linarith only [htri, htv]
  have hpt : ∀ k : Fin m,
      Real.log ‖(1 : ℂ) - (t : ℂ) * v k‖ ≤ -(v k).re * t + ‖v k‖ ^ 2 * t ^ 2 / 2 := fun k => by
    have hsq : ‖(1 : ℂ) - (t : ℂ) * v k‖ ^ 2 =
        1 - 2 * t * (v k).re + t ^ 2 * ‖v k‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hlog2 := Real.log_le_sub_one_of_pos (sq_pos_of_pos (hfac_pos k))
    rw [Real.log_pow, Nat.cast_ofNat, hsq] at hlog2
    linarith only [hlog2]
  have hR2_le : ∑ k : Fin m, ‖v k‖ ^ 2 ≤ (m : ℝ) * r ^ 2 := by
    calc ∑ k : Fin m, ‖v k‖ ^ 2
        ≤ ∑ _k : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hv_le k) 2
      _ = (m : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Complex.norm_prod]
  have hprod_pos : 0 < ∏ k : Fin m, ‖(1 : ℂ) - (t : ℂ) * v k‖ :=
    Finset.prod_pos fun k _ => hfac_pos k
  rw [← Real.exp_log hprod_pos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod fun k _ => (hfac_pos k).ne']
  calc ∑ k : Fin m, Real.log ‖(1 : ℂ) - (t : ℂ) * v k‖
      ≤ ∑ k : Fin m, (-(v k).re * t + ‖v k‖ ^ 2 * t ^ 2 / 2) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = -Z.re * t + (∑ k : Fin m, ‖v k‖ ^ 2) * t ^ 2 / 2 := by
        dsimp [Z]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul,
          Finset.sum_neg_distrib, Complex.re_sum]
    _ ≤ -Z.re * t + ((m : ℝ) * r ^ 2) * t ^ 2 / 2 := by
        have hnn : 0 ≤ t ^ 2 / 2 := by positivity
        nlinarith only [hR2_le, hnn]

/-- Jensen lower bound `s ≥ (1 + r₁)⁻² ≥ 0.999` for `r₁ ≤ 1/2000`. -/
theorem small_offset_s_lower {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    (999 / 1000 : ℝ) ≤ (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ) := by
  set r : ℝ := ‖nc.z 0 - nc.b‖
  have hr_pos : 0 < r := nc.r_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  set x₀ : ℝ := 1 + r
  have hx0_pos : 0 < x₀ := by linarith only [hr_pos]
  have hsum_d : ∑ k : Fin m, ‖nc.z 0 - nc.ζ k‖ ≤ (m : ℝ) * x₀ := by
    calc ∑ k : Fin m, ‖nc.z 0 - nc.ζ k‖
        ≤ ∑ k : Fin m, (‖nc.ζ k - nc.b‖ + r) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have heq : nc.z 0 - nc.ζ k = (nc.z 0 - nc.b) - (nc.ζ k - nc.b) := by ring
          rw [heq]
          have h := norm_sub_le (nc.z 0 - nc.b) (nc.ζ k - nc.b)
          linarith only [h]
      _ = (∑ k : Fin m, ‖nc.ζ k - nc.b‖) + (m : ℝ) * r := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (m : ℝ) + (m : ℝ) * r := by linarith only [nc.majorization]
      _ = (m : ℝ) * x₀ := by dsimp [x₀]; ring
  have hpt : ∀ k : Fin m,
      3 / x₀ ^ 2 - 2 * ‖nc.z 0 - nc.ζ k‖ / x₀ ^ 3 ≤ ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2 := fun k => by
    set d : ℝ := ‖nc.z 0 - nc.ζ k‖
    have hd_pos : 0 < d := lt_trans zero_lt_one (nc.hcrit k)
    rw [norm_inv, inv_pow, ← one_div]
    have hpoly : 0 ≤ (d - x₀) ^ 2 * (2 * d + x₀) := by positivity
    have hnum : (3 * x₀ - 2 * d) * d ^ 2 ≤ x₀ ^ 3 := by nlinarith only [hpoly]
    have hmul : 0 < x₀ ^ 3 * d ^ 2 := by positivity
    rw [show 3 / x₀ ^ 2 - 2 * d / x₀ ^ 3 = (3 * x₀ - 2 * d) / x₀ ^ 3 by
      field_simp [hx0_pos.ne']]
    rw [div_le_div_iff₀ (pow_pos hx0_pos 3) (sq_pos_of_pos hd_pos)]
    linarith only [hnum]
  have hsum_inv : (m : ℝ) / x₀ ^ 2 ≤ ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2 := by
    calc (m : ℝ) / x₀ ^ 2
        = (m : ℝ) * (3 / x₀ ^ 2) - 2 * ((m : ℝ) * x₀) / x₀ ^ 3 := by
          field_simp [hx0_pos.ne']; ring
      _ ≤ (m : ℝ) * (3 / x₀ ^ 2) - 2 * (∑ k : Fin m, ‖nc.z 0 - nc.ζ k‖) / x₀ ^ 3 := by
          have hdiv : 2 * (∑ k : Fin m, ‖nc.z 0 - nc.ζ k‖) / x₀ ^ 3 ≤
              2 * ((m : ℝ) * x₀) / x₀ ^ 3 :=
            div_le_div_of_nonneg_right (by linarith only [hsum_d]) (by positivity)
          linarith only [hdiv]
      _ = ∑ k : Fin m, (3 / x₀ ^ 2 - 2 * ‖nc.z 0 - nc.ζ k‖ / x₀ ^ 3) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2 := Finset.sum_le_sum fun k _ => hpt k
  have hs_ge : 1 / x₀ ^ 2 ≤ (∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc 1 / x₀ ^ 2 * (m : ℝ) = (m : ℝ) / x₀ ^ 2 := by ring
      _ ≤ ∑ k : Fin m, ‖(nc.z 0 - nc.ζ k)⁻¹‖ ^ 2 := hsum_inv
  have hnum : (999 / 1000 : ℝ) ≤ 1 / x₀ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx0_pos)]
    have hx0_hi : x₀ ≤ (2001 / 2000 : ℝ) := by dsimp [x₀]; linarith only [hr_hi]
    nlinarith only [hx0_pos, hx0_hi]
  exact hnum.trans hs_ge

/-- Lower bound on `Re(Γ) = Re(∑ v_k²)` for `r₁ ≤ 1/2000`:
    `∑ ‖v_k‖² - 4.002 * Re(Z) ≤ Re(Γ)`. -/
theorem small_offset_gamma_re_lower {m : ℕ} (nc : NormalizedCounterexample m)
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    let v : Fin m → ℂ := fun k => (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)
    (∑ k : Fin m, ‖v k‖ ^ 2) - (4002 / 1000 : ℝ) * (∑ k : Fin m, v k).re ≤
      (∑ k : Fin m, v k ^ 2).re := by
  dsimp only
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set v : Fin m → ℂ := fun k => c / (nc.z 0 - nc.ζ k)
  have hr_pos : 0 < r := nc.r_pos
  have h1r : 1 + r ≤ (2001 / 2000 : ℝ) := by linarith only [hr_hi]
  have hL_le : ∀ k : Fin m, ‖(1 : ℂ) - v k‖ ≤ ‖nc.ζ k - nc.b‖ := fun k => by
    have hne : nc.z 0 - nc.ζ k ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (nc.hcrit k))
    have h1 : (1 : ℂ) - v k = (nc.b - nc.ζ k) / (nc.z 0 - nc.ζ k) := by
      dsimp [v, c]; field_simp [hne]; ring
    rw [h1, norm_div, norm_sub_rev]
    exact div_le_self (norm_nonneg _) (nc.hcrit k).le
  have hsum_L : ∑ k : Fin m, ‖(1 : ℂ) - v k‖ ≤ (m : ℝ) :=
    (Finset.sum_le_sum fun k _ => hL_le k).trans nc.majorization
  have hpt : ∀ k : Fin m,
      ‖v k‖ ^ 2 - 4 * (1 + r) * (‖(1 : ℂ) - v k‖ - 1 + (v k).re) ≤ (v k ^ 2).re := fun k => by
    set L : ℝ := ‖(1 : ℂ) - v k‖
    have hv_le : ‖v k‖ ≤ r := by
      dsimp [v]; rw [norm_div]; exact div_le_self hr_pos.le (nc.hcrit k).le
    have hL_ge_re : 1 - (v k).re ≤ L := by
      have h := Complex.re_le_norm ((1 : ℂ) - v k)
      simpa only [Complex.sub_re, Complex.one_re] using h
    have hL_le_1r : L ≤ 1 + r := by
      have h := norm_sub_le (1 : ℂ) (v k)
      rw [norm_one] at h
      linarith only [h, hv_le]
    have hre_ge : -(r : ℝ) ≤ (v k).re := by
      have h := Complex.abs_re_le_norm (v k)
      linarith only [(abs_le.mp h).1, hv_le]
    have hL_sq : L ^ 2 = (1 - (v k).re) ^ 2 + (v k).im ^ 2 := by
      dsimp [L]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    have him2 : (v k).im ^ 2 ≤ 2 * (1 + r) * (L - 1 + (v k).re) := by
      calc (v k).im ^ 2 = (L + 1 - (v k).re) * (L - 1 + (v k).re) := by linarith only [hL_sq]
        _ ≤ (2 * (1 + r)) * (L - 1 + (v k).re) :=
          mul_le_mul_of_nonneg_right (by linarith only [hL_le_1r, hre_ge]) (by linarith only [hL_ge_re])
    have hv2_re : (v k ^ 2).re = ‖v k‖ ^ 2 - 2 * (v k).im ^ 2 := by
      rw [pow_two, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; ring
    linarith only [him2, hv2_re]
  have hsum_v : ∑ k : Fin m, (‖v k‖ ^ 2 - 4 * (1 + r) * (‖(1 : ℂ) - v k‖ - 1 + (v k).re)) ≤
      (∑ k : Fin m, v k ^ 2).re := by
    rw [Complex.re_sum]
    exact Finset.sum_le_sum fun k _ => hpt k
  have hLHS_eq : ∑ k : Fin m, (‖v k‖ ^ 2 - 4 * (1 + r) * (‖(1 : ℂ) - v k‖ - 1 + (v k).re)) =
      (∑ k : Fin m, ‖v k‖ ^ 2) - 4 * (1 + r) * ((∑ k : Fin m, ‖(1 : ℂ) - v k‖) - (m : ℝ)) -
        4 * (1 + r) * (∑ k : Fin m, v k).re := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.re_sum]
    ring
  rw [hLHS_eq] at hsum_v
  have hZre_nn : 0 ≤ (∑ k : Fin m, v k).re := by
    have hproj := small_offset_geom_and_proj nc hr_hi
    dsimp only at hproj
    have hZ_eq : ∑ k : Fin m, v k = ∑ k : Fin m, c * (nc.z 0 - nc.ζ k)⁻¹ :=
      Finset.sum_congr rfl fun k _ => div_eq_mul_inv _ _
    rw [hZ_eq]
    have hpos : 0 ≤ (9989 / 10000 : ℝ) * (m : ℝ) * r * ((c * nc.z 0).re / r) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hα_nn : 0 ≤ (c * nc.z 0).re / r := hproj.1.le
      positivity
    linarith only [hproj.2.2.2.2, hpos]
  have hLterm : 4 * (1 + r) * ((∑ k : Fin m, ‖(1 : ℂ) - v k‖) - (m : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [hr_pos]) (sub_nonpos.mpr hsum_L)
  have h4r : 4 * (1 + r) * (∑ k : Fin m, v k).re ≤ (4002 / 1000 : ℝ) * (∑ k : Fin m, v k).re :=
    mul_le_mul_of_nonneg_right (by linarith only [hr_hi]) hZre_nn
  linarith only [hsum_v, hLterm, h4r]

set_option maxHeartbeats 800000 in
private theorem thm_small_case2b {m : ℕ} {v : Fin m → ℂ} {r R R2 : ℝ}
    {Z Γ γ I : ℂ} {F W : ℝ → ℂ}
    (hr_pos : 0 < r) (hr_hi : r ≤ (1 / 2000 : ℝ))
    (hR_pos : 0 < R) (hR80 : (80 : ℝ) ≤ R)
    (hR2_eq_sum : R2 = ∑ k : Fin m, ‖v k‖ ^ 2) (hR2_le : R2 ≤ R ^ 2)
    (hv_le : ∀ k : Fin m, ‖v k‖ ≤ r)
    (hF_def : F = fun t : ℝ => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k))
    (hZ_def : Z = ∑ k : Fin m, v k) (hΓ_def : Γ = ∑ k : Fin m, v k ^ 2)
    (hγ_def : γ = Γ / (R : ℂ) ^ 2)
    (hZre_nn : 0 ≤ Z.re) (hZ10 : ‖Z‖ < 10 * R)
    (hγ_re : (599 / 1000 : ℝ) ≤ γ.re) (hγ_norm : ‖γ‖ ≤ 1)
    (hW1_ge_R2 : (598 / 1000 : ℝ) * R ^ 2 ≤ ‖W 1‖)
    (hF_cont : Continuous F)
    (hF_bd_05 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
      ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * t ^ 2))
    (hF_bd_58 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 5 : ℝ),
      ‖F t‖ ≤ Real.exp (-(784 / 10000 : ℝ) * R ^ 2))
    (htail_ibp : ‖W 1 * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t)‖ ≤
      ‖F (4 / 5 : ℝ)‖ + ‖F 1‖ + (653 / 100 : ℝ) / R ^ 2)
    (hF45_lt : ‖F (4 / 5 : ℝ)‖ ≤ (1 / 1000000 : ℝ))
    (hF1_lt : ‖F 1‖ ≤ (1 / 1000000 : ℝ))
    (h653 : (653 / 100 : ℝ) / R ^ 2 ≤ (11 / 10000 : ℝ))
    (hsplit_I : I = (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) +
      (∫ t : ℝ in (4 / 5 : ℝ)..1, F t))
    (hRI_lt : R * ‖I‖ < (1 / 1000000 : ℝ)) : False := by
  let E : ℝ → ℂ := fun t => ∑ k : Fin m,
    (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k + ((t : ℂ) * v k) ^ 2 / 2)
  have hF_form : ∀ t ∈ Set.Icc (0 : ℝ) (6 / R),
      F t = Complex.exp (-Z * (t : ℂ) - γ * (R : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2 + E t) := by
    intro t ht
    have hγR2 : γ * (R : ℂ) ^ 2 = Γ := by
      rw [hγ_def]
      have hRC : (R : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR_pos.ne')
      exact div_mul_cancel₀ Γ hRC
    rw [hγR2]
    have hfac : ∀ k : Fin m, (1 : ℂ) - (t : ℂ) * v k =
        Complex.exp (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
          (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
            ((t : ℂ) * v k) ^ 2 / 2)) := fun k => by
      have htv : ‖(t : ℂ) * v k‖ < 1 := by
        have ht1 : t ≤ 1 := by
          have h6 : 6 / R ≤ 1 := by rw [div_le_one hR_pos]; linarith only [hR80]
          exact ht.2.trans h6
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith only [ht1, hv_le k, hr_hi, norm_nonneg (v k)]
      simpa only [neg_mul] using (complex_log_one_sub_cubic htv).1
    rw [hF_def, hZ_def, hΓ_def]
    dsimp [E]
    calc ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
        = ∏ k : Fin m, Complex.exp (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
            (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2)) := Finset.prod_congr rfl fun k _ => hfac k
      _ = Complex.exp (∑ k : Fin m, (-(t : ℂ) * v k - ((t : ℂ) * v k) ^ 2 / 2 +
            (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2))) := (Complex.exp_sum _ _).symm
      _ = Complex.exp (-(∑ k : Fin m, v k) * (t : ℂ) -
            (∑ k : Fin m, v k ^ 2) * (t : ℂ) ^ 2 / 2 +
            ∑ k : Fin m, (Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2)) := by
          congr 1
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hsq_sum : ∑ k : Fin m, ((t : ℂ) * v k) ^ 2 / 2 =
              (∑ k : Fin m, v k ^ 2) * (t : ℂ) ^ 2 / 2 := by
            rw [← Finset.sum_div, Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [hsq_sum]; ring
  have hE_bd : ∀ t ∈ Set.Icc (0 : ℝ) (6 / R),
      ‖E t‖ ≤ (209 / 100000000 : ℝ) * (R * t) ^ 3 := by
    intro t ht
    have ht1 : t ≤ 1 := by
      have h6 : 6 / R ≤ 1 := by rw [div_le_one hR_pos]; linarith only [hR80]
      exact ht.2.trans h6
    have h1 : ‖E t‖ ≤ ∑ k : Fin m, ‖Complex.log ((1 : ℂ) - (t : ℂ) * v k) +
        (t : ℂ) * v k + ((t : ℂ) * v k) ^ 2 / 2‖ := norm_sum_le _ _
    have hpt : ∀ k : Fin m,
        ‖Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
          ((t : ℂ) * v k) ^ 2 / 2‖ ≤
        (209 / 100000000 : ℝ) * R * t ^ 3 * ‖v k‖ ^ 2 := fun k => by
      have htv : ‖(t : ℂ) * v k‖ ≤ r * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        simpa only [mul_comm r t] using mul_le_mul_of_nonneg_left (hv_le k) ht.1
      have htv_lt : ‖(t : ℂ) * v k‖ < 1 := by nlinarith only [htv, ht1, hr_hi, hr_pos]
      have hc3 := (complex_log_one_sub_cubic htv_lt).2
      have hden : (1999 / 2000 : ℝ) ≤ 1 - ‖(t : ℂ) * v k‖ := by
        nlinarith only [htv, ht1, hr_hi, hr_pos]
      have hcub : ‖(t : ℂ) * v k‖ ^ 3 ≤ r * t ^ 3 * ‖v k‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
        have hvk3 : ‖v k‖ ^ 3 ≤ r * ‖v k‖ ^ 2 := by
          have h3 : ‖v k‖ ^ 3 = ‖v k‖ * ‖v k‖ ^ 2 := by ring
          rw [h3]; exact mul_le_mul_of_nonneg_right (hv_le k) (sq_nonneg _)
        have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht.1 3
        nlinarith only [hvk3, ht3_nn]
      have hcoef : r / (3 * (1999 / 2000 : ℝ)) ≤ (209 / 100000000 : ℝ) * R := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith only [hr_hi, hR80]
      have ht0 : 0 ≤ t := ht.1
      have hnum_nn : 0 ≤ r * t ^ 3 * ‖v k‖ ^ 2 :=
        mul_nonneg (mul_nonneg hr_pos.le (pow_nonneg ht0 3)) (sq_nonneg _)
      have hprod_nn : 0 ≤ t ^ 3 * ‖v k‖ ^ 2 :=
        mul_nonneg (pow_nonneg ht0 3) (sq_nonneg _)
      calc ‖Complex.log ((1 : ℂ) - (t : ℂ) * v k) + (t : ℂ) * v k +
              ((t : ℂ) * v k) ^ 2 / 2‖
          ≤ ‖(t : ℂ) * v k‖ ^ 3 / (3 * (1 - ‖(t : ℂ) * v k‖)) := hc3
        _ ≤ (r * t ^ 3 * ‖v k‖ ^ 2) / (3 * (1999 / 2000 : ℝ)) :=
            div_le_div₀ hnum_nn hcub (by norm_num) (by linarith only [hden])
        _ = (r / (3 * (1999 / 2000 : ℝ))) * (t ^ 3 * ‖v k‖ ^ 2) := by ring
        _ ≤ ((209 / 100000000 : ℝ) * R) * (t ^ 3 * ‖v k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hprod_nn
        _ = (209 / 100000000 : ℝ) * R * t ^ 3 * ‖v k‖ ^ 2 := by ring
    have hcoeff_nn : 0 ≤ (209 / 100000000 : ℝ) * R * t ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) (pow_nonneg ht.1 3)
    calc ‖E t‖
        ≤ ∑ k : Fin m, ((209 / 100000000 : ℝ) * R * t ^ 3 * ‖v k‖ ^ 2) :=
          h1.trans (Finset.sum_le_sum fun k _ => hpt k)
      _ = (209 / 100000000 : ℝ) * R * t ^ 3 * R2 := by rw [hR2_eq_sum, ← Finset.mul_sum]
      _ ≤ (209 / 100000000 : ℝ) * R * t ^ 3 * R ^ 2 :=
          mul_le_mul_of_nonneg_left hR2_le hcoeff_nn
      _ = (209 / 100000000 : ℝ) * (R * t) ^ 3 := by ring
  have hmain2b := t54_case2_bounded_z_main (F := F) (E := E) (Z := Z) (γ := γ) (R := R)
    hR80 hZre_nn hγ_re hF_cont.continuousOn hF_form hE_bd
    (fun t ht => hF_bd_05 t ⟨le_trans (by positivity) ht.1, ht.2⟩) hF_bd_58
  have htail2b : R * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ ≤ (3 / 100000 : ℝ) := by
    rw [norm_mul] at htail_ibp
    have hmul : (598 / 1000 : ℝ) * R * (R * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖) ≤
        ‖W 1‖ * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := by
      have hnn : 0 ≤ ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := norm_nonneg _
      have hsq : (598 / 1000 : ℝ) * R * (R * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖) =
          ((598 / 1000 : ℝ) * R ^ 2) * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := by ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hW1_ge_R2 hnn
    have h598R : (47 : ℝ) ≤ (598 / 1000 : ℝ) * R := by linarith only [hR80]
    have hRHS : ‖F (4 / 5 : ℝ)‖ + ‖F 1‖ + (653 / 100 : ℝ) / R ^ 2 ≤ (12 / 10000 : ℝ) := by
      linarith only [hF45_lt, hF1_lt, h653]
    have hnn : 0 ≤ R * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := by positivity
    nlinarith only [hmul, htail_ibp, hRHS, h598R, hnn]
  have hz_re : 0 ≤ (Z / (R : ℂ)).re := by
    rw [Complex.div_ofReal_re]; exact div_nonneg hZre_nn hR_pos.le
  have hz_norm : ‖Z / (R : ℂ)‖ ≤ 10 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_le_iff₀ hR_pos]
    linarith only [hZ10]
  have hgauss := lem_gaussian_complete hz_re hz_norm hγ_re hγ_norm
  set G6 : ℂ := ∫ u in (0 : ℝ)..6,
    Complex.exp (-(Z / (R : ℂ)) * (u : ℂ) - γ * (u : ℂ) ^ 2 / 2)
  have htri1 : ‖G6‖ ≤ ‖(R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t)‖ +
      ‖(R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - G6‖ := by
    have h := norm_sub_le ((R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t))
      ((R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - G6)
    simpa only [sub_sub_cancel] using h
  have htri2 : ‖(R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t)‖ ≤
      ‖(R : ℂ) * I‖ + ‖(R : ℂ) * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t)‖ := by
    have heq : (R : ℂ) * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) =
        (R : ℂ) * I - (R : ℂ) * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t) := by
      rw [hsplit_I]; ring
    rw [heq]
    exact norm_sub_le _ _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at htri1 htri2
  linarith only [hgauss, htri1, htri2, hmain2b, htail2b, hRI_lt]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- **Paper Theorem `thm:t54` (Complete Small-Offset Regime)**:
    No `NormalizedCounterexample m` exists with `0 < r₁ ≤ 1/2000` and `n = m + 1 ≥ 10^{3500}`. -/
theorem thm_small_normalized {m : ℕ} (nc : NormalizedCounterexample m)
    (hm_ge : (10 : ℝ) ^ 3500 ≤ ((m + 1 : ℕ) : ℝ))
    (hr_hi : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)) :
    False := by
  set a : ℂ := nc.z 0
  set c : ℂ := nc.z 0 - nc.b
  set r : ℝ := ‖c‖
  set α : ℝ := (c * a).re / r
  set q : Fin m → ℂ := fun k => (a - nc.ζ k)⁻¹
  set v : Fin m → ℂ := fun k => c / (a - nc.ζ k)
  set F : ℝ → ℂ := fun t => ∏ k : Fin m, ((1 : ℂ) - (t : ℂ) * v k)
  set W : ℝ → ℂ := fun t => ∑ k : Fin m, v k / ((1 : ℂ) - (t : ℂ) * v k)
  set W' : ℝ → ℂ := fun t => ∑ k : Fin m, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2
  set Z : ℂ := ∑ k : Fin m, v k
  set Γ : ℂ := ∑ k : Fin m, v k ^ 2
  set R2 : ℝ := ∑ k : Fin m, ‖v k‖ ^ 2
  set R : ℝ := r * Real.sqrt (m : ℝ)
  set s : ℝ := (∑ k : Fin m, ‖q k‖ ^ 2) / (m : ℝ)
  set μ : ℂ := (∑ k : Fin m, q k) / (m : ℂ)
  set I : ℂ := ∫ t : ℝ in (0 : ℝ)..1, F t
  have hr_pos : 0 < r := nc.r_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr nc.hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ge_big : (10 : ℝ) ^ 10 ≤ ((m + 1 : ℕ) : ℝ) :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 10 ≤ 3500)) hm_ge
  have hm_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have h10 : (10000 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
    linarith only [hm1_ge_big, hcast, h10]
  have hR_pos : 0 < R := mul_pos hr_pos (Real.sqrt_pos.mpr hm_pos)
  have hR_sq : R ^ 2 = (m : ℝ) * r ^ 2 := by
    dsimp [R]; rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
  have hR2_eq : R2 = s * R ^ 2 := by
    dsimp [R2, s, v, q]
    rw [hR_sq]
    have hnorm : ∀ k : Fin m, ‖c / (a - nc.ζ k)‖ ^ 2 = r ^ 2 * ‖(a - nc.ζ k)⁻¹‖ ^ 2 := fun k => by
      rw [div_eq_mul_inv, norm_mul, mul_pow]
    simp_rw [hnorm]
    rw [← Finset.mul_sum]
    field_simp [hm_pos.ne']
  have hs_le1 : s ≤ 1 := by
    dsimp [s]
    rw [div_le_one hm_pos]
    calc ∑ k : Fin m, ‖q k‖ ^ 2
        ≤ ∑ _k : Fin m, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          dsimp [q]; rw [norm_inv, inv_pow]
          exact inv_le_one_of_one_le₀ (by nlinarith only [nc.hcrit k])
      _ = (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hs_nn : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hm_pos.le
  have hR2_le : R2 ≤ R ^ 2 := by
    rw [hR2_eq]; nlinarith only [hs_le1, sq_nonneg R]
  have hv_le : ∀ k : Fin m, ‖v k‖ ≤ r := fun k => by
    dsimp [v]; rw [norm_div]; exact div_le_self hr_pos.le (nc.hcrit k).le
  have hZ_eq_cq : Z = ∑ k : Fin m, c * q k :=
    Finset.sum_congr rfl fun k _ => div_eq_mul_inv _ _
  have hproj := small_offset_geom_and_proj nc hr_hi
  dsimp only at hproj
  rw [← hZ_eq_cq] at hproj
  obtain ⟨hα_pos, hrb_le, h1ms, hμa, hZre_lo⟩ := hproj
  have hZre_nn : 0 ≤ Z.re := by
    have hpos : 0 ≤ (9989 / 10000 : ℝ) * (m : ℝ) * r * α := by positivity
    linarith only [hZre_lo, hpos]
  have hW_all := small_offset_W_bounds nc hr_hi
  dsimp only at hW_all
  obtain ⟨hW_t, hW1_tay⟩ := hW_all
  have hF0 : F 0 = 1 := by simp [F]
  have hW0 : W 0 = Z := by simp [W, Z]
  have hF_cont : Continuous F := by
    have hcont : ∀ T : Finset (Fin m),
        Continuous (fun t : ℝ => ∏ k ∈ T, ((1 : ℂ) - (t : ℂ) * v k)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert k s hk ih =>
        have hfun : (fun t : ℝ => ∏ j ∈ insert k s, ((1 : ℂ) - (t : ℂ) * v j)) =
            fun t : ℝ => ((1 : ℂ) - (t : ℂ) * v k) *
              ∏ j ∈ s, ((1 : ℂ) - (t : ℂ) * v j) := by
          ext t; exact Finset.prod_insert hk
        rw [hfun]
        exact (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).mul ih
    exact hcont Finset.univ
  have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin m, (1 : ℂ) - (t : ℂ) * v k ≠ 0 := by
    intro t ht k h0
    have htv : ‖(t : ℂ) * v k‖ ≤ (1 / 2000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith only [ht.2, hv_le k, hr_hi, norm_nonneg (v k)]
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - (t : ℂ) * v k‖ + ‖(t : ℂ) * v k‖ :=
      norm_le_norm_sub_add _ _
    rw [norm_one, h0, norm_zero] at htri
    linarith only [htri, htv]
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hW_t t ht.1 ht.2).2.1.continuousAt.continuousWithinAt
  have hW'_cont : ContinuousOn W' (Set.Icc (0 : ℝ) 1) := by
    have hcont : ∀ T : Finset (Fin m),
        ContinuousOn (fun t : ℝ => ∑ k ∈ T, v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2)
          (Set.Icc (0 : ℝ) 1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert k s hk ih =>
        have hfun : (fun t : ℝ => ∑ j ∈ insert k s, v j ^ 2 / ((1 : ℂ) - (t : ℂ) * v j) ^ 2) =
            fun t : ℝ => v k ^ 2 / ((1 : ℂ) - (t : ℂ) * v k) ^ 2 +
              ∑ j ∈ s, v j ^ 2 / ((1 : ℂ) - (t : ℂ) * v j) ^ 2 := by
          ext t; exact Finset.sum_insert hk
        rw [hfun]
        exact (continuousOn_const.div
          ((continuousOn_const.sub
            (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)).pow 2)
          (fun t ht => pow_ne_zero 2 (hden_ne t ht k))).add ih
    exact hcont Finset.univ
  have hF_quad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F t‖ ≤ Real.exp (-Z.re * t + R ^ 2 * t ^ 2 / 2) := by
    intro t ht
    have h := small_offset_log_quad_bound nc hr_hi ht.1 ht.2
    dsimp only at h
    rwa [← hR_sq] at h
  have hF_21g : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * min (t ^ 2) (t * (1 - t))) := by
    intro t ht
    have h := small_offset_21g nc hr_hi ht.1 ht.2
    rwa [← hR_sq] at h
  have hΓ_norm : ‖Γ‖ ≤ R ^ 2 := by
    calc ‖Γ‖ ≤ ∑ k : Fin m, ‖v k ^ 2‖ := norm_sum_le _ _
      _ = R2 := by simp_rw [norm_pow]; rfl
      _ ≤ R ^ 2 := hR2_le
  have hΓ_re_ge : s * R ^ 2 - (4002 / 1000 : ℝ) * Z.re ≤ Γ.re := by
    have h : R2 - (4002 / 1000 : ℝ) * Z.re ≤ Γ.re := small_offset_gamma_re_lower nc hr_hi
    rwa [hR2_eq] at h
  have hs_ge_999 : (999 / 1000 : ℝ) ≤ s := small_offset_s_lower nc hr_hi
  -- Bounds on `‖I‖`, `‖Z * I‖`, and `R * ‖I‖` from `nc.e7_integral_bound`
  have hI_le : ‖I‖ ≤ (272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have he7 := nc.e7_integral_bound
    have hs_rpow : s ^ ((m : ℝ) / 2) ≤ 1 := Real.rpow_le_one hs_nn hs_le1 (by positivity)
    have hexp_le : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) ≤ (272 / 100 : ℝ) := by
      have h1 : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by
          have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by positivity
          linarith only [hr_pos, hnn])
      linarith only [h1, Real.exp_one_lt_d9]
    have hprod : Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) * s ^ ((m : ℝ) / 2) ≤
        (272 / 100 : ℝ) := by
      have h0 : 0 ≤ s ^ ((m : ℝ) / 2) := Real.rpow_nonneg hs_nn _
      nlinarith only [hexp_le, hs_rpow, h0]
    have hinv_nn : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr hm1_pos.le
    have hstep := mul_le_mul_of_nonneg_left hprod hinv_nn
    have hstep' : ((m + 1 : ℕ) : ℝ)⁻¹ * Real.exp (1 - r - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) *
        s ^ ((m : ℝ) / 2) ≤ (272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [mul_assoc]
      exact hstep.trans_eq (by ring)
    exact he7.trans hstep'
  have hZ_norm_le : ‖Z‖ ≤ (m : ℝ) * r := by
    calc ‖Z‖ ≤ ∑ k : Fin m, ‖v k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin m, r := Finset.sum_le_sum fun k _ => hv_le k
      _ = (m : ℝ) * r := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZI_lt : ‖Z * I‖ < (2 / 1000 : ℝ) := by
    rw [norm_mul]
    have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : ‖Z‖ * ‖I‖ ≤ ((m : ℝ) * r) * ((272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul hZ_norm_le hI_le (norm_nonneg _) (by positivity)
    have h2 : ((m : ℝ) * r) * ((272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (272 / 100 : ℝ) * r := by
      rw [mul_div_assoc', div_le_iff₀ hm1_pos]
      have hnn : 0 ≤ (272 / 100 : ℝ) * r := by positivity
      nlinarith only [hm_le_m1, hnn]
    linarith only [h1, h2, hr_hi]
  have hRI_lt : R * ‖I‖ < (1 / 1000000 : ℝ) := by
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 10000 := by
      have hm1_ge : (10000 : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        have h10 : (10000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 10 := by norm_num
        exact h10.trans hm1_ge_big
      have hsq : (Real.sqrt (m : ℝ)) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) / 10000) ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le, div_pow]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000 ^ 2)]
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith only [hm_le, hm1_ge, hm1_pos]
      nlinarith only [hsq, Real.sqrt_nonneg (m : ℝ), hm1_pos]
    have h1 : R * ‖I‖ ≤ (r * Real.sqrt (m : ℝ)) * ((272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hI_le hR_pos.le
    have h2 : (r * Real.sqrt (m : ℝ)) * ((272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
        r * (272 / 100 : ℝ) / 10000 := by
      have h3 : Real.sqrt (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (1 / 10000 : ℝ) := by
        rw [div_le_iff₀ hm1_pos]
        linarith only [hsqrt_le]
      have heq : (r * Real.sqrt (m : ℝ)) * ((272 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          (r * (272 / 100 : ℝ)) * (Real.sqrt (m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
      rw [heq]
      have hnn : 0 ≤ r * (272 / 100 : ℝ) := by positivity
      nlinarith only [h3, hnn]
    linarith only [h1, h2, hr_hi]
  have hexp_cub : ∀ x : ℝ, 0 ≤ x → x ^ 3 / 6 ≤ Real.exp x := fun x hx => by
    have hsum := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    have hsq : 0 ≤ x ^ 2 / 2 := by positivity
    linarith only [hsum, hx, hsq]
  -- Split into Case 3 (`R < 80`), Case 1 (`R ≥ 80, A ≥ 0.1 R²`), Case 2 (`R ≥ 80, A < 0.1 R²`)
  by_cases hR80 : R < 80
  · -- **Case 3**: `R < 80`
    have hlog_gt : (8050 : ℝ) < Real.log ((m + 1 : ℕ) : ℝ) := by
      have he1 : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith only [Real.exp_one_lt_d9]
      have hpow23 : ((27183 / 10000 : ℝ) ^ 23) < (10 : ℝ) ^ 10 := by norm_num
      have hexp23 : Real.exp (23 : ℝ) < (10 : ℝ) ^ 10 := by
        have h1 : Real.exp (23 : ℝ) = (Real.exp 1) ^ 23 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        exact lt_trans (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)) hpow23
      have hlog_mono : (3500 : ℝ) * Real.log 10 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 3500) hm_ge
        rw [Real.log_pow] at h
        have h3500 : ((3500 : ℕ) : ℝ) = (3500 : ℝ) := by norm_num
        rw [h3500] at h
        exact h
      have hlog10 : (23 : ℝ) < 10 * Real.log 10 := by
        have h10 : ((10 : ℕ) : ℝ) * Real.log 10 = Real.log ((10 : ℝ) ^ 10) :=
          (Real.log_pow 10 10).symm
        push_cast at h10
        rw [h10, Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (10 : ℝ) ^ 10)]
        exact hexp23
      calc (8050 : ℝ) = 350 * 23 := by norm_num
        _ < 350 * (10 * Real.log 10) := by linarith only [hlog10]
        _ = 3500 * Real.log 10 := by ring
        _ ≤ Real.log ((m + 1 : ℕ) : ℝ) := hlog_mono
    have ht53 := small_offset_t53 nc hr_hi
    dsimp only at ht53
    have hR2_lt : (m : ℝ) * r ^ 2 < 6400 := by
      rw [← hR_sq]; nlinarith only [hR_pos, hR80]
    have hnrα : (4785 : ℝ) < ((m + 1 : ℕ) : ℝ) * r * α := by
      nlinarith only [hlog_gt, ht53, hr_pos, hR2_lt]
    have hmrα : (4780 : ℝ) < (m : ℝ) * r * α := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hratio : (999 / 1000 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        linarith only [hcast, hm_ge_1000]
      have hnn : 0 ≤ r * α := mul_nonneg hr_pos.le hα_pos.le
      have hmul : (999 / 1000 : ℝ) * (((m + 1 : ℕ) : ℝ) * r * α) ≤ (m : ℝ) * r * α := by
        nlinarith only [hratio, hnn]
      linarith only [hnrα, hmul]
    have hA_gt : (4774 : ℝ) < Z.re := by linarith only [hZre_lo, hmrα]
    have hcase3 := t54_case3_small_R (F := F) (W := W) (Z := Z) (R := R)
      hR_pos hR80 (by linarith only [hA_gt]) hF0
      (fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact (hW_t t ht.1 ht.2).1)
      (hF_cont.continuousOn)
      (by rwa [Set.uIcc_of_le zero_le_one])
      (fun t ht => le_trans (hW_t t ht.1 ht.2).2.2.1 (by
        have hnn : 0 ≤ (1001 / 1000 : ℝ) * t := mul_nonneg (by norm_num) ht.1
        nlinarith only [hR2_le, hnn]))
      (fun t ht => by
        have ht1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
        have ht_le_AR : t ≤ Z.re / R ^ 2 := le_trans ht.2 (min_le_right _ _)
        have hRt : R ^ 2 * t ≤ Z.re := by
          rwa [le_div_iff₀ (sq_pos_of_pos hR_pos), mul_comm] at ht_le_AR
        exact (hF_quad t ⟨ht.1, ht1⟩).trans (Real.exp_le_exp.mpr (by
          nlinarith only [hRt, ht.1])))
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans (le_min zero_le_one (div_nonneg hZre_nn (sq_nonneg R))) ht.1
        have hR2_lt6400 : R ^ 2 < 6400 := by nlinarith only [hR_pos, hR80]
        exact (hF_quad t ⟨ht0, ht.2⟩).trans (Real.exp_le_exp.mpr (by
          have h74 : (74 / 100 : ℝ) * R ^ 2 ≤ Z.re := by linarith only [hA_gt, hR2_lt6400]
          have ht2 : t ^ 2 ≤ t := by nlinarith only [ht0, ht.2]
          have h1 : R ^ 2 * t ^ 2 / 2 ≤ R ^ 2 * t / 2 := by nlinarith only [ht2, sq_nonneg R]
          have h2 : -Z.re * t ≤ -(74 / 100 : ℝ) * R ^ 2 * t := by nlinarith only [h74, ht0]
          linarith only [h1, h2])))
    have htri : (1 : ℝ) ≤ ‖Z * I‖ + ‖Z * I - 1‖ := by
      have h := norm_sub_le (Z * I) (Z * I - 1)
      simpa only [sub_sub_cancel, norm_one] using h
    linarith only [htri, hZI_lt, hcase3]
  · -- `R ≥ 80`
    push Not at hR80
    have hR2_ge : (6400 : ℝ) ≤ R ^ 2 := by nlinarith only [hR80]
    have hsplit_I : I = (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) +
        (∫ t : ℝ in (4 / 5 : ℝ)..1, F t) := by
      dsimp [I]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)).symm
    have hF_bd_05 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
        ‖F t‖ ≤ Real.exp (-(49 / 100 : ℝ) * R ^ 2 * t ^ 2) := fun t ht => by
      have h := hF_21g t ⟨ht.1, by linarith only [ht.2]⟩
      have hmin : min (t ^ 2) (t * (1 - t)) = t ^ 2 := min_eq_left (by nlinarith only [ht.1, ht.2])
      rwa [hmin] at h
    have hF_bd_58 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (4 / 5 : ℝ),
        ‖F t‖ ≤ Real.exp (-(784 / 10000 : ℝ) * R ^ 2) := fun t ht => by
      have h := hF_21g t ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hmin : (16 / 100 : ℝ) ≤ min (t ^ 2) (t * (1 - t)) :=
        le_min (by nlinarith only [ht.1]) (by nlinarith only [ht.1, ht.2])
      exact h.trans (Real.exp_le_exp.mpr (by nlinarith only [hmin, sq_nonneg R]))
    have hF_bd_81 : ∀ t ∈ Set.Icc (4 / 5 : ℝ) 1,
        ‖F t‖ ≤ Real.exp (-(392 / 1000 : ℝ) * R ^ 2 * (1 - t)) := fun t ht => by
      have h := hF_21g t ⟨by linarith only [ht.1], ht.2⟩
      have hmin : (4 / 5 : ℝ) * (1 - t) ≤ min (t ^ 2) (t * (1 - t)) :=
        le_min (by nlinarith only [ht.1, ht.2]) (by nlinarith only [ht.1, ht.2])
      exact h.trans (Real.exp_le_exp.mpr (by nlinarith only [hmin, sq_nonneg R]))
    have hF45_lt : ‖F (4 / 5 : ℝ)‖ ≤ (1 / 1000000 : ℝ) := by
      have h1 := hF_bd_58 (4 / 5 : ℝ) ⟨by norm_num, le_rfl⟩
      have h2 := hexp_cub ((784 / 10000 : ℝ) * R ^ 2) (by positivity)
      have hx : (500 : ℝ) ≤ (784 / 10000 : ℝ) * R ^ 2 := by linarith only [hR2_ge]
      have h3 : (1000000 : ℝ) ≤ Real.exp ((784 / 10000 : ℝ) * R ^ 2) := by
        have h500 : (1000000 : ℝ) ≤ (500 : ℝ) ^ 3 / 6 := by norm_num
        have hpow : (500 : ℝ) ^ 3 ≤ ((784 / 10000 : ℝ) * R ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hx 3
        linarith only [h2, h500, hpow]
      have hneg : -(784 / 10000 : ℝ) * R ^ 2 = -((784 / 10000 : ℝ) * R ^ 2) := by ring
      rw [hneg, Real.exp_neg] at h1
      have hinv : (Real.exp ((784 / 10000 : ℝ) * R ^ 2))⁻¹ ≤ (1 / 1000000 : ℝ) := by
        simpa only [one_div] using inv_anti₀ (by norm_num) h3
      exact h1.trans hinv
    have htail_ibp : ‖W 1 * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t)‖ ≤
        ‖F (4 / 5 : ℝ)‖ + ‖F 1‖ + (653 / 100 : ℝ) / R ^ 2 :=
      t54_tail_ibp_bound hR80
        (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num : (4 / 5 : ℝ) ≤ 1)] at ht
          exact (hW_t t (by linarith only [ht.1]) ht.2).1)
        hF_cont.continuousOn
        (hW_cont.mono (by
          rw [Set.uIcc_of_le (by norm_num : (4 / 5 : ℝ) ≤ 1)]
          intro t ht; exact ⟨by linarith only [ht.1], ht.2⟩))
        (fun t ht => le_trans (hW_t t (by linarith only [ht.1]) ht.2).2.2.2.2 (by
          have hnn : 0 ≤ (1002 / 1000 : ℝ) * (1 - t) := by linarith only [ht.2]
          nlinarith only [hR2_le, hnn]))
        hF_bd_81
    by_cases hA_ge : (1 / 10 : ℝ) * R ^ 2 ≤ Z.re
    · -- **Case 1**: `R ≥ 80` and `A ≥ 0.1 R²`
      have hmain1 := t54_case1_large_A_main (F := F) (W := W) (Z := Z) (R := R)
        hR80 hA_ge hF0
        (fun t ht => by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)] at ht
          exact (hW_t t ht.1 (by linarith only [ht.2])).1)
        hF_cont.continuousOn
        (hW_cont.mono (by
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
          intro t ht; exact ⟨ht.1, by linarith only [ht.2]⟩))
        (fun t ht => le_trans (hW_t t ht.1 (by linarith only [ht.2])).2.2.1 (by
          have hnn : 0 ≤ (1001 / 1000 : ℝ) * t := mul_nonneg (by norm_num) ht.1
          nlinarith only [hR2_le, hnn]))
        (fun t ht => (hF_quad t ⟨ht.1, by linarith only [ht.2]⟩).trans (Real.exp_le_exp.mpr (by
          have ht0 : 0 ≤ t := ht.1
          have ht1 : t ≤ 1 / 10 := ht.2
          have ht2 : t ^ 2 ≤ (1 / 10 : ℝ) * t := by nlinarith only [ht0, ht1]
          have h1 : R ^ 2 * t ^ 2 ≤ (1 / 10 : ℝ) * R ^ 2 * t := by
            calc R ^ 2 * t ^ 2 ≤ R ^ 2 * ((1 / 10 : ℝ) * t) :=
                  mul_le_mul_of_nonneg_left ht2 (sq_nonneg R)
              _ = (1 / 10 : ℝ) * R ^ 2 * t := by ring
          nlinarith only [hA_ge, ht0, h1])))
        (fun t ht => hF_bd_05 t ⟨by linarith only [ht.1], ht.2⟩)
        hF_bd_58
      have htail1_lt : ‖Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t)‖ < (1 / 10 : ℝ) := by
        by_cases hW1_small : ‖W 1‖ < (15 / 100 : ℝ) * ‖Z‖
        · -- Subcase 1b: `‖W 1‖ < 0.15 ‖Z‖`
          have hW1_Z : ‖W 1 - Z‖ ≤ (1000501 / 1000000 : ℝ) * R ^ 2 := by
            have h1 : ‖W 1 - Z - Γ‖ ≤ (501 / 1000000 : ℝ) * R ^ 2 :=
              hW1_tay.trans (by nlinarith only [hR2_le])
            have htri : ‖W 1 - Z‖ ≤ ‖W 1 - Z - Γ‖ + ‖Γ‖ := by
              have h := norm_add_le (W 1 - Z - Γ) Γ
              simpa only [sub_add_cancel] using h
            linarith only [htri, h1, hΓ_norm]
          have hZ_lt : ‖Z‖ < (118 / 100 : ℝ) * R ^ 2 := by
            have htri : ‖Z‖ ≤ ‖W 1‖ + ‖W 1 - Z‖ := by
              have h := norm_sub_le (W 1) (W 1 - Z)
              simpa only [sub_sub_cancel] using h
            linarith only [htri, hW1_small, hW1_Z, hR2_ge]
          have hZΓ_lt : |Z.re + Γ.re| < (178 / 1000 : ℝ) * R ^ 2 := by
            have h1 : |Z.re + Γ.re| ≤ ‖Z + Γ‖ := by
              rw [← Complex.add_re]; exact Complex.abs_re_le_norm (Z + Γ)
            have h2 : ‖Z + Γ‖ ≤ ‖W 1‖ + ‖W 1 - Z - Γ‖ := by
              have h := norm_sub_le (W 1) (W 1 - Z - Γ)
              have heq : W 1 - (W 1 - Z - Γ) = Z + Γ := by ring
              rw [heq] at h; exact h
            have h3 : ‖W 1 - Z - Γ‖ ≤ (501 / 1000000 : ℝ) * R ^ 2 :=
              hW1_tay.trans (by nlinarith only [hR2_le])
            linarith only [h1, h2, h3, hW1_small, hZ_lt, hR2_ge]
          have hA_gt27 : (27 / 100 : ℝ) * R ^ 2 < Z.re := by
            have hΓ_lo : (999 / 1000 : ℝ) * R ^ 2 - (4002 / 1000 : ℝ) * Z.re ≤ Γ.re := by
              nlinarith only [hΓ_re_ge, hs_ge_999, sq_nonneg R]
            have hupper := (abs_lt.mp hZΓ_lt).2
            linarith only [hΓ_lo, hupper, hR2_ge]
          have hF_81_exp : ∀ t ∈ Set.Icc (4 / 5 : ℝ) 1,
              ‖F t‖ ≤ Real.exp (-(4 / 100 : ℝ) * R ^ 2) := fun t ht => by
            have ht0 : 0 ≤ t := by linarith only [ht.1]
            have hrt : r * t < 1 := by nlinarith only [hr_pos, hr_hi, ht.2]
            obtain ⟨E, hF_eq, hE_le⟩ := product_complex_log_cubic Finset.univ v r t
              hr_pos.le ht0 hrt (fun k _ => hv_le k)
            have hF_norm : ‖F t‖ = Real.exp (-Z.re * t - Γ.re * t ^ 2 / 2 + E.re) := by
              dsimp [F]; rw [hF_eq, Complex.norm_exp]
              congr 1
              rw [show (-(t : ℂ)) = ((-t : ℝ) : ℂ) from (Complex.ofReal_neg t).symm,
                  show ((t : ℂ) ^ 2 / 2 : ℂ) = ((t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
              rw [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
              ring
            rw [hF_norm]
            apply Real.exp_le_exp.mpr
            have hE_re : E.re ≤ (167 / 1000000 : ℝ) * R ^ 2 := by
              have h1 : E.re ≤ ‖E‖ := Complex.re_le_norm E
              have h2 : r * t ^ 3 / (3 * (1 - r * t)) ≤ (167 / 1000000 : ℝ) := by
                have hden : (1999 / 2000 : ℝ) ≤ 1 - r * t := by
                  nlinarith only [hr_pos, hr_hi, ht0, ht.2]
                rw [div_le_iff₀ (by linarith only [hden])]
                have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht.2
                nlinarith only [hr_pos, hr_hi, ht3, hden]
              have h3 : r * t ^ 3 / (3 * (1 - r * t)) * R2 ≤ (167 / 1000000 : ℝ) * R ^ 2 := by
                have hR2_nn : 0 ≤ R2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
                nlinarith only [h2, hR2_le, hR2_nn]
              exact h1.trans (hE_le.trans h3)
            have hnegΓ : -Γ.re ≤ Z.re + (178 / 1000 : ℝ) * R ^ 2 := by
              have hlow := (abs_lt.mp hZΓ_lt).1
              linarith only [hlow]
            have ht2_nn : 0 ≤ t ^ 2 / 2 := by positivity
            have hquad_t : (48 / 100 : ℝ) ≤ t - t ^ 2 / 2 := by nlinarith only [ht.1, ht.2]
            have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht.2]
            nlinarith only [hE_re, hnegΓ, ht2_nn, hquad_t, ht2_le1, hA_gt27, hR2_ge]
          have hint_le : ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ ≤
              (1 / 5 : ℝ) * Real.exp (-(4 / 100 : ℝ) * R ^ 2) := by
            calc ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖
                ≤ ∫ t : ℝ in (4 / 5 : ℝ)..1, ‖F t‖ :=
                  intervalIntegral.norm_integral_le_integral_norm (by norm_num)
              _ ≤ ∫ _t : ℝ in (4 / 5 : ℝ)..1, Real.exp (-(4 / 100 : ℝ) * R ^ 2) :=
                  intervalIntegral.integral_mono_on (by norm_num)
                    (hF_cont.norm.intervalIntegrable _ _) intervalIntegrable_const hF_81_exp
              _ = (1 / 5 : ℝ) * Real.exp (-(4 / 100 : ℝ) * R ^ 2) := by
                  rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          have hR2_exp : R ^ 2 * Real.exp (-(4 / 100 : ℝ) * R ^ 2) ≤ (1 / 100 : ℝ) := by
            have hcub := hexp_cub ((4 / 100 : ℝ) * R ^ 2) (by positivity)
            have hneg : -(4 / 100 : ℝ) * R ^ 2 = -((4 / 100 : ℝ) * R ^ 2) := by ring
            rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            have hR4 : (40960000 : ℝ) ≤ R ^ 4 := by nlinarith only [hR2_ge]
            have hR6 : R ^ 6 = R ^ 2 * R ^ 4 := by ring
            have hpow : ((4 / 100 : ℝ) * R ^ 2) ^ 3 / 6 =
                ((4 / 100 : ℝ) ^ 3 / 6) * (R ^ 2 * R ^ 4) := by ring
            nlinarith only [hcub, hpow, hR4, hR2_ge]
          rw [norm_mul]
          have hmul := mul_le_mul hZ_lt.le hint_le (norm_nonneg _) (by positivity)
          linarith only [hmul, hR2_exp]
        · -- `0.15 * ‖Z‖ ≤ ‖W 1‖`
          push Not at hW1_small
          by_cases hρ_big : (35 : ℝ) ≤ ‖nc.b‖ * Real.sqrt (m : ℝ)
          · -- Subcase 1a: `ρ √m ≥ 35` and `‖W 1‖ ≥ 0.15 ‖Z‖`
            have hF1_lt : ‖F 1‖ ≤ (1 / 1000000 : ℝ) := by
              have hF1 := nc.F1_bound
              have hs_rpow : s ^ ((m : ℝ) / 2) ≤ 1 := Real.rpow_le_one hs_nn hs_le1 (by positivity)
              have h1 : ‖F 1‖ ≤ Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) := by
                have hstep := mul_le_mul_of_nonneg_left hs_rpow
                  (Real.exp_pos (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8)).le
                rw [mul_one] at hstep
                have hF1_eq : F 1 = ∏ k : Fin m, (1 - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) := by
                  simp [F, v, c, a]
                rw [hF1_eq]
                exact hF1.trans hstep
              have hmb : (1225 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 := by
                have hsq : (1225 : ℝ) ≤ (‖nc.b‖ * Real.sqrt (m : ℝ)) ^ 2 := by
                  nlinarith only [hρ_big]
                rw [mul_pow, Real.sq_sqrt hm_pos.le] at hsq
                have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
                nlinarith only [hsq, hm_le, sq_nonneg ‖nc.b‖]
              have hexp_arg : 1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 ≤ -(150 : ℝ) := by
                linarith only [hmb]
              have h2 : Real.exp (-(150 : ℝ)) ≤ (1 / 1000000 : ℝ) := by
                have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 150) 5
                norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
                have hge : (1000000 : ℝ) ≤ Real.exp 150 := by linarith only [hsum]
                rw [Real.exp_neg]
                simpa only [one_div] using inv_anti₀ (by norm_num) hge
              exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans h2)
            have hW1_pos : 0 < ‖W 1‖ := by
              have hZ_pos : 0 < ‖Z‖ := lt_of_lt_of_le (by linarith only [hA_ge, hR2_ge])
                (Complex.re_le_norm Z)
              linarith only [hW1_small, hZ_pos]
            have h653 : (653 / 100 : ℝ) / R ^ 2 ≤ (11 / 10000 : ℝ) := by
              rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
              linarith only [hR2_ge]
            rw [norm_mul]
            rw [norm_mul] at htail_ibp
            have hmul : (15 / 100 : ℝ) * (‖Z‖ * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖) ≤
                ‖W 1‖ * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := by
              have hnn : 0 ≤ ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := norm_nonneg _
              nlinarith only [hW1_small, hnn]
            linarith only [hmul, htail_ibp, hF45_lt, hF1_lt, h653]
          · -- Subcase 1c: `ρ √m < 35`
            push Not at hρ_big
            have hρ_r : ‖nc.b‖ < (438 / 1000 : ℝ) * r := by
              have h1 : ‖nc.b‖ * Real.sqrt (m : ℝ) < (438 / 1000 : ℝ) * (r * Real.sqrt (m : ℝ)) := by
                nlinarith only [hρ_big, hR80]
              rw [← mul_assoc] at h1
              exact lt_of_mul_lt_mul_right h1 (Real.sqrt_nonneg _)
            have hα_gt : (562 / 1000 : ℝ) * r < α := by linarith only [hrb_le, hρ_r]
            have hA_gt561 : (561 / 1000 : ℝ) * R ^ 2 < Z.re := by
              rw [hR_sq]
              have h1 : (9989 / 10000 : ℝ) * (m : ℝ) * r * ((562 / 1000 : ℝ) * r) <
                  (9989 / 10000 : ℝ) * (m : ℝ) * r * α := by
                have hpos : 0 < (9989 / 10000 : ℝ) * (m : ℝ) * r := by positivity
                nlinarith only [hα_gt, hpos]
              have h2 : (561 / 1000 : ℝ) * ((m : ℝ) * r ^ 2) ≤
                  (9989 / 10000 : ℝ) * (m : ℝ) * r * ((562 / 1000 : ℝ) * r) := by
                have hnn : 0 ≤ (m : ℝ) * r ^ 2 := by positivity
                nlinarith only [hnn]
              linarith only [hZre_lo, h1, h2]
            have hZ_le344 : ‖Z‖ ≤ (344 / 100 : ℝ) * R ^ 2 := by
              have hZ_eq_m : Z = (m : ℂ) * c * μ := by
                dsimp [μ]
                rw [hZ_eq_cq, ← Finset.mul_sum]
                have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_pos.ne'
                field_simp [hm_ne]
              have ha_le : ‖a‖ ≤ r + ‖nc.b‖ := by
                have h : a = c + nc.b := by dsimp [a, c]; ring
                rw [h]; exact norm_add_le c nc.b
              have hμ_le : ‖μ‖ ≤ (344 / 100 : ℝ) * r := by
                have htri : ‖μ‖ ≤ ‖μ - a‖ + ‖a‖ := by
                  have h := norm_add_le (μ - a) a
                  simpa only [sub_add_cancel] using h
                have hmr : ‖μ - a‖ ≤ 2 * r := nc.mean_reciprocal
                linarith only [htri, hmr, ha_le, hρ_r, hr_pos]
              rw [hZ_eq_m, norm_mul, norm_mul, Complex.norm_natCast, hR_sq]
              have hnn : 0 ≤ (m : ℝ) * r := by positivity
              nlinarith only [hμ_le, hnn]
            have hF_81_exp : ∀ t ∈ Set.Icc (4 / 5 : ℝ) 1,
                ‖F t‖ ≤ Real.exp (-(48 / 1000 : ℝ) * R ^ 2) := fun t ht => by
              have ht0 : 0 ≤ t := by linarith only [ht.1]
              exact (hF_quad t ⟨ht0, ht.2⟩).trans (Real.exp_le_exp.mpr (by
                have ht2_le : t ^ 2 ≤ t := by nlinarith only [ht0, ht.2]
                have h1a : R ^ 2 * t ^ 2 / 2 ≤ R ^ 2 * t / 2 := by
                  nlinarith only [ht2_le, sq_nonneg R]
                have h1b : -Z.re * t ≤ -(561 / 1000 : ℝ) * R ^ 2 * t := by
                  nlinarith only [hA_gt561, ht0]
                have h1 : -Z.re * t + R ^ 2 * t ^ 2 / 2 ≤ -(61 / 1000 : ℝ) * R ^ 2 * t := by
                  linarith only [h1a, h1b]
                nlinarith only [h1, ht.1, sq_nonneg R]))
            have hint_le : ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ ≤
                (1 / 5 : ℝ) * Real.exp (-(48 / 1000 : ℝ) * R ^ 2) := by
              calc ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖
                  ≤ ∫ t : ℝ in (4 / 5 : ℝ)..1, ‖F t‖ :=
                    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
                _ ≤ ∫ _t : ℝ in (4 / 5 : ℝ)..1, Real.exp (-(48 / 1000 : ℝ) * R ^ 2) :=
                    intervalIntegral.integral_mono_on (by norm_num)
                      (hF_cont.norm.intervalIntegrable _ _) intervalIntegrable_const hF_81_exp
                _ = (1 / 5 : ℝ) * Real.exp (-(48 / 1000 : ℝ) * R ^ 2) := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
            have hR2_exp : R ^ 2 * Real.exp (-(48 / 1000 : ℝ) * R ^ 2) ≤ (1 / 100 : ℝ) := by
              have hcub := hexp_cub ((48 / 1000 : ℝ) * R ^ 2) (by positivity)
              have hneg : -(48 / 1000 : ℝ) * R ^ 2 = -((48 / 1000 : ℝ) * R ^ 2) := by ring
              rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
              have hR4 : (40960000 : ℝ) ≤ R ^ 4 := by nlinarith only [hR2_ge]
              have hpow : ((48 / 1000 : ℝ) * R ^ 2) ^ 3 / 6 =
                  ((48 / 1000 : ℝ) ^ 3 / 6) * (R ^ 2 * R ^ 4) := by ring
              nlinarith only [hcub, hpow, hR4, hR2_ge]
            rw [norm_mul]
            have hmul := mul_le_mul hZ_le344 hint_le (norm_nonneg _) (by positivity)
            linarith only [hmul, hR2_exp]
      have hZI_m1 : ‖Z * I - 1‖ < (2 / 10 : ℝ) := by
        have heq : Z * I - 1 = (Z * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1) +
            Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t) := by rw [hsplit_I]; ring
        rw [heq]
        have htri := norm_add_le (Z * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1)
          (Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t))
        linarith only [htri, hmain1, htail1_lt]
      have htri : (1 : ℝ) ≤ ‖Z * I‖ + ‖Z * I - 1‖ := by
        have h := norm_sub_le (Z * I) (Z * I - 1)
        simpa only [sub_sub_cancel, norm_one] using h
      linarith only [htri, hZI_lt, hZI_m1]
    · -- **Case 2**: `R ≥ 80` and `A < 0.1 R²`
      push Not at hA_ge
      have hα_lt : α < (101 / 1000 : ℝ) * r := by
        rw [hR_sq] at hA_ge
        have h1 : (9989 / 10000 : ℝ) * (m : ℝ) * r * α < (1 / 10 : ℝ) * ((m : ℝ) * r ^ 2) :=
          lt_of_le_of_lt hZre_lo hA_ge
        have hpos : 0 < (m : ℝ) * r := by positivity
        nlinarith only [h1, hpos, hr_pos]
      have hρ_gt : (899 / 1000 : ℝ) * r < ‖nc.b‖ := by linarith only [hrb_le, hα_lt]
      have hF1_lt : ‖F 1‖ ≤ (1 / 1000000 : ℝ) := by
        have hF1 := nc.F1_bound
        have hs_rpow : s ^ ((m : ℝ) / 2) ≤ 1 := Real.rpow_le_one hs_nn hs_le1 (by positivity)
        have h1 : ‖F 1‖ ≤ Real.exp (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8) := by
          have hstep := mul_le_mul_of_nonneg_left hs_rpow
            (Real.exp_pos (1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8)).le
          rw [mul_one] at hstep
          have hF1_eq : F 1 = ∏ k : Fin m, (1 - (nc.z 0 - nc.b) / (nc.z 0 - nc.ζ k)) := by
            simp [F, v, c, a]
          rw [hF1_eq]
          exact hF1.trans hstep
        have hmb : (1 / 10 : ℝ) * R ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 := by
          rw [hR_sq]
          have hρ2 : ((899 / 1000 : ℝ) * r) ^ 2 ≤ ‖nc.b‖ ^ 2 := by nlinarith only [hρ_gt, hr_pos]
          have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith only [hρ2, hm_le, hm_pos, sq_nonneg r, sq_nonneg ‖nc.b‖]
        have hexp_arg : 1 - ((m + 1 : ℕ) : ℝ) * ‖nc.b‖ ^ 2 / 8 ≤ -(600 : ℝ) := by
          linarith only [hmb, hR2_ge]
        have h2 : Real.exp (-(600 : ℝ)) ≤ (1 / 1000000 : ℝ) := by
          have hcub := hexp_cub 600 (by norm_num)
          have hge : (1000000 : ℝ) ≤ Real.exp 600 := by linarith only [hcub]
          rw [Real.exp_neg]
          simpa only [one_div] using inv_anti₀ (by norm_num) hge
        exact h1.trans ((Real.exp_le_exp.mpr hexp_arg).trans h2)
      have hs_gt : (999999 / 1000000 : ℝ) < s := by
        have hden : (1999 / 2000 : ℝ) ≤ 1 - r := by linarith only [hr_hi]
        have hnum : 2 * r * α < (101 / 1000 : ℝ) * (2 * (1 / 2000 : ℝ) ^ 2) := by
          nlinarith only [hα_lt, hr_pos, hr_hi]
        have hdiv : 2 * r * α / (1 - r) < (1 / 1000000 : ℝ) := by
          rw [div_lt_iff₀ (by linarith only [hden])]
          linarith only [hnum, hden]
        linarith only [h1ms, hdiv]
      set γ : ℂ := Γ / (R : ℂ) ^ 2
      have hγ_norm : ‖γ‖ ≤ 1 := by
        dsimp [γ]
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          div_le_one (sq_pos_of_pos hR_pos)]
        exact hΓ_norm
      have hΓ_re_gt : (5995 / 10000 : ℝ) * R ^ 2 < Γ.re := by
        nlinarith only [hΓ_re_ge, hs_gt, hA_ge, hR2_ge]
      have hγ_re : (599 / 1000 : ℝ) ≤ γ.re := by
        dsimp [γ]
        have hRC : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hRC, Complex.div_ofReal_re, le_div_iff₀ (sq_pos_of_pos hR_pos)]
        linarith only [hΓ_re_gt, hR2_ge]
      have hW1_re : (598 / 1000 : ℝ) * R ^ 2 < (W 1).re := by
        have h1 : |(W 1 - Z - Γ).re| ≤ ‖W 1 - Z - Γ‖ := Complex.abs_re_le_norm _
        have h2 : ‖W 1 - Z - Γ‖ ≤ (501 / 1000000 : ℝ) * R ^ 2 :=
          hW1_tay.trans (by nlinarith only [hR2_le])
        have hre : (W 1 - Z - Γ).re = (W 1).re - Z.re - Γ.re := by simp
        rw [hre] at h1
        linarith only [(abs_le.mp h1).1, h2, hZre_nn, hΓ_re_gt, hR2_ge]
      have hW1_ge_R2 : (598 / 1000 : ℝ) * R ^ 2 ≤ ‖W 1‖ :=
        le_trans hW1_re.le (Complex.re_le_norm (W 1))
      have h653 : (653 / 100 : ℝ) / R ^ 2 ≤ (11 / 10000 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]; linarith only [hR2_ge]
      by_cases hZ10 : 10 * R ≤ ‖Z‖
      · -- Subcase 2a: `‖Z‖ ≥ 10 R`
        have hmain2a := t54_case2_large_z_main (F := F) (W := W) (W' := W') (Z := Z) (R := R)
          hR80 hZ10 hF0 hW0
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)] at ht
            exact (hW_t t ht.1 (by linarith only [ht.2])).1)
          (fun t ht => by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)] at ht
            exact (hW_t t ht.1 (by linarith only [ht.2])).2.1)
          hF_cont.continuousOn
          (hW_cont.mono (by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
            intro t ht; exact ⟨ht.1, by linarith only [ht.2]⟩))
          (hW'_cont.mono (by
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4 / 5)]
            intro t ht; exact ⟨ht.1, by linarith only [ht.2]⟩))
          (fun t ht => le_trans (hW_t t ht.1 (by linarith only [ht.2])).2.2.1 (by
            have hnn : 0 ≤ (1001 / 1000 : ℝ) * t := mul_nonneg (by norm_num) ht.1
            nlinarith only [hR2_le, hnn]))
          (fun t ht => le_trans (hW_t t ht.1 (by linarith only [ht.2])).2.2.2.1 (by
            nlinarith only [hR2_le]))
          hF_bd_05 hF_bd_58
        have hW1_ge_Z : (37 / 100 : ℝ) * ‖Z‖ ≤ ‖W 1‖ := by
          by_cases hZ16 : ‖Z‖ ≤ (16 / 10 : ℝ) * R ^ 2
          · linarith only [hW1_ge_R2, hZ16, sq_nonneg R]
          · push Not at hZ16
            have h1 : ‖W 1 - Z‖ ≤ (1001 / 1000 : ℝ) * R ^ 2 := by
              have h := (hW_t 1 zero_le_one le_rfl).2.2.1
              rw [mul_one] at h
              exact h.trans (by nlinarith only [hR2_le])
            have htri : ‖Z‖ ≤ ‖W 1‖ + ‖W 1 - Z‖ := by
              have h := norm_sub_le (W 1) (W 1 - Z)
              simpa only [sub_sub_cancel] using h
            linarith only [htri, h1, hZ16, sq_nonneg R]
        have htail2a : ‖Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t)‖ < (1 / 100 : ℝ) := by
          rw [norm_mul]
          rw [norm_mul] at htail_ibp
          have hmul : (37 / 100 : ℝ) * (‖Z‖ * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖) ≤
              ‖W 1‖ * ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := by
            have hnn : 0 ≤ ‖∫ t : ℝ in (4 / 5 : ℝ)..1, F t‖ := norm_nonneg _
            nlinarith only [hW1_ge_Z, hnn]
          linarith only [hmul, htail_ibp, hF45_lt, hF1_lt, h653]
        have hZI_m1 : ‖Z * I - 1‖ < (3 / 10 : ℝ) := by
          have heq : Z * I - 1 = (Z * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1) +
              Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t) := by rw [hsplit_I]; ring
          rw [heq]
          have htri := norm_add_le (Z * (∫ t : ℝ in (0 : ℝ)..(4 / 5 : ℝ), F t) - 1)
            (Z * (∫ t : ℝ in (4 / 5 : ℝ)..1, F t))
          linarith only [htri, hmain2a, htail2a]
        have htri : (1 : ℝ) ≤ ‖Z * I‖ + ‖Z * I - 1‖ := by
          have h := norm_sub_le (Z * I) (Z * I - 1)
          simpa only [sub_sub_cancel, norm_one] using h
        linarith only [htri, hZI_lt, hZI_m1]
      · -- Subcase 2b: `‖Z‖ < 10 R`
        push Not at hZ10
        exact thm_small_case2b hr_pos hr_hi hR_pos hR80 rfl hR2_le hv_le rfl rfl rfl rfl
          hZre_nn hZ10 hγ_re hγ_norm hW1_ge_R2 hF_cont hF_bd_05 hF_bd_58
          htail_ibp hF45_lt hF1_lt h653 hsplit_I hRI_lt

set_option maxRecDepth 8192 in
/-- **Complete Exclusion of Normalized Counterexamples (`n = m + 1 ≥ 10^{3500}`)**:
    Combines `thm_small_normalized` (`r₁ ≤ 1/2000`), `thm_compact_normalized` (`1/2000 ≤ r₁ ≤ 10^{20}`),
    and `thm_large_normalized` (`10^{20} ≤ r₁`). -/
theorem no_normalized_counterexample {m : ℕ}
    (hm_ge : (10 : ℝ) ^ 3500 ≤ ((m + 1 : ℕ) : ℝ))
    (nc : NormalizedCounterexample m) : False := by
  have hm3400 : (10 : ℝ) ^ 3400 ≤ (m : ℝ) := by
    have hpow : (10 : ℝ) ^ 3400 + 1 ≤ (10 : ℝ) ^ 3500 := by
      have hA1 : (1 : ℝ) ≤ (10 : ℝ) ^ 3400 := one_le_pow₀ (by norm_num)
      have h100 : (2 : ℝ) ≤ (10 : ℝ) ^ 100 :=
        (by norm_num : (2 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num))
      have hmul : (10 : ℝ) ^ 3400 * 2 ≤ (10 : ℝ) ^ 3400 * (10 : ℝ) ^ 100 :=
        mul_le_mul_of_nonneg_left h100 (le_trans zero_le_one hA1)
      have heq : (10 : ℝ) ^ 3400 * (10 : ℝ) ^ 100 = (10 : ℝ) ^ 3500 :=
        (pow_add (10 : ℝ) 3400 100).symm.trans
          (congrArg ((10 : ℝ) ^ ·) (by omega : 3400 + 100 = 3500))
      have hstep : ∀ {A B : ℝ}, 1 ≤ A → A * 2 ≤ B → A + 1 ≤ B := fun h1 h2 => by linarith
      exact hstep hA1 (hmul.trans_eq heq)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep2 : ∀ {A B C : ℝ}, A + 1 ≤ B → B ≤ C + 1 → A ≤ C := fun h1 h2 => by linarith
    exact hstep2 hpow (hm_ge.trans_eq hcast)
  by_cases h1 : ‖nc.z 0 - nc.b‖ ≤ (1 / 2000 : ℝ)
  · exact thm_small_normalized nc hm_ge h1
  · push Not at h1
    by_cases h2 : ‖nc.z 0 - nc.b‖ ≤ (10 : ℝ) ^ 20
    · exact thm_compact_normalized nc hm3400 h1.le h2
    · push Not at h2
      exact thm_large_normalized nc hm3400 h2.le

/-- **Paper Main Theorem (`thm:main`): Explicit Asymptotic Resolution of Borcea's `p = 1`
    Mean Deviation Conjecture**.
    For every complex polynomial `P` of degree `n = m + 1 ≥ 10^{3500}` with root tuple
    `z : Fin (m + 1) → ℂ`, and for every zero `z i₀` of `P`, there exists a critical point
    `ζ ∈ ℂ` (`P.derivative.eval ζ = 0`) satisfying `‖z i₀ - ζ‖ ≤ meanDeviation z`. -/
theorem borcea_p1_asymptotic_mean_deviation {m : ℕ}
    (hm_ge : (10 : ℝ) ^ 3500 ≤ ((m + 1 : ℕ) : ℝ))
    (P : Polynomial ℂ) (z : Fin (m + 1) → ℂ) (hP_ne : P ≠ 0)
    (hP_fac : P = Polynomial.C P.leadingCoeff *
      ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j)))
    (i₀ : Fin (m + 1)) :
    ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧ ‖z i₀ - ζ‖ ≤ meanDeviation z := by
  by_contra hno
  push Not at hno
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmeq : m = 0 := by omega
    subst hmeq
    have h1 : (2 : ℝ) ≤ (10 : ℝ) ^ 3500 :=
      le_trans (by norm_num : (2 : ℝ) ≤ 10)
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num))
    have h2 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h2] at hm_ge
    exact not_lt_of_ge (h1.trans hm_ge) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨nc⟩ := exists_normalized_counterexample hm_pos P z hP_ne hP_fac i₀ hno
  exact no_normalized_counterexample hm_ge nc

/-- **Paper Corollary (All Borcea `p`-Variance Conjectures for `1 ≤ p ≤ ∞` and `n ≥ 10^{3500}`)**:
    For every complex polynomial `P` of degree `n = m + 1 ≥ 10^{3500}` and every zero `z i₀`,
    there exists a critical point `ζ` whose distance `‖z i₀ - ζ‖` is at most every `p`-variance
    (`1 ≤ p < ∞`) and every `L^∞` covering radius (`p = ∞`, Sendov). -/
theorem borcea_p_variance_asymptotic {m : ℕ}
    (hm_ge : (10 : ℝ) ^ 3500 ≤ ((m + 1 : ℕ) : ℝ))
    (P : Polynomial ℂ) (z : Fin (m + 1) → ℂ) (hP_ne : P ≠ 0)
    (hP_fac : P = Polynomial.C P.leadingCoeff *
      ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (z j)))
    (i₀ : Fin (m + 1)) :
    ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧
      (∀ (p : ℝ) (w : ℂ), 1 ≤ p →
        ‖z i₀ - ζ‖ ≤ ((∑ j : Fin (m + 1), ‖z j - w‖ ^ p) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p)) ∧
      (∀ (w : ℂ) (R : ℝ), (∀ j : Fin (m + 1), ‖z j - w‖ ≤ R) → ‖z i₀ - ζ‖ ≤ R) := by
  obtain ⟨ζ, hζ, hle⟩ := borcea_p1_asymptotic_mean_deviation hm_ge P z hP_ne hP_fac i₀
  exact ⟨ζ, hζ,
    fun p w hp => hle.trans (meanDeviation_le_p_variance (Nat.succ_pos m) z w hp),
    fun w R hR => hle.trans (meanDeviation_le_inf_variance (Nat.succ_pos m) z w hR)⟩

end SmallOffsetClosureAndMain

#print axioms small_offset_log_quad_bound
#print axioms small_offset_s_lower
#print axioms small_offset_gamma_re_lower
#print axioms thm_small_normalized
#print axioms no_normalized_counterexample
#print axioms borcea_p1_asymptotic_mean_deviation
#print axioms borcea_p_variance_asymptotic

end BorceaP1
