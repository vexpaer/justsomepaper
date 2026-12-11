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

end BorceaP1
