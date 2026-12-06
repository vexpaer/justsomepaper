import Mathlib

namespace SharpSeparable

/-- Scalar two-coordinate deficit estimate, with d and f the square roots of the defects. -/
theorem rankTwo (a b d f e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : a^2 + b^2 = 1) (he : e ≤ d*f) :
    a^2*(1-d^2) + b^2*(1-f^2) + 2*a*b*e ≤ 1 := by
  have h := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr he)
  nlinarith only [hn, h, sq_nonneg (a*d-b*f)]

/-- Weighted three-pair Cauchy--Schwarz, proved by a variance identity. -/
theorem weightedPairs (p q r x y z : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (p*x+q*y+r*z)^2 ≤ (p+q+r)*(p*x^2+q*y^2+r*z^2) := by
  have h₁ := mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x-y))
  have h₂ := mul_nonneg (mul_nonneg hp hr) (sq_nonneg (x-z))
  have h₃ := mul_nonneg (mul_nonneg hq hr) (sq_nonneg (y-z))
  nlinarith only [h₁,h₂,h₃]

/-- Three unordered pairs of nonnegative weights: the final sharp scalar estimate.
    x,y,z represent the square roots of the v-defects. -/
theorem threePairBound (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2 = 1) :
    2*(a*b*x*y+a*c*x*z+b*c*y*z) -
      (a*x^2+b*y^2+c*z^2)^2 ≤ 1/3 := by
  have hs : a*b+a*c+b*c ≤ 1 := by
    nlinarith only [hn, sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  have hq : 0 ≤ a*b*(x*y)^2+a*c*(x*z)^2+b*c*(y*z)^2 :=
    add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x*y)))
      (mul_nonneg (mul_nonneg ha hc) (sq_nonneg (x*z))))
      (mul_nonneg (mul_nonneg hb hc) (sq_nonneg (y*z)))
  have hcs := weightedPairs (a*b) (a*c) (b*c) (x*y) (x*z) (y*z)
    (mul_nonneg ha hb) (mul_nonneg ha hc) (mul_nonneg hb hc)
  have hm := mul_nonneg (sub_nonneg.mpr hs) hq
  have hpair : (a*b*x*y+a*c*x*z+b*c*y*z)^2 ≤
      a*b*(x*y)^2+a*c*(x*z)^2+b*c*(y*z)^2 := by
    nlinarith only [hcs, hm]
  have hv : 3*(a*b*(x*y)^2+a*c*(x*z)^2+b*c*(y*z)^2) ≤
      (a*x^2+b*y^2+c*z^2)^2 := by
    nlinarith only [sq_nonneg (a*x^2-b*y^2),
      sq_nonneg (a*x^2-c*z^2), sq_nonneg (b*y^2-c*z^2)]
  nlinarith only [hpair, hv, sq_nonneg (a*b*x*y+a*c*x*z+b*c*y*z-1/3)]

/-- Rank-three scalar optimization from the paper.
    d,e,f are square roots of u; x,y,z are square roots of v.
    qij are off-diagonal block energies, wij the trace overlaps.
    The three pair bounds and global Gram bound are explicit hypotheses. -/
theorem rankThree (a b c d e f x y z q12 q13 q23 w12 w13 w23 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2 = 1)
    (h12 : q12 ≤ d*e+x*y-w12)
    (h13 : q13 ≤ d*f+x*z-w13)
    (h23 : q23 ≤ e*f+y*z-w23)
    (hg : (a*x^2+b*y^2+c*z^2)^2 ≤
      a^2*(x^2-d^2)+b^2*(y^2-e^2)+c^2*(z^2-f^2) +
        2*(a*b*w12+a*c*w13+b*c*w23)) :
    a^2*(1-d^2-x^2)+b^2*(1-e^2-y^2)+c^2*(1-f^2-z^2) +
      2*(a*b*q12+a*c*q13+b*c*q23) ≤ 4/3 := by
  have h₁ := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h12)
  have h₂ := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr h13)
  have h₃ := mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr h23)
  have hu : 2*(a*b*d*e+a*c*d*f+b*c*e*f) ≤
      2*(a^2*d^2+b^2*e^2+c^2*f^2) := by
    nlinarith only [sq_nonneg (a*d-b*e), sq_nonneg (a*d-c*f), sq_nonneg (b*e-c*f)]
  have hv := threePairBound a b c x y z ha hb hc hn
  nlinarith only [hn,h₁,h₂,h₃,hg,hu,hv]

/-- Rank one: a nonnegative diagonal defect cannot amplify. -/
theorem rankOne (d : ℝ) : 1-d^2 ≤ 1 := by
  nlinarith only [sq_nonneg d]

/-- Scalar transfer of two filtered bounds using a squared Cauchy--Schwarz bound. -/
theorem transfer (g j k C : ℝ) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hC : 0 ≤ C) (hjC : j ≤ C) (hkC : k ≤ C) (hcs : g^2 ≤ j*k) :
    g ≤ C := by
  have h₁ := mul_nonneg hj (sub_nonneg.mpr hkC)
  have h₂ := mul_nonneg hC (sub_nonneg.mpr hjC)
  have hh : g^2 ≤ C^2 := by nlinarith only [hcs,h₁,h₂]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hC hn) hC)
  nlinarith only [hh,hp]

end SharpSeparable
