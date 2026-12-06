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



/-- Exact infimum argument, including vanishing coefficients.
No attainment or strictly positive coefficient is assumed. -/
theorem halfAMGMInf (a b e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z : ℝ, 0 < z → e ≤ (a*z+b/z)/2) :
    e ≤ Real.sqrt (a*b) := by
  by_contra! he
  have hroot := Real.sq_sqrt (mul_nonneg ha hb)
  have hr := Real.sqrt_nonneg (a*b)
  have hepos : 0 < e := lt_of_le_of_lt hr he
  have hm := mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg hepos hr)
  have hab : a*b < e*e := by nlinarith only [hroot, hm]
  rcases eq_or_lt_of_le ha with haz | hap
  · let z := (b+1)/e
    have hz : 0 < z := div_pos (by linarith) hepos
    have hzmul : e*z = b+1 := by
      dsimp [z]
      field_simp
    have hlt : b/z < e := (div_lt_iff₀ hz).2 (by linarith only [hzmul])
    have hh := h z hz
    rw [← haz] at hh
    simp only [zero_mul,zero_add] at hh
    linarith only [hh, hlt, hepos]
  · let z := e/a
    have hz : 0 < z := div_pos hepos hap
    have hzmul : a*z = e := by
      dsimp [z]
      field_simp
    have hlt : b/z < e := by
      apply (div_lt_iff₀ hz).2
      dsimp [z]
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ hap).2 (by nlinarith only [hab])
    have hh := h z hz
    rw [hzmul] at hh
    linarith only [hh, hlt]

/-- Independent two-coordinate minimizations in the off-diagonal trace bound. -/
theorem doubleAMGMInf (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ z : ℝ, 0 < z → ∀ w : ℝ, 0 < w →
      e ≤ (a*z+b/z+c*w+d/w)/2) :
    e ≤ Real.sqrt (a*b) + Real.sqrt (c*d) := by
  have hz : ∀ z : ℝ, 0 < z →
      e - Real.sqrt (c*d) ≤ (a*z+b/z)/2 := by
    intro z hzp
    have hw := halfAMGMInf c d (e-(a*z+b/z)/2) hc hd (by
      intro w hwp
      have hh := h z hzp w hwp
      linarith only [hh])
    linarith only [hw]
  have hh := halfAMGMInf a b (e-Real.sqrt (c*d)) ha hb hz
  linarith only [hh]

/-- Comparison of nonnegative quantities from their squares. -/
theorem nonnegLeOfSqLe (a b : ℝ) (hb : 0 ≤ b) (h : a^2 ≤ b^2) :
    a ≤ b := by
  by_contra! hab
  have ha := lt_of_le_of_lt hb hab
  have hpos := mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg ha hb)
  nlinarith only [hpos,h]

/-- The overlap subtraction step in the two-coordinate defect estimate. -/
theorem sqrtOverlap (a b w : ℝ) (hw : 0 ≤ w)
    (hwa : w ≤ a) (hwb : w ≤ b) :
    Real.sqrt (a-w) * Real.sqrt (b-w) ≤ Real.sqrt (a*b) - w := by
  have ha := le_trans hw hwa
  have hb := le_trans hw hwb
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hsc := Real.sq_sqrt (sub_nonneg.mpr hwa)
  have hsd := Real.sq_sqrt (sub_nonneg.mpr hwb)
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have hs : Real.sqrt a * Real.sqrt b = Real.sqrt (a*b) := by
    rw [Real.sqrt_mul ha]
  rw [← hs]
  have hh : w ≤ Real.sqrt a * Real.sqrt b := by
    rcases le_total (Real.sqrt a) (Real.sqrt b) with h | h
    · have hm := mul_le_mul_of_nonneg_left h hx
      nlinarith only [hm,hsa,hwa]
    · have hm := mul_le_mul_of_nonneg_right h hy
      nlinarith only [hm,hsb,hwb]
  apply nonnegLeOfSqLe _ _ (sub_nonneg.mpr hh)
  have hpos := mul_nonneg hw (sq_nonneg (Real.sqrt a - Real.sqrt b))
  have hleft : (Real.sqrt (a-w)*Real.sqrt (b-w))^2 = (a-w)*(b-w) := by
    rw [mul_pow,hsc,hsd]
  have hright : (Real.sqrt a * Real.sqrt b-w)^2 =
      a*b-2*w*(Real.sqrt a * Real.sqrt b)+w^2 := by
    calc
      _ = (Real.sqrt a)^2*(Real.sqrt b)^2 -
          2*w*(Real.sqrt a * Real.sqrt b)+w^2 := by ring
      _ = _ := by rw [hsa,hsb]
  have hpos' : 0 ≤ w*(a+b-2*Real.sqrt a*Real.sqrt b) := by
    calc
      0 ≤ w*(Real.sqrt a-Real.sqrt b)^2 := hpos
      _ = w*((Real.sqrt a)^2+(Real.sqrt b)^2-
            2*Real.sqrt a*Real.sqrt b) := by ring
      _ = _ := by rw [hsa,hsb]
  rw [hleft,hright]
  nlinarith only [hpos']

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators


/-- Equality in the sharp three-pair optimization forces flat first weights
and equality of the three weighted second defects. -/
theorem threePairEquality (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : a^2+b^2+c^2=1)
    (he : 2*(a*b*x*y+a*c*x*z+b*c*y*z) -
      (a*x^2+b*y^2+c*z^2)^2 = 1/3) :
    a=b ∧ b=c ∧ a*x^2=b*y^2 ∧ b*y^2=c*z^2 ∧
      a*b*x*y+a*c*x*z+b*c*y*z=1/3 := by
  let S := a*b+a*c+b*c
  let T := a*b*x*y+a*c*x*z+b*c*y*z
  let Q := a*b*(x*y)^2+a*c*(x*z)^2+b*c*(y*z)^2
  let V := a*x^2+b*y^2+c*z^2
  have hs : S ≤ 1 := by
    dsimp [S]
    nlinarith only [hn,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hq : 0 ≤ Q := add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x*y)))
    (mul_nonneg (mul_nonneg ha hc) (sq_nonneg (x*z))))
    (mul_nonneg (mul_nonneg hb hc) (sq_nonneg (y*z)))
  have hcs : T^2 ≤ S*Q := by
    simpa only [T,S,Q,mul_assoc] using weightedPairs (a*b) (a*c) (b*c) (x*y) (x*z) (y*z)
      (mul_nonneg ha hb) (mul_nonneg ha hc) (mul_nonneg hb hc)
  have hsq := mul_nonneg (sub_nonneg.mpr hs) hq
  have hpair : T^2 ≤ Q := by nlinarith only [hcs,hsq]
  have hv : 3*Q ≤ V^2 := by
    dsimp [Q,V]
    nlinarith only [sq_nonneg (a*x^2-b*y^2),sq_nonneg (a*x^2-c*z^2),sq_nonneg (b*y^2-c*z^2)]
  change 2*T-V^2=1/3 at he
  have ht0 : (T-1/3)^2=0 := by
    nlinarith only [he,hpair,hv,sq_nonneg (T-1/3)]
  have ht : T=1/3 := by nlinarith only [ht0]
  have hV : V^2=1/3 := by linarith only [he,ht]
  have hQ : Q=1/9 := by
    rw [ht] at hpair
    linarith only [hpair,hv,hV]
  have hS : S=1 := by
    rw [ht,hQ] at hcs
    linarith only [hcs,hs]
  dsimp [S] at hS
  have hab : (a-b)^2=0 := by
    nlinarith only [hn,hS,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hbc : (b-c)^2=0 := by
    nlinarith only [hn,hS,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have hQV : 3*Q=V^2 := by linarith only [hQ,hV]
  dsimp [Q,V] at hQV
  have hxy : (a*x^2-b*y^2)^2=0 := by
    nlinarith only [hQV,sq_nonneg (a*x^2-b*y^2),sq_nonneg (a*x^2-c*z^2),sq_nonneg (b*y^2-c*z^2)]
  have hyz : (b*y^2-c*z^2)^2=0 := by
    nlinarith only [hQV,sq_nonneg (a*x^2-b*y^2),sq_nonneg (a*x^2-c*z^2),sq_nonneg (b*y^2-c*z^2)]
  exact ⟨by nlinarith only [hab],by nlinarith only [hbc],
    by nlinarith only [hxy],by nlinarith only [hyz],ht⟩


set_option maxHeartbeats 2000000 in
/-- Equality in the full scalar rank-three bound forces the pair, Gram and
variance inequalities to be equalities. This is the first rigidity step. -/
theorem rankThreeEquality (a b c d e f x y z q12 q13 q23 w12 w13 w23 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2=1)
    (h12 : q12 ≤ d*e+x*y-w12)
    (h13 : q13 ≤ d*f+x*z-w13)
    (h23 : q23 ≤ e*f+y*z-w23)
    (hg : (a*x^2+b*y^2+c*z^2)^2 ≤
      a^2*(x^2-d^2)+b^2*(y^2-e^2)+c^2*(z^2-f^2)+
        2*(a*b*w12+a*c*w13+b*c*w23))
    (he : a^2*(1-d^2-x^2)+b^2*(1-e^2-y^2)+c^2*(1-f^2-z^2)+
      2*(a*b*q12+a*c*q13+b*c*q23)=4/3) :
    a=b ∧ b=c ∧ a*d=b*e ∧ b*e=c*f ∧
    a*x^2=b*y^2 ∧ b*y^2=c*z^2 ∧
    q12=d*e+x*y-w12 ∧ q13=d*f+x*z-w13 ∧ q23=e*f+y*z-w23 ∧
    (a*x^2+b*y^2+c*z^2)^2 =
      a^2*(x^2-d^2)+b^2*(y^2-e^2)+c^2*(z^2-f^2)+
        2*(a*b*w12+a*c*w13+b*c*w23) ∧
    a*b*x*y+a*c*x*z+b*c*y*z=1/3 := by
  have h₁ := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h12)
  have h₂ := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr h13)
  have h₃ := mul_nonneg (mul_nonneg hb hc) (sub_nonneg.mpr h23)
  have hu : 2*(a*b*d*e+a*c*d*f+b*c*e*f) ≤
      2*(a^2*d^2+b^2*e^2+c^2*f^2) := by
    nlinarith only [sq_nonneg (a*d-b*e),sq_nonneg (a*d-c*f),sq_nonneg (b*e-c*f)]
  have hv := threePairBound a b c x y z ha hb hc hn
  have heV : 2*(a*b*x*y+a*c*x*z+b*c*y*z)-
      (a*x^2+b*y^2+c*z^2)^2=1/3 := by
    nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,hv]
  obtain ⟨hab,hbc,hxy,hyz,ht⟩ := threePairEquality a b c x y z ha hb hc hn heV
  have hap : 0<a := by
    by_contra! h
    have haz := le_antisymm h ha
    rw [← hbc,← hab,haz] at hn
    norm_num at hn
  have hbp : 0<b := hab ▸ hap
  have hcp : 0<c := hbc ▸ hbp
  have huE : 2*(a*b*d*e+a*c*d*f+b*c*e*f) =
      2*(a^2*d^2+b^2*e^2+c^2*f^2) := by
    nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,heV]
  have hde : (a*d-b*e)^2=0 := by
    nlinarith only [huE,sq_nonneg (a*d-b*e),sq_nonneg (a*d-c*f),sq_nonneg (b*e-c*f)]
  have hef : (b*e-c*f)^2=0 := by
    nlinarith only [huE,sq_nonneg (a*d-b*e),sq_nonneg (a*d-c*f),sq_nonneg (b*e-c*f)]
  have h12E : a*b*(d*e+x*y-w12-q12)=0 := by
    nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,heV]
  have h13E : a*c*(d*f+x*z-w13-q13)=0 := by
    nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,heV]
  have h23E : b*c*(e*f+y*z-w23-q23)=0 := by
    nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,heV]
  have h12z := (mul_eq_zero.mp h12E).resolve_left (ne_of_gt (mul_pos hap hbp))
  have h13z := (mul_eq_zero.mp h13E).resolve_left (ne_of_gt (mul_pos hap hcp))
  have h23z := (mul_eq_zero.mp h23E).resolve_left (ne_of_gt (mul_pos hbp hcp))
  exact ⟨hab,hbc,by nlinarith only [hde],by nlinarith only [hef],hxy,hyz,
    by linarith only [h12z],by linarith only [h13z],by linarith only [h23z],
    by nlinarith only [he,hn,h₁,h₂,h₃,hg,hu,heV],ht⟩


/-- Flat Schmidt weights and flat squared second defects at saturation. -/
theorem flatThreeValues (a b c x y z : ℝ)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : a^2+b^2+c^2=1) (hab : a=b) (hbc : b=c)
    (hxy : a*x^2=b*y^2) (hyz : b*y^2=c*z^2)
    (ht : a*b*x*y+a*c*x*z+b*c*y*z=1/3) :
    a^2=1/3 ∧ b^2=1/3 ∧ c^2=1/3 ∧ x^2=1/3 ∧ y^2=1/3 ∧ z^2=1/3 := by
  subst c
  subst b
  have ha2 : a^2=1/3 := by nlinarith only [hn]
  have ha0 : a≠0 := by
    intro h
    rw [h] at ha2
    norm_num at ha2
  have hxy2 : x^2=y^2 := mul_left_cancel₀ ha0 hxy
  have hyz2 : y^2=z^2 := mul_left_cancel₀ ha0 hyz
  have hxy' : x=y := le_antisymm (nonnegLeOfSqLe x y hy hxy2.le)
    (nonnegLeOfSqLe y x hx hxy2.ge)
  have hyz' : y=z := le_antisymm (nonnegLeOfSqLe y z hz hyz2.le)
    (nonnegLeOfSqLe z y hy hyz2.ge)
  subst z
  subst y
  have hmul := congrArg (fun t : ℝ => t*x^2) ha2
  have hx2 : x^2=1/3 := by nlinarith only [ht,hmul]
  exact ⟨ha2,ha2,ha2,hx2,hx2,hx2⟩

section ComplexMatrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real trace pairing on complex square matrices. -/
def tracePair (A B : Matrix n n ℂ) : ℝ := (Matrix.trace (A * B)).re

/-- Trace of a product of positive semidefinite matrices is nonnegative.
This is the positivity input of the two-coordinate trace lemma. -/
theorem psdTraceProduct (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B = Cᴴ * C at hC
  rw [hC, Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same C).trace_nonneg

theorem psdTracePair (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ tracePair A B :=
  (RCLike.nonneg_iff.mp (psdTraceProduct A B hA hB)).1

/-- The trace argument preceding the two independent scalar minimizations.
The four PSD tests are the matrix inequalities R ± D and S ± D. -/
theorem twoCoordinateTrace (R S D : Matrix n n ℂ)
    (hrp : (R + D).PosSemidef) (hrm : (R - D).PosSemidef)
    (hsp : (S + D).PosSemidef) (hsm : (S - D).PosSemidef) :
    tracePair D D ≤ tracePair R S := by
  have h₁ := psdTracePair (R + D) (S - D) hrp hsm
  have h₂ := psdTracePair (R - D) (S + D) hrm hsp
  simp only [tracePair, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Complex.add_re,
    Complex.sub_re] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

/-- Zero trace of a product of positive matrices forces the product to vanish. -/
theorem psdTraceZeroProduct (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ht : Matrix.trace (A * B) = 0) : A * B = 0 := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change B = Cᴴ * C at hC
  change A = Dᴴ * D at hD
  have hpos := hA.mul_mul_conjTranspose_same C
  have hzero : C * A * Cᴴ = 0 := by
    apply hpos.trace_eq_zero_iff.mp
    rw [hC, Matrix.trace_mul_cycle', ← Matrix.mul_assoc] at ht
    exact ht
  have hprod : (D * Cᴴ)ᴴ * (D * Cᴴ) = 0 := by
    rw [hD] at hzero
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      C * Dᴴ * (D * Cᴴ) = C * (Dᴴ * D) * Cᴴ := by noncomm_ring
      _ = 0 := hzero
  have hz : D * Cᴴ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hprod
  rw [hD,hC]
  calc
    (Dᴴ * D) * (Cᴴ * C) = Dᴴ * (D * Cᴴ) * C := by noncomm_ring
    _ = 0 := by rw [hz, Matrix.mul_zero, Matrix.zero_mul]

/-- The two-coordinate equality argument: both positive products vanish. -/
theorem twoCoordinateEquality (R S D : Matrix n n ℂ)
    (hrp : (R + D).PosSemidef) (hrm : (R - D).PosSemidef)
    (hsp : (S + D).PosSemidef) (hsm : (S - D).PosSemidef)
    (he : tracePair D D = tracePair R S) :
    (R + D) * (S - D) = 0 ∧ (R - D) * (S + D) = 0 := by
  have h₁ := psdTraceProduct (R + D) (S - D) hrp hsm
  have h₂ := psdTraceProduct (R - D) (S + D) hrm hsp
  have hr₁ := (RCLike.nonneg_iff.mp h₁).1
  have hr₂ := (RCLike.nonneg_iff.mp h₂).1
  change 0 ≤ (Matrix.trace ((R + D) * (S - D))).re at hr₁
  change 0 ≤ (Matrix.trace ((R - D) * (S + D))).re at hr₂
  have hi₁ := (RCLike.nonneg_iff.mp h₁).2
  have hi₂ := (RCLike.nonneg_iff.mp h₂).2
  have hsum :
      (Matrix.trace ((R + D) * (S - D))).re +
      (Matrix.trace ((R - D) * (S + D))).re = 0 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    unfold tracePair at he
    linarith only [he]
  constructor
  · apply psdTraceZeroProduct _ _ hrp hsm
    apply Complex.ext
    · simp only [Complex.zero_re]
      linarith only [hr₁,hr₂,hsum]
    · simpa using hi₁
  · apply psdTraceZeroProduct _ _ hrm hsp
    apply Complex.ext
    · simp only [Complex.zero_re]
      linarith only [hr₁,hr₂,hsum]
    · simpa using hi₂

/-- Algebraic consequence of the two vanishing products in the equality proof. -/
theorem twoCoordinateRigidity (R S D : Matrix n n ℂ)
    (h₁ : (R+D)*(S-D) = 0) (h₂ : (R-D)*(S+D) = 0) :
    R*S = D*D ∧ R*D = D*S := by
  have hsum : (R+D)*(S-D)+(R-D)*(S+D) = 0 := by rw [h₁,h₂,add_zero]
  have hdiff : (R-D)*(S+D)-(R+D)*(S-D) = 0 := by rw [h₁,h₂,sub_zero]
  have hs : (R*S-D*D)+(R*S-D*D) = 0 := by
    calc
      _ = (R+D)*(S-D)+(R-D)*(S+D) := by noncomm_ring
      _ = 0 := hsum
  have hd : (R*D-D*S)+(R*D-D*S) = 0 := by
    calc
      _ = (R-D)*(S+D)-(R+D)*(S-D) := by noncomm_ring
      _ = 0 := hdiff
  constructor
  · apply sub_eq_zero.mp
    ext i j
    have h := congrArg (fun M : Matrix n n ℂ => M i j) hs
    simp only [Matrix.add_apply, Matrix.zero_apply] at h
    change (R*S-D*D) i j = 0
    linear_combination h / 2
  · apply sub_eq_zero.mp
    ext i j
    have h := congrArg (fun M : Matrix n n ℂ => M i j) hd
    simp only [Matrix.add_apply, Matrix.zero_apply] at h
    change (R*D-D*S) i j = 0
    linear_combination h / 2

/-- Entrywise form of diagonal filtering. -/
def filtered (d : n → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => d i * A i j * d j

/-- Schmidt-basis contraction identity, with the ordinary transpose on J.
The weights d are square roots of the products of the two Schmidt amplitudes. -/
theorem schmidtTraceIdentity (d : n → ℂ) (J K : Matrix n n ℂ) :
    (∑ i, ∑ j, d i^2 * d j^2 * J i j * K i j) =
      Matrix.trace (filtered d Jᵀ * filtered d K) := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, filtered,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Ordinary transpose and compression preserve positive semidefiniteness. -/
theorem transposeCompression {m : Type*} (J : Matrix n n ℂ)
    (hJ : J.PosSemidef) (e : m → n) :
    (Jᵀ.submatrix e e).PosSemidef := hJ.transpose.submatrix e


/-- Squaring a Hermitian matrix gives a nonnegative real trace. -/
theorem tracePairSelfNonneg (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    0 ≤ tracePair A A := by
  have h := Matrix.posSemidef_conjTranspose_mul_self A
  rw [hA.eq] at h
  exact (RCLike.nonneg_iff.mp h.trace_nonneg).1

theorem tracePairSymm (A B : Matrix n n ℂ) : tracePair A B = tracePair B A := by
  simp only [tracePair]
  rw [Matrix.trace_mul_comm]

theorem tracePairAddLeft (A B C : Matrix n n ℂ) :
    tracePair (A+B) C = tracePair A C + tracePair B C := by
  simp only [tracePair,Matrix.add_mul,Matrix.trace_add,Complex.add_re]

theorem tracePairSubLeft (A B C : Matrix n n ℂ) :
    tracePair (A-B) C = tracePair A C - tracePair B C := by
  simp only [tracePair,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]

theorem tracePairSmulLeft (t : ℝ) (A B : Matrix n n ℂ) :
    tracePair ((t : ℂ) • A) B = t * tracePair A B := by
  simp [tracePair,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re]

/-- Normalized Hilbert--Schmidt Cauchy--Schwarz, proved by a nonnegative square.
This is the global Gram inequality used in the rank-three proof. -/
theorem normalizedTraceCS (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hn : tracePair B B = 1) :
    tracePair A B ^ 2 ≤ tracePair A A := by
  let t := tracePair A B
  have ht : IsSelfAdjoint (t : ℂ) := by simp [IsSelfAdjoint]
  have hH := hA.sub (hB.smul ht)
  have h := tracePairSelfNonneg (A-(t:ℂ) • B) hH
  rw [tracePairSubLeft, tracePairSmulLeft,
      tracePairSymm A (A-(t:ℂ) • B),
      tracePairSymm B (A-(t:ℂ) • B),
      tracePairSubLeft, tracePairSubLeft, tracePairSmulLeft,tracePairSmulLeft,
      tracePairSymm B A,hn] at h
  dsimp [t] at h
  nlinarith only [h]


theorem tracePairAddRight (A B C : Matrix n n ℂ) :
    tracePair A (B+C) = tracePair A B + tracePair A C := by
  simp only [tracePair,Matrix.mul_add,Matrix.trace_add,Complex.add_re]

theorem tracePairSubRight (A B C : Matrix n n ℂ) :
    tracePair A (B-C) = tracePair A B - tracePair A C := by
  simp only [tracePair,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]

theorem tracePairSmulRight (t : ℝ) (A B : Matrix n n ℂ) :
    tracePair A ((t : ℂ) • B) = t * tracePair A B := by
  rw [tracePairSymm A ((t:ℂ) • B),tracePairSmulLeft,tracePairSymm B A]

theorem tracePairRealSmulLeft (t : ℝ) (A B : Matrix n n ℂ) :
    tracePair (t • A) B = t * tracePair A B := by
  unfold tracePair
  rw [Matrix.smul_mul,Matrix.trace_smul]
  exact RCLike.smul_re (K := ℂ) t (Matrix.trace (A*B))

theorem tracePairRealSmulRight (t : ℝ) (A B : Matrix n n ℂ) :
    tracePair A (t • B) = t * tracePair A B := by
  rw [tracePairSymm A (t • B),tracePairRealSmulLeft,tracePairSymm B A]

/-- Three-matrix Gram inequality, with no scalar Gram assumption. -/
theorem gramThree (B P Q T : Matrix n n ℂ) (a b c : ℝ)
    (hB : B.IsHermitian) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hT : T.IsHermitian) (hn : tracePair B B = 1) :
    (a*tracePair B P+b*tracePair B Q+c*tracePair B T)^2 ≤
      a^2*tracePair P P+b^2*tracePair Q Q+c^2*tracePair T T+
      2*(a*b*tracePair P Q+a*c*tracePair P T+b*c*tracePair Q T) := by
  let X := (a:ℂ) • P + (b:ℂ) • Q + (c:ℂ) • T
  have ha : IsSelfAdjoint (a:ℂ) := by simp [IsSelfAdjoint]
  have hb : IsSelfAdjoint (b:ℂ) := by simp [IsSelfAdjoint]
  have hc : IsSelfAdjoint (c:ℂ) := by simp [IsSelfAdjoint]
  have hX : X.IsHermitian := (hP.smul ha).add (hQ.smul hb) |>.add (hT.smul hc)
  have h := normalizedTraceCS X B hX hB hn
  dsimp [X] at h
  simp only [tracePairAddLeft,tracePairAddRight,tracePairSmulLeft,tracePairSmulRight,
    tracePairRealSmulLeft,tracePairRealSmulRight] at h
  rw [tracePairSymm P B,tracePairSymm Q B,tracePairSymm T B,
      tracePairSymm Q P,tracePairSymm T P,tracePairSymm T Q] at h
  nlinarith only [h]

/-- Diagonal defect identity: v-u = Tr(P²). -/
theorem diagonalDefectGram (B P : Matrix n n ℂ) :
    tracePair P P = tracePair B P-tracePair (B-P) P := by
  rw [tracePairSubLeft]
  ring

/-- Diagonal filtered energy identity: Tr(U²)=1-u-v for U=B-P. -/
theorem diagonalDefectEnergy (B P : Matrix n n ℂ) (hn : tracePair B B = 1) :
    tracePair (B-P) (B-P) = 1-tracePair (B-P) P-tracePair B P := by
  simp only [tracePairSubLeft,tracePairSubRight,tracePairSymm P B,hn]
  ring

/-- Rank-three matrix trace theorem: the Gram bound and all diagonal defects are
derived from positive matrices. The remaining three hypotheses are precisely
the off-diagonal trace inequalities, to be derived from product positivity. -/
theorem rankThreeFromTraceData (B P Q T : Matrix n n ℂ)
    (a b c q12 q13 q23 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : a^2+b^2+c^2=1)
    (hB : B.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hT : T.PosSemidef) (hUP : (B-P).PosSemidef)
    (hUQ : (B-Q).PosSemidef) (hUT : (B-T).PosSemidef)
    (hBn : tracePair B B = 1)
    (h12 : q12 ≤ Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q)-tracePair P Q)
    (h13 : q13 ≤ Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-T) T)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B T)-tracePair P T)
    (h23 : q23 ≤ Real.sqrt (tracePair (B-Q) Q)*Real.sqrt (tracePair (B-T) T)+
      Real.sqrt (tracePair B Q)*Real.sqrt (tracePair B T)-tracePair Q T) :
    a^2*tracePair (B-P) (B-P)+b^2*tracePair (B-Q) (B-Q)+
      c^2*tracePair (B-T) (B-T)+2*(a*b*q12+a*c*q13+b*c*q23) ≤ 4/3 := by
  have huP := psdTracePair (B-P) P hUP hP
  have huQ := psdTracePair (B-Q) Q hUQ hQ
  have huT := psdTracePair (B-T) T hUT hT
  have hvP := psdTracePair B P hB hP
  have hvQ := psdTracePair B Q hB hQ
  have hvT := psdTracePair B T hB hT
  have hgram := gramThree B P Q T a b c hB.isHermitian hP.isHermitian
    hQ.isHermitian hT.isHermitian hBn
  rw [diagonalDefectGram B P,diagonalDefectGram B Q,diagonalDefectGram B T] at hgram
  have hg :
    (a*(Real.sqrt (tracePair B P))^2+b*(Real.sqrt (tracePair B Q))^2+
      c*(Real.sqrt (tracePair B T))^2)^2 ≤
    a^2*((Real.sqrt (tracePair B P))^2-(Real.sqrt (tracePair (B-P) P))^2)+
    b^2*((Real.sqrt (tracePair B Q))^2-(Real.sqrt (tracePair (B-Q) Q))^2)+
    c^2*((Real.sqrt (tracePair B T))^2-(Real.sqrt (tracePair (B-T) T))^2)+
      2*(a*b*tracePair P Q+a*c*tracePair P T+b*c*tracePair Q T) := by
    simpa only [Real.sq_sqrt huP,Real.sq_sqrt huQ,Real.sq_sqrt huT,
      Real.sq_sqrt hvP,Real.sq_sqrt hvQ,Real.sq_sqrt hvT] using hgram
  have h := rankThree a b c (Real.sqrt (tracePair (B-P) P))
    (Real.sqrt (tracePair (B-Q) Q)) (Real.sqrt (tracePair (B-T) T))
    (Real.sqrt (tracePair B P)) (Real.sqrt (tracePair B Q))
    (Real.sqrt (tracePair B T)) q12 q13 q23
    (tracePair P Q) (tracePair P T) (tracePair Q T) ha hb hc hn h12 h13 h23 hg
  rw [diagonalDefectEnergy B P hBn,diagonalDefectEnergy B Q hBn,diagonalDefectEnergy B T hBn]
  simpa only [Real.sq_sqrt huP,Real.sq_sqrt huQ,Real.sq_sqrt huT,
    Real.sq_sqrt hvP,Real.sq_sqrt hvQ,Real.sq_sqrt hvT] using h


/-- Weighted two-coordinate diagonal average used in the block-positivity tests. -/
noncomputable def weightedAverage (s : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  ((s/2 : ℝ):ℂ) • A + ((1/(2*s) : ℝ):ℂ) • B

/-- The four phase tests for the real and imaginary Hermitian off-diagonal parts. -/
def phaseTests (A B H L : Matrix n n ℂ) : Prop :=
  ∀ s : ℝ, 0 < s →
    (weightedAverage s A B + H).PosSemidef ∧
    (weightedAverage s A B - H).PosSemidef ∧
    (weightedAverage s A B + L).PosSemidef ∧
    (weightedAverage s A B - L).PosSemidef

theorem weightedTraceExpansion (B P Q : Matrix n n ℂ) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) :
    tracePair (weightedAverage s (B-P) (B-Q)) (weightedAverage t P Q) =
      ((s*t)*tracePair (B-P) P + tracePair (B-Q) Q/(s*t) +
        (s/t)*(tracePair B Q-tracePair P Q) +
        (t/s)*(tracePair B P-tracePair P Q))/4 := by
  simp only [weightedAverage,tracePairAddLeft,tracePairAddRight,
    tracePairSmulLeft,tracePairSmulRight,tracePairSubLeft,tracePairSymm Q P]
  field_simp [ne_of_gt hs,ne_of_gt ht] <;> ring

/-- The two positive scale combinations s*t and s/t can vary independently. -/
theorem independentScales (z w : ℝ) (hz : 0 < z) (hw : 0 < w) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s*t=z ∧ s/t=w ∧ t/s=1/w := by
  let s := Real.sqrt (z*w)
  let t := z/s
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hz hw)
  have ht : 0 < t := div_pos hz hs
  have hs2 : s^2 = z*w := Real.sq_sqrt (mul_nonneg hz.le hw.le)
  have hst : s*t=z := by
    dsimp [t]
    field_simp [ne_of_gt hs]
  have hsw : s/t=w := by
    apply (div_eq_iff (ne_of_gt ht)).2
    change s = w*(z/s)
    rw [← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hs)).2
    nlinarith only [hs2]
  have hrel : s=w*t := (div_eq_iff (ne_of_gt ht)).1 hsw
  have hts : t/s=1/w := by
    field_simp [ne_of_gt hs,ne_of_gt hw] <;> nlinarith only [hrel]
  exact ⟨s,t,hs,ht,hst,hsw,hts⟩

/-- The complete optimized off-diagonal trace estimate from the phase tests.
No numerical optimization, invertibility of the defects or attainment assumption. -/
theorem pairBoundFromTests (B P Q H L : Matrix n n ℂ)
    (hB : B.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hUP : (B-P).PosSemidef) (hUQ : (B-Q).PosSemidef)
    (hU : phaseTests (B-P) (B-Q) H L) (hD : phaseTests P Q H L) :
    tracePair H H + tracePair L L ≤
      Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q)-tracePair P Q := by
  have huP := psdTracePair (B-P) P hUP hP
  have huQ := psdTracePair (B-Q) Q hUQ hQ
  have hvP := psdTracePair B P hB hP
  have hvQ := psdTracePair B Q hB hQ
  have hw := psdTracePair P Q hP hQ
  have hcrossP := psdTracePair (B-Q) P hUQ hP
  rw [tracePairSubLeft,tracePairSymm Q P] at hcrossP
  have hcrossQ := psdTracePair (B-P) Q hUP hQ
  rw [tracePairSubLeft] at hcrossQ
  have hall : ∀ z : ℝ, 0 < z → ∀ w : ℝ, 0 < w →
      tracePair H H+tracePair L L ≤
      (tracePair (B-P) P*z+tracePair (B-Q) Q/z+
      (tracePair B Q-tracePair P Q)*w+(tracePair B P-tracePair P Q)/w)/2 := by
    intro z hz w hwp
    obtain ⟨s,t,hs,ht,hst,hsw,hts⟩ := independentScales z w hz hwp
    obtain ⟨hp,hm,lp,lm⟩ := hU s hs
    obtain ⟨hqp,hqm,lqp,lqm⟩ := hD t ht
    have hh := twoCoordinateTrace _ _ H hp hm hqp hqm
    have hl := twoCoordinateTrace _ _ L lp lm lqp lqm
    calc
      _ ≤ 2*tracePair (weightedAverage s (B-P) (B-Q)) (weightedAverage t P Q) := by
        linarith only [hh,hl]
      _ = _ := by rw [weightedTraceExpansion B P Q s t hs ht,hst,hsw,hts]; ring
  have hmin := doubleAMGMInf _ _ _ _ _ huP huQ hcrossQ hcrossP hall
  rw [Real.sqrt_mul huP,Real.sqrt_mul hcrossQ] at hmin
  have hov := sqrtOverlap (tracePair B Q) (tracePair B P) (tracePair P Q)
    hw (sub_nonneg.mp hcrossQ) (sub_nonneg.mp hcrossP)
  rw [Real.sqrt_mul hvQ] at hov
  nlinarith only [hmin,hov]

/-- The rank-three trace estimate with all scalar pair inequalities derived from
the twelve families of positive phase tests for the three matrix pairs. -/
theorem rankThreeFromPhaseTests (B P Q T H12 L12 H13 L13 H23 L23 : Matrix n n ℂ)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : a^2+b^2+c^2=1)
    (hB : B.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hT : T.PosSemidef)
    (hUP : (B-P).PosSemidef) (hUQ : (B-Q).PosSemidef) (hUT : (B-T).PosSemidef)
    (hBn : tracePair B B = 1)
    (hU12 : phaseTests (B-P) (B-Q) H12 L12) (hD12 : phaseTests P Q H12 L12)
    (hU13 : phaseTests (B-P) (B-T) H13 L13) (hD13 : phaseTests P T H13 L13)
    (hU23 : phaseTests (B-Q) (B-T) H23 L23) (hD23 : phaseTests Q T H23 L23) :
    a^2*tracePair (B-P) (B-P)+b^2*tracePair (B-Q) (B-Q)+
      c^2*tracePair (B-T) (B-T)+
      2*(a*b*(tracePair H12 H12+tracePair L12 L12)+
        a*c*(tracePair H13 H13+tracePair L13 L13)+
        b*c*(tracePair H23 H23+tracePair L23 L23)) ≤ 4/3 := by
  exact rankThreeFromTraceData B P Q T a b c _ _ _ ha hb hc hn
    hB hP hQ hT hUP hUQ hUT hBn
    (pairBoundFromTests B P Q H12 L12 hB hP hQ hUP hUQ hU12 hD12)
    (pairBoundFromTests B P T H13 L13 hB hP hT hUP hUT hU13 hD13)
    (pairBoundFromTests B Q T H23 L23 hB hQ hT hUQ hUT hU23 hD23)


/-- Full trace Cauchy--Schwarz for Hermitian matrices, including zero energy. -/
theorem tracePairCauchySchwarz (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    tracePair A B ^ 2 ≤ tracePair A A * tracePair B B := by
  let x := tracePair A A
  let y := tracePair A B
  let z := tracePair B B
  have hx : 0 ≤ x := tracePairSelfNonneg A hA
  have hz : 0 ≤ z := tracePairSelfNonneg B hB
  have hquad (t : ℝ) : 0 ≤ x-2*t*y+t^2*z := by
    have ht : IsSelfAdjoint (t:ℂ) := by simp [IsSelfAdjoint]
    have h := tracePairSelfNonneg (A-(t:ℂ) • B) (hA.sub (hB.smul ht))
    simp only [tracePairSubLeft,tracePairSubRight,tracePairSmulLeft,
      tracePairSmulRight,tracePairRealSmulLeft,tracePairRealSmulRight,
      tracePairSymm B A] at h
    change 0 ≤ x-t*y-(t*(y-t*z)) at h
    nlinarith only [h]
  change y^2 ≤ x*z
  by_cases hz0 : z=0
  · by_cases hy : y=0
    · simp [hz0,hy]
    · have h := hquad ((x+1)/(2*y))
      have ht : 2*((x+1)/(2*y))*y=x+1 := by field_simp [hy]
      rw [hz0,mul_zero,add_zero,ht] at h
      linarith
  · have h := mul_nonneg (hquad (y/z)) hz
    have heq : (x-2*(y/z)*y+(y/z)^2*z)*z=x*z-y^2 := by
      field_simp [hz0] <;> ring
    rw [heq] at h
    linarith

theorem realDiagonalHermitian (d : n → ℝ) :
    (Matrix.diagonal (fun i => (d i:ℂ))).IsHermitian := by
  rw [Matrix.isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

theorem realFilteredPsd (d : n → ℝ) (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (filtered (fun i => (d i:ℂ)) A).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same (Matrix.diagonal (fun i => (d i:ℂ)))
  rw [(realDiagonalHermitian d).eq] at h
  convert h using 1
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

/-- Transfer the common filtered bound to the tensor trace contraction. -/
theorem diagonalTensorTransfer (d : n → ℝ) (J K : Matrix n n ℂ) (C : ℝ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) (hC : 0 ≤ C)
    (h1 : tracePair (filtered (fun i => (d i:ℂ)) Jᵀ)
      (filtered (fun i => (d i:ℂ)) Jᵀ) ≤ C)
    (h2 : tracePair (filtered (fun i => (d i:ℂ)) K)
      (filtered (fun i => (d i:ℂ)) K) ≤ C) :
    (∑ i, ∑ j, (d i:ℂ)^2*(d j:ℂ)^2*J i j*K i j).re ≤ C := by
  let A := filtered (fun i => (d i:ℂ)) Jᵀ
  let B := filtered (fun i => (d i:ℂ)) K
  have hA := realFilteredPsd d Jᵀ hJ.transpose
  have hB := realFilteredPsd d K hK
  have hcs := tracePairCauchySchwarz A B hA.isHermitian hB.isHermitian
  have h := transfer (tracePair A B) (tracePair A A) (tracePair B B) C
    (tracePairSelfNonneg A hA.isHermitian) (tracePairSelfNonneg B hB.isHermitian)
    hC h1 h2 hcs
  rw [schmidtTraceIdentity (fun i => (d i:ℂ)) J K]
  exact h


/-- Paired Schmidt vector in the actual tensor-product coordinate space. -/
def pairedVector (w : n → ℝ) : n × n → ℂ :=
  fun p => if p.1=p.2 then (w p.1:ℂ) else 0

/-- The paired Schmidt contraction is precisely an expectation of J ⊗ K. -/
theorem pairedExpectation (w : n → ℝ) (J K : Matrix n n ℂ) :
    star (pairedVector w) ⬝ᵥ ((Matrix.kronecker J K) *ᵥ pairedVector w) =
      ∑ i, ∑ j, (w i:ℂ)*(w j:ℂ)*J i j*K i j := by
  classical
  have hv (i j : n) :
      ((Matrix.kronecker J K) *ᵥ pairedVector w) (i,j) =
        ∑ k, J i k*K j k*(w k:ℂ) := by
    change (∑ p : n × n, J i p.1*K j p.2*(if p.1=p.2 then (w p.1:ℂ) else 0)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_eq_single k]
    · simp
    · intro l hl hne
      have hne' : k ≠ l := Ne.symm hne
      simp [hne']
    · simp
  change (∑ p : n × n, star (if p.1=p.2 then (w p.1:ℂ) else 0) *
    ((Matrix.kronecker J K) *ᵥ pairedVector w) p) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, hv]
    have hs : star (w i:ℂ) = (w i:ℂ) := by simp
    rw [hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · intro l hl hne
    have hne' : i ≠ l := Ne.symm hne
    simp [hne']
  · simp


/-- Equality of normalized Hilbert–Schmidt Cauchy–Schwarz gives proportional
Hermitian matrices, not merely equality of scalar traces. -/
theorem normalizedTraceEquality (A B : Matrix n n ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hn : tracePair B B=1)
    (he : tracePair A B^2=tracePair A A) :
    A = (tracePair A B:ℂ) • B := by
  let t := tracePair A B
  let X := A-(t:ℂ) • B
  have ht : IsSelfAdjoint (t:ℂ) := by simp [IsSelfAdjoint]
  have hX : X.IsHermitian := hA.sub (hB.smul ht)
  have hXX : tracePair X X=0 := by
    dsimp [X]
    simp only [tracePairSubLeft,tracePairSubRight,tracePairSmulLeft,tracePairSmulRight,
      tracePairRealSmulLeft,tracePairRealSmulRight,tracePairSymm B A,hn]
    dsimp [t]
    nlinarith only [he]
  have hp := Matrix.posSemidef_conjTranspose_mul_self X
  rw [hX.eq] at hp
  have hn' := hp.trace_nonneg
  have htrace : Matrix.trace (X*X)=0 := by
    apply Complex.ext
    · exact hXX
    · simpa using (RCLike.nonneg_iff.mp hn').2
  have hzero := hp.trace_eq_zero_iff.mp htrace
  have hprod : Xᴴ*X=0 := by rw [hX.eq]; exact hzero
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hprod)

/-- Positive matrices cannot anticommute nontrivially with Hermitian matrices. -/
theorem psdAnticommutingZero (P D : Matrix n n ℂ)
    (hP : P.PosSemidef) (hD : D.IsHermitian) (h : P*D+D*P=0) :
    P*D=0 ∧ D*P=0 := by
  have htrace := congrArg (fun X : Matrix n n ℂ => Matrix.trace (X*D)) h
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.zero_mul,Matrix.trace_zero,
    Matrix.mul_assoc P D D,Matrix.trace_mul_cycle D P D] at htrace
  rw [Matrix.trace_mul_comm (D*D) P] at htrace
  have ht : Matrix.trace (P*(D*D))=0 := by
    exact add_self_eq_zero.mp htrace
  have hd2 := Matrix.posSemidef_conjTranspose_mul_self D
  rw [hD.eq] at hd2
  have hzero := psdTraceZeroProduct P (D*D) hP hd2 ht
  have hprod : (D*P)ᴴ*(D*P)=0 := by
    rw [Matrix.conjTranspose_mul,hD.eq,hP.isHermitian.eq]
    calc
      _ = (P*(D*D))*P := by noncomm_ring
      _ = 0 := by rw [hzero,Matrix.zero_mul]
  have hDP := Matrix.conjTranspose_mul_self_eq_zero.mp hprod
  rw [hDP,add_zero] at h
  exact ⟨h,hDP⟩


/-- From an extremal two-coordinate trace test, derive support annihilation
without using simultaneous diagonalization or an invertible filter. -/
theorem twoCoordinateSupport (R S D : Matrix n n ℂ)
    (hR : R.IsHermitian) (hS : S.PosSemidef) (hD : D.IsHermitian)
    (hP : (R-S).PosSemidef)
    (hrp : (R+D).PosSemidef) (hrm : (R-D).PosSemidef)
    (hsp : (S+D).PosSemidef) (hsm : (S-D).PosSemidef)
    (he : tracePair D D=tracePair R S) :
    (R-S)*D=0 ∧ D*(R-S)=0 ∧ (R-S)*S=0 ∧ S*(R-S)=0 := by
  obtain ⟨h₁,h₂⟩ := twoCoordinateEquality R S D hrp hrm hsp hsm he
  obtain ⟨hrs,hrd⟩ := twoCoordinateRigidity R S D h₁ h₂
  have hsr := congrArg Matrix.conjTranspose hrs
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hR.eq,hS.isHermitian.eq,hD.eq] at hsr
  have hdr := congrArg Matrix.conjTranspose hrd
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hR.eq,hS.isHermitian.eq,hD.eq] at hdr
  have hanti : (R-S)*D+D*(R-S)=0 := by
    calc
      _ = (R*D-D*S)+(D*R-S*D) := by noncomm_ring
      _ = 0 := by rw [hrd,hdr,sub_self,sub_self,add_zero]
  obtain ⟨hpd,hdp⟩ := psdAnticommutingZero (R-S) D hP hD hanti
  let P := R-S
  have hPRS : P*(R*S)=0 := by rw [hrs,← Matrix.mul_assoc]; exact by simpa only [P,hpd,Matrix.zero_mul]
  have hsum : P*P*S+P*(S*S)=0 := by
    calc
      _ = P*(R*S) := by dsimp [P]; noncomm_ring
      _ = 0 := hPRS
  have hp2 := Matrix.posSemidef_conjTranspose_mul_self P
  rw [hP.isHermitian.eq] at hp2
  have hs2 := Matrix.posSemidef_conjTranspose_mul_self S
  rw [hS.isHermitian.eq] at hs2
  have htr := congrArg Matrix.trace hsum
  rw [Matrix.trace_add,Matrix.trace_zero] at htr
  have htr1 := psdTraceProduct (P*P) S hp2 hS
  have htr2 := psdTraceProduct P (S*S) hP hs2
  have hzero : Matrix.trace (P*(S*S))=0 := by
    apply Complex.ext
    · have h₁ := (RCLike.nonneg_iff.mp htr1).1
      have h₂ := (RCLike.nonneg_iff.mp htr2).1
      have hh := congrArg Complex.re htr
      simp only [Complex.add_re,Complex.zero_re] at hh
      change 0 ≤ (Matrix.trace ((P*P)*S)).re at h₁
      change 0 ≤ (Matrix.trace (P*(S*S))).re at h₂
      change (Matrix.trace (P*(S*S))).re=0
      linarith only [h₁,h₂,hh]
    · simpa using (RCLike.nonneg_iff.mp htr2).2
  have hpS2 := psdTraceZeroProduct P (S*S) hP hs2 hzero
  have hnorm : (S*P)ᴴ*(S*P)=0 := by
    rw [Matrix.conjTranspose_mul,hP.isHermitian.eq,hS.isHermitian.eq]
    change (P*S)*(S*P)=0
    calc
      _ = (P*(S*S))*P := by noncomm_ring
      _ = 0 := by rw [hpS2,Matrix.zero_mul]
  have hsp0 := Matrix.conjTranspose_mul_self_eq_zero.mp hnorm
  have hps0 := congrArg Matrix.conjTranspose hsp0
  rw [Matrix.conjTranspose_mul,hP.isHermitian.eq,hS.isHermitian.eq,Matrix.conjTranspose_zero] at hps0
  exact ⟨hpd,hdp,hps0,hsp0⟩


set_option maxHeartbeats 3000000 in
/-- Saturation of the rank-three filtered trace inequality forces flat
weights and a partition of the reference filter by its three defects. -/
theorem rankThreeDefectRigidity (B P Q T : Matrix n n ℂ)
    (a b c q12 q13 q23 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : a^2+b^2+c^2=1)
    (hB : B.PosSemidef) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hT : T.PosSemidef) (hUP : (B-P).PosSemidef)
    (hUQ : (B-Q).PosSemidef) (hUT : (B-T).PosSemidef)
    (hBn : tracePair B B = 1)
    (h12 : q12 ≤ Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q)-tracePair P Q)
    (h13 : q13 ≤ Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-T) T)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B T)-tracePair P T)
    (h23 : q23 ≤ Real.sqrt (tracePair (B-Q) Q)*Real.sqrt (tracePair (B-T) T)+
      Real.sqrt (tracePair B Q)*Real.sqrt (tracePair B T)-tracePair Q T)
    (he : a^2*tracePair (B-P) (B-P)+b^2*tracePair (B-Q) (B-Q)+
      c^2*tracePair (B-T) (B-T)+2*(a*b*q12+a*c*q13+b*c*q23)=4/3) :
    a=b ∧ b=c ∧ tracePair B P=1/3 ∧ tracePair B Q=1/3 ∧ tracePair B T=1/3 ∧
    P+Q+T=B ∧ tracePair (B-P) P=tracePair (B-Q) Q ∧
      tracePair (B-Q) Q=tracePair (B-T) T ∧
      q12=Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q)+
        Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q)-tracePair P Q ∧
      q13=Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-T) T)+
        Real.sqrt (tracePair B P)*Real.sqrt (tracePair B T)-tracePair P T ∧
      q23=Real.sqrt (tracePair (B-Q) Q)*Real.sqrt (tracePair (B-T) T)+
        Real.sqrt (tracePair B Q)*Real.sqrt (tracePair B T)-tracePair Q T := by
  have huP := psdTracePair (B-P) P hUP hP
  have huQ := psdTracePair (B-Q) Q hUQ hQ
  have huT := psdTracePair (B-T) T hUT hT
  have hvP := psdTracePair B P hB hP
  have hvQ := psdTracePair B Q hB hQ
  have hvT := psdTracePair B T hB hT
  have hgram := gramThree B P Q T a b c hB.isHermitian hP.isHermitian
    hQ.isHermitian hT.isHermitian hBn
  rw [diagonalDefectGram B P,diagonalDefectGram B Q,diagonalDefectGram B T] at hgram
  have hg :
    (a*(Real.sqrt (tracePair B P))^2+b*(Real.sqrt (tracePair B Q))^2+
      c*(Real.sqrt (tracePair B T))^2)^2 ≤
    a^2*((Real.sqrt (tracePair B P))^2-(Real.sqrt (tracePair (B-P) P))^2)+
    b^2*((Real.sqrt (tracePair B Q))^2-(Real.sqrt (tracePair (B-Q) Q))^2)+
    c^2*((Real.sqrt (tracePair B T))^2-(Real.sqrt (tracePair (B-T) T))^2)+
      2*(a*b*tracePair P Q+a*c*tracePair P T+b*c*tracePair Q T) := by
    simpa only [Real.sq_sqrt huP,Real.sq_sqrt huQ,Real.sq_sqrt huT,
      Real.sq_sqrt hvP,Real.sq_sqrt hvQ,Real.sq_sqrt hvT] using hgram

  have he' :
      a^2*(1-(Real.sqrt (tracePair (B-P) P))^2-(Real.sqrt (tracePair B P))^2)+
      b^2*(1-(Real.sqrt (tracePair (B-Q) Q))^2-(Real.sqrt (tracePair B Q))^2)+
      c^2*(1-(Real.sqrt (tracePair (B-T) T))^2-(Real.sqrt (tracePair B T))^2)+
      2*(a*b*q12+a*c*q13+b*c*q23)=4/3 := by
    rw [diagonalDefectEnergy B P hBn,diagonalDefectEnergy B Q hBn,diagonalDefectEnergy B T hBn] at he
    simpa only [Real.sq_sqrt huP,Real.sq_sqrt huQ,Real.sq_sqrt huT,
      Real.sq_sqrt hvP,Real.sq_sqrt hvQ,Real.sq_sqrt hvT] using he
  obtain ⟨hab,hbc,hde,hef,hxy,hyz,hq12,hq13,hq23,hge,hTval⟩ := rankThreeEquality a b c
    (Real.sqrt (tracePair (B-P) P)) (Real.sqrt (tracePair (B-Q) Q)) (Real.sqrt (tracePair (B-T) T))
    (Real.sqrt (tracePair B P)) (Real.sqrt (tracePair B Q)) (Real.sqrt (tracePair B T))
    q12 q13 q23 (tracePair P Q) (tracePair P T) (tracePair Q T)
    ha hb hc hn h12 h13 h23 hg he'
  obtain ⟨ha2,hb2,hc2,hv1,hv2,hv3⟩ := flatThreeValues a b c
    (Real.sqrt (tracePair B P)) (Real.sqrt (tracePair B Q)) (Real.sqrt (tracePair B T))
    ha (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hn hab hbc hxy hyz hTval
  rw [Real.sq_sqrt hvP] at hv1
  rw [Real.sq_sqrt hvQ] at hv2
  rw [Real.sq_sqrt hvT] at hv3
  have ha0 : a≠0 := by intro h; rw [h] at ha2; norm_num at ha2
  have hb0 : b≠0 := by intro h; rw [h] at hb2; norm_num at hb2
  rw [← hab] at hde
  rw [← hbc] at hef
  have hdu := mul_left_cancel₀ ha0 hde
  have heu := mul_left_cancel₀ hb0 hef
  have hu1 := congrArg (fun t : ℝ => t^2) hdu
  have hu2 := congrArg (fun t : ℝ => t^2) heu
  rw [Real.sq_sqrt huP,Real.sq_sqrt huQ] at hu1
  rw [Real.sq_sqrt huQ,Real.sq_sqrt huT] at hu2
  rw [Real.sq_sqrt hvP,Real.sq_sqrt hvQ,Real.sq_sqrt hvT,
    Real.sq_sqrt huP,Real.sq_sqrt huQ,Real.sq_sqrt huT,
    ← diagonalDefectGram B P,← diagonalDefectGram B Q,← diagonalDefectGram B T] at hge
  have hAB : tracePair (P+Q+T) B=1 := by
    simp only [tracePairAddLeft,tracePairSymm P B,tracePairSymm Q B,tracePairSymm T B,hv1,hv2,hv3]
    norm_num
  have hAA0 : a^2*tracePair (P+Q+T) (P+Q+T)=a^2 := by
    rw [← hbc,← hab,hv1,hv2,hv3] at hge
    simp only [tracePairAddLeft,tracePairAddRight,tracePairSymm Q P,tracePairSymm T P,tracePairSymm T Q]
    nlinarith only [hge]
  have hAA : tracePair (P+Q+T) (P+Q+T)=1 := by
    apply mul_left_cancel₀ (show a^2≠0 by rw [ha2]; norm_num)
    simpa only [mul_one] using hAA0
  have hsum := normalizedTraceEquality (P+Q+T) B
    ((hP.isHermitian.add hQ.isHermitian).add hT.isHermitian) hB.isHermitian hBn
    (by rw [hAB,hAA]; norm_num)
  have hsum' : P+Q+T=B := by simpa [hAB] using hsum
  exact ⟨hab,hbc,hv1,hv2,hv3,hsum',hu1,hu2,hq12,hq13,hq23⟩



theorem weightedAveragePsd (s : ℝ) (hs : 0 < s) (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (weightedAverage s A B).PosSemidef := by
  have h := (hA.smul (α := ℝ) (show 0 ≤ s/2 by positivity)).add
    (hB.smul (α := ℝ) (show 0 ≤ 1/(2*s) by positivity))
  have he : weightedAverage s A B = (s/2 : ℝ) • A+(1/(2*s):ℝ) • B := by
    ext i j
    have hs (r : ℝ) (z : ℂ) : r • z = (r:ℂ)*z := by
      exact RCLike.real_smul_eq_coe_mul (K := ℂ) r z
    simp only [weightedAverage,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hs]
  rw [he]
  exact h

/-- A PSD product sum can vanish only when each product vanishes. -/
theorem psdSumAnnihilate (A B C : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (he : A*(B+C)=0) : A*B=0 ∧ A*C=0 := by
  have ht := congrArg Matrix.trace he
  rw [Matrix.mul_add,Matrix.trace_add,Matrix.trace_zero] at ht
  have h1 := psdTraceProduct A B hA hB
  have h2 := psdTraceProduct A C hA hC
  have h1r := (RCLike.nonneg_iff.mp h1).1
  have h2r := (RCLike.nonneg_iff.mp h2).1
  change 0 ≤ (Matrix.trace (A*B)).re at h1r
  change 0 ≤ (Matrix.trace (A*C)).re at h2r
  have hsum := congrArg Complex.re ht
  simp only [Complex.add_re,Complex.zero_re] at hsum
  constructor
  · apply psdTraceZeroProduct A B hA hB
    apply Complex.ext
    · change (Matrix.trace (A*B)).re=0
      linarith only [h1r,h2r,hsum]
    · simpa using (RCLike.nonneg_iff.mp h1).2
  · apply psdTraceZeroProduct A C hA hC
    apply Complex.ext
    · change (Matrix.trace (A*C)).re=0
      linarith only [h1r,h2r,hsum]
    · simpa using (RCLike.nonneg_iff.mp h2).2

set_option maxHeartbeats 2000000 in
/-- A saturated off-diagonal estimate annihilates the complementary
defect and forces it orthogonal to both participating defects. -/
theorem saturatedPairSupport (B P Q T H L : Matrix n n ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hT : T.PosSemidef)
    (hUP : (B-P).PosSemidef) (hUQ : (B-Q).PosSemidef)
    (hB : B.PosSemidef) (hsum : P+Q+T=B)
    (hu : tracePair (B-P) P=tracePair (B-Q) Q)
    (hv : tracePair B P=tracePair B Q)
    (hU : phaseTests (B-P) (B-Q) H L) (hD : phaseTests P Q H L)
    (he : tracePair H H+tracePair L L=
      Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q)+
      Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q)-tracePair P Q) :
    T*H=0 ∧ H*T=0 ∧ T*L=0 ∧ L*T=0 ∧ T*P=0 ∧ T*Q=0 ∧
      H*H=(1/4:ℂ) • ((P+Q)*(P+Q)) ∧
      L*L=(1/4:ℂ) • ((P+Q)*(P+Q)) := by
  let R := weightedAverage 1 (B-P) (B-Q)
  let S := weightedAverage 1 P Q
  have hR : R.PosSemidef := weightedAveragePsd 1 (by norm_num) _ _ hUP hUQ
  have hS : S.PosSemidef := weightedAveragePsd 1 (by norm_num) _ _ hP hQ
  obtain ⟨hrp,hrm,hrlp,hrlm⟩ := hU 1 (by norm_num)
  obtain ⟨hsp,hsm,hslp,hslm⟩ := hD 1 (by norm_num)
  have hH : H.IsHermitian := by
    have h := hrp.isHermitian.sub hR.isHermitian
    change (R+H-R).IsHermitian at h
    simpa only [add_sub_cancel_left] using h
  have hL : L.IsHermitian := by
    have h := hrlp.isHermitian.sub hR.isHermitian
    change (R+L-R).IsHermitian at h
    simpa only [add_sub_cancel_left] using h
  have hu0 := psdTracePair (B-P) P hUP hP
  have hv0 := psdTracePair B P hB hP
  have he' : tracePair H H+tracePair L L=
      tracePair (B-P) P+tracePair B P-tracePair P Q := by
    rw [← hu,← hv,← pow_two,Real.sq_sqrt hu0,← pow_two,Real.sq_sqrt hv0] at he
    exact he
  have htr := weightedTraceExpansion B P Q 1 1 (by norm_num) (by norm_num)
  change tracePair R S = _ at htr
  rw [← hu,← hv] at htr
  norm_num at htr
  have hHle := twoCoordinateTrace R S H hrp hrm hsp hsm
  have hLle := twoCoordinateTrace R S L hrlp hrlm hslp hslm
  have heH : tracePair H H=tracePair R S := by linarith only [htr,he',hHle,hLle]
  have heL : tracePair L L=tracePair R S := by linarith only [htr,he',hHle,hLle]
  have hRS : R-S=T := by
    ext i j
    have hh := congrArg (fun M : Matrix n n ℂ => M i j) hsum
    simp only [R,S,weightedAverage,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.of_apply] at *
    norm_num at *
    linear_combination -hh
  have hdef : (R-S).PosSemidef := by rw [hRS]; exact hT
  obtain ⟨hTH,hHT,hTS,_⟩ := twoCoordinateSupport R S H hR.isHermitian hS hH hdef
    hrp hrm hsp hsm heH
  obtain ⟨hTL,hLT,_,_⟩ := twoCoordinateSupport R S L hR.isHermitian hS hL hdef
    hrlp hrlm hslp hslm heL
  rw [hRS] at hTH hHT hTS hTL hLT
  have h2S : (2:ℂ) • S=P+Q := by
    ext i j
    simp [S,weightedAverage,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  have hTPQ : T*(P+Q)=0 := by
    rw [← h2S,Matrix.mul_smul,hTS,smul_zero]
  obtain ⟨hTP,hTQ⟩ := psdSumAnnihilate T P Q hT hP hQ hTPQ
  obtain ⟨hH1,hH2⟩ := twoCoordinateEquality R S H hrp hrm hsp hsm heH
  obtain ⟨hL1,hL2⟩ := twoCoordinateEquality R S L hrlp hrlm hslp hslm heL
  have hHS := (twoCoordinateRigidity R S H hH1 hH2).1
  have hLS := (twoCoordinateRigidity R S L hL1 hL2).1
  have hRSprod : R*S=S*S := by
    have hR' : R=S+T := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hRS
    rw [hR',Matrix.add_mul,hTS,add_zero]
  have hSS : S*S=(1/4:ℂ) • ((P+Q)*(P+Q)) := by
    have hS' : S=(1/2:ℂ) • (P+Q) := by
      ext i j
      simp [S,weightedAverage,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
      ring
    rw [hS',Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    norm_num
  exact ⟨hTH,hHT,hTL,hLT,hTP,hTQ,hHS.symm.trans (hRSprod.trans hSS),hLS.symm.trans (hRSprod.trans hSS)⟩

end ComplexMatrices


section Bipartite

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The (i,j) block of a bipartite operator in a product basis. -/
def operatorBlock (J : Matrix (m × n) (m × n) ℂ) (i j : m) : Matrix n n ℂ :=
  fun k l => J (i,k) (j,l)

/-- The actual partial quadratic compression by a first-party vector. -/
def firstCompression (J : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) : Matrix n n ℂ :=
  fun k l => ∑ i, ∑ j, star (x i) * J (i,k) (j,l) * x j

/-- The natural product-vector embedding y ↦ x ⊗ y. -/
def productColumn (x : m → ℂ) : Matrix (m × n) n ℂ :=
  fun p k => if p.2 = k then x p.1 else 0

def productVector (x : m → ℂ) (y : n → ℂ) : m × n → ℂ :=
  fun p => x p.1 * y p.2

theorem productColumn_mulVec (x : m → ℂ) (y : n → ℂ) :
    productColumn x *ᵥ y = productVector x y := by
  classical
  ext p
  simp [Matrix.mulVec, dotProduct, productColumn, productVector, ite_mul]

theorem firstCompression_eq (J : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) :
    firstCompression J x = Matrix.conjTranspose (productColumn (n := n) x) * J * productColumn (n := n) x := by
  classical
  ext k l
  simp only [firstCompression, Matrix.mul_apply, Matrix.conjTranspose_apply, productColumn,
    Fintype.sum_prod_type, apply_ite, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Product positivity is stated for every actual product vector, not for a
surrogate scalar or an assumed positive phase test. -/
def productPositive (J : Matrix (m × n) (m × n) ℂ) : Prop :=
  J.IsHermitian ∧ ∀ (x : m → ℂ) (y : n → ℂ),
    0 ≤ star (productVector x y) ⬝ᵥ (J *ᵥ productVector x y)

theorem productPositiveCompression (J : Matrix (m × n) (m × n) ℂ)
    (hJ : productPositive J) (x : m → ℂ) :
    (firstCompression J x).PosSemidef := by
  rw [firstCompression_eq]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_conjTranspose_mul_mul (productColumn (n := n) x) hJ.1
  · intro y
    have h := hJ.2 x y
    rw [← productColumn_mulVec x y] at h
    simpa only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul] using h

theorem psdProductPositive (J : Matrix (m × n) (m × n) ℂ) (hJ : J.PosSemidef) :
    productPositive J :=
  ⟨hJ.isHermitian, fun x y => hJ.dotProduct_mulVec_nonneg (productVector x y)⟩

theorem firstCompression_single (J : Matrix (m × n) (m × n) ℂ) (i : m) :
    firstCompression J (Pi.single i 1) = operatorBlock J i i := by
  classical
  ext k l
  simp [firstCompression, operatorBlock, Pi.single_apply, apply_ite, ite_mul, mul_ite]

/-- Exact expansion of a two-coordinate product compression. -/
theorem firstCompression_pair (J : Matrix (m × n) (m × n) ℂ)
    (i j : m) (p q : ℂ) :
    firstCompression J (Pi.single i p + Pi.single j q) =
      (star p*p) • operatorBlock J i i + (star p*q) • operatorBlock J i j +
      (star q*p) • operatorBlock J j i + (star q*q) • operatorBlock J j j := by
  classical
  ext k l
  have hs (u v : m) (r t : ℂ) :
      (∑ x, ∑ y, star ((Pi.single u r : m → ℂ) x) * J (x,k) (y,l) * (Pi.single v t : m → ℂ) y) =
        star r * J (u,k) (v,l) * t := by
    calc
      _ = ∑ x, star ((Pi.single u r : m → ℂ) x) * J (x,k) (v,l) * t := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_eq_single v]
        · simp
        · intro y hy hne
          simp [Pi.single_apply,hne]
        · simp
      _ = _ := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro x hx hne
          simp [Pi.single_apply,hne]
        · simp
  simp only [firstCompression,operatorBlock,Pi.add_apply,star_add,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,add_mul,mul_add,Finset.sum_add_distrib,hs]
  ring

theorem operatorBlock_adjoint (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.IsHermitian) (i j : m) :
    (operatorBlock J i j)ᴴ = operatorBlock J j i := by
  ext k l
  exact congrFun (congrFun hJ.eq (j,k)) (i,l)


/-- Hermitian real and imaginary parts of an arbitrary off-diagonal block. -/
noncomputable def hermitianPart (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (1/2 : ℂ) • (Y+Yᴴ)

noncomputable def imaginaryPart (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I/2) • (Y-Yᴴ)

/-- All four phase inequalities follow from genuine product positivity. -/
theorem productPositivePhaseTests (J : Matrix (m × n) (m × n) ℂ)
    (hJ : productPositive J) (i j : m) :
    phaseTests (operatorBlock J i i) (operatorBlock J j j)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j)) := by
  intro s hs
  have hsC : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨?_,?_,?_,?_⟩
  · have h := (productPositiveCompression J hJ (Pi.single i (s:ℂ) + Pi.single j (1:ℂ))).smul
        (α := ℝ) (show 0 ≤ 1/(2*s) by positivity)
    rw [firstCompression_pair, ← operatorBlock_adjoint J hJ.1 i j] at h
    convert h using 1
    ext k l
    change ((s/2:ℝ):ℂ)*(operatorBlock J i i k l) + ((1/(2*s):ℝ):ℂ)*(operatorBlock J j j k l) + (1/2:ℂ)*((operatorBlock J i j k l)+((operatorBlock J i j)ᴴ k l)) = ((1/(2*s):ℝ):ℂ)*((star (s:ℂ)*(s:ℂ))*(operatorBlock J i i k l) + (star (s:ℂ)*(1:ℂ))*(operatorBlock J i j k l) + (star (1:ℂ)*(s:ℂ))*((operatorBlock J i j)ᴴ k l) + (star (1:ℂ)*(1:ℂ))*(operatorBlock J j j k l))
    have hstar : star (s:ℂ) = (s:ℂ) := by simp
    rw [hstar]
    simp only [star_one,star_neg,one_mul,mul_one,neg_mul,mul_neg,neg_neg]
    push_cast
    field_simp [hsC] <;> ring
  · have h := (productPositiveCompression J hJ (Pi.single i (s:ℂ) + Pi.single j (-1:ℂ))).smul
        (α := ℝ) (show 0 ≤ 1/(2*s) by positivity)
    rw [firstCompression_pair, ← operatorBlock_adjoint J hJ.1 i j] at h
    convert h using 1
    ext k l
    change ((s/2:ℝ):ℂ)*(operatorBlock J i i k l) + ((1/(2*s):ℝ):ℂ)*(operatorBlock J j j k l) - (1/2:ℂ)*((operatorBlock J i j k l)+((operatorBlock J i j)ᴴ k l)) = ((1/(2*s):ℝ):ℂ)*((star (s:ℂ)*(s:ℂ))*(operatorBlock J i i k l) + (star (s:ℂ)*(-1:ℂ))*(operatorBlock J i j k l) + (star (-1:ℂ)*(s:ℂ))*((operatorBlock J i j)ᴴ k l) + (star (-1:ℂ)*(-1:ℂ))*(operatorBlock J j j k l))
    have hstar : star (s:ℂ) = (s:ℂ) := by simp
    rw [hstar]
    simp only [star_one,star_neg,one_mul,mul_one,neg_mul,mul_neg,neg_neg]
    push_cast
    field_simp [hsC] <;> ring
  · have h := (productPositiveCompression J hJ (Pi.single i (s:ℂ) + Pi.single j (-Complex.I:ℂ))).smul
        (α := ℝ) (show 0 ≤ 1/(2*s) by positivity)
    rw [firstCompression_pair, ← operatorBlock_adjoint J hJ.1 i j] at h
    convert h using 1
    ext k l
    simp [weightedAverage, imaginaryPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.star_def]
    push_cast
    field_simp [hsC] <;> ring
  · have h := (productPositiveCompression J hJ (Pi.single i (s:ℂ) + Pi.single j (Complex.I:ℂ))).smul
        (α := ℝ) (show 0 ≤ 1/(2*s) by positivity)
    rw [firstCompression_pair, ← operatorBlock_adjoint J hJ.1 i j] at h
    convert h using 1
    ext k l
    simp [weightedAverage, imaginaryPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.star_def]
    push_cast
    field_simp [hsC] <;> ring

/-- The filtered reference operator I ⊗ B. -/
def referenceOperator (B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q => if p.1 = q.1 then B p.2 q.2 else 0

theorem referenceDiagonal (B : Matrix n n ℂ) (i : m) :
    operatorBlock (referenceOperator (m := m) B) i i = B := by
  ext k l
  simp [operatorBlock,referenceOperator]

theorem referenceOffDiagonal (B : Matrix n n ℂ) (i j : m) (hij : i ≠ j) :
    operatorBlock (referenceOperator (m := m) B) i j = 0 := by
  ext k l
  simp [operatorBlock,referenceOperator,hij]

theorem operatorBlock_sub (J K : Matrix (m × n) (m × n) ℂ) (i j : m) :
    operatorBlock (J-K) i j = operatorBlock J i j - operatorBlock K i j := rfl

theorem hermitianPart_neg (Y : Matrix n n ℂ) :
    hermitianPart (-Y) = -hermitianPart Y := by
  ext k l
  simp only [hermitianPart,Matrix.conjTranspose_neg,Matrix.smul_apply,Matrix.add_apply,
    Matrix.neg_apply,smul_eq_mul]
  ring

theorem imaginaryPart_neg (Y : Matrix n n ℂ) :
    imaginaryPart (-Y) = -imaginaryPart Y := by
  ext k l
  simp only [imaginaryPart,Matrix.conjTranspose_neg,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.neg_apply,smul_eq_mul]
  ring

theorem phaseTests_neg (A B H L : Matrix n n ℂ)
    (h : phaseTests A B (-H) (-L)) : phaseTests A B H L := by
  intro s hs
  obtain ⟨h1,h2,h3,h4⟩ := h s hs
  exact ⟨by simpa using h2,by simpa [sub_eq_add_neg] using h1,
    by simpa using h4,by simpa [sub_eq_add_neg] using h3⟩

/-- All defect phase inequalities follow from positivity of I ⊗ B − J on
product vectors, with no PSD assumption on the deficit operator itself. -/
theorem deficitPhaseTests (B : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (h : productPositive (referenceOperator B-J)) (i j : m) (hij : i ≠ j) :
    phaseTests (B-operatorBlock J i i) (B-operatorBlock J j j)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j)) := by
  have hh := productPositivePhaseTests _ h i j
  rw [operatorBlock_sub,operatorBlock_sub,operatorBlock_sub,
      referenceDiagonal,referenceDiagonal,referenceOffDiagonal B i j hij,zero_sub,
      hermitianPart_neg,imaginaryPart_neg] at hh
  exact phaseTests_neg _ _ _ _ hh

theorem diagonalBlockPsd (J : Matrix (m × n) (m × n) ℂ)
    (h : productPositive J) (i : m) : (operatorBlock J i i).PosSemidef := by
  simpa only [firstCompression_single] using productPositiveCompression J h (Pi.single i 1)

theorem diagonalDefectPsd (B : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (h : productPositive (referenceOperator B-J)) (i : m) :
    (B-operatorBlock J i i).PosSemidef := by
  simpa only [operatorBlock_sub,referenceDiagonal] using diagonalBlockPsd _ h i


/-- Off-diagonal Hilbert--Schmidt energy in terms of the two Hermitian parts. -/
noncomputable def offEnergy (Y : Matrix n n ℂ) : ℝ :=
  tracePair (hermitianPart Y) (hermitianPart Y) +
  tracePair (imaginaryPart Y) (imaginaryPart Y)

theorem offEnergy_eq (Y : Matrix n n ℂ) :
    offEnergy Y = tracePair Yᴴ Y := by
  have hI : (-Complex.I/2 : ℂ)*(-Complex.I/2) = -(1/4) := by
    calc
      _ = Complex.I^2/4 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hR : (1/2 : ℂ)*(1/2) = 1/4 := by ring
  have htrace :
      Matrix.trace ((hermitianPart Y)*(hermitianPart Y)) +
      Matrix.trace ((imaginaryPart Y)*(imaginaryPart Y)) = Matrix.trace (Yᴴ*Y) := by
    simp only [hermitianPart,imaginaryPart,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hI,hR,Matrix.trace_smul,smul_eq_mul,Matrix.add_mul,
      Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub]
    rw [Matrix.trace_mul_comm Y Yᴴ]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h := congrArg Complex.re htrace
  simpa only [Complex.add_re,offEnergy,tracePair] using h

/-- Normalized rank-three bound expressed directly in blocks of an actual
bipartite operator. Product positivity of the deficit is the normalized
separable-overlap condition after the second-party filter. -/
theorem rankThreeOperatorBlocks (B : Matrix n n ℂ)
    (J : Matrix (m × n) (m × n) ℂ) (i j k : m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : a^2+b^2+c^2=1) (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    a^2*tracePair (operatorBlock J i i) (operatorBlock J i i)+
      b^2*tracePair (operatorBlock J j j) (operatorBlock J j j)+
      c^2*tracePair (operatorBlock J k k) (operatorBlock J k k)+
      2*(a*b*offEnergy (operatorBlock J i j)+a*c*offEnergy (operatorBlock J i k)+
        b*c*offEnergy (operatorBlock J j k)) ≤ 4/3 := by
  let P := B-operatorBlock J i i
  let Q := B-operatorBlock J j j
  let T := B-operatorBlock J k k
  have hprod := psdProductPositive J hJ
  have hP : P.PosSemidef := diagonalDefectPsd B J hD i
  have hQ : Q.PosSemidef := diagonalDefectPsd B J hD j
  have hT : T.PosSemidef := diagonalDefectPsd B J hD k
  have hUP : (B-P).PosSemidef := by
    simpa only [P,sub_sub_cancel] using diagonalBlockPsd J hprod i
  have hUQ : (B-Q).PosSemidef := by
    simpa only [Q,sub_sub_cancel] using diagonalBlockPsd J hprod j
  have hUT : (B-T).PosSemidef := by
    simpa only [T,sub_sub_cancel] using diagonalBlockPsd J hprod k
  have h12 := productPositivePhaseTests J hprod i j
  have h13 := productPositivePhaseTests J hprod i k
  have h23 := productPositivePhaseTests J hprod j k
  have h12' := deficitPhaseTests B J hD i j hij
  have h13' := deficitPhaseTests B J hD i k hik
  have h23' := deficitPhaseTests B J hD j k hjk
  have h := rankThreeFromPhaseTests B P Q T
    (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j))
    (hermitianPart (operatorBlock J i k)) (imaginaryPart (operatorBlock J i k))
    (hermitianPart (operatorBlock J j k)) (imaginaryPart (operatorBlock J j k))
    a b c ha hb hc hn hB hP hQ hT hUP hUQ hUT hBn
    (by simpa only [P,Q,sub_sub_cancel] using h12) h12'
    (by simpa only [P,T,sub_sub_cancel] using h13) h13'
    (by simpa only [Q,T,sub_sub_cancel] using h23) h23'
  simpa only [P,Q,T,sub_sub_cancel,offEnergy] using h

/-- Rank-two bound for the same actual bipartite operator blocks. -/
theorem rankTwoOperatorBlocks (B : Matrix n n ℂ)
    (J : Matrix (m × n) (m × n) ℂ) (i j : m) (hij : i ≠ j)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a^2+b^2=1)
    (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    a^2*tracePair (operatorBlock J i i) (operatorBlock J i i)+
      b^2*tracePair (operatorBlock J j j) (operatorBlock J j j)+
      2*a*b*offEnergy (operatorBlock J i j) ≤ 1 := by
  let P := B-operatorBlock J i i
  let Q := B-operatorBlock J j j
  have hprod := psdProductPositive J hJ
  have hP : P.PosSemidef := diagonalDefectPsd B J hD i
  have hQ : Q.PosSemidef := diagonalDefectPsd B J hD j
  have hUP : (B-P).PosSemidef := by
    simpa only [P,sub_sub_cancel] using diagonalBlockPsd J hprod i
  have hUQ : (B-Q).PosSemidef := by
    simpa only [Q,sub_sub_cancel] using diagonalBlockPsd J hprod j
  have h12 := productPositivePhaseTests J hprod i j
  have h12' := deficitPhaseTests B J hD i j hij
  have hpair := pairBoundFromTests B P Q
    (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j))
    hB hP hQ hUP hUQ (by simpa only [P,Q,sub_sub_cancel] using h12) h12'
  have hp := psdTracePair (B-P) P hUP hP
  have hq := psdTracePair (B-Q) Q hUQ hQ
  have hvp := psdTracePair B P hB hP
  have hvq := psdTracePair B Q hB hQ
  have hw := psdTracePair P Q hP hQ
  have hmul := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hpair)
  have hwm := mul_nonneg (mul_nonneg ha hb) hw
  have hu := sq_nonneg (a*Real.sqrt (tracePair (B-P) P)-b*Real.sqrt (tracePair (B-Q) Q))
  have hv := sq_nonneg (a*Real.sqrt (tracePair B P)-b*Real.sqrt (tracePair B Q))
  have hu' : 0 ≤ a^2*tracePair (B-P) P+b^2*tracePair (B-Q) Q-
      2*a*b*Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q) := by
    calc
      0 ≤ (a*Real.sqrt (tracePair (B-P) P)-b*Real.sqrt (tracePair (B-Q) Q))^2 := hu
      _ = _ := by
        calc
          _ = a^2*(Real.sqrt (tracePair (B-P) P))^2+b^2*(Real.sqrt (tracePair (B-Q) Q))^2-
              2*a*b*Real.sqrt (tracePair (B-P) P)*Real.sqrt (tracePair (B-Q) Q) := by ring
          _ = _ := by rw [Real.sq_sqrt hp,Real.sq_sqrt hq]
  have hv' : 0 ≤ a^2*tracePair B P+b^2*tracePair B Q-
      2*a*b*Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q) := by
    calc
      0 ≤ (a*Real.sqrt (tracePair B P)-b*Real.sqrt (tracePair B Q))^2 := hv
      _ = _ := by
        calc
          _ = a^2*(Real.sqrt (tracePair B P))^2+b^2*(Real.sqrt (tracePair B Q))^2-
              2*a*b*Real.sqrt (tracePair B P)*Real.sqrt (tracePair B Q) := by ring
          _ = _ := by rw [Real.sq_sqrt hvp,Real.sq_sqrt hvq]
  have h : a^2*tracePair (B-P) (B-P)+b^2*tracePair (B-Q) (B-Q)+
      2*a*b*offEnergy (operatorBlock J i j) ≤ 1 := by
    rw [diagonalDefectEnergy B P hBn,diagonalDefectEnergy B Q hBn]
    unfold offEnergy
    nlinarith only [hn,hmul,hwm,hu',hv']
  simpa only [P,Q,sub_sub_cancel] using h

theorem rankOneOperatorBlock (B : Matrix n n ℂ)
    (J : Matrix (m × n) (m × n) ℂ) (i : m)
    (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    tracePair (operatorBlock J i i) (operatorBlock J i i) ≤ 1 := by
  let P := B-operatorBlock J i i
  have hP : P.PosSemidef := diagonalDefectPsd B J hD i
  have hUP : (B-P).PosSemidef := by
    simpa only [P,sub_sub_cancel] using diagonalBlockPsd J (psdProductPositive J hJ) i
  have hp := psdTracePair (B-P) P hUP hP
  have hv := psdTracePair B P hB hP
  have h : tracePair (B-P) (B-P) ≤ 1 := by
    rw [diagonalDefectEnergy B P hBn]
    linarith only [hp,hv]
  simpa only [P,sub_sub_cancel] using h


/-- The trace of the actual bipartite matrix product is the sum of the traces
of the products of opposite blocks. -/
theorem traceBlockProduct (J K : Matrix (m × n) (m × n) ℂ) :
    Matrix.trace (J*K) = ∑ i, ∑ j, Matrix.trace (operatorBlock J i j * operatorBlock K j i) := by
  classical
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,operatorBlock,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

theorem tracePairBlockProduct (J K : Matrix (m × n) (m × n) ℂ) :
    tracePair J K = ∑ i, ∑ j, tracePair (operatorBlock J i j) (operatorBlock K j i) := by
  unfold tracePair
  rw [traceBlockProduct]
  change Complex.reLm (∑ i, ∑ j, Matrix.trace (operatorBlock J i j * operatorBlock K j i)) = _
  simp only [map_sum,Complex.reLm_coe]

/-- The genuine first-party diagonal square-root filter. -/
noncomputable def firstFiltered (a : m → ℝ) (J : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  filtered (fun p => (Real.sqrt (a p.1):ℂ)) J

theorem firstFilteredBlock (a : m → ℝ) (J : Matrix (m × n) (m × n) ℂ) (i j : m) :
    operatorBlock (firstFiltered a J) i j =
      ((Real.sqrt (a i)*Real.sqrt (a j):ℝ):ℂ) • operatorBlock J i j := by
  ext k l
  simp only [operatorBlock,firstFiltered,filtered,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

theorem offEnergy_adjoint (Y : Matrix n n ℂ) :
    offEnergy Yᴴ = offEnergy Y := by
  rw [offEnergy_eq,offEnergy_eq,Matrix.conjTranspose_conjTranspose,tracePairSymm Y Yᴴ]

theorem offEnergy_block_symm (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.IsHermitian) (i j : m) :
    offEnergy (operatorBlock J j i) = offEnergy (operatorBlock J i j) := by
  rw [← operatorBlock_adjoint J hJ i j,offEnergy_adjoint]

theorem offEnergy_diagonal (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.IsHermitian) (i : m) :
    offEnergy (operatorBlock J i i) = tracePair (operatorBlock J i i) (operatorBlock J i i) := by
  rw [offEnergy_eq,operatorBlock_adjoint J hJ i i]

/-- Identity (3) of the paper as an actual Frobenius-square trace after filtering. -/
theorem filteredTraceSum (a : m → ℝ) (J : Matrix (m × n) (m × n) ℂ)
    (ha : ∀ i, 0 ≤ a i) (hJ : J.IsHermitian) :
    tracePair (firstFiltered a J) (firstFiltered a J) =
      ∑ i, ∑ j, a i*a j*offEnergy (operatorBlock J i j) := by
  rw [tracePairBlockProduct]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [firstFilteredBlock,firstFilteredBlock,tracePairSmulLeft,tracePairSmulRight,
      tracePairSymm (operatorBlock J i j) (operatorBlock J j i),
      ← operatorBlock_adjoint J hJ i j,← offEnergy_eq]
  calc
    _ = (Real.sqrt (a i)*Real.sqrt (a j))^2 * offEnergy (operatorBlock J i j) := by ring
    _ = _ := by rw [mul_pow,Real.sq_sqrt (ha i),Real.sq_sqrt (ha j)]

/-- Actual filtered operator rank-three bound, without scalar pair, Gram or
phase-test assumptions. The sole overlap condition is product positivity. -/
theorem filteredRankThree (B : Matrix n n ℂ)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2+a 1^2+a 2^2=1)
    (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    tracePair (firstFiltered a J) (firstFiltered a J) ≤ 4/3 := by
  rw [filteredTraceSum a J ha hJ.isHermitian]
  simp only [Fin.sum_univ_three,offEnergy_diagonal J hJ.isHermitian,
    offEnergy_block_symm J hJ.isHermitian (0:Fin 3) 1,
    offEnergy_block_symm J hJ.isHermitian (0:Fin 3) 2,
    offEnergy_block_symm J hJ.isHermitian (1:Fin 3) 2]
  have h := rankThreeOperatorBlocks B J 0 1 2 (by decide) (by decide) (by decide)
    (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2) hn hB hBn hJ hD
  nlinarith only [h]

theorem filteredRankTwo (B : Matrix n n ℂ)
    (J : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (a : Fin 2 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2+a 1^2=1)
    (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    tracePair (firstFiltered a J) (firstFiltered a J) ≤ 1 := by
  rw [filteredTraceSum a J ha hJ.isHermitian]
  simp only [Fin.sum_univ_two,offEnergy_diagonal J hJ.isHermitian,
    offEnergy_block_symm J hJ.isHermitian (0:Fin 2) 1]
  have h := rankTwoOperatorBlocks B J 0 1 (by decide)
    (a 0) (a 1) (ha 0) (ha 1) hn hB hBn hJ hD
  nlinarith only [h]


/-- Reference matrix is exactly a Kronecker product with the identity. -/
theorem referenceKronecker (B : Matrix n n ℂ) :
    referenceOperator (m := m) B = Matrix.kronecker (1 : Matrix m m ℂ) B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  change (if i=j then B k l else 0) = (1 : Matrix m m ℂ) i j * B k l
  by_cases hij : i=j <;> simp [Matrix.one_apply,hij]

theorem referenceOne :
    referenceOperator (m := m) (1 : Matrix n n ℂ) = 1 := by
  rw [referenceKronecker]
  exact Matrix.one_kronecker_one

theorem referenceAdjoint (B : Matrix n n ℂ) :
    (referenceOperator (m := m) B)ᴴ = referenceOperator Bᴴ := by
  rw [referenceKronecker,referenceKronecker]
  simp only [Matrix.kronecker]
  simpa only [Matrix.conjTranspose_one] using
    (Matrix.conjTranspose_kronecker (1 : Matrix m m ℂ) B)

theorem referenceMul (B C : Matrix n n ℂ) :
    referenceOperator (m := m) B * referenceOperator C = referenceOperator (B*C) := by
  rw [referenceKronecker,referenceKronecker,referenceKronecker]
  simp only [Matrix.kronecker]
  simpa only [Matrix.mul_one] using
    (Matrix.mul_kronecker_mul (1 : Matrix m m ℂ) (1 : Matrix m m ℂ) B C).symm

theorem referenceMulVec (C : Matrix n n ℂ) (x : m → ℂ) (y : n → ℂ) :
    referenceOperator C *ᵥ productVector x y = productVector x (C *ᵥ y) := by
  classical
  ext ⟨i,k⟩
  simp only [Matrix.mulVec, dotProduct,referenceOperator,productVector,Fintype.sum_prod_type,
    ite_mul,zero_mul]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring
  · intro j hj hne
    have hne' : i ≠ j := Ne.symm hne
    simp [hne']
  · simp

/-- A second-party congruence preserves positivity on all genuine product vectors. -/
theorem productPositiveReferenceCongruence (C : Matrix n n ℂ)
    (J : Matrix (m × n) (m × n) ℂ) (hJ : productPositive J) :
    productPositive ((referenceOperator C)ᴴ * J * referenceOperator C) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul _ hJ.1, ?_⟩
  intro x y
  have h := hJ.2 x (C *ᵥ y)
  rw [← referenceMulVec C x y] at h
  simpa only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul] using h

def secondFiltered (C : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ :=
  (referenceOperator C)ᴴ * J * referenceOperator C

theorem secondFilteredPsd (C : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.PosSemidef) : (secondFiltered C J).PosSemidef :=
  hJ.conjTranspose_mul_mul_same _

/-- The overlap constraint I−J ≥ 0 on product vectors is transported through
the actual second-party filter, deriving the required I⊗B−J_filtered constraint. -/
theorem secondFilteredDeficit (C : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (hD : productPositive (1-J)) :
    productPositive (referenceOperator (Cᴴ*C)-secondFiltered C J) := by
  have h := productPositiveReferenceCongruence C (1-J) hD
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,referenceAdjoint,referenceMul] at h
  unfold secondFiltered
  rw [referenceAdjoint]
  exact h

/-- Normalized filtered rank-three inequality directly from the original
positive bipartite operator and its product-positive identity deficit. -/
theorem originalFilteredRankThree (C : Matrix n n ℂ)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2+a 1^2+a 2^2=1)
    (hC : tracePair (Cᴴ*C) (Cᴴ*C) = 1)
    (hJ : J.PosSemidef) (hD : productPositive (1-J)) :
    tracePair (firstFiltered a (secondFiltered C J))
      (firstFiltered a (secondFiltered C J)) ≤ 4/3 := by
  exact filteredRankThree (Cᴴ*C) (secondFiltered C J) a ha hn
    (Matrix.posSemidef_conjTranspose_mul_self C) hC
    (secondFilteredPsd C J hJ) (secondFilteredDeficit C J hD)

theorem originalFilteredRankTwo (C : Matrix n n ℂ)
    (J : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (a : Fin 2 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2+a 1^2=1)
    (hC : tracePair (Cᴴ*C) (Cᴴ*C) = 1)
    (hJ : J.PosSemidef) (hD : productPositive (1-J)) :
    tracePair (firstFiltered a (secondFiltered C J))
      (firstFiltered a (secondFiltered C J)) ≤ 1 := by
  exact filteredRankTwo (Cᴴ*C) (secondFiltered C J) a ha hn
    (Matrix.posSemidef_conjTranspose_mul_self C) hC
    (secondFilteredPsd C J hJ) (secondFilteredDeficit C J hD)


/-- Product positivity is preserved by ordinary transpose. -/
theorem productPositiveTranspose (J : Matrix (m × n) (m × n) ℂ)
    (hJ : productPositive J) : productPositive Jᵀ := by
  refine ⟨hJ.1.transpose, ?_⟩
  intro x y
  have h := hJ.2 (star x) (star y)
  simp only [productVector,Pi.star_apply,star_mul,star_star,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum] at h ⊢
  rw [Finset.sum_comm] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Diagonal square-root filter on the second system. -/
noncomputable def secondDiagonal (b : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (Real.sqrt (b i):ℂ))

theorem secondDiagonalGram (b : n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (secondDiagonal b)ᴴ*secondDiagonal b = Matrix.diagonal (fun i => (b i:ℂ)) := by
  unfold secondDiagonal
  rw [(realDiagonalHermitian (fun i => Real.sqrt (b i))).eq,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact_mod_cast (Real.mul_self_sqrt (hb i))

theorem secondDiagonalNorm (b : n → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hn : ∑ i, b i^2 = 1) :
    tracePair ((secondDiagonal b)ᴴ*secondDiagonal b)
      ((secondDiagonal b)ᴴ*secondDiagonal b) = 1 := by
  rw [secondDiagonalGram b hb]
  unfold tracePair
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  change Complex.reLm (∑ i, (b i:ℂ)*(b i:ℂ)) = 1
  simp only [map_sum,Complex.reLm_coe,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  simpa only [pow_two] using hn

theorem referenceDiagonalMatrix (d : n → ℂ) :
    referenceOperator (m := m) (Matrix.diagonal d) =
      Matrix.diagonal (fun p : m × n => d p.2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases hij : i=j <;> by_cases hkl : k=l <;>
    simp [referenceOperator,Matrix.diagonal_apply,Prod.mk.injEq,hij,hkl]

/-- The two actual filters combine to the Schmidt-basis diagonal filter. -/
theorem jointDiagonalFilter (a : m → ℝ) (b : n → ℝ)
    (J : Matrix (m × n) (m × n) ℂ) :
    firstFiltered a (secondFiltered (secondDiagonal b) J) =
      filtered (fun p => ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)) J := by
  unfold firstFiltered secondFiltered secondDiagonal
  rw [referenceAdjoint,(realDiagonalHermitian (fun i => Real.sqrt (b i))).eq,
    referenceDiagonalMatrix]
  ext p q
  simp only [filtered,Matrix.mul_diagonal,Matrix.diagonal_mul,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 3000000 in
/-- Tensor contraction bound for Schmidt weights, rank three in the first
local factor, with actual normalized product-overlap constraints on J and K. -/
theorem tensorSchmidtRankThree (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (∑ p, ∑ q, ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 *
      ((Real.sqrt (a q.1)*Real.sqrt (b q.2):ℝ):ℂ)^2 * J p q * K p q).re ≤ 4/3 := by
  have hJD' : productPositive (1-Jᵀ) := by
    simpa only [Matrix.transpose_sub,Matrix.transpose_one] using
      productPositiveTranspose (1-J) hJD
  have hn := secondDiagonalNorm b hb hbn
  have h1 := originalFilteredRankThree (secondDiagonal b) Jᵀ a ha han hn hJ.transpose hJD'
  have h2 := originalFilteredRankThree (secondDiagonal b) K a ha han hn hK hKD
  rw [jointDiagonalFilter a b Jᵀ] at h1
  rw [jointDiagonalFilter a b K] at h2
  exact diagonalTensorTransfer (fun p => Real.sqrt (a p.1)*Real.sqrt (b p.2))
    J K (4/3) hJ hK (by norm_num) h1 h2

set_option maxHeartbeats 3000000 in
theorem tensorSchmidtRankTwo (a : Fin 2 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (∑ p, ∑ q, ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 *
      ((Real.sqrt (a q.1)*Real.sqrt (b q.2):ℝ):ℂ)^2 * J p q * K p q).re ≤ 1 := by
  have hJD' : productPositive (1-Jᵀ) := by
    simpa only [Matrix.transpose_sub,Matrix.transpose_one] using
      productPositiveTranspose (1-J) hJD
  have hn := secondDiagonalNorm b hb hbn
  have h1 := originalFilteredRankTwo (secondDiagonal b) Jᵀ a ha han hn hJ.transpose hJD'
  have h2 := originalFilteredRankTwo (secondDiagonal b) K a ha han hn hK hKD
  rw [jointDiagonalFilter a b Jᵀ] at h1
  rw [jointDiagonalFilter a b K] at h2
  exact diagonalTensorTransfer (n := Fin 2 × n) (fun p => Real.sqrt (a p.1)*Real.sqrt (b p.2))
    J K 1 hJ hK zero_le_one h1 h2


/-- Exchange operator on two identical finite-dimensional factors. -/
def exchange : Matrix (n × n) (n × n) ℂ :=
  fun p q => if q = (p.2,p.1) then 1 else 0

theorem exchangeHermitian : (exchange (n := n)).IsHermitian := by
  change (exchange (n := n))ᴴ = exchange
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.conjTranspose_apply,exchange,Prod.mk.injEq,apply_ite,star_one,star_zero]
  by_cases h1 : i = l <;> by_cases h2 : j = k <;>
    simp [h1,h2,eq_comm]

theorem exchangeMulVec (v : n × n → ℂ) :
    exchange *ᵥ v = fun p => v (p.2,p.1) := by
  classical
  ext p
  simp [Matrix.mulVec,dotProduct,exchange,ite_mul]

theorem exchangeSquare : (exchange (n := n)) * exchange = 1 := by
  classical
  ext p q
  simp only [Matrix.mul_apply,exchange,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Matrix.one_apply,eq_comm]

theorem exchangeProductPositive : productPositive (exchange (n := n)) := by
  refine ⟨exchangeHermitian, ?_⟩
  intro x y
  rw [exchangeMulVec]
  have heq :
      star (productVector x y) ⬝ᵥ (fun p : n × n => productVector x y (p.2,p.1)) =
        star (∑ i, x i*star (y i)) * (∑ j, x j*star (y j)) := by
    simp only [dotProduct,productVector,Pi.star_apply,star_mul,star_star,
      Fintype.sum_prod_type,star_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  exact star_mul_self_nonneg _

/-- The actual positive antisymmetric operator W=I−F. -/
def wernerHolevo : Matrix (n × n) (n × n) ℂ := 1-exchange

theorem wernerHolevoHermitian : (wernerHolevo (n := n)).IsHermitian :=
  Matrix.isHermitian_one.sub exchangeHermitian

theorem wernerHolevoSquare :
    (wernerHolevo (n := n))*wernerHolevo = wernerHolevo+wernerHolevo := by
  simp only [wernerHolevo,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    exchangeSquare]
  abel

theorem wernerHolevoPsd : (wernerHolevo (n := n)).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (wernerHolevo (n := n))
  rw [wernerHolevoHermitian.eq,wernerHolevoSquare] at h
  have h' := h.smul (α := ℝ) (show 0 ≤ 1/2 by norm_num)
  convert h' using 1
  ext p q
  simp only [Matrix.smul_apply,Matrix.add_apply,RCLike.real_smul_eq_coe_mul (K := ℂ)]
  push_cast
  ring

theorem wernerHolevoDeficit : productPositive (1-(wernerHolevo (n := n))) := by
  unfold wernerHolevo
  rw [sub_sub_cancel]
  exact exchangeProductPositive

theorem qutritExchangeTrace : Matrix.trace (exchange (n := Fin 3)) = 3 := by
  simp only [Matrix.trace,Matrix.diag_apply,exchange,Fintype.sum_prod_type,Prod.mk.injEq,Fin.sum_univ_three]
  norm_num

theorem qutritWernerHolevoSquareTrace :
    Matrix.trace ((wernerHolevo (n := Fin 3))*wernerHolevo) = 12 := by
  rw [wernerHolevoSquare,Matrix.trace_add]
  simp only [wernerHolevo,Matrix.trace_sub,Matrix.trace_one,qutritExchangeTrace]
  norm_num [Fintype.card_prod]

/-- Explicit qutrit antisymmetric witness attains exactly 4/3 in the
normalized maximally-entangled Schmidt contraction. -/
theorem qutritWernerHolevoAttains :
    (Matrix.trace ((wernerHolevo (n := Fin 3))*wernerHolevo) / 9).re = 4/3 := by
  rw [qutritWernerHolevoSquareTrace]
  norm_num [Complex.div_re,Complex.normSq]


/-- Rank one for the original positive operator, with actual local filtering. -/
theorem originalFilteredRankOne (C : Matrix n n ℂ)
    (J : Matrix (Fin 1 × n) (Fin 1 × n) ℂ) (a : Fin 1 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2=1)
    (hC : tracePair (Cᴴ*C) (Cᴴ*C) = 1)
    (hJ : J.PosSemidef) (hD : productPositive (1-J)) :
    tracePair (firstFiltered a (secondFiltered C J))
      (firstFiltered a (secondFiltered C J)) ≤ 1 := by
  let B := Cᴴ*C
  let M := secondFiltered C J
  have hM := secondFilteredPsd C J hJ
  have hMD := secondFilteredDeficit C J hD
  have h := rankOneOperatorBlock B M 0
    (Matrix.posSemidef_conjTranspose_mul_self C) hC hM hMD
  change tracePair (firstFiltered a M) (firstFiltered a M) ≤ 1
  rw [filteredTraceSum a M ha hM.isHermitian]
  simp only [Fin.sum_univ_one,offEnergy_diagonal M hM.isHermitian]
  rw [← pow_two,hn,one_mul]
  exact h

set_option maxHeartbeats 3000000 in
theorem tensorSchmidtRankOne (a : Fin 1 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 1 × n) (Fin 1 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (∑ p, ∑ q, ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 *
      ((Real.sqrt (a q.1)*Real.sqrt (b q.2):ℝ):ℂ)^2 * J p q * K p q).re ≤ 1 := by
  have hJD' : productPositive (1-Jᵀ) := by
    simpa only [Matrix.transpose_sub,Matrix.transpose_one] using
      productPositiveTranspose (1-J) hJD
  have hn := secondDiagonalNorm b hb hbn
  have h1 := originalFilteredRankOne (secondDiagonal b) Jᵀ a ha han hn hJ.transpose hJD'
  have h2 := originalFilteredRankOne (secondDiagonal b) K a ha han hn hK hKD
  rw [jointDiagonalFilter a b Jᵀ] at h1
  rw [jointDiagonalFilter a b K] at h2
  exact diagonalTensorTransfer (n := Fin 1 × n) (fun p => Real.sqrt (a p.1)*Real.sqrt (b p.2))
    J K 1 hJ hK zero_le_one h1 h2

theorem pairedRankThreeExpectation (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ 4/3 := by
  rw [pairedExpectation]
  have h := tensorSchmidtRankThree a b ha hb han hbn J K hJ hK hJD hKD
  have hs (p : Fin 3 × n) :
      ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 =
        ((a p.1*b p.2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (ha p.1),Real.sq_sqrt (hb p.2)]
  simpa only [hs] using h


/-- Columns of a Gram factor indexed by one first-party basis coordinate. -/
def gramColumn (C : Matrix (m × n) (m × n) ℂ) (i : m) : Matrix (m × n) n ℂ :=
  fun p k => C p (i,k)

theorem gramColumnBlock (C : Matrix (m × n) (m × n) ℂ) (i j : m) :
    operatorBlock (Cᴴ*C) i j = (gramColumn C i)ᴴ * gramColumn C j := by
  ext k l
  rfl

theorem rectangularGramTrace {p q : Type*} [Fintype p] [Fintype q]
    (X Y : Matrix p q ℂ) :
    tracePair (Yᴴ*X) (Xᴴ*Y) = tracePair (X*Xᴴ) (Y*Yᴴ) := by
  unfold tracePair
  congr 1
  calc
    Matrix.trace ((Yᴴ*X)*(Xᴴ*Y)) = Matrix.trace (Yᴴ*((X*Xᴴ)*Y)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((X*Xᴴ)*Y)*Yᴴ) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- PSD of the full operator supplies the second off-diagonal energy bound,
without a Schur-complement invertibility assumption. -/
theorem weightedBlockEnergy (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.PosSemidef) (i j : m) (a b : ℝ) :
    2*a*b*offEnergy (operatorBlock J i j) ≤
      a^2*offEnergy (operatorBlock J i i)+b^2*offEnergy (operatorBlock J j j) := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  change J=Cᴴ*C at hC
  rw [hC,offEnergy_eq,offEnergy_eq,offEnergy_eq,gramColumnBlock,gramColumnBlock,gramColumnBlock]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [rectangularGramTrace,rectangularGramTrace,rectangularGramTrace]
  let X := gramColumn C i * (gramColumn C i)ᴴ
  let Y := gramColumn C j * (gramColumn C j)ᴴ
  have hX : X.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  have hY : Y.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  have ha : IsSelfAdjoint (a:ℂ) := by simp [IsSelfAdjoint]
  have hb : IsSelfAdjoint (b:ℂ) := by simp [IsSelfAdjoint]
  have h := tracePairSelfNonneg ((a:ℂ) • X-(b:ℂ) • Y)
    ((hX.smul ha).sub (hY.smul hb))
  simp only [tracePairSubLeft,tracePairSubRight,tracePairSmulLeft,tracePairSmulRight,
    tracePairSymm Y X] at h
  change 2*a*b*tracePair X Y ≤ a^2*tracePair X X+b^2*tracePair Y Y
  nlinarith only [h]

/-- Homogeneous version of the rank-two inequality, used for arbitrary rank. -/
theorem weightedDefectEnergy (B : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (i j : m) (hij : i ≠ j) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : B.PosSemidef) (hBn : tracePair B B = 1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    2*a*b*offEnergy (operatorBlock J i j) ≤
      a^2*(1-offEnergy (operatorBlock J i i))+b^2*(1-offEnergy (operatorBlock J j j)) := by
  let t := Real.sqrt (a^2+b^2)
  have ht : t^2=a^2+b^2 := Real.sq_sqrt (by positivity)
  by_cases hz : t=0
  · rw [hz,zero_pow (by decide)] at ht
    have ha0 : a=0 := by nlinarith only [ht,sq_nonneg b]
    have hb0 : b=0 := by nlinarith only [ht,sq_nonneg a]
    simp [ha0,hb0]
  have htp : 0 < t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  have hn : (a/t)^2+(b/t)^2=1 := by field_simp [hz]; nlinarith only [ht]
  have h := rankTwoOperatorBlocks B J i j hij (a/t) (b/t)
    (div_nonneg ha htp.le) (div_nonneg hb htp.le) hn hB hBn hJ hD
  rw [← offEnergy_diagonal J hJ.isHermitian i,← offEnergy_diagonal J hJ.isHermitian j] at h
  have hscaled : a^2*offEnergy (operatorBlock J i i)+b^2*offEnergy (operatorBlock J j j)+
      2*a*b*offEnergy (operatorBlock J i j) ≤ t^2 := by
    calc
      _ = ((a/t)^2*offEnergy (operatorBlock J i i)+(b/t)^2*offEnergy (operatorBlock J j j)+
          2*(a/t)*(b/t)*offEnergy (operatorBlock J i j))*t^2 := by field_simp [hz] <;> ring
      _ ≤ 1*t^2 := mul_le_mul_of_nonneg_right h (sq_nonneg t)
      _ = _ := one_mul _
  nlinarith only [hscaled,ht]

/-- General-rank energy estimate from the two complementary pair inequalities. -/
theorem generalRankEnergy {r : Type*} [Fintype r] [DecidableEq r]
    (a d : r → ℝ) (E : r → r → ℝ)
    (hn : ∑ i, a i^2 = 1) (hr : 2 ≤ Fintype.card r)
    (hdiag : ∀ i, E i i=d i)
    (hfirst : ∀ i j, 2*a i*a j*E i j ≤ a i^2*d i+a j^2*d j)
    (hsecond : ∀ i j, i ≠ j → 2*a i*a j*E i j ≤
      a i^2*(1-d i)+a j^2*(1-d j)) :
    (∑ i, ∑ j, a i*a j*E i j) ≤ (Fintype.card r:ℝ)/2 := by
  classical
  let G := ∑ i, ∑ j, a i*a j*E i j
  let S := ∑ i, a i^2*d i
  let R : ℝ := Fintype.card r
  have hsum (f : r → ℝ) :
      (∑ i, ∑ j, (f i+f j)) = 2*R*(∑ i, f i) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,R]
    ring
  have hG : 2*G ≤ 2*R*S := by
    calc
      2*G = ∑ i, ∑ j, 2*(a i*a j*E i j) := by simp only [G,Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, (a i^2*d i+a j^2*d j) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        simpa only [mul_assoc] using hfirst i j
      _ = 2*R*S := hsum _
  have hpoint (i j : r) : 2*a i*a j*E i j ≤
      a i^2*(1-d i)+a j^2*(1-d j)+
      (if i=j then 2*a i^2*(2*d i-1) else 0) := by
    by_cases hij : i=j
    · subst j
      simp only [hdiag,ite_true]
      ring_nf
      exact le_rfl
    · simpa [hij] using hsecond i j hij
  have hG' : 2*G ≤ 2*R*(1-S)+4*S-2 := by
    have h : 2*G ≤ ∑ i, ∑ j, (a i^2*(1-d i)+a j^2*(1-d j)+
        (if i=j then 2*a i^2*(2*d i-1) else 0)) := by
      dsimp [G]
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa only [mul_assoc] using hpoint i j
    have hD : (∑ i, a i^2*(1-d i)) = 1-S := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn,S]
    have hE : (∑ i, 2*a i^2*(2*d i-1)) = 4*S-2 := by
      calc
        _ = ∑ i, (4*(a i^2*d i)-2*a i^2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hn,S]; ring
    calc
      2*G ≤ _ := h
      _ = (∑ i, ∑ j, (a i^2*(1-d i)+a j^2*(1-d j))) +
          (∑ i, 2*a i^2*(2*d i-1)) := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      _ = _ := by rw [hsum,hD,hE]; ring
  have hR : 2 ≤ R := by dsimp [R]; exact_mod_cast hr
  have hRpos : 0 < R := by linarith
  -- If S≤1/2 the first bound suffices; otherwise use the second.
  by_cases hS : S ≤ 1/2
  · have h := mul_nonneg hRpos.le (sub_nonneg.mpr hS)
    change G ≤ R/2
    nlinarith only [hG,h]
  · have h := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hS)))
    change G ≤ R/2
    nlinarith only [hG',h]

theorem filteredGeneralRank (B : Matrix n n ℂ) (J : Matrix (m × n) (m × n) ℂ)
    (a : m → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i^2=1)
    (hr : 2 ≤ Fintype.card m) (hB : B.PosSemidef) (hBn : tracePair B B=1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J)) :
    tracePair (firstFiltered a J) (firstFiltered a J) ≤ (Fintype.card m:ℝ)/2 := by
  rw [filteredTraceSum a J ha hJ.isHermitian]
  exact generalRankEnergy a (fun i => offEnergy (operatorBlock J i i))
    (fun i j => offEnergy (operatorBlock J i j)) hn hr (fun _ => rfl)
    (fun i j => weightedBlockEnergy J hJ i j (a i) (a j))
    (fun i j hij => weightedDefectEnergy B J i j hij (a i) (a j) (ha i) (ha j) hB hBn hJ hD)

theorem originalFilteredGeneralRank (C : Matrix n n ℂ)
    (J : Matrix (m × n) (m × n) ℂ) (a : m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : ∑ i, a i^2=1) (hr : 2 ≤ Fintype.card m)
    (hC : tracePair (Cᴴ*C) (Cᴴ*C)=1) (hJ : J.PosSemidef)
    (hD : productPositive (1-J)) :
    tracePair (firstFiltered a (secondFiltered C J))
      (firstFiltered a (secondFiltered C J)) ≤ (Fintype.card m:ℝ)/2 :=
  filteredGeneralRank (Cᴴ*C) (secondFiltered C J) a ha hn hr
    (Matrix.posSemidef_conjTranspose_mul_self C) hC
    (secondFilteredPsd C J hJ) (secondFilteredDeficit C J hD)


/-- General-rank normalized tensor contraction in paired Schmidt coordinates. -/
theorem tensorSchmidtGeneralRank (a : m → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : ∑ i, a i^2=1) (hbn : ∑ j, b j^2=1) (hr : 2 ≤ Fintype.card m)
    (J K : Matrix (m × n) (m × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (∑ p, ∑ q, ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 *
      ((Real.sqrt (a q.1)*Real.sqrt (b q.2):ℝ):ℂ)^2 * J p q * K p q).re ≤
        (Fintype.card m:ℝ)/2 := by
  have hJD' : productPositive (1-Jᵀ) := by
    simpa only [Matrix.transpose_sub,Matrix.transpose_one] using
      productPositiveTranspose (1-J) hJD
  have hn := secondDiagonalNorm b hb hbn
  have h1 := originalFilteredGeneralRank (secondDiagonal b) Jᵀ a ha han hr hn hJ.transpose hJD'
  have h2 := originalFilteredGeneralRank (secondDiagonal b) K a ha han hr hn hK hKD
  rw [jointDiagonalFilter a b Jᵀ] at h1
  rw [jointDiagonalFilter a b K] at h2
  exact diagonalTensorTransfer (n := m × n) (fun p => Real.sqrt (a p.1)*Real.sqrt (b p.2))
    J K _ hJ hK (by positivity) h1 h2

/-- Product positivity is stable under addition and nonnegative real scaling. -/
theorem productPositiveSmul (J : Matrix (m × n) (m × n) ℂ)
    (hJ : productPositive J) (t : ℝ) (ht : 0 ≤ t) :
    productPositive (t • J) := by
  have hts : IsSelfAdjoint t := by simp [IsSelfAdjoint]
  refine ⟨hJ.1.smul hts, ?_⟩
  intro x y
  have h := hJ.2 x y
  rw [Matrix.smul_mulVec, dotProduct_smul]
  exact smul_nonneg ht h

/-- A homogeneous overlap bound: equivalent to the upper bound on product
unit vectors by homogeneity, and meaningful also at overlap zero. -/
def overlapAtMost (J : Matrix (m × n) (m × n) ℂ) (h : ℝ) : Prop :=
  productPositive (h • (1 : Matrix (m × n) (m × n) ℂ)-J)

theorem normalizedOverlap (J : Matrix (m × n) (m × n) ℂ)
    (h : ℝ) (hp : 0 < h) (hh : overlapAtMost J h) :
    productPositive (1-h⁻¹ • J) := by
  have H := productPositiveSmul _ hh h⁻¹ (inv_nonneg.mpr hp.le)
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul] at H
  exact H

set_option maxHeartbeats 1000000 in
/-- The positive-overlap tensor bound in paired coordinates, without assuming
unit-normalized input operators. -/
theorem unnormalizedRankThreeExpectation (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ (4/3)*u*v := by
  let J' := u⁻¹ • J
  let K' := v⁻¹ • K
  have hJ' : J'.PosSemidef := hJ.smul (α := ℝ) (inv_nonneg.mpr hu.le)
  have hK' : K'.PosSemidef := hK.smul (α := ℝ) (inv_nonneg.mpr hv.le)
  have h := pairedRankThreeExpectation a b ha hb han hbn J' K' hJ' hK'
    (normalizedOverlap J u hu hJD) (normalizedOverlap K v hv hKD)
  rw [pairedExpectation] at h ⊢
  let E := ∑ p : Fin 3 × n, ∑ q : Fin 3 × n,
    ((a p.1*b p.2:ℝ):ℂ)*((a q.1*b q.2:ℝ):ℂ)*J p q*K p q
  have hscale :
      (∑ p : Fin 3 × n, ∑ q : Fin 3 × n,
        ((a p.1*b p.2:ℝ):ℂ)*((a q.1*b q.2:ℝ):ℂ)*J' p q*K' p q) =
        ((u⁻¹*v⁻¹:ℝ):ℂ)*E := by
    dsimp [E]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hsmul (r : ℝ) (z : ℂ) : r • z = (r:ℂ)*z := by
      exact RCLike.real_smul_eq_coe_mul (K := ℂ) r z
    simp only [J',K',Matrix.smul_apply,hsmul,Complex.ofReal_mul]
    push_cast
    ring
  rw [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  change E.re ≤ _
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg hu.le hv.le)
  have hcancel : u⁻¹*v⁻¹*(u*v)=1 := by field_simp [hu.ne',hv.ne']
  calc
    E.re = (u⁻¹*v⁻¹*E.re)*(u*v) := by
      calc
        _ = (u⁻¹*v⁻¹*(u*v))*E.re := by rw [hcancel,one_mul]
        _ = _ := by ring
    _ ≤ _ := by nlinarith only [hh]


/-- A positive operator with zero homogeneous product overlap is zero. -/
theorem zeroOverlapOperator (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.PosSemidef) (hD : overlapAtMost J 0) : J=0 := by
  have hn : productPositive (-J) := by simpa [overlapAtMost] using hD
  have hblock (i : m) : operatorBlock J i i = 0 := by
    have hp := diagonalBlockPsd J (psdProductPositive J hJ) i
    have hm := diagonalBlockPsd (-J) hn i
    have hm' : (-operatorBlock J i i).PosSemidef := hm
    exact le_antisymm (neg_nonneg.mp hm'.nonneg) hp.nonneg
  apply hJ.trace_eq_zero_iff.mp
  change (∑ p : m × n, J p p)=0
  rw [Fintype.sum_prod_type]
  have hh (i : m) (j : n) : J (i,j) (i,j)=0 := by
    have h := congrArg (fun M : Matrix n n ℂ => M j j) (hblock i)
    exact h
  simp [hh]

/-- The exact normalized-to-unnormalized tensor expectation transfer, including
zero overlap bounds. The normalized estimate is an explicitly quantified premise. -/
theorem unnormalizedPairedTransfer (w : m × n → ℝ) (C : ℝ)
    (hnorm : ∀ (J K : Matrix (m × n) (m × n) ℂ),
      J.PosSemidef → K.PosSemidef → productPositive (1-J) → productPositive (1-K) →
      (star (pairedVector w) ⬝ᵥ (Matrix.kronecker J K *ᵥ pairedVector w)).re ≤ C)
    (J K : Matrix (m × n) (m × n) ℂ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector w) ⬝ᵥ (Matrix.kronecker J K *ᵥ pairedVector w)).re ≤ C*u*v := by
  rcases eq_or_lt_of_le hu with hu0 | hup
  · have hJ0 := zeroOverlapOperator J hJ (by simpa only [← hu0] using hJD)
    rw [pairedExpectation,hJ0,← hu0]
    simp
  rcases eq_or_lt_of_le hv with hv0 | hvp
  · have hK0 := zeroOverlapOperator K hK (by simpa only [← hv0] using hKD)
    rw [pairedExpectation,hK0,← hv0]
    simp
  let J' := u⁻¹ • J
  let K' := v⁻¹ • K
  have h := hnorm J' K'
    (hJ.smul (α := ℝ) (inv_nonneg.mpr hu))
    (hK.smul (α := ℝ) (inv_nonneg.mpr hv))
    (normalizedOverlap J u hup hJD) (normalizedOverlap K v hvp hKD)
  rw [pairedExpectation] at h ⊢
  let E := ∑ p : m × n, ∑ q : m × n,
    (w p:ℂ)*(w q:ℂ)*J p q*K p q
  have hscale :
      (∑ p : m × n, ∑ q : m × n, (w p:ℂ)*(w q:ℂ)*J' p q*K' p q) =
        ((u⁻¹*v⁻¹:ℝ):ℂ)*E := by
    dsimp [E]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have hsmul (r : ℝ) (z : ℂ) : r • z = (r:ℂ)*z := by
      exact RCLike.real_smul_eq_coe_mul (K := ℂ) r z
    simp only [J',K',Matrix.smul_apply,hsmul,Complex.ofReal_mul]
    push_cast
    ring
  rw [hscale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  change E.re ≤ _
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg hu hv)
  have hcancel : u⁻¹*v⁻¹*(u*v)=1 := by field_simp [hup.ne',hvp.ne']
  calc
    E.re = (u⁻¹*v⁻¹*E.re)*(u*v) := by
      calc
        _ = (u⁻¹*v⁻¹*(u*v))*E.re := by rw [hcancel,one_mul]
        _ = _ := by ring
    _ ≤ _ := by nlinarith only [hh]

theorem unnormalizedPairedRankThree (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ (4/3)*u*v := by
  exact unnormalizedPairedTransfer (fun p => a p.1*b p.2) (4/3)
    (fun X Y hX hY hXD hYD => pairedRankThreeExpectation a b ha hb han hbn X Y hX hY hXD hYD)
    J K u v hu hv hJ hK hJD hKD

theorem unnormalizedPairedGeneralRank (a : m → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : ∑ i, a i^2=1) (hbn : ∑ j, b j^2=1) (hr : 2 ≤ Fintype.card m)
    (J K : Matrix (m × n) (m × n) ℂ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤
        ((Fintype.card m:ℝ)/2)*u*v := by
  apply unnormalizedPairedTransfer _ _ _ J K u v hu hv hJ hK hJD hKD
  intro X Y hX hY hXD hYD
  rw [pairedExpectation]
  have h := tensorSchmidtGeneralRank a b ha hb han hbn hr X Y hX hY hXD hYD
  have hs (p : m × n) :
      ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 =
        ((a p.1*b p.2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (ha p.1),Real.sq_sqrt (hb p.2)]
  simpa only [hs] using h


theorem pairedRankOneExpectation (a : Fin 1 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 1 × n) (Fin 1 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ 1 := by
  rw [pairedExpectation]
  have h := tensorSchmidtRankOne a b ha hb han hbn J K hJ hK hJD hKD
  have hs (p : Fin 1 × n) :
      ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 =
        ((a p.1*b p.2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (ha p.1),Real.sq_sqrt (hb p.2)]
  simpa only [hs] using h

theorem unnormalizedPairedRankOne (a : Fin 1 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 1 × n) (Fin 1 × n) ℂ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ 1*u*v := by
  exact unnormalizedPairedTransfer (fun p => a p.1*b p.2) 1
    (fun X Y hX hY hXD hYD => pairedRankOneExpectation a b ha hb han hbn X Y hX hY hXD hYD)
    J K u v hu hv hJ hK hJD hKD

theorem pairedRankTwoExpectation (a : Fin 2 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 2 × n) (Fin 2 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K)) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ 1 := by
  rw [pairedExpectation]
  have h := tensorSchmidtRankTwo a b ha hb han hbn J K hJ hK hJD hKD
  have hs (p : Fin 2 × n) :
      ((Real.sqrt (a p.1)*Real.sqrt (b p.2):ℝ):ℂ)^2 =
        ((a p.1*b p.2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (ha p.1),Real.sq_sqrt (hb p.2)]
  simpa only [hs] using h

theorem unnormalizedPairedRankTwo (a : Fin 2 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 2 × n) (Fin 2 × n) ℂ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re ≤ 1*u*v := by
  exact unnormalizedPairedTransfer (fun p => a p.1*b p.2) 1
    (fun X Y hX hY hXD hYD => pairedRankTwoExpectation a b ha hb han hbn X Y hX hY hXD hYD)
    J K u v hu hv hJ hK hJD hKD


set_option maxHeartbeats 4000000 in
/-- Matrix rigidity from actual saturation of the filtered rank-three bound.
The three diagonal defects have orthogonal supports and off-diagonal
Hermitian components square to the indicated complementary filter. -/
theorem saturatedFilteredDefects (B : Matrix n n ℂ)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : a 0^2+a 1^2+a 2^2=1)
    (hB : B.PosSemidef) (hBn : tracePair B B=1)
    (hJ : J.PosSemidef) (hD : productPositive (referenceOperator B-J))
    (he : tracePair (firstFiltered a J) (firstFiltered a J)=4/3) :
    let P := fun i => B-operatorBlock J i i
    a 0=a 1 ∧ a 1=a 2 ∧
    P 0+P 1+P 2=B ∧ (∀ i, tracePair B (P i)=1/3) ∧
    (∀ i j, i≠j → P i*P j=0) ∧
    (∀ i j k, i≠j → i≠k → j≠k →
      P k*hermitianPart (operatorBlock J i j)=0 ∧
      hermitianPart (operatorBlock J i j)*P k=0 ∧
      P k*imaginaryPart (operatorBlock J i j)=0 ∧
      imaginaryPart (operatorBlock J i j)*P k=0 ∧
      hermitianPart (operatorBlock J i j)*hermitianPart (operatorBlock J i j)=
        (1/4:ℂ) • ((P i+P j)*(P i+P j))) := by
  let P := fun i : Fin 3 => B-operatorBlock J i i
  have hp (i : Fin 3) : (P i).PosSemidef := diagonalDefectPsd B J hD i
  have hup (i : Fin 3) : (B-P i).PosSemidef := by
    simpa only [P,sub_sub_cancel] using diagonalBlockPsd J (psdProductPositive J hJ) i
  have ht (i j : Fin 3) : phaseTests (B-P i) (B-P j)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j)) := by
    simpa only [P,sub_sub_cancel] using productPositivePhaseTests J (psdProductPositive J hJ) i j
  have hd (i j : Fin 3) (hij : i≠j) : phaseTests (P i) (P j)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j)) :=
    deficitPhaseTests B J hD i j hij
  have hpair (i j : Fin 3) (hij : i≠j) :=
    pairBoundFromTests B (P i) (P j)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j))
      hB (hp i) (hp j) (hup i) (hup j) (ht i j) (hd i j hij)
  rw [filteredTraceSum a J ha hJ.isHermitian] at he
  simp only [Fin.sum_univ_three,offEnergy_diagonal J hJ.isHermitian,
    offEnergy_block_symm J hJ.isHermitian (0:Fin 3) 1,
    offEnergy_block_symm J hJ.isHermitian (0:Fin 3) 2,
    offEnergy_block_symm J hJ.isHermitian (1:Fin 3) 2] at he
  have he' : a 0^2*tracePair (B-P 0) (B-P 0)+a 1^2*tracePair (B-P 1) (B-P 1)+
      a 2^2*tracePair (B-P 2) (B-P 2)+
      2*(a 0*a 1*offEnergy (operatorBlock J 0 1)+a 0*a 2*offEnergy (operatorBlock J 0 2)+
        a 1*a 2*offEnergy (operatorBlock J 1 2))=4/3 := by
    simp only [P,sub_sub_cancel]
    nlinarith only [he]
  obtain ⟨hab,hbc,hv0,hv1,hv2,hsum,hu01,hu12,hq01,hq02,hq12⟩ :=
    rankThreeDefectRigidity B (P 0) (P 1) (P 2) (a 0) (a 1) (a 2)
      (offEnergy (operatorBlock J 0 1)) (offEnergy (operatorBlock J 0 2))
      (offEnergy (operatorBlock J 1 2)) (ha 0) (ha 1) (ha 2) hn
      hB (hp 0) (hp 1) (hp 2) (hup 0) (hup 1) (hup 2) hBn
      (hpair 0 1 (by decide)) (hpair 0 2 (by decide)) (hpair 1 2 (by decide)) he'
  have hv (i : Fin 3) : tracePair B (P i)=1/3 := by fin_cases i <;> assumption
  have hu (i j : Fin 3) : tracePair (B-P i) (P i)=tracePair (B-P j) (P j) := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hq (i j : Fin 3) (hij : i≠j) : offEnergy (operatorBlock J i j)=
      Real.sqrt (tracePair (B-P i) (P i))*Real.sqrt (tracePair (B-P j) (P j))+
      Real.sqrt (tracePair B (P i))*Real.sqrt (tracePair B (P j))-tracePair (P i) (P j) := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals first | assumption | (rw [offEnergy_block_symm J hJ.isHermitian,tracePairSymm (P _) (P _),
      mul_comm (Real.sqrt (tracePair (B-P _) (P _))),mul_comm (Real.sqrt (tracePair B (P _)))]; assumption)
  have hperm (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      P i+P j+P k=B := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
    all_goals exact (show _ = P 0+P 1+P 2 by ac_rfl).trans hsum
  have hsup (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :=
    saturatedPairSupport B (P i) (P j) (P k)
      (hermitianPart (operatorBlock J i j)) (imaginaryPart (operatorBlock J i j))
      (hp i) (hp j) (hp k) (hup i) (hup j) hB (hperm i j k hij hik hjk)
      (hu i j) (by rw [hv i,hv j]) (ht i j) (hd i j hij) (hq i j hij)
  have ho (i j : Fin 3) (hij : i≠j) : P i*P j=0 := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact (hsup 1 2 0 (by decide) (by decide) (by decide)).2.2.2.2.1
    · exact (hsup 1 2 0 (by decide) (by decide) (by decide)).2.2.2.2.2.1
    · exact (hsup 0 2 1 (by decide) (by decide) (by decide)).2.2.2.2.1
    · exact (hsup 0 2 1 (by decide) (by decide) (by decide)).2.2.2.2.2.1
    · exact (hsup 0 1 2 (by decide) (by decide) (by decide)).2.2.2.2.1
    · exact (hsup 0 1 2 (by decide) (by decide) (by decide)).2.2.2.2.2.1
  refine ⟨hab,hbc,hsum,hv,ho,?_⟩
  intro i j k hij hik hjk
  have h := hsup i j k hij hik hjk
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.1⟩


end Bipartite

section LocalCompression

variable {p q s t : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- A product of actual local embeddings, with no restriction to coordinate inclusions. -/
def localEmbedding (U : Matrix p s ℂ) (V : Matrix q t ℂ) : Matrix (p × q) (s × t) ℂ :=
  Matrix.kronecker U V

theorem localEmbedding_mulVec (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (x : s → ℂ) (y : t → ℂ) :
    localEmbedding U V *ᵥ productVector x y = productVector (U *ᵥ x) (V *ᵥ y) := by
  classical
  ext ⟨i,j⟩
  change (∑ k : s × t, U i k.1 * V j k.2 * (x k.1*y k.2)) =
    (∑ k, U i k*x k)*(∑ l, V j l*y l)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem localEmbeddingAdjoint (U : Matrix p s ℂ) (V : Matrix q t ℂ) :
    Matrix.conjTranspose (localEmbedding U V) =
      localEmbedding (Matrix.conjTranspose U) (Matrix.conjTranspose V) := by
  simp only [localEmbedding,Matrix.kronecker]
  exact Matrix.conjTranspose_kronecker U V

theorem localEmbeddingMul {u v : Type*} [Fintype u] [Fintype v]
    (A : Matrix p s ℂ) (B : Matrix s u ℂ) (C : Matrix q t ℂ) (D : Matrix t v ℂ) :
    localEmbedding A C * localEmbedding B D = localEmbedding (A*B) (C*D) := by
  simp only [localEmbedding,Matrix.kronecker]
  exact (Matrix.mul_kronecker_mul A B C D).symm

theorem localEmbeddingIsometry (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (hU : Matrix.conjTranspose U*U=1) (hV : Matrix.conjTranspose V*V=1) :
    Matrix.conjTranspose (localEmbedding U V)*localEmbedding U V=1 := by
  rw [localEmbeddingAdjoint,localEmbeddingMul,hU,hV]
  exact Matrix.one_kronecker_one

/-- Compression along arbitrary local orthonormal systems. -/
def localCompress (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) : Matrix (s × t) (s × t) ℂ :=
  Matrix.conjTranspose (localEmbedding U V)*J*localEmbedding U V

theorem localCompressPsd (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (hJ : J.PosSemidef) :
    (localCompress U V J).PosSemidef :=
  hJ.conjTranspose_mul_mul_same _

theorem localCompressProductPositive (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (hJ : productPositive J) :
    productPositive (localCompress U V J) := by
  refine ⟨Matrix.isHermitian_conjTranspose_mul_mul _ hJ.1, ?_⟩
  intro x y
  have h := hJ.2 (U *ᵥ x) (V *ᵥ y)
  rw [← localEmbedding_mulVec U V x y] at h
  simpa only [localCompress,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul] using h

theorem localCompressOverlap (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (h : ℝ)
    (hU : Matrix.conjTranspose U*U=1) (hV : Matrix.conjTranspose V*V=1)
    (hJ : overlapAtMost J h) : overlapAtMost (localCompress U V J) h := by
  have hh := localCompressProductPositive U V _ hJ
  unfold localCompress at hh ⊢
  unfold overlapAtMost
  unfold overlapAtMost at hJ
  change productPositive (Matrix.conjTranspose (localEmbedding U V)*
      (h • (1 : Matrix (p × q) (p × q) ℂ)-J)*localEmbedding U V) at hh
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,localEmbeddingIsometry U V hU hV] at hh
  exact hh


/-- Exact transfer of an arbitrary tensor expectation through a rectangular
paired local embedding. -/
theorem tensorCompressionExpectation {p' q' : Type*}
    [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
    (U : Matrix p s ℂ) (V : Matrix q t ℂ)
    (U' : Matrix p' s ℂ) (V' : Matrix q' t ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (w : (s × t) × (s × t) → ℂ) :
    let E := localEmbedding (localEmbedding U V) (localEmbedding U' V')
    star (E *ᵥ w) ⬝ᵥ ((Matrix.kronecker J K) *ᵥ (E *ᵥ w)) =
      star w ⬝ᵥ (Matrix.kronecker (localCompress U V J) (localCompress U' V' K) *ᵥ w) := by
  dsimp
  have heq :
      Matrix.conjTranspose (localEmbedding (localEmbedding U V) (localEmbedding U' V')) *
      localEmbedding J K * localEmbedding (localEmbedding U V) (localEmbedding U' V') =
      localEmbedding (localCompress U V J) (localCompress U' V' K) := by
    rw [localEmbeddingAdjoint,localEmbeddingMul,localEmbeddingMul]
    rfl
  change star (localEmbedding (localEmbedding U V) (localEmbedding U' V') *ᵥ w) ⬝ᵥ
      (localEmbedding J K *ᵥ (localEmbedding (localEmbedding U V) (localEmbedding U' V') *ᵥ w)) =
    star w ⬝ᵥ (localEmbedding (localCompress U V J) (localCompress U' V' K) *ᵥ w)
  rw [← heq]
  simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

set_option maxHeartbeats 3000000 in
/-- Rank-three bound in arbitrary local orthonormal Schmidt systems of both
input operators. The Schmidt decomposition is supplied as its explicit
isometric embeddings and normalized nonnegative amplitudes. -/
theorem rankThreeInLocalBases {p' q' : Type*}
    [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
    (U : Matrix p (Fin 3) ℂ) (V : Matrix q t ℂ)
    (U' : Matrix p' (Fin 3) ℂ) (V' : Matrix q' t ℂ)
    (hU : Matrix.conjTranspose U*U=1) (hV : Matrix.conjTranspose V*V=1)
    (hU' : Matrix.conjTranspose U'*U'=1) (hV' : Matrix.conjTranspose V'*V'=1)
    (a : Fin 3 → ℝ) (b : t → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    let w := pairedVector (fun r : Fin 3 × t => a r.1*b r.2)
    let z := localEmbedding (localEmbedding U V) (localEmbedding U' V') *ᵥ w
    (star z ⬝ᵥ (Matrix.kronecker J K *ᵥ z)).re ≤ (4/3)*u*v := by
  dsimp
  have h := tensorCompressionExpectation U V U' V' J K
    (pairedVector (fun r : Fin 3 × t => a r.1*b r.2))
  simp only [Matrix.kronecker] at h
  rw [h]
  exact unnormalizedRankThreeExpectation a b ha hb han hbn
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD)

end LocalCompression

section SchmidtExistence

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

set_option maxHeartbeats 2000000 in
/-- Rectangular Gram diagonalization with the exact number of nonzero
singular values. This uses Mathlib's Hermitian spectral theorem. -/
theorem gramSpectralData (X : Matrix p q ℂ) :
    ∃ (V : Matrix q q ℂ) (l : q → ℝ),
      Vᴴ*V=1 ∧ V*Vᴴ=1 ∧ (∀ j, 0 ≤ l j) ∧
      (X*V)ᴴ*(X*V)=Matrix.diagonal (fun j => (l j:ℂ)) ∧
      Fintype.card {j // l j≠0}=X.rank := by
  classical
  let G := Matrix.conjTranspose X*X
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  let hH := hG.isHermitian
  let V := (hH.eigenvectorUnitary : Matrix q q ℂ)
  let l := hH.eigenvalues
  have h1 : Vᴴ*V=1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 : V*Vᴴ=1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hdiag
  change Vᴴ*G*V=Matrix.diagonal (fun j => (l j:ℂ)) at hdiag
  refine ⟨V,l,h1,h2,fun j => hG.eigenvalues_nonneg j,?_,?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = Vᴴ*G*V := by simp only [G, Matrix.mul_assoc]
      _ = _ := hdiag
  · change Fintype.card {j // hH.eigenvalues j ≠ 0}=X.rank
    rw [← hH.rank_eq_card_non_zero_eigs]
    exact Matrix.rank_conjTranspose_mul_self X

set_option maxHeartbeats 4000000 in
/-- Every finite complex matrix has a rank-sized singular-value decomposition.
The column isometries and positive amplitudes are constructed, not assumed. -/
theorem matrixSchmidtExistence (X : Matrix p q ℂ) :
    ∃ (U : Matrix p (Fin X.rank) ℂ) (V : Matrix q (Fin X.rank) ℂ)
      (a : Fin X.rank → ℝ),
      Matrix.conjTranspose U*U=1 ∧ Matrix.conjTranspose V*V=1 ∧
      (∀ k, 0 < a k) ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Matrix.conjTranspose V := by
  classical
  obtain ⟨W,l,hW1,hW2,hl,hdiag,hcard⟩ := gramSpectralData X
  let Z := X*W
  let e : Fin X.rank ≃ {j // l j≠0} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcard.symm)
  let a : Fin X.rank → ℝ := fun k => Real.sqrt (l (e k).val)
  let U : Matrix p (Fin X.rank) ℂ := fun i k => (a k:ℂ)⁻¹*Z i (e k).val
  let V : Matrix q (Fin X.rank) ℂ := fun j k => W j (e k).val
  have ha (k : Fin X.rank) : 0 < a k :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (hl (e k).val) (Ne.symm (e k).property))
  have haC (k : Fin X.rank) : (a k:ℂ)≠0 := by exact_mod_cast (ha k).ne'
  have ha2 (k : Fin X.rank) : (a k)^2=l (e k).val := Real.sq_sqrt (hl (e k).val)
  have hZd (i j : q) :
      (∑ k, star (Z k i)*Z k j) = if i=j then (l i:ℂ) else 0 := by
    have h := congrArg (fun M : Matrix q q ℂ => M i j) hdiag
    change (∑ k, star (Z k i)*Z k j) = if i=j then (l i:ℂ) else 0 at h
    exact h
  have hU : Matrix.conjTranspose U*U=1 := by
    ext i j
    change (∑ k, star ((a i:ℂ)⁻¹*Z k (e i).val)*((a j:ℂ)⁻¹*Z k (e j).val)) =
      (1 : Matrix (Fin X.rank) (Fin X.rank) ℂ) i j
    have hs (k : Fin X.rank) : star ((a k:ℂ)⁻¹)=(a k:ℂ)⁻¹ := by simp
    simp only [star_mul,hs]
    calc
      _ = ((a i:ℂ)⁻¹*(a j:ℂ)⁻¹) * (∑ k, star (Z k (e i).val)*Z k (e j).val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by
        rw [hZd]
        by_cases hij : i=j
        · subst j
          simp only [ite_true,Matrix.one_apply_eq]
          have hsq : (a i:ℂ)^2=(l (e i).val:ℂ) := by exact_mod_cast ha2 i
          rw [← hsq]
          field_simp [haC i]
        · have heq : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
          simp [heq,Matrix.one_apply,hij]
  have hV : Matrix.conjTranspose V*V=1 := by
    ext i j
    have h := congrArg (fun M : Matrix q q ℂ => M (e i).val (e j).val) hW1
    change (∑ k, star (W k (e i).val)*W k (e j).val) =
      (1 : Matrix (Fin X.rank) (Fin X.rank) ℂ) i j
    rw [Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq,ite_true] using h
    · have heq : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
      simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,hij,ite_false] using h
  have hz0 (j : q) (hj : l j=0) : ∀ i, Z i j=0 := by
    have h := hZd j j
    rw [if_pos rfl,hj,Complex.ofReal_zero] at h
    have hvec : star (fun i => Z i j) ⬝ᵥ (fun i => Z i j) = 0 := h
    have hzero := dotProduct_star_self_eq_zero.mp hvec
    intro i
    exact congrFun hzero i
  have hX : X=Z*Wᴴ := by
    dsimp [Z]
    rw [Matrix.mul_assoc,hW2,Matrix.mul_one]
  refine ⟨U,V,a,hU,hV,ha,?_⟩
  ext i j
  have hXij := congrArg (fun M : Matrix p q ℂ => M i j) hX
  rw [hXij]
  change (∑ k, Z i k * star (W j k)) =
    ∑ k, (U*Matrix.diagonal (fun k => (a k:ℂ))) i k * star (V j k)
  simp_rw [Matrix.mul_diagonal]
  have hterm (k : Fin X.rank) :
      U i k*(a k:ℂ)*star (V j k)=Z i (e k).val*star (W j (e k).val) := by
    dsimp [U,V]
    field_simp [haC k] <;> ring
  simp_rw [hterm]
  let f : q → ℂ := fun k => Z i k*star (W j k)
  change (∑ k, f k) = ∑ k : Fin X.rank, f (e k).val
  calc
    _ = ∑ k ∈ Finset.univ.filter (fun k => l k≠0), f k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hn
      have hzero : l k=0 := by simpa using hn
      simp [f,hz0 k hzero]
    _ = ∑ k : {j // l j≠0}, f k.val := by
      apply Finset.sum_subtype
      intro k
      simp
    _ = _ := (Fintype.sum_equiv e (fun k : Fin X.rank => f (e k).val) (fun k : {j // l j≠0} => f k.val) (fun _ => rfl)).symm

end SchmidtExistence

section GroupedTester

variable {p q p' q' s t : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
  [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

/-- The actual tensor tester after grouping corresponding parties. -/
def groupedTester (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ) :
    (p × q) × (p' × q') → ℂ :=
  fun z => X z.1.1 z.2.1 * Y z.1.2 z.2.2

/-- Entrywise conjugation of a rectangular matrix. -/
def conjugateEntries (W : Matrix p s ℂ) : Matrix p s ℂ := fun i j => star (W i j)

theorem conjugateEntriesIsometry (W : Matrix p s ℂ)
    (hW : Matrix.conjTranspose W*W=1) :
    Matrix.conjTranspose (conjugateEntries W)*conjugateEntries W=1 := by
  ext i j
  have h := congrArg (fun M : Matrix s s ℂ => M j i) hW
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,conjugateEntries,star_star]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,
    mul_comm] using h

theorem svdEntry (X : Matrix p p' ℂ) (U : Matrix p s ℂ) (W : Matrix p' s ℂ) (a : s → ℝ)
    (h : X=U*Matrix.diagonal (fun k => (a k:ℂ))*Matrix.conjTranspose W) (i : p) (j : p') :
    X i j=∑ k, (a k:ℂ)*U i k*conjugateEntries W j k := by
  rw [h]
  change (∑ k, (U*Matrix.diagonal (fun k => (a k:ℂ))) i k*star (W j k)) =
    ∑ k, (a k:ℂ)*U i k*star (W j k)
  simp_rw [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem groupedTesterEmbedding (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (U : Matrix p s ℂ) (U' : Matrix p' s ℂ) (V : Matrix q t ℂ) (V' : Matrix q' t ℂ)
    (a : s → ℝ) (b : t → ℝ)
    (hX : ∀ i j, X i j=∑ k, (a k:ℂ)*U i k*U' j k)
    (hY : ∀ i j, Y i j=∑ k, (b k:ℂ)*V i k*V' j k) :
    groupedTester X Y =
      localEmbedding (localEmbedding U V) (localEmbedding U' V') *ᵥ
        pairedVector (fun r : s × t => a r.1*b r.2) := by
  classical
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩
  change X i k*Y j l =
    ∑ z : (s × t) × (s × t),
      (U i z.1.1*V j z.1.2)*(U' k z.2.1*V' l z.2.2)*
        (if z.1=z.2 then ((a z.1.1*b z.1.2:ℝ):ℂ) else 0)
  rw [hX i k,hY j l,Fintype.sum_prod_type]
  have hcollapse (r : s × t) :
      (∑ z : s × t, (U i r.1*V j r.2)*(U' k z.1*V' l z.2)*
        (if r=z then ((a r.1*b r.2:ℝ):ℂ) else 0)) =
      (U i r.1*V j r.2)*(U' k r.1*V' l r.2)*((a r.1*b r.2:ℝ):ℂ) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro z hz hne
      simp [Ne.symm hne]
    · simp
  simp_rw [hcollapse]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  push_cast
  ring

/-- Frobenius-square normalization of the matrix representing a tester. -/
def testerNormSq (X : Matrix p p' ℂ) : ℝ :=
  (Matrix.trace (Matrix.conjTranspose X*X)).re

theorem svdTesterNorm (X : Matrix p p' ℂ) (U : Matrix p s ℂ) (W : Matrix p' s ℂ)
    (a : s → ℝ) (hU : Matrix.conjTranspose U*U=1) (hW : Matrix.conjTranspose W*W=1)
    (hX : X=U*Matrix.diagonal (fun k => (a k:ℂ))*Matrix.conjTranspose W) :
    testerNormSq X=∑ i, a i^2 := by
  let D := Matrix.diagonal (fun k => (a k:ℂ))
  have hD : D.IsHermitian := realDiagonalHermitian a
  change X=U*D*Matrix.conjTranspose W at hX
  unfold testerNormSq
  rw [hX,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hD.eq]
  have h :
      W*(D*Matrix.conjTranspose U)*(U*D*Matrix.conjTranspose W) =
        W*(D*D)*Matrix.conjTranspose W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.conjTranspose U) U (D*Matrix.conjTranspose W),hU,Matrix.one_mul]
  rw [h,Matrix.trace_mul_comm,← Matrix.mul_assoc,hW,Matrix.one_mul]
  dsimp [D]
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
  change Complex.reLm (∑ i, (a i:ℂ)*(a i:ℂ)) = _
  simp only [map_sum,Complex.reLm_coe,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,pow_two]


theorem matrixSchmidtExistenceOfRank (X : Matrix p p' ℂ) (r : ℕ) (hr : X.rank=r) :
    ∃ (U : Matrix p (Fin r) ℂ) (V : Matrix p' (Fin r) ℂ) (a : Fin r → ℝ),
      Matrix.conjTranspose U*U=1 ∧ Matrix.conjTranspose V*V=1 ∧
      (∀ k, 0 < a k) ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Matrix.conjTranspose V := by
  subst r
  exact matrixSchmidtExistence X

set_option maxHeartbeats 4000000 in
/-- The rank-three amplification bound for actual arbitrary unit testers.
No Schmidt decomposition, basis or filtered inequality is assumed. -/
theorem groupedRankThreeBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤ (4/3)*u*v := by
  obtain ⟨U,W,a,hU,hW,ha,hXa⟩ := matrixSchmidtExistenceOfRank X 3 hr
  obtain ⟨V,Z,b,hV,hZ,hb,hYb⟩ := matrixSchmidtExistence Y
  have han := (svdTesterNorm X U W a hU hW hXa).symm.trans hX
  have hbn := (svdTesterNorm Y V Z b hV hZ hYb).symm.trans hY
  have han' : a 0^2+a 1^2+a 2^2=1 := by simpa only [Fin.sum_univ_three] using han
  let U' := conjugateEntries W
  let V' := conjugateEntries Z
  have hU' : Matrix.conjTranspose U'*U'=1 := conjugateEntriesIsometry W hW
  have hV' : Matrix.conjTranspose V'*V'=1 := conjugateEntriesIsometry Z hZ
  have hemb := groupedTesterEmbedding X Y U U' V V' a b
    (fun i j => svdEntry X U W a hXa i j) (fun i j => svdEntry Y V Z b hYb i j)
  rw [hemb]
  rw [tensorCompressionExpectation U V U' V' J K]
  exact unnormalizedPairedRankThree a b (fun i => (ha i).le) (fun j => (hb j).le) han' hbn
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD)

set_option maxHeartbeats 4000000 in
theorem groupedGeneralRankBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : 2 ≤ X.rank)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      (X.rank:ℝ)/2*u*v := by
  obtain ⟨U,W,a,hU,hW,ha,hXa⟩ := matrixSchmidtExistence X
  obtain ⟨V,Z,b,hV,hZ,hb,hYb⟩ := matrixSchmidtExistence Y
  have han := (svdTesterNorm X U W a hU hW hXa).symm.trans hX
  have hbn := (svdTesterNorm Y V Z b hV hZ hYb).symm.trans hY
  let U' := conjugateEntries W
  let V' := conjugateEntries Z
  have hU' : Matrix.conjTranspose U'*U'=1 := conjugateEntriesIsometry W hW
  have hV' : Matrix.conjTranspose V'*V'=1 := conjugateEntriesIsometry Z hZ
  have hemb := groupedTesterEmbedding X Y U U' V V' a b
    (fun i j => svdEntry X U W a hXa i j) (fun i j => svdEntry Y V Z b hYb i j)
  rw [hemb]
  rw [tensorCompressionExpectation U V U' V' J K]
  have h := unnormalizedPairedGeneralRank a b (fun i => (ha i).le) (fun j => (hb j).le)
    han hbn (by simpa only [Fintype.card_fin] using hr)
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD)
  simpa only [Fintype.card_fin] using h


set_option maxHeartbeats 4000000 in
theorem groupedRankOneBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤ 1*u*v := by
  obtain ⟨U,W,a,hU,hW,ha,hXa⟩ := matrixSchmidtExistenceOfRank X 1 hr
  obtain ⟨V,Z,b,hV,hZ,hb,hYb⟩ := matrixSchmidtExistence Y
  have han := (svdTesterNorm X U W a hU hW hXa).symm.trans hX
  have hbn := (svdTesterNorm Y V Z b hV hZ hYb).symm.trans hY
  have han' : a 0^2=1 := by simpa only [Fin.sum_univ_one] using han
  let U' := conjugateEntries W
  let V' := conjugateEntries Z
  have hU' : Matrix.conjTranspose U'*U'=1 := conjugateEntriesIsometry W hW
  have hV' : Matrix.conjTranspose V'*V'=1 := conjugateEntriesIsometry Z hZ
  have hemb := groupedTesterEmbedding X Y U U' V V' a b
    (fun i j => svdEntry X U W a hXa i j) (fun i j => svdEntry Y V Z b hYb i j)
  rw [hemb]
  rw [tensorCompressionExpectation U V U' V' J K]
  exact unnormalizedPairedRankOne a b (fun i => (ha i).le) (fun j => (hb j).le) han' hbn
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD)

set_option maxHeartbeats 4000000 in
theorem groupedRankTwoBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=2)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤ 1*u*v := by
  obtain ⟨U,W,a,hU,hW,ha,hXa⟩ := matrixSchmidtExistenceOfRank X 2 hr
  obtain ⟨V,Z,b,hV,hZ,hb,hYb⟩ := matrixSchmidtExistence Y
  have han := (svdTesterNorm X U W a hU hW hXa).symm.trans hX
  have hbn := (svdTesterNorm Y V Z b hV hZ hYb).symm.trans hY
  have han' : a 0^2+a 1^2=1 := by simpa only [Fin.sum_univ_two] using han
  let U' := conjugateEntries W
  let V' := conjugateEntries Z
  have hU' : Matrix.conjTranspose U'*U'=1 := conjugateEntriesIsometry W hW
  have hV' : Matrix.conjTranspose V'*V'=1 := conjugateEntriesIsometry Z hZ
  have hemb := groupedTesterEmbedding X Y U U' V V' a b
    (fun i j => svdEntry X U W a hXa i j) (fun i j => svdEntry Y V Z b hYb i j)
  rw [hemb]
  rw [tensorCompressionExpectation U V U' V' J K]
  exact unnormalizedPairedRankTwo a b (fun i => (ha i).le) (fun j => (hb j).le) han' hbn
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD)


/-- The sharp amplification constant for every positive smaller local rank. -/
noncomputable def amplificationConstant (r : ℕ) : ℝ :=
  if r ≤ 2 then 1 else if r=3 then 4/3 else (r:ℝ)/2

theorem testerRankPositive (X : Matrix p p' ℂ) (hX : testerNormSq X=1) : 0<X.rank := by
  by_contra! h
  have h0 : X.rank=0 := Nat.eq_zero_of_le_zero h
  obtain ⟨U,V,a,hU,hV,ha,hXa⟩ := matrixSchmidtExistenceOfRank X 0 h0
  have hnorm := (svdTesterNorm X U V a hU hV hXa).symm.trans hX
  simp at hnorm

set_option maxHeartbeats 4000000 in
/-- Unified upper bound based on the first grouped tester's Schmidt rank. -/
theorem groupedRankBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      amplificationConstant X.rank*u*v := by
  have hr := testerRankPositive X hX
  by_cases h1 : X.rank=1
  · simpa [amplificationConstant,h1] using groupedRankOneBound X Y hX hY h1 J K u v hu hv hJ hK hJD hKD
  by_cases h2 : X.rank=2
  · simpa [amplificationConstant,h2] using groupedRankTwoBound X Y hX hY h2 J K u v hu hv hJ hK hJD hKD
  by_cases h3 : X.rank=3
  · simpa [amplificationConstant,h3] using groupedRankThreeBound X Y hX hY h3 J K u v hu hv hJ hK hJD hKD
  have h4 : 4 ≤ X.rank := by omega
  have hle : 2 ≤ X.rank := by omega
  have hnot : ¬ X.rank ≤ 2 := by omega
  simpa [amplificationConstant,hnot,h3] using groupedGeneralRankBound X Y hX hY hle J K u v hu hv hJ hK hJD hKD


end GroupedTester

section SwapParties

variable {p q p' q' : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']

/-- Reindex an actual quadratic form along an equivalence of finite coordinates. -/
theorem quadraticReindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℂ) (x : β → ℂ) :
    star (x ∘ e) ⬝ᵥ (M.submatrix e e *ᵥ (x ∘ e)) =
      star x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have hx : (x ∘ e) ∘ e.symm=x := by ext i; simp
  rw [hx]
  change (star x ∘ e) ⬝ᵥ ((M *ᵥ x) ∘ e)=_
  exact comp_equiv_dotProduct_comp_equiv _ _ e

def swapParties (J : Matrix (p × q) (p × q) ℂ) : Matrix (q × p) (q × p) ℂ :=
  J.submatrix (Equiv.prodComm q p) (Equiv.prodComm q p)

theorem swapPartiesPsd (J : Matrix (p × q) (p × q) ℂ) (hJ : J.PosSemidef) :
    (swapParties J).PosSemidef := hJ.submatrix _

theorem swapPartiesProductPositive (J : Matrix (p × q) (p × q) ℂ) (hJ : productPositive J) :
    productPositive (swapParties J) := by
  refine ⟨hJ.1.submatrix _,?_⟩
  intro y x
  have he : productVector y x = productVector x y ∘ Equiv.prodComm q p := by
    ext z
    exact mul_comm _ _
  rw [he,swapParties,quadraticReindex]
  exact hJ.2 x y

theorem swapPartiesOverlap (J : Matrix (p × q) (p × q) ℂ) (u : ℝ)
    (hJ : overlapAtMost J u) : overlapAtMost (swapParties J) u := by
  have h := swapPartiesProductPositive _ hJ
  have he : swapParties (u • (1:Matrix (p × q) (p × q) ℂ)-J) =
      u • (1:Matrix (q × p) (q × p) ℂ)-swapParties J := by
    ext i j
    simp only [swapParties,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply]
    have h1 : (1:Matrix (p × q) (p × q) ℂ) ((Equiv.prodComm q p) i) ((Equiv.prodComm q p) j) =
        (1:Matrix (q × p) (q × p) ℂ) i j := by
      simp only [Matrix.one_apply,Equiv.apply_eq_iff_eq]
    rw [h1]
  rw [he] at h
  exact h

theorem groupedSwapExpectation (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ) :
    star (groupedTester Y X) ⬝ᵥ
      (Matrix.kronecker (swapParties J) (swapParties K) *ᵥ groupedTester Y X) =
      star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y) := by
  let e := Equiv.prodCongr (Equiv.prodComm q p) (Equiv.prodComm q' p')
  have he : groupedTester Y X=groupedTester X Y ∘ e := by
    ext z
    exact mul_comm _ _
  have hm : Matrix.kronecker (swapParties J) (swapParties K) =
      (Matrix.kronecker J K).submatrix e e := rfl
  rw [he,hm,quadraticReindex]

set_option maxHeartbeats 4000000 in
/-- The full amplification inequality for the smaller of the two actual
tester matrix ranks, with arbitrary finite complex bipartite operators. -/
theorem groupedMinimumRankBound (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      amplificationConstant (min X.rank Y.rank)*u*v := by
  by_cases h : X.rank ≤ Y.rank
  · rw [min_eq_left h]
    exact groupedRankBound X Y hX hY J K u v hu hv hJ hK hJD hKD
  · rw [min_eq_right (le_of_not_ge h)]
    rw [← groupedSwapExpectation X Y J K]
    exact groupedRankBound Y X hY hX (swapParties J) (swapParties K) u v hu hv
      (swapPartiesPsd J hJ) (swapPartiesPsd K hK)
      (swapPartiesOverlap J u hJD) (swapPartiesOverlap K v hKD)

end SwapParties

section Saturation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Saturation of trace Cauchy–Schwarz under a common positive norm bound
forces the two actual Hermitian matrices to coincide. -/
theorem saturatedTraceTransfer (A B : Matrix n n ℂ) (C : ℝ) (hC : 0<C)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h1 : tracePair A A ≤ C) (h2 : tracePair B B ≤ C)
    (he : tracePair A B=C) :
    tracePair A A=C ∧ tracePair B B=C ∧ A=B := by
  have ha := tracePairSelfNonneg A hA
  have hb := tracePairSelfNonneg B hB
  have hcs := tracePairCauchySchwarz A B hA hB
  rw [he] at hcs
  have hle1 := mul_le_mul_of_nonneg_left h2 ha
  have hle2 := mul_le_mul_of_nonneg_right h1 hb
  have hA' : tracePair A A=C := by
    apply le_antisymm h1
    by_contra! hlt
    have hh := mul_pos hC (sub_pos.mpr hlt)
    nlinarith only [hcs,hle1,hh]
  have hB' : tracePair B B=C := by
    apply le_antisymm h2
    by_contra! hlt
    have hh := mul_pos hC (sub_pos.mpr hlt)
    nlinarith only [hcs,hle2,hh]
  have h : tracePair (A-B) (A-B)=0 := by
    simp only [tracePairSubLeft,tracePairSubRight,tracePairSymm B A,hA',hB',he]
    ring
  let X := A-B
  have hX : X.IsHermitian := hA.sub hB
  have hpos := Matrix.posSemidef_conjTranspose_mul_self X
  rw [hX.eq] at hpos
  have htrace : Matrix.trace (X*X)=0 := by
    apply Complex.ext
    · exact h
    · simpa using (RCLike.nonneg_iff.mp hpos.trace_nonneg).2
  have hx := hpos.trace_eq_zero_iff.mp htrace
  have hz : Xᴴ*X=0 := by rw [hX.eq]; exact hx
  exact ⟨hA',hB',sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)⟩

theorem filteredInjective (d : n → ℂ) (hd : ∀ i, d i≠0) :
    Function.Injective (filtered d) := by
  intro A B h
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  change d i*A i j*d j=d i*B i j*d j at hh
  exact mul_left_cancel₀ (hd i) (mul_right_cancel₀ (hd j) hh)

set_option maxHeartbeats 3000000 in
/-- Saturation of the paired rank-three tensor bound forces both filtered
energies to saturate and the normalized compressed operators to be transposes. -/
theorem pairedRankThreeSaturation (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : productPositive (1-J)) (hKD : productPositive (1-K))
    (he : (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re=4/3) :
    Jᵀ=K ∧
    tracePair (firstFiltered a (secondFiltered (secondDiagonal b) K))
      (firstFiltered a (secondFiltered (secondDiagonal b) K))=4/3 := by
  let d : Fin 3 × n → ℝ := fun p => Real.sqrt (a p.1)*Real.sqrt (b p.2)
  have hJD' : productPositive (1-Jᵀ) := by
    simpa only [Matrix.transpose_sub,Matrix.transpose_one] using productPositiveTranspose (1-J) hJD
  have hn := secondDiagonalNorm b (fun i => (hb i).le) hbn
  have h1 := originalFilteredRankThree (secondDiagonal b) Jᵀ a (fun i => (ha i).le) han hn hJ.transpose hJD'
  have h2 := originalFilteredRankThree (secondDiagonal b) K a (fun i => (ha i).le) han hn hK hKD
  rw [jointDiagonalFilter a b Jᵀ] at h1
  rw [jointDiagonalFilter a b K] at h2
  let A := filtered (fun i => (d i:ℂ)) Jᵀ
  let B := filtered (fun i => (d i:ℂ)) K
  have hA := realFilteredPsd d Jᵀ hJ.transpose
  have hB := realFilteredPsd d K hK
  have hE : tracePair A B=4/3 := by
    rw [pairedExpectation] at he
    have hs (p : Fin 3 × n) : (d p:ℂ)^2=((a p.1*b p.2:ℝ):ℂ) := by
      dsimp [d]
      rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt (ha p.1).le,Real.sq_sqrt (hb p.2).le]
    change (Matrix.trace (A*B)).re=_
    rw [← schmidtTraceIdentity (fun i => (d i:ℂ)) J K]
    simpa only [hs] using he
  obtain ⟨_,hbe,hab⟩ := saturatedTraceTransfer A B (4/3) (by norm_num)
    hA.isHermitian hB.isHermitian h1 h2 hE
  have hd (i : Fin 3 × n) : (d i:ℂ)≠0 := by
    have hp : 0<d i := mul_pos (Real.sqrt_pos.2 (ha i.1)) (Real.sqrt_pos.2 (hb i.2))
    exact_mod_cast hp.ne'
  refine ⟨filteredInjective _ hd hab,?_⟩
  rw [jointDiagonalFilter]
  exact hbe

end Saturation

section ProjectionAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Commutation with a positive real diagonal matrix implies commutation
with its positive square root. -/
theorem commuteDiagonalSqrt (b : n → ℝ) (A : Matrix n n ℂ)
    (hb : ∀ i, 0 ≤ b i)
    (h : A*Matrix.diagonal (fun i => (b i:ℂ))=Matrix.diagonal (fun i => (b i:ℂ))*A) :
    A*secondDiagonal b=secondDiagonal b*A := by
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  unfold secondDiagonal
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : b i=b j
  · rw [he,mul_comm]
  · have hn : (b j:ℂ)-(b i:ℂ)≠0 := by
      intro hz
      apply he
      exact_mod_cast (sub_eq_zero.mp hz).symm
    have hz : A i j*((b j:ℂ)-(b i:ℂ))=0 := by
      linear_combination hh
    rw [(mul_eq_zero.mp hz).resolve_right hn,zero_mul,mul_zero]

theorem commuteDiagonalSq (b : n → ℝ) (A : Matrix n n ℂ)
    (hb : ∀ i, 0 < b i)
    (h : A*(Matrix.diagonal (fun i => (b i:ℂ))*
        Matrix.diagonal (fun i => (b i:ℂ)))=
        (Matrix.diagonal (fun i => (b i:ℂ))*Matrix.diagonal (fun i => (b i:ℂ)))*A) :
    A*Matrix.diagonal (fun i => (b i:ℂ))=Matrix.diagonal (fun i => (b i:ℂ))*A := by
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.diagonal_mul_diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.mul_apply] at hh
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : b i=b j
  · rw [he,mul_comm]
  · have hn : (b j:ℂ)*(b j:ℂ)-(b i:ℂ)*(b i:ℂ)≠0 := by
      intro hz
      have hz' : b j*b j=b i*b i := by exact_mod_cast sub_eq_zero.mp hz
      have hsum := mul_pos (add_pos (hb i) (hb j)) (show 0 < |b i-b j| by
        exact abs_pos.mpr (sub_ne_zero.mpr he))
      apply he
      nlinarith only [hz',hb i,hb j,sq_nonneg (b i-b j)]
    have hz : A i j*((b j:ℂ)*(b j:ℂ)-(b i:ℂ)*(b i:ℂ))=0 := by
      linear_combination hh
    rw [(mul_eq_zero.mp hz).resolve_right hn,zero_mul,mul_zero]

theorem diagonalSandwichInjective (d : n → ℂ) (hd : ∀ i, d i≠0) :
    Function.Injective (fun A : Matrix n n ℂ => Matrix.diagonal d*A*Matrix.diagonal d) := by
  intro A B h
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  exact mul_left_cancel₀ (hd i) (mul_right_cancel₀ (hd j) hh)

theorem diagonalRightCancel (d : n → ℂ) (hd : ∀ i, d i≠0)
    (A B : Matrix n n ℂ) (h : A*Matrix.diagonal d=B*Matrix.diagonal d) : A=B := by
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.mul_diagonal] at hh
  exact mul_right_cancel₀ (hd j) hh

theorem diagonalLeftCancel (d : n → ℂ) (hd : ∀ i, d i≠0)
    (A B : Matrix n n ℂ) (h : Matrix.diagonal d*A=Matrix.diagonal d*B) : A=B := by
  ext i j
  have hh := congrArg (fun M : Matrix n n ℂ => M i j) h
  simp only [Matrix.diagonal_mul] at hh
  exact mul_left_cancel₀ (hd i) hh

/-- An orthogonal partition after strictly positive diagonal filtering
is already an orthogonal partition of projections before filtering. -/
theorem unfilterProjectionPartition (b : n → ℝ) (hb : ∀ i, 0<b i)
    (E : Fin 3 → Matrix n n ℂ)
    (hE : ∀ i, (E i).IsHermitian)
    (hsum : ∑ i, E i=1)
    (horth : ∀ i j, i≠j →
      (secondDiagonal b*E i*secondDiagonal b)*(secondDiagonal b*E j*secondDiagonal b)=0) :
    (∀ i, E i*E i=E i) ∧ (∀ i j, i≠j → E i*E j=0) ∧
    (∀ i, E i*secondDiagonal b=secondDiagonal b*E i) := by
  let C := secondDiagonal b
  let B := Matrix.diagonal (fun i => (b i:ℂ))
  have hC : C*C=B := by
    have h := secondDiagonalGram b (fun i => (hb i).le)
    have hc : (secondDiagonal b).IsHermitian := realDiagonalHermitian _
    rw [hc.eq] at h
    exact h
  have hc (i : n) : (Real.sqrt (b i):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (hb i)).ne'
  have hd (i : n) : (b i:ℂ)≠0 := by exact_mod_cast (hb i).ne'
  have hzero (i j : Fin 3) (hij : i≠j) : E i*B*E j=0 := by
    apply diagonalSandwichInjective (fun i => (Real.sqrt (b i):ℂ)) hc
    change C*(E i*B*E j)*C=C*0*C
    rw [← hC,Matrix.mul_zero,Matrix.zero_mul]
    calc
      _ = (C*E i*C)*(C*E j*C) := by noncomm_ring
      _ = 0 := horth i j hij
  have hright (i : Fin 3) : E i*B=E i*B*E i := by
    calc
      _ = E i*B*(∑ j, E j) := by rw [hsum,Matrix.mul_one]
      _ = ∑ j, E i*B*E j := by rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · intro j hj hji
          exact hzero i j (Ne.symm hji)
        · simp
  have hleft (i : Fin 3) : B*E i=E i*B*E i := by
    calc
      _ = (∑ j, E j)*B*E i := by rw [hsum,Matrix.one_mul]
      _ = ∑ j, E j*B*E i := by rw [Finset.sum_mul,Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · intro j hj hji
          exact hzero j i hji
        · simp
  have hcomm (i : Fin 3) : E i*B=B*E i := (hright i).trans (hleft i).symm
  have horth' (i j : Fin 3) (hij : i≠j) : E i*E j=0 := by
    apply diagonalRightCancel (fun i => (b i:ℂ)) hd
    change E i*E j*B=0*B
    rw [Matrix.zero_mul,Matrix.mul_assoc,hcomm j,← Matrix.mul_assoc]
    exact hzero i j hij
  have hidem (i : Fin 3) : E i*E i=E i := by
    calc
      _ = ∑ j, E i*E j := by
        symm
        rw [Finset.sum_eq_single i]
        · intro j hj hji
          exact horth' i j (Ne.symm hji)
        · simp
      _ = _ := by rw [← Finset.mul_sum,hsum,Matrix.mul_one]
  exact ⟨hidem,horth',fun i => commuteDiagonalSqrt b (E i) (fun j => (hb j).le) (hcomm i)⟩


/-- Positivity of a block matrix forces off-diagonal blocks to annihilate
the kernel of the corresponding diagonal block. -/
theorem psdBlockAnnihilate {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix (m × n) (m × n) ℂ) (hJ : J.PosSemidef)
    (i j : m) (P : Matrix n n ℂ) (hP : P.IsHermitian)
    (hz : operatorBlock J i i*P=0) :
    P*operatorBlock J i j=0 ∧ operatorBlock J j i*P=0 := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  change J=Cᴴ*C at hC
  let X := gramColumn C i
  let Y := gramColumn C j
  rw [hC,gramColumnBlock] at hz
  have hz' : Xᴴ*X*P=0 := hz
  have hzero : (X*P)ᴴ*(X*P)=0 := by
    rw [Matrix.conjTranspose_mul,hP.eq]
    calc
      _ = P*(Xᴴ*X*P) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz',Matrix.mul_zero]
  have hXP := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  have hPX := congrArg Matrix.conjTranspose hXP
  rw [Matrix.conjTranspose_mul,hP.eq,Matrix.conjTranspose_zero] at hPX
  rw [hC,gramColumnBlock,gramColumnBlock]
  change P*(Xᴴ*Y)=0 ∧ (Yᴴ*X)*P=0
  constructor
  · rw [← Matrix.mul_assoc,hPX,Matrix.zero_mul]
  · rw [Matrix.mul_assoc,hXP,Matrix.mul_zero]

/-- A matrix that is supported between orthogonal projections squares to zero. -/
theorem offDiagonalNilpotent (E F Z : Matrix n n ℂ)
    (hEF : E*F=0) (hZ : F*Z*E=Z) :
    Z*Z=0 := by
  calc
    Z*Z=(F*Z*E)*(F*Z*E) := by rw [hZ]
    _=F*Z*(E*F)*Z*E := by noncomm_ring
    _=0 := by rw [hEF,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

/-- Recover the original complex off-diagonal block from its two
Hermitian parts. -/
theorem hermitianPartsReconstruct (Y : Matrix n n ℂ) :
    hermitianPart Y + Complex.I • imaginaryPart Y=Y := by
  ext i j
  simp only [hermitianPart,imaginaryPart,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have h : Complex.I^2 = -1 := Complex.I_sq
  ring_nf
  rw [Complex.I_sq]
  ring

theorem hermitianPartSquare (Y : Matrix n n ℂ)
    (h1 : Y*Y=0) (h2 : Yᴴ*Yᴴ=0) :
    (4:ℂ) • (hermitianPart Y*hermitianPart Y)=Y*Yᴴ+Yᴴ*Y := by
  unfold hermitianPart
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
  norm_num
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,h1,h2,zero_add,add_zero]

/-- Weighted partial-isometry relations imply commutation with the square
of the positive reference filter. -/
theorem supportedWeightedCommute (B E F Y : Matrix n n ℂ)
    (hE : E*E=E) (hF : F*F=F)
    (hEB : E*B=B*E) (hFB : F*B=B*F)
    (hY : F*Y=Y) (hY' : Y*E=Y)
    (h1 : Yᴴ*Y=B*B*E) (h2 : Y*Yᴴ=B*B*F) :
    Y*(B*B)=(B*B)*Y := by
  have hEB2 : E*(B*B)=(B*B)*E := by
    rw [← Matrix.mul_assoc,hEB,Matrix.mul_assoc,hEB,← Matrix.mul_assoc]
  calc
    Y*(B*B)=Y*E*(B*B) := by rw [hY']
    _=Y*(B*B*E) := by rw [Matrix.mul_assoc,hEB2]
    _=Y*(Yᴴ*Y) := by rw [h1]
    _=(Y*Yᴴ)*Y := by rw [Matrix.mul_assoc]
    _=(B*B*F)*Y := by rw [h2]
    _=(B*B)*Y := by rw [Matrix.mul_assoc,hY]



/-- Complementary supports and the saturated Hermitian square force
both weighted partial-isometry equations. -/
theorem supportedSquareRigidity (P Q Y : Matrix n n ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (E F : Matrix n n ℂ) (hE : E.IsHermitian) (hF : F.IsHermitian)
    (hEF : E*F=0) (hFE : F*E=0)
    (hEP : E*P=P) (hPE : P*E=P) (hFQ : F*Q=Q) (hQF : Q*F=Q)
    (hEQ : E*Q=0) (hQE : Q*E=0) (hFP : F*P=0) (hPF : P*F=0)
    (hY : F*Y=Y) (hY' : Y*E=Y)
    (hH : hermitianPart Y*hermitianPart Y=(1/4:ℂ) • ((P+Q)*(P+Q))) :
    Yᴴ*Y=P*P ∧ Y*Yᴴ=Q*Q := by
  have hYad1 := congrArg Matrix.conjTranspose hY
  rw [Matrix.conjTranspose_mul,hF.eq] at hYad1
  have hYad2 := congrArg Matrix.conjTranspose hY'
  rw [Matrix.conjTranspose_mul,hE.eq] at hYad2
  have hnil := offDiagonalNilpotent E F Y hEF (by rw [hY,hY'])
  have hnil' := offDiagonalNilpotent F E Yᴴ hFE (by rw [hYad2,hYad1])
  have hsum := hermitianPartSquare Y hnil hnil'
  rw [hH,smul_smul] at hsum
  norm_num at hsum
  have hEY : E*Y=0 := by
    calc
      _ = E*(F*Y) := by rw [hY]
      _ = 0 := by rw [← Matrix.mul_assoc,hEF,Matrix.zero_mul]
  have hFYad : F*Yᴴ=0 := by
    calc
      _ = F*(E*Yᴴ) := by rw [hYad2]
      _ = 0 := by rw [← Matrix.mul_assoc,hFE,Matrix.zero_mul]
  have h1 := congrArg (fun M : Matrix n n ℂ => E*M) hsum
  have h2 := congrArg (fun M : Matrix n n ℂ => F*M) hsum
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hEP,hEQ,hEY,hYad2,Matrix.zero_mul,add_zero,zero_add,hPE,hQE] at h1
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hFP,hFQ,hFYad,hY,Matrix.zero_mul,add_zero,zero_add,hPF,hQF] at h2
  -- Eliminate the two cross terms by the orthogonal supports.
  have hpq : P*Q=0 := by rw [← hPE,Matrix.mul_assoc,hEQ,Matrix.mul_zero]
  have hqp : Q*P=0 := by rw [← hQF,Matrix.mul_assoc,hFP,Matrix.mul_zero]
  rw [hpq,add_zero] at h1
  rw [hqp,zero_add] at h2
  exact ⟨h1.symm,h2.symm⟩

/-- Coherence of extremal partial isometries follows from a PSD Gram matrix.
This is the algebraic form of the final Werner–Holevo sign constraint. -/
theorem gramPartialIsometryCoherence (A B C : Matrix n n ℂ)
    (E F G : Matrix n n ℂ)
    (hE : E.IsHermitian) (hF : F.IsHermitian) (hG : G.IsHermitian)
    (hAA : Aᴴ*A=E) (hBB : Bᴴ*B=F) (hCC : Cᴴ*C=G)
    (U V W : Matrix n n ℂ)
    (hAB : Bᴴ*A= -U) (hBC : Cᴴ*B= -V) (hAC : Cᴴ*A= -W)
    (hU : Uᴴ*U=E) (hFU : F*U=U) :
    W= -V*U := by
  have hAB' := congrArg Matrix.conjTranspose hAB
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_neg] at hAB'
  have hzero : (A+B*U)ᴴ*(A+B*U)=0 := by
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    rw [hAA,← Matrix.mul_assoc Aᴴ B U,hAB',Matrix.neg_mul,hU]
    rw [Matrix.mul_assoc Uᴴ Bᴴ A,hAB,Matrix.mul_neg,hU]
    rw [Matrix.mul_assoc Uᴴ Bᴴ (B*U),← Matrix.mul_assoc Bᴴ B U,hBB,hFU,hU]
    abel
  have h := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  have hh := congrArg (fun M : Matrix n n ℂ => Cᴴ*M) h
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hAC,hBC,Matrix.neg_mul,Matrix.mul_zero] at hh
  simpa only [neg_neg,Matrix.neg_mul] using (neg_eq_iff_eq_neg.mp (eq_neg_of_add_eq_zero_left hh))



/-- The second diagonal filter acts by the same two-sided sandwich on
every block, including off-diagonal blocks. -/
theorem secondFilteredBlockDiagonal {m : Type*} [Fintype m] [DecidableEq m]
    (b : n → ℝ) (J : Matrix (m × n) (m × n) ℂ) (i j : m) :
    operatorBlock (secondFiltered (secondDiagonal b) J) i j =
      secondDiagonal b*operatorBlock J i j*secondDiagonal b := by
  unfold secondFiltered
  have hC : (secondDiagonal b).IsHermitian := realDiagonalHermitian _
  rw [referenceAdjoint,hC.eq]
  unfold secondDiagonal
  rw [referenceDiagonalMatrix]
  ext k l
  simp only [operatorBlock,Matrix.mul_diagonal,Matrix.diagonal_mul]

/-- A strictly positive diagonal sandwich preserves and reflects
a zero product with a commuting projection. -/
theorem unfilterSupport (b : n → ℝ) (hb : ∀ i, 0<b i)
    (E Z : Matrix n n ℂ) (hcomm : E*secondDiagonal b=secondDiagonal b*E)
    (h : E*(secondDiagonal b*Z*secondDiagonal b)=0) :
    E*Z=0 := by
  have hc (i : n) : (Real.sqrt (b i):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (hb i)).ne'
  apply diagonalSandwichInjective _ hc
  change secondDiagonal b*(E*Z)*secondDiagonal b=secondDiagonal b*0*secondDiagonal b
  rw [Matrix.mul_zero,Matrix.zero_mul]
  calc
    _ = (secondDiagonal b*E)*Z*secondDiagonal b := by noncomm_ring
    _ = E*(secondDiagonal b*Z*secondDiagonal b) := by rw [← hcomm]; noncomm_ring
    _ = _ := h

set_option maxHeartbeats 4000000 in
/-- Orthogonal filtered defects induce orthogonal unfiltered projections
with exactly the diagonal blocks of a normalized saturating operator. -/
theorem saturatedOperatorProjections (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    let E := fun i : Fin 3 => 1-operatorBlock J i i
    a 0=a 1 ∧ a 1=a 2 ∧
      (∀ i, (E i).IsHermitian) ∧ (∑ i, E i=1) ∧
      (∀ i, E i*E i=E i) ∧ (∀ i j, i≠j → E i*E j=0) ∧
      (∀ i, E i*secondDiagonal b=secondDiagonal b*E i) := by
  let C := secondDiagonal b
  let B := Cᴴ*C
  let F := secondFiltered C J
  let E := fun i : Fin 3 => 1-operatorBlock J i i
  let P := fun i : Fin 3 => B-operatorBlock F i i
  have hCh : C.IsHermitian := realDiagonalHermitian _
  have hC : B=C*C := by dsimp [B]; rw [hCh.eq]
  have hE (i : Fin 3) : (E i).IsHermitian :=
    Matrix.isHermitian_one.sub (diagonalBlockPsd J (psdProductPositive J hJ) i).isHermitian
  have hP (i : Fin 3) : P i=C*E i*C := by
    dsimp [P,E,F,C]
    rw [secondFilteredBlockDiagonal]
    change B-secondDiagonal b*operatorBlock J i i*secondDiagonal b =
      secondDiagonal b*(1-operatorBlock J i i)*secondDiagonal b
    rw [hC]
    change secondDiagonal b*secondDiagonal b-secondDiagonal b*operatorBlock J i i*secondDiagonal b=_
    noncomm_ring
  obtain ⟨hflat1,hflat2,hsum,hv,horth,hsupport⟩ := saturatedFilteredDefects B F a ha han
    (Matrix.posSemidef_conjTranspose_mul_self C) (secondDiagonalNorm b (fun i => (hb i).le) hbn)
    (secondFilteredPsd C J hJ) (secondFilteredDeficit C J hD) he
  change P 0+P 1+P 2=B at hsum
  change ∀ i j, i≠j → P i*P j=0 at horth
  have hc (i : n) : (Real.sqrt (b i):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (hb i)).ne'
  have hsumE : ∑ i, E i=1 := by
    rw [Fin.sum_univ_three]
    apply diagonalSandwichInjective _ hc
    change C*(E 0+E 1+E 2)*C=C*1*C
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,← hP]
    rw [hsum,hC]
  have horthE (i j : Fin 3) (hij : i≠j) :
      (C*E i*C)*(C*E j*C)=0 := by rw [← hP,← hP]; exact horth i j hij
  obtain ⟨hi,ho,hcom⟩ := unfilterProjectionPartition b hb E hE hsumE horthE
  exact ⟨hflat1,hflat2,hE,hsumE,hi,ho,hcom⟩



/-- Recover a supported off-diagonal block from two vanishing products
and a three-projection partition of identity. -/
theorem supportFromPartition (E F G Y : Matrix n n ℂ)
    (hs : E+F+G=1) (hEY : E*Y=0) (hGY : G*Y=0)
    (hYF : Y*F=0) (hYG : Y*G=0) :
    F*Y=Y ∧ Y*E=Y := by
  have h1 := congrArg (fun M : Matrix n n ℂ => M*Y) hs
  have h2 := congrArg (fun M : Matrix n n ℂ => Y*M) hs
  exact ⟨by simpa only [Matrix.add_mul,hEY,hGY,zero_add,add_zero,Matrix.one_mul] using h1,
    by simpa only [Matrix.mul_add,hYF,hYG,add_zero,Matrix.mul_one] using h2⟩


set_option maxHeartbeats 4000000 in
/-- Removing a strictly positive diagonal filter from weighted partial
isometries produces actual partial isometries commuting with the filter. -/
theorem unfilterWeightedPartialIsometry (b : n → ℝ) (hb : ∀ i, 0<b i)
    (E F Z : Matrix n n ℂ)
    (hE : E.IsHermitian) (hF : F.IsHermitian)
    (hE2 : E*E=E) (hF2 : F*F=F)
    (hEC : E*secondDiagonal b=secondDiagonal b*E)
    (hFC : F*secondDiagonal b=secondDiagonal b*F)
    (hFZ : F*Z=Z) (hZE : Z*E=Z)
    (h1 : (secondDiagonal b*Z*secondDiagonal b)ᴴ*(secondDiagonal b*Z*secondDiagonal b)=
      (secondDiagonal b*E*secondDiagonal b)*(secondDiagonal b*E*secondDiagonal b))
    (h2 : (secondDiagonal b*Z*secondDiagonal b)*(secondDiagonal b*Z*secondDiagonal b)ᴴ=
      (secondDiagonal b*F*secondDiagonal b)*(secondDiagonal b*F*secondDiagonal b)) :
    Zᴴ*Z=E ∧ Z*Zᴴ=F ∧ Z*secondDiagonal b=secondDiagonal b*Z := by
  let C := secondDiagonal b
  let B := Matrix.diagonal (fun i => (b i:ℂ))
  let Y := C*Z*C
  have hCh : C.IsHermitian := realDiagonalHermitian _
  have hC : C*C=B := by
    have h := secondDiagonalGram b (fun i => (hb i).le)
    rw [hCh.eq] at h
    exact h
  have hEC' : E*C=C*E := hEC
  have hFC' : F*C=C*F := hFC
  have hEB : E*B=B*E := by
    rw [← hC,← Matrix.mul_assoc,hEC',Matrix.mul_assoc,hEC',← Matrix.mul_assoc]
  have hFB : F*B=B*F := by
    rw [← hC,← Matrix.mul_assoc,hFC',Matrix.mul_assoc,hFC',← Matrix.mul_assoc]
  have hFY : F*Y=Y := by
    dsimp [Y]
    rw [← Matrix.mul_assoc F (C*Z) C,← Matrix.mul_assoc F C Z,hFC',Matrix.mul_assoc C F Z,hFZ]
  have hYE : Y*E=Y := by
    dsimp [Y]
    rw [Matrix.mul_assoc (C*Z) C E,← hEC',← Matrix.mul_assoc (C*Z) E C,Matrix.mul_assoc C Z E,hZE]
  have hnorm (P : Matrix n n ℂ) (hPC : P*C=C*P) (hPB : P*B=B*P) (hP : P*P=P) :
      (C*P*C)*(C*P*C)=B*B*P := by
    have hPC' : C*P*C=B*P := by rw [Matrix.mul_assoc, hPC,← Matrix.mul_assoc,hC]
    rw [hPC']
    calc
      (B*P)*(B*P)=B*(P*B)*P := by noncomm_ring
      _=B*(B*P)*P := by rw [hPB]
      _=B*B*(P*P) := by noncomm_ring
      _=_ := by rw [hP]
  have h1' : Yᴴ*Y=B*B*E := h1.trans (hnorm E hEC' hEB hE2)
  have h2' : Y*Yᴴ=B*B*F := h2.trans (hnorm F hFC' hFB hF2)
  have hYB2 := supportedWeightedCommute B E F Y hE2 hF2 hEB hFB hFY hYE h1' h2'
  have hYB : Y*B=B*Y := commuteDiagonalSq b Y hb hYB2
  have hYC : Y*C=C*Y := commuteDiagonalSqrt b Y (fun i => (hb i).le) hYB
  have hc (i : n) : (Real.sqrt (b i):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (hb i)).ne'
  have hZC : Z*C=C*Z := by
    apply diagonalSandwichInjective _ hc
    change C*(Z*C)*C=C*(C*Z)*C
    calc
      _ = Y*C := by dsimp [Y]; noncomm_ring
      _ = C*Y := hYC
      _ = _ := by dsimp [Y]; noncomm_ring
  have hZadC := congrArg Matrix.conjTranspose hZC
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hCh.eq] at hZadC
  have hYZ : Y=B*Z := by dsimp [Y]; rw [Matrix.mul_assoc,hZC,← Matrix.mul_assoc,hC]
  have hYZad : Yᴴ=B*Zᴴ := by
    dsimp [Y]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hCh.eq]
    rw [← hZadC,← Matrix.mul_assoc,hC]
  have hZB : Z*B=B*Z := by rw [← hC,← Matrix.mul_assoc,hZC,Matrix.mul_assoc,hZC,← Matrix.mul_assoc]
  have hZadB : Zᴴ*B=B*Zᴴ := by rw [← hC,← Matrix.mul_assoc,← hZadC,Matrix.mul_assoc,← hZadC,← Matrix.mul_assoc]
  have hn1 : B*B*(Zᴴ*Z)=B*B*E := by
    calc
      _=B*(B*Zᴴ)*Z := by noncomm_ring
      _=B*(Zᴴ*B)*Z := by rw [hZadB]
      _=(B*Zᴴ)*(B*Z) := by noncomm_ring
      _=Yᴴ*Y := by rw [hYZad,hYZ]
      _=_ := h1'
  have hn2 : B*B*(Z*Zᴴ)=B*B*F := by
    calc
      _=B*(B*Z)*Zᴴ := by noncomm_ring
      _=B*(Z*B)*Zᴴ := by rw [hZB]
      _=(B*Z)*(B*Zᴴ) := by noncomm_ring
      _=Y*Yᴴ := by rw [hYZad,hYZ]
      _=_ := h2'
  have hd (i : n) : (b i:ℂ)≠0 := by exact_mod_cast (hb i).ne'
  have cancel (A D : Matrix n n ℂ) (h : B*B*A=B*B*D) : A=D := by
    apply diagonalLeftCancel (fun i => (b i:ℂ)) hd
    apply diagonalLeftCancel (fun i => (b i:ℂ)) hd
    simpa only [← Matrix.mul_assoc] using h
  exact ⟨cancel _ _ hn1,cancel _ _ hn2,hZC⟩



/-- A three-projection partition can be permuted in any order. -/
theorem projectionPartitionPermute (E : Fin 3 → Matrix n n ℂ) (hs : ∑ i, E i=1)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    E i+E j+E k=1 := by
  rw [Fin.sum_univ_three] at hs
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  all_goals exact (show _ = E 0+E 1+E 2 by ac_rfl).trans hs

set_option maxHeartbeats 4000000 in
/-- All off-diagonal blocks of the original normalized extremal operator
are partial isometries between the three mutually orthogonal projections. -/
theorem saturatedOperatorPartialIsometries (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    let E := fun i : Fin 3 => 1-operatorBlock J i i
    ∀ i j, i≠j →
      E j*operatorBlock J i j=operatorBlock J i j ∧
      operatorBlock J i j*E i=operatorBlock J i j ∧
      (operatorBlock J i j)ᴴ*operatorBlock J i j=E i ∧
      operatorBlock J i j*(operatorBlock J i j)ᴴ=E j ∧
      operatorBlock J i j*secondDiagonal b=secondDiagonal b*operatorBlock J i j := by
  let C := secondDiagonal b
  let B := Cᴴ*C
  let F := secondFiltered C J
  let E := fun i : Fin 3 => 1-operatorBlock J i i
  let P := fun i : Fin 3 => B-operatorBlock F i i
  have hCh : C.IsHermitian := realDiagonalHermitian _
  have hC : B=C*C := by dsimp [B]; rw [hCh.eq]
  obtain ⟨_,_,hE,hs,hi,ho,hcom⟩ := saturatedOperatorProjections a b ha hb han hbn J hJ hD he
  change ∑ i, E i=1 at hs
  change ∀ i, (E i).IsHermitian at hE
  change ∀ i, E i*E i=E i at hi
  change ∀ i j, i≠j → E i*E j=0 at ho
  change ∀ i, E i*C=C*E i at hcom
  have hP (i : Fin 3) : P i=C*E i*C := by
    dsimp [P,E,F,C]
    rw [secondFilteredBlockDiagonal]
    change B-secondDiagonal b*operatorBlock J i i*secondDiagonal b =
      secondDiagonal b*(1-operatorBlock J i i)*secondDiagonal b
    rw [hC]
    change secondDiagonal b*secondDiagonal b-secondDiagonal b*operatorBlock J i i*secondDiagonal b=_
    noncomm_ring
  have hPB (i : Fin 3) : P i=B*E i := by rw [hP,Matrix.mul_assoc,hcom,← Matrix.mul_assoc,hC]
  have hYP (i j : Fin 3) : operatorBlock F i j=C*operatorBlock J i j*C :=
    secondFilteredBlockDiagonal b J i j
  have hc (i : n) : (Real.sqrt (b i):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 (hb i)).ne'
  have hzero (i : Fin 3) : operatorBlock J i i*E i=0 := by
    have heq : operatorBlock J i i=1-E i := by simp [E]
    rw [heq,Matrix.sub_mul,Matrix.one_mul,hi,sub_self]
  obtain ⟨_,_,_,_,_,hsupport⟩ := saturatedFilteredDefects B F a ha han
    (Matrix.posSemidef_conjTranspose_mul_self C) (secondDiagonalNorm b (fun i => (hb i).le) hbn)
    (secondFilteredPsd C J hJ) (secondFilteredDeficit C J hD) he
  change ∀ i j : Fin 3, i≠j →
    E j*operatorBlock J i j=operatorBlock J i j ∧
    operatorBlock J i j*E i=operatorBlock J i j ∧
    (operatorBlock J i j)ᴴ*operatorBlock J i j=E i ∧
    operatorBlock J i j*(operatorBlock J i j)ᴴ=E j ∧
    operatorBlock J i j*C=C*operatorBlock J i j
  intro i j hij
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i≠k ∧ j≠k := by
    fin_cases i <;> fin_cases j <;> try contradiction
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  let Z := operatorBlock J i j
  let Y := operatorBlock F i j
  have hYC : Y=C*Z*C := hYP i j
  have hEiZ : E i*Z=0 := (psdBlockAnnihilate J hJ i j (E i) (hE i) (hzero i)).1
  have hZEj : Z*E j=0 := (psdBlockAnnihilate J hJ j i (E j) (hE j) (hzero j)).2
  obtain ⟨hPH,hHP,hPL,hLP,hHs⟩ := hsupport i j k hij hik hjk
  change P k*hermitianPart Y=0 at hPH
  change hermitianPart Y*P k=0 at hHP
  change P k*imaginaryPart Y=0 at hPL
  change imaginaryPart Y*P k=0 at hLP
  change hermitianPart Y*hermitianPart Y=(1/4:ℂ) • ((P i+P j)*(P i+P j)) at hHs
  have hPY : P k*Y=0 := by
    rw [← hermitianPartsReconstruct Y,Matrix.mul_add,Matrix.mul_smul,hPH,hPL,smul_zero,add_zero]
  have hYP' : Y*P k=0 := by
    rw [← hermitianPartsReconstruct Y,Matrix.add_mul,Matrix.smul_mul,hHP,hLP,smul_zero,add_zero]
  have hEkY : E k*Y=0 := by
    apply diagonalLeftCancel _ hc
    change C*(E k*Y)=C*0
    apply diagonalLeftCancel _ hc
    change C*(C*(E k*Y))=C*(C*0)
    simp only [Matrix.mul_zero]
    calc
      _=C*(C*E k)*Y := by noncomm_ring
      _=C*(E k*C)*Y := by rw [hcom k]
      _=P k*Y := by rw [hP]; noncomm_ring
      _=0 := hPY
  -- derive both complementary zero products directly by cancelling B
  have hEkZ : E k*Z=0 := by
    have h' : E k*Y=0 := hEkY
    rw [hYC] at h'
    exact unfilterSupport b hb (E k) Z (hcom k) h'
  have hZEk : Z*E k=0 := by
    have h' : Y*E k=0 := by
      apply diagonalRightCancel _ hc
      change Y*E k*C=0*C
      apply diagonalRightCancel _ hc
      change Y*E k*C*C=0*C*C
      rw [Matrix.zero_mul,Matrix.zero_mul]
      calc
        _=Y*(E k*C)*C := by noncomm_ring
        _=Y*(C*E k)*C := by rw [hcom k]
        _=Y*P k := by rw [hP]; noncomm_ring
        _=0 := hYP'
    rw [hYC] at h'
    apply diagonalSandwichInjective _ hc
    change C*(Z*E k)*C=C*0*C
    rw [Matrix.mul_zero,Matrix.zero_mul]
    calc
      _=C*Z*(E k*C) := by noncomm_ring
      _=C*Z*(C*E k) := by rw [hcom k]
      _=(C*Z*C)*E k := by noncomm_ring
      _=0 := h'
  obtain ⟨hEjZ,hZEi⟩ := supportFromPartition (E i) (E j) (E k) Z
    (projectionPartitionPermute E hs i j k hij hik hjk) hEiZ hEkZ hZEj hZEk
  have hEjY : E j*Y=Y := by
    rw [hYC,← Matrix.mul_assoc (E j) (C*Z) C,← Matrix.mul_assoc (E j) C Z,hcom,Matrix.mul_assoc C (E j) Z,hEjZ]
  have hYEi : Y*E i=Y := by
    rw [hYC,Matrix.mul_assoc (C*Z) C (E i),← hcom,← Matrix.mul_assoc (C*Z) (E i) C,Matrix.mul_assoc C Z (E i),hZEi]
  have hPiH (r : Fin 3) : (P r).IsHermitian :=
    (diagonalDefectPsd B F (secondFilteredDeficit C J hD) r).isHermitian
  have hEP (r : Fin 3) : E r*P r=P r := by
    rw [hP,← Matrix.mul_assoc (E r) (C*E r) C,← Matrix.mul_assoc (E r) C (E r),hcom,
      Matrix.mul_assoc C (E r) (E r),hi]
  have hPE (r : Fin 3) : P r*E r=P r := by
    rw [hP]
    calc
      _=C*E r*(C*E r) := by noncomm_ring
      _=C*E r*(E r*C) := by rw [hcom r]
      _=C*(E r*E r)*C := by noncomm_ring
      _=_ := by rw [hi r]
  have hEP0 (r s : Fin 3) (hrs : r≠s) : E r*P s=0 := by
    rw [hP,← Matrix.mul_assoc (E r) (C*E s) C,← Matrix.mul_assoc (E r) C (E s),hcom,
      Matrix.mul_assoc C (E r) (E s),ho r s hrs,Matrix.mul_zero,Matrix.zero_mul]
  have hPE0 (r s : Fin 3) (hrs : r≠s) : P r*E s=0 := by
    rw [hP]
    calc
      _=C*E r*(C*E s) := by noncomm_ring
      _=C*E r*(E s*C) := by rw [hcom s]
      _=C*(E r*E s)*C := by noncomm_ring
      _=0 := by rw [ho r s hrs,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨hY1,hY2⟩ := supportedSquareRigidity (P i) (P j) Y (hPiH i) (hPiH j)
    (E i) (E j) (hE i) (hE j) (ho i j hij) (ho j i (Ne.symm hij))
    (hEP i) (hPE i) (hEP j) (hPE j) (hEP0 i j hij) (hPE0 j i (Ne.symm hij))
    (hEP0 j i (Ne.symm hij)) (hPE0 i j hij) hEjY hYEi hHs
  rw [hYC,hP i] at hY1
  rw [hYC,hP j] at hY2
  obtain ⟨hZ1,hZ2,hZC⟩ := unfilterWeightedPartialIsometry b hb (E i) (E j) Z
    (hE i) (hE j) (hi i) (hi j) (hcom i) (hcom j) hEjZ hZEi hY1 hY2
  exact ⟨hEjZ,hZEi,hZ1,hZ2,hZC⟩



/-- A block supported on the indicated two projection summands is
annihilated by all other projection compressions. -/
theorem supportedCompression (E : Fin 3 → Matrix n n ℂ)
    (ho : ∀ i j, i≠j → E i*E j=0)
    (Z : Matrix n n ℂ) (i j k l : Fin 3)
    (h1 : E j*Z=Z) (h2 : Z*E i=Z) :
    E l*Z*E k=if k=i ∧ l=j then Z else 0 := by
  by_cases hl : l=j
  · subst l
    rw [h1]
    by_cases hk : k=i
    · subst k; simp [h2]
    · rw [if_neg (fun h => hk h.1)]
      calc
        _=(Z*E i)*E k := by rw [h2]
        _=0 := by rw [Matrix.mul_assoc,ho i k (Ne.symm hk),Matrix.mul_zero]
  · rw [if_neg (fun h => hl h.2)]
    have hz : E l*Z=0 := by
      calc
        _=E l*(E j*Z) := by rw [h1]
        _=0 := by rw [← Matrix.mul_assoc,ho l j hl,Matrix.zero_mul]
    rw [hz,Matrix.zero_mul]

set_option maxHeartbeats 3000000 in
/-- The product-positive deficit gives a PSD Gram matrix on the
orthogonal projection summands. Its compressed entries recover all
deficit blocks, including the off-diagonal signs. -/
theorem deficitGramBlocks (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hD : productPositive (1-J))
    (E : Fin 3 → Matrix n n ℂ)
    (hE : ∀ i, (E i).IsHermitian)
    (hi : ∀ i, E i*E i=E i)
    (ho : ∀ i j, i≠j → E i*E j=0)
    (hdiag : ∀ i, operatorBlock (1-J) i i=E i)
    (hsup : ∀ i j, i≠j →
      E j*operatorBlock J i j=operatorBlock J i j ∧
      operatorBlock J i j*E i=operatorBlock J i j) :
    ∃ A : Fin 3 → Matrix n n ℂ,
      (∀ i, (A i)ᴴ*A i=E i) ∧
      (∀ i j, i≠j → (A j)ᴴ*A i= -operatorBlock J i j) := by
  let D := (1-J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
  let M := firstCompression D (fun _=>1)
  have hM : M.PosSemidef := productPositiveCompression D hD _
  have hMsum : M=∑ i, ∑ j, operatorBlock D i j := by
    ext k l
    simp only [M,firstCompression,star_one,one_mul,mul_one,Matrix.sum_apply,operatorBlock]
  have hOff (i j : Fin 3) (hij : i≠j) : operatorBlock D i j= -operatorBlock J i j := by
    dsimp [D]
    rw [operatorBlock_sub,← referenceOne (m := Fin 3) (n := n),referenceOffDiagonal _ _ _ hij,zero_sub]
  have hsupD (i j : Fin 3) :
      E j*operatorBlock D i j=operatorBlock D i j ∧
      operatorBlock D i j*E i=operatorBlock D i j := by
    by_cases h : i=j
    · subst j; rw [hdiag]; exact ⟨hi i,hi i⟩
    · rw [hOff i j h,Matrix.mul_neg,Matrix.neg_mul,(hsup i j h).1,(hsup i j h).2]
      exact ⟨rfl,rfl⟩
  have hentry (i j : Fin 3) : E j*M*E i=operatorBlock D i j := by
    rw [hMsum]
    simp only [Finset.mul_sum,Finset.sum_mul]
    simp_rw [supportedCompression E ho _ _ _ i j (hsupD _ _).1 (hsupD _ _).2]
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hkj; simp [hkj,Ne.symm hkj]
      · simp
    · intro k hk hki; simp [hki,Ne.symm hki]
    · simp
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  change M=Cᴴ*C at hC
  let A := fun i => C*E i
  have hA (i j : Fin 3) : (A j)ᴴ*A i=operatorBlock D i j := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul,(hE j).eq]
    calc
      _=E j*(Cᴴ*C)*E i := by noncomm_ring
      _=E j*M*E i := by rw [← hC]
      _=_ := hentry i j
  exact ⟨A,fun i => (hA i i).trans (hdiag i),fun i j h => (hA i j).trans (hOff i j h)⟩

set_option maxHeartbeats 4000000 in
theorem saturatedOperatorCoherence (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    ∀ i j k, i≠j → i≠k → j≠k →
      operatorBlock J i k= -operatorBlock J j k*operatorBlock J i j := by
  let E := fun i : Fin 3 => 1-operatorBlock J i i
  obtain ⟨_,_,hE,hs,hi,ho,hcom⟩ := saturatedOperatorProjections a b ha hb han hbn J hJ hD he
  have hZ := saturatedOperatorPartialIsometries a b ha hb han hbn J hJ hD he
  have hdiag (i : Fin 3) : operatorBlock (1-J) i i=E i := by
    rw [operatorBlock_sub,← referenceOne (m := Fin 3) (n := n),referenceDiagonal]
  obtain ⟨A,hA,hAB⟩ := deficitGramBlocks J hD E hE hi ho hdiag
    (fun i j hij => ⟨(hZ i j hij).1,(hZ i j hij).2.1⟩)
  intro i j k hij hik hjk
  exact gramPartialIsometryCoherence (A i) (A j) (A k) (E i) (E j) (E k)
    (hE i) (hE j) (hE k) (hA i) (hA j) (hA k)
    (operatorBlock J i j) (operatorBlock J j k) (operatorBlock J i k)
    (hAB i j hij) (hAB j k hjk) (hAB i k hik)
    (hZ i j hij).2.2.1 (hZ i j hij).1



set_option maxHeartbeats 3000000 in
/-- A Hermitian projection has an orthonormal matrix basis of its range,
with dimension exactly equal to its rank. -/
theorem projectionRangeBasis (E : Matrix n n ℂ) (hE : E.IsHermitian) (hi : E*E=E) :
    ∃ U : Matrix n (Fin E.rank) ℂ, Uᴴ*U=1 ∧ U*Uᴴ=E := by
  obtain ⟨U,V,a,hU,hV,ha,hsvd⟩ := matrixSchmidtExistence E
  let D := Matrix.diagonal (fun k => (a k:ℂ))
  change E=U*D*Vᴴ at hsvd
  have hev : E*V=U*D := by
    calc
      E*V=(U*D*Vᴴ)*V := congrArg (fun M : Matrix n n ℂ => M*V) hsvd
      _=U*D := by rw [Matrix.mul_assoc (U*D),hV,Matrix.mul_one]
  have hEUd : (E*U)*D=U*D := by
    calc
      _=E*(U*D) := by rw [Matrix.mul_assoc]
      _=E*(E*V) := by rw [← hev]
      _=E*V := by rw [← Matrix.mul_assoc,hi]
      _=_ := hev
  have hEU : E*U=U := by
    ext i j
    have hh := congrArg (fun M : Matrix n (Fin E.rank) ℂ => M i j) hEUd
    dsimp [D] at hh
    simp only [Matrix.mul_diagonal] at hh
    have hn : (a j:ℂ)≠0 := by exact_mod_cast (ha j).ne'
    exact mul_right_cancel₀ hn hh
  have hEUU : E*(U*Uᴴ)=U*Uᴴ := by rw [← Matrix.mul_assoc,hEU]
  have hUUE := congrArg Matrix.conjTranspose hEUU
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hE.eq] at hUUE
  have hUUE' : (U*Uᴴ)*E=E := by
    calc
      _=(U*Uᴴ)*(U*D*Vᴴ) := congrArg (fun M : Matrix n n ℂ => (U*Uᴴ)*M) hsvd
      _=U*D*Vᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U (D*Vᴴ),hU,Matrix.one_mul]
      _=E := hsvd.symm
  exact ⟨U,hU,hUUE.symm.trans hUUE'⟩

/-- A rectangular matrix that is both an isometry and a coisometry
has equal source and target dimensions. -/
theorem rectangularUnitaryCard {r : Type*} [Fintype r] [DecidableEq r]
    (W : Matrix n r ℂ) (h1 : Wᴴ*W=1) (h2 : W*Wᴴ=1) :
    Fintype.card n=Fintype.card r := by
  have h3 := Matrix.rank_mul_le_left W Wᴴ
  have h4 := Matrix.rank_mul_le_right Wᴴ W
  rw [h2,Matrix.rank_one] at h3
  rw [h1,Matrix.rank_one] at h4
  exact le_antisymm (h3.trans (Matrix.rank_le_card_width W))
    (h4.trans (Matrix.rank_le_card_height W))

set_option maxHeartbeats 4000000 in
/-- Assemble the three orthogonal range bases into a rectangular unitary. -/
theorem assembleProjectionBases {r : Type*} [Fintype r] [DecidableEq r]
    (E : Fin 3 → Matrix n n ℂ) (W : Fin 3 → Matrix n r ℂ)
    (hE : ∀ i, (E i).IsHermitian) (ho : ∀ i j, i≠j → E i*E j=0)
    (hs : ∑ i, E i=1)
    (hW1 : ∀ i, (W i)ᴴ*W i=1) (hW2 : ∀ i, W i*(W i)ᴴ=E i) :
    let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
    Vᴴ*V=1 ∧ V*Vᴴ=1 := by
  let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
  have hEW (i : Fin 3) : E i*W i=W i := by rw [← hW2,Matrix.mul_assoc,hW1,Matrix.mul_one]
  have hWE (i : Fin 3) : (W i)ᴴ*E i=(W i)ᴴ := by
    have h := congrArg Matrix.conjTranspose (hEW i)
    simpa only [Matrix.conjTranspose_mul,(hE i).eq] using h
  have hcross (i j : Fin 3) (hij : i≠j) : (W i)ᴴ*W j=0 := by
    calc
      _=((W i)ᴴ*E i)*(E j*W j) := by rw [hWE,hEW]
      _=(W i)ᴴ*(E i*E j)*W j := by simp only [Matrix.mul_assoc]
      _=0 := by rw [ho i j hij,Matrix.mul_zero,Matrix.zero_mul]
  constructor
  · ext ⟨i,k⟩ ⟨j,l⟩
    change ((W i)ᴴ*W j) k l=(1:Matrix (Fin 3 × r) (Fin 3 × r) ℂ) (i,k) (j,l)
    by_cases hij : i=j
    · subst j
      rw [hW1]
      simp [Matrix.one_apply]
    · rw [hcross i j hij]
      simp [Matrix.one_apply,hij]
  · ext k l
    change (∑ z : Fin 3 × r, W z.1 k z.2 * star (W z.1 l z.2))=(1:Matrix n n ℂ) k l
    rw [Fintype.sum_prod_type]
    have he (i : Fin 3) : (∑ j, W i k j*star (W i l j))=E i k l := by
      exact congrArg (fun M : Matrix n n ℂ => M k l) (hW2 i)
    simp_rw [he]
    simpa only [Matrix.sum_apply] using congrArg (fun M : Matrix n n ℂ => M k l) hs



set_option maxHeartbeats 4000000 in
/-- Coherent partial isometries identify all three projection ranges
with one common orthonormal basis. -/
theorem coherentProjectionBases (E : Fin 3 → Matrix n n ℂ)
    (Z : Fin 3 → Fin 3 → Matrix n n ℂ)
    (hE : ∀ i, (E i).IsHermitian) (hi : ∀ i, E i*E i=E i)
    (hZ : ∀ i j, i≠j → E j*Z i j=Z i j ∧ Z i j*E i=Z i j ∧
      (Z i j)ᴴ*Z i j=E i ∧ Z i j*(Z i j)ᴴ=E j)
    (had : ∀ i j, (Z i j)ᴴ=Z j i)
    (hcoh : ∀ i j k, i≠j → i≠k → j≠k → Z i k= -Z j k*Z i j) :
    ∃ W : Fin 3 → Matrix n (Fin (E 0).rank) ℂ,
      (∀ i, (W i)ᴴ*W i=1) ∧ (∀ i, W i*(W i)ᴴ=E i) ∧
      (∀ i j, i≠j → Z i j= -(W j*(W i)ᴴ)) := by
  obtain ⟨U,hU,hUU⟩ := projectionRangeBasis (E 0) (hE 0) (hi 0)
  let W : Fin 3 → Matrix n (Fin (E 0).rank) ℂ :=
    fun i => if i=0 then U else -(Z 0 i*U)
  have h0 : W 0=U := by simp [W]
  have hnon (i : Fin 3) (h : i≠0) : W i= -(Z 0 i*U) := by simp [W,h]
  have hE0U : E 0*U=U := by
    calc
      _=(U*Uᴴ)*U := congrArg (fun M : Matrix n n ℂ => M*U) hUU.symm
      _=U := by rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  have hW1 (i : Fin 3) : (W i)ᴴ*W i=1 := by
    by_cases h : i=0
    · subst i; rw [h0]; exact hU
    · rw [hnon i h,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
        Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Z 0 i)ᴴ (Z 0 i) U,(hZ 0 i (Ne.symm h)).2.2.1,hE0U,hU]
  have hW2 (i : Fin 3) : W i*(W i)ᴴ=E i := by
    by_cases h : i=0
    · subst i; rw [h0]; exact hUU
    · rw [hnon i h,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,
        Matrix.conjTranspose_mul]
      calc
        _=Z 0 i*(U*Uᴴ)*(Z 0 i)ᴴ := by simp only [Matrix.mul_assoc]
        _=Z 0 i*(Z 0 i)ᴴ := by rw [hUU,(hZ 0 i (Ne.symm h)).2.1]
        _=_ := (hZ 0 i (Ne.symm h)).2.2.2
  have hbase (j : Fin 3) (hj : j≠0) : Z 0 j= -(W j*(W 0)ᴴ) := by
    rw [h0,hnon j hj,Matrix.neg_mul,neg_neg,Matrix.mul_assoc,hUU,(hZ 0 j (Ne.symm hj)).2.1]
  refine ⟨W,hW1,hW2,?_⟩
  intro i j hij
  by_cases hi0 : i=0
  · subst i; exact hbase j (Ne.symm hij)
  by_cases hj0 : j=0
  · subst j
    have h := congrArg Matrix.conjTranspose (hbase i hi0)
    rw [had,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
    exact h
  have h := hcoh 0 i j (Ne.symm hi0) (Ne.symm hj0) hij
  have hh' : Z 0 j*(Z 0 i)ᴴ= -(Z i j) := by
    calc
      _=(-Z i j*Z 0 i)*(Z 0 i)ᴴ := congrArg (fun M : Matrix n n ℂ => M*(Z 0 i)ᴴ) h
      _= -Z i j*E i := by rw [Matrix.mul_assoc,(hZ 0 i (Ne.symm hi0)).2.2.2]
      _= -(Z i j) := by rw [Matrix.neg_mul,(hZ i j hij).2.1]
  rw [hnon i hi0,hnon j hj0,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  symm
  calc
    _= -(Z 0 j*(U*Uᴴ)*(Z 0 i)ᴴ) := by simp only [Matrix.mul_assoc]
    _= -(Z 0 j*(Z 0 i)ᴴ) := by rw [hUU,(hZ 0 j (Ne.symm hj0)).2.1]
    _=Z i j := by rw [hh',neg_neg]

set_option maxHeartbeats 4000000 in
/-- The exact rank-three Werner–Holevo rigidity in orthonormal block form.
The common spectator dimension and all orthonormal bases are constructed. -/
theorem saturatedOperatorWernerHolevoBlocks (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    (∀ i, a i=1/Real.sqrt 3) ∧ ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ),
      Fintype.card n=3*k ∧
      (∀ i, (W i)ᴴ*W i=1) ∧
      (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
       Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
      (∀ i, operatorBlock J i i=1-W i*(W i)ᴴ) ∧
      (∀ i j, i≠j → operatorBlock J i j= -(W j*(W i)ᴴ)) := by
  let E := fun i : Fin 3 => 1-operatorBlock J i i
  obtain ⟨hflat1,hflat2,hE,hs,hi,ho,hcom⟩ := saturatedOperatorProjections a b ha hb han hbn J hJ hD he
  have hZ := saturatedOperatorPartialIsometries a b ha hb han hbn J hJ hD he
  have hcoh := saturatedOperatorCoherence a b ha hb han hbn J hJ hD he
  obtain ⟨W,hW1,hW2,hW3⟩ := coherentProjectionBases E (operatorBlock J) hE hi
    (fun i j hij => ⟨(hZ i j hij).1,(hZ i j hij).2.1,(hZ i j hij).2.2.1,(hZ i j hij).2.2.2.1⟩)
    (operatorBlock_adjoint J hJ.isHermitian) hcoh
  have hV := assembleProjectionBases E W hE ho hs hW1 hW2
  have hcard := rectangularUnitaryCard _ hV.1 hV.2
  have hcard' : Fintype.card n=3*(E 0).rank := by simpa only [Fintype.card_prod,Fintype.card_fin] using hcard
  have ha2 : (a 0)^2=1/3 := by rw [← hflat2,← hflat1] at han; nlinarith only [han]
  have hroot : 0<Real.sqrt 3 := by positivity
  have hroot2 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hsquare : (a 0)^2=(1/Real.sqrt 3)^2 := by rw [ha2,div_pow,hroot2]; norm_num
  have ha0 : a 0=1/Real.sqrt 3 :=
    le_antisymm (nonnegLeOfSqLe _ _ (by positivity) hsquare.le)
      (nonnegLeOfSqLe _ _ (ha 0) hsquare.ge)
  refine ⟨?_,(E 0).rank,W,hcard',hW1,hV,?_,hW3⟩
  · intro i
    fin_cases i
    · exact ha0
    · exact hflat1.symm.trans ha0
    · exact hflat2.symm.trans (hflat1.symm.trans ha0)
  · intro i
    rw [hW2]
    simp [E]


end ProjectionAlgebra








section EndToEnd

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A normalized paired quadratic form is the original quadratic form
divided by the two positive overlap bounds. -/
theorem pairedScale (w : m × n → ℝ)
    (J K : Matrix (m × n) (m × n) ℂ) (u v : ℝ) :
    (star (pairedVector w) ⬝ᵥ (Matrix.kronecker (u • J) (v • K) *ᵥ pairedVector w)).re =
      u*v*(star (pairedVector w) ⬝ᵥ (Matrix.kronecker J K *ᵥ pairedVector w)).re := by
  rw [pairedExpectation,pairedExpectation]
  let E := ∑ p : m × n, ∑ q : m × n, (w p:ℂ)*(w q:ℂ)*J p q*K p q
  have he :
      (∑ p : m × n, ∑ q : m × n,
        (w p:ℂ)*(w q:ℂ)*(u • J) p q*(v • K) p q) = ((u*v:ℝ):ℂ)*E := by
    dsimp [E]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hs (r : ℝ) (z : ℂ) : r • z = (r:ℂ)*z :=
      RCLike.real_smul_eq_coe_mul (K := ℂ) r z
    simp only [Matrix.smul_apply,hs,Complex.ofReal_mul]
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- Exact rigidity of the normalized compressed pair. The orthonormal
range bases give a local unitary witness, not just spectral agreement. -/
def rankThreeNormalForm (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) : Prop :=
  ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ),
    Fintype.card n=3*k ∧ (∀ i, (W i)ᴴ*W i=1) ∧
    (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
     Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
    (∀ i, operatorBlock K i i=1-W i*(W i)ᴴ) ∧
    (∀ i j, i≠j → operatorBlock K i j= -(W j*(W i)ᴴ))

set_option maxHeartbeats 4000000 in
theorem pairedRankThreeRigidity (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0<a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (u v : ℝ)
    (hu : 0<u) (hv : 0<v) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v)
    (he : (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J K *ᵥ pairedVector (fun p => a p.1*b p.2))).re=(4/3)*u*v) :
    (∀ i, a i=1/Real.sqrt 3) ∧
      (u⁻¹ • J)ᵀ=(v⁻¹ • K) ∧ rankThreeNormalForm (v⁻¹ • K) := by
  let J' := u⁻¹ • J
  let K' := v⁻¹ • K
  have hJ' : J'.PosSemidef := hJ.smul (α := ℝ) (inv_nonneg.mpr hu.le)
  have hK' : K'.PosSemidef := hK.smul (α := ℝ) (inv_nonneg.mpr hv.le)
  have hJD' : productPositive (1-J') := normalizedOverlap J u hu hJD
  have hKD' : productPositive (1-K') := normalizedOverlap K v hv hKD
  have hEq : (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker J' K' *ᵥ pairedVector (fun p => a p.1*b p.2))).re=4/3 := by
    change (star (pairedVector (fun p => a p.1*b p.2)) ⬝ᵥ
      (Matrix.kronecker (u⁻¹ • J) (v⁻¹ • K) *ᵥ pairedVector (fun p => a p.1*b p.2))).re=4/3
    rw [pairedScale (fun p => a p.1*b p.2) J K u⁻¹ v⁻¹,he]
    field_simp [hu.ne',hv.ne']
  obtain ⟨ht,hs⟩ := pairedRankThreeSaturation a b ha hb han hbn J' K' hJ' hK' hJD' hKD' hEq
  obtain ⟨hf,hw⟩ := saturatedOperatorWernerHolevoBlocks a b (fun i => (ha i).le) hb han hbn K' hK' hKD' hs
  exact ⟨hf,ht,hw⟩

set_option maxHeartbeats 4000000 in
/-- Equality classification for the original arbitrary grouped unit
testers, with actual rank-sized Schmidt decompositions and compressions. -/
theorem groupedRankThreeRigidity (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (u v : ℝ) (hu : 0<u) (hv : 0<v)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hJD : overlapAtMost J u) (hKD : overlapAtMost K v)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re=(4/3)*u*v) :
    ∃ (U : Matrix p (Fin 3) ℂ) (W : Matrix p' (Fin 3) ℂ)
      (V : Matrix q (Fin Y.rank) ℂ) (Z : Matrix q' (Fin Y.rank) ℂ)
      (a : Fin 3 → ℝ) (b : Fin Y.rank → ℝ),
      Uᴴ*U=1 ∧ Wᴴ*W=1 ∧ Vᴴ*V=1 ∧ Zᴴ*Z=1 ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Wᴴ ∧
      Y=V*Matrix.diagonal (fun k => (b k:ℂ))*Zᴴ ∧
      (∀ j, 0<b j) ∧ (∀ i, a i=1/Real.sqrt 3) ∧
      (u⁻¹ • localCompress U V J)ᵀ =
        v⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K ∧
      rankThreeNormalForm (v⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K) := by
  obtain ⟨U,W,a,hU,hW,ha,hXa⟩ := matrixSchmidtExistenceOfRank X 3 hr
  obtain ⟨V,Z,b,hV,hZ,hb,hYb⟩ := matrixSchmidtExistence Y
  have han := (svdTesterNorm X U W a hU hW hXa).symm.trans hX
  have hbn := (svdTesterNorm Y V Z b hV hZ hYb).symm.trans hY
  have han' : a 0^2+a 1^2+a 2^2=1 := by simpa only [Fin.sum_univ_three] using han
  let U' := conjugateEntries W
  let V' := conjugateEntries Z
  have hU' : U'ᴴ*U'=1 := conjugateEntriesIsometry W hW
  have hV' : V'ᴴ*V'=1 := conjugateEntriesIsometry Z hZ
  have hemb := groupedTesterEmbedding X Y U U' V V' a b
    (fun i j => svdEntry X U W a hXa i j) (fun i j => svdEntry Y V Z b hYb i j)
  rw [hemb,tensorCompressionExpectation U V U' V' J K] at he
  obtain ⟨hf,ht,hw⟩ := pairedRankThreeRigidity a b ha hb han' hbn
    (localCompress U V J) (localCompress U' V' K) u v hu hv
    (localCompressPsd U V J hJ) (localCompressPsd U' V' K hK)
    (localCompressOverlap U V J u hU hV hJD) (localCompressOverlap U' V' K v hU' hV' hKD) he
  exact ⟨U,W,V,Z,a,b,hU,hW,hV,hZ,hXa,hYb,hb,hf,ht,hw⟩

end EndToEnd


section MaximumOverlap

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def vectorNormSq (x : m → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

def productExpectation (J : Matrix (m × n) (m × n) ℂ) (x : m → ℂ) (y : n → ℂ) : ℝ :=
  (star (productVector x y) ⬝ᵥ (J *ᵥ productVector x y)).re

def unitProductValues (J : Matrix (m × n) (m × n) ℂ) : Set ℝ :=
  {t | ∃ (x : m → ℂ) (y : n → ℂ), vectorNormSq x=1 ∧ vectorNormSq y=1 ∧
      productExpectation J x y=t}

theorem vectorNormSqNonneg (x : m → ℂ) : 0 ≤ vectorNormSq x :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

theorem vectorNormSqZero (x : m → ℂ) (hx : vectorNormSq x=0) : x=0 := by
  ext i
  have h := Finset.single_le_sum (f := fun j => Complex.normSq (x j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  change Complex.normSq (x i) ≤ vectorNormSq x at h
  rw [hx] at h
  exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))

theorem vectorNormSqScale (t : ℝ) (x : m → ℂ) :
    vectorNormSq (fun i => (t:ℂ)*x i)=t^2*vectorNormSq x := by
  unfold vectorNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem productExpectationScale (J : Matrix (m × n) (m × n) ℂ)
    (x : m → ℂ) (y : n → ℂ) (s t : ℝ) :
    productExpectation J (fun i => (s:ℂ)*x i) (fun j => (t:ℂ)*y j) =
      s^2*t^2*productExpectation J x y := by
  unfold productExpectation
  have he :
      star (productVector (fun i => (s:ℂ)*x i) (fun j => (t:ℂ)*y j)) ⬝ᵥ
        (J *ᵥ productVector (fun i => (s:ℂ)*x i) (fun j => (t:ℂ)*y j)) =
      ((s^2*t^2:ℝ):ℂ)*(star (productVector x y) ⬝ᵥ (J *ᵥ productVector x y)) := by
    simp only [productVector,dotProduct,Matrix.mulVec,Pi.star_apply,star_mul,
      Complex.star_def,Complex.conj_ofReal,Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem productIdentityExpectation (x : m → ℂ) (y : n → ℂ) :
    productExpectation (1 : Matrix (m × n) (m × n) ℂ) x y =
      vectorNormSq x*vectorNormSq y := by
  unfold productExpectation
  rw [Matrix.one_mulVec]
  have he : star (productVector x y) ⬝ᵥ productVector x y =
      ((vectorNormSq x*vectorNormSq y:ℝ):ℂ) := by
    simp only [dotProduct,productVector,Pi.star_apply,star_mul,Fintype.sum_prod_type,
      vectorNormSq,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset m))]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hs (z : ℂ) : star z*z=(Complex.normSq z:ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.star_def] <;> ring
    calc
      _=(star (x i)*x i)*(star (y j)*y j) := by ring
      _=_ := by rw [hs,hs]
  rw [he,Complex.ofReal_re]

theorem overlapDeficitExpectation (J : Matrix (m × n) (m × n) ℂ) (h : ℝ)
    (x : m → ℂ) (y : n → ℂ) :
    productExpectation (h • (1 : Matrix (m × n) (m × n) ℂ)-J) x y =
      h*vectorNormSq x*vectorNormSq y-productExpectation J x y := by
  unfold productExpectation
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul]
  have hs (r : ℝ) (z : ℂ) : r • z = (r:ℂ)*z :=
    RCLike.real_smul_eq_coe_mul (K := ℂ) r z
  rw [Complex.sub_re,hs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change h*productExpectation (1:Matrix (m × n) (m × n) ℂ) x y - _ = _
  rw [productIdentityExpectation]
  ring

/-- For Hermitian operators the homogeneous product-positivity deficit
is precisely the upper-bound property on unit product expectations. -/
theorem overlapAtMostIffUnit (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.IsHermitian) (h : ℝ) :
    overlapAtMost J h ↔ ∀ x y, vectorNormSq x=1 → vectorNormSq y=1 →
      productExpectation J x y ≤ h := by
  constructor
  · intro hd x y hx hy
    have hh := (RCLike.nonneg_iff.mp (hd.2 x y)).1
    change 0 ≤ productExpectation (h • (1:Matrix (m × n) (m × n) ℂ)-J) x y at hh
    rw [overlapDeficitExpectation,hx,hy,mul_one,mul_one] at hh
    linarith
  · intro hd
    have hh : (h • (1:Matrix (m × n) (m × n) ℂ)-J).IsHermitian := by
      have hreal : IsSelfAdjoint (h:ℂ) := by simp [IsSelfAdjoint]
      have hsm : h • (1:Matrix (m × n) (m × n) ℂ)=(h:ℂ) • (1:Matrix (m × n) (m × n) ℂ) := by
        ext i j
        exact RCLike.real_smul_eq_coe_mul (K := ℂ) h _
      rw [hsm]
      exact (Matrix.isHermitian_one.smul hreal).sub hJ
    refine ⟨hh,?_⟩
    intro x y
    have hreal := hh.star_dotProduct_mulVec_comm (productVector x y) (productVector x y)
    apply RCLike.nonneg_iff.mpr
    constructor
    · change 0 ≤ productExpectation (h • (1:Matrix (m × n) (m × n) ℂ)-J) x y
      rw [overlapDeficitExpectation]
      by_cases hx : vectorNormSq x=0
      · rw [vectorNormSqZero x hx]
        have hz : productVector (0 : m → ℂ) y=0 := by ext p; simp [productVector]
        simp [productExpectation,vectorNormSq,hz]
      by_cases hy : vectorNormSq y=0
      · rw [vectorNormSqZero y hy]
        have hz : productVector x (0 : n → ℂ)=0 := by ext p; simp [productVector]
        simp [productExpectation,vectorNormSq,hz]
      have hx' : 0<vectorNormSq x := lt_of_le_of_ne (vectorNormSqNonneg x) (Ne.symm hx)
      have hy' : 0<vectorNormSq y := lt_of_le_of_ne (vectorNormSqNonneg y) (Ne.symm hy)
      let s := (Real.sqrt (vectorNormSq x))⁻¹
      let t := (Real.sqrt (vectorNormSq y))⁻¹
      have hs : s^2*vectorNormSq x=1 := by
        dsimp [s]
        rw [inv_pow,Real.sq_sqrt hx'.le,inv_mul_cancel₀ hx]
      have ht : t^2*vectorNormSq y=1 := by
        dsimp [t]
        rw [inv_pow,Real.sq_sqrt hy'.le,inv_mul_cancel₀ hy]
      have he := hd (fun i => (s:ℂ)*x i) (fun j => (t:ℂ)*y j)
        ((vectorNormSqScale s x).trans hs) ((vectorNormSqScale t y).trans ht)
      rw [productExpectationScale] at he
      have hm := mul_le_mul_of_nonneg_right he (mul_nonneg hx'.le hy'.le)
      have hc : s^2*t^2*(vectorNormSq x*vectorNormSq y)=1 := by
        calc
          _=(s^2*vectorNormSq x)*(t^2*vectorNormSq y) := by ring
          _=1 := by rw [hs,ht,one_mul]
      nlinarith only [hm,hc,show (s^2*t^2*productExpectation J x y)*(vectorNormSq x*vectorNormSq y)=productExpectation J x y by
        calc
          _=(s^2*t^2*(vectorNormSq x*vectorNormSq y))*productExpectation J x y := by ring
          _=_ := by rw [hc,one_mul]]
    · have hh' := congrArg Complex.im hreal
      simp only [Complex.star_def,Complex.conj_im] at hh'
      change (star (productVector x y) ⬝ᵥ ((h • (1:Matrix (m × n) (m × n) ℂ)-J) *ᵥ productVector x y)).im=0
      linarith only [hh']

theorem unitVectorCompact : IsCompact {x : m → ℂ | vectorNormSq x=1} := by
  have hcont : Continuous (vectorNormSq : (m → ℂ) → ℝ) := by
    unfold vectorNormSq
    fun_prop
  apply (isCompact_closedBall (0 : m → ℂ) 1).of_isClosed_subset (isClosed_eq hcont continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have h := Finset.single_le_sum (f := fun j => Complex.normSq (x j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  change Complex.normSq (x i) ≤ vectorNormSq x at h
  change vectorNormSq x=1 at hx
  rw [hx,← Complex.sq_norm] at h
  nlinarith only [h,norm_nonneg (x i)]

theorem productExpectationContinuous (J : Matrix (m × n) (m × n) ℂ) :
    Continuous (fun xy : (m → ℂ) × (n → ℂ) => productExpectation J xy.1 xy.2) := by
  unfold productExpectation productVector
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply]
  fun_prop

theorem unitProductValuesCompact (J : Matrix (m × n) (m × n) ℂ) :
    IsCompact (unitProductValues J) := by
  have h := (unitVectorCompact (m:=m)).prod (unitVectorCompact (m:=n))
  have he : unitProductValues J =
      (fun xy : (m → ℂ) × (n → ℂ) => productExpectation J xy.1 xy.2) ''
        ({x : m → ℂ | vectorNormSq x=1} ×ˢ {y : n → ℂ | vectorNormSq y=1}) := by
    ext t
    constructor
    · rintro ⟨x,y,hx,hy,ht⟩
      exact ⟨(x,y),⟨hx,hy⟩,ht⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,ht⟩
      exact ⟨x,y,hx,hy,ht⟩
  rw [he]
  exact h.image (productExpectationContinuous J)

theorem basisVectorNorm (i : m) : vectorNormSq (fun j => if j=i then (1:ℂ) else 0)=1 := by
  simp [vectorNormSq,apply_ite,Complex.normSq_one,Complex.normSq_zero]

theorem unitProductValuesNonempty [Nonempty m] [Nonempty n] (J : Matrix (m × n) (m × n) ℂ) :
    (unitProductValues J).Nonempty := by
  let i : m := Classical.choice inferInstance
  let j : n := Classical.choice inferInstance
  exact ⟨_,_,_,basisVectorNorm i,basisVectorNorm j,rfl⟩

noncomputable def separableOverlap (J : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sSup (unitProductValues J)

theorem separableOverlapGreatest [Nonempty m] [Nonempty n] (J : Matrix (m × n) (m × n) ℂ) :
    IsGreatest (unitProductValues J) (separableOverlap J) :=
  (unitProductValuesCompact J).isGreatest_sSup (unitProductValuesNonempty J)

theorem separableOverlapNonneg [Nonempty m] [Nonempty n] (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.PosSemidef) : 0 ≤ separableOverlap J := by
  obtain ⟨x,y,hx,hy,he⟩ := (separableOverlapGreatest J).1
  rw [← he]
  exact (RCLike.nonneg_iff.mp (hJ.dotProduct_mulVec_nonneg (productVector x y))).1

theorem separableOverlapBound [Nonempty m] [Nonempty n] (J : Matrix (m × n) (m × n) ℂ)
    (hJ : J.IsHermitian) : overlapAtMost J (separableOverlap J) := by
  apply (overlapAtMostIffUnit J hJ _).mpr
  intro x y hx hy
  exact (separableOverlapGreatest J).2 ⟨x,y,hx,hy,rfl⟩

end MaximumOverlap


section FinalTheorems

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

/-- Main theorem with the attained separable overlap itself, rather than
arbitrary upper bounds on it. -/
theorem sharpLowRankAmplification (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      amplificationConstant (min X.rank Y.rank)*separableOverlap J*separableOverlap K :=
  groupedMinimumRankBound X Y hX hY J K (separableOverlap J) (separableOverlap K)
    (separableOverlapNonneg J hJ) (separableOverlapNonneg K hK) hJ hK
    (separableOverlapBound J hJ.isHermitian) (separableOverlapBound K hK.isHermitian)

/-- The rank-three equality classification using the actual overlap and
the original two tester matrices, in the orientation of the smaller rank. -/
theorem sharpRankThreeRigidity (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    ∃ (U : Matrix p (Fin 3) ℂ) (W : Matrix p' (Fin 3) ℂ)
      (V : Matrix q (Fin Y.rank) ℂ) (Z : Matrix q' (Fin Y.rank) ℂ)
      (a : Fin 3 → ℝ) (b : Fin Y.rank → ℝ),
      Uᴴ*U=1 ∧ Wᴴ*W=1 ∧ Vᴴ*V=1 ∧ Zᴴ*Z=1 ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Wᴴ ∧
      Y=V*Matrix.diagonal (fun k => (b k:ℂ))*Zᴴ ∧
      (∀ j, 0<b j) ∧ (∀ i, a i=1/Real.sqrt 3) ∧
      ((separableOverlap J)⁻¹ • localCompress U V J)ᵀ =
        (separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K ∧
      rankThreeNormalForm ((separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K) :=
  groupedRankThreeRigidity X Y hX hY hr J K (separableOverlap J) (separableOverlap K)
    hu hv hJ hK (separableOverlapBound J hJ.isHermitian) (separableOverlapBound K hK.isHermitian) he

theorem separableOverlapSwap (J : Matrix (p × q) (p × q) ℂ) :
    separableOverlap (swapParties J)=separableOverlap J := by
  unfold separableOverlap
  congr 1
  ext t
  constructor
  · rintro ⟨y,x,hy,hx,h⟩
    refine ⟨x,y,hx,hy,?_⟩
    have he : productVector y x=productVector x y ∘ Equiv.prodComm q p := by
      ext z
      exact mul_comm _ _
    unfold productExpectation at h ⊢
    rw [he,swapParties,quadraticReindex] at h
    exact h
  · rintro ⟨x,y,hx,hy,h⟩
    refine ⟨y,x,hy,hx,?_⟩
    have he : productVector y x=productVector x y ∘ Equiv.prodComm q p := by
      ext z
      exact mul_comm _ _
    unfold productExpectation at h ⊢
    rw [he,swapParties,quadraticReindex]
    exact h

/-- Divisibility is invariant under the party interchange; this explicitly
covers the case where the second tester has the smaller rank. -/
theorem sharpMinimumRankThreeDivisibility (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : min X.rank Y.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    3 ∣ X.rank ∧ 3 ∣ Y.rank := by
  by_cases h : X.rank ≤ Y.rank
  · rw [min_eq_left h] at hr
    obtain ⟨U,W,V,Z,a,b,hU,hW,hV,hZ,hXa,hYb,hb,hflat,ht,k,W',hcard,_⟩ :=
      sharpRankThreeRigidity X Y hX hY hr J K hJ hK hu hv he
    exact ⟨by rw [hr],⟨k,by simpa only [Fintype.card_fin] using hcard⟩⟩
  · rw [min_eq_right (le_of_not_ge h)] at hr
    have he' : (star (groupedTester Y X) ⬝ᵥ
      (Matrix.kronecker (swapParties J) (swapParties K) *ᵥ groupedTester Y X)).re =
      (4/3)*separableOverlap (swapParties J)*separableOverlap (swapParties K) := by
      rw [groupedSwapExpectation,separableOverlapSwap,separableOverlapSwap]
      exact he
    obtain ⟨U,W,V,Z,a,b,hU,hW,hV,hZ,hYa,hXb,hb,hflat,ht,k,W',hcard,_⟩ :=
      sharpRankThreeRigidity Y X hY hX hr (swapParties J) (swapParties K)
        (swapPartiesPsd J hJ) (swapPartiesPsd K hK)
        (by simpa only [separableOverlapSwap] using hu)
        (by simpa only [separableOverlapSwap] using hv) he'
    exact ⟨⟨k,by simpa only [Fintype.card_fin] using hcard⟩,by rw [hr]⟩

end FinalTheorems


section Sharpness

noncomputable def flatTester (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun _ => ((1/Real.sqrt (r:ℝ):ℝ):ℂ))

theorem flatTesterRank (r : ℕ) (hr : 0<r) : (flatTester r).rank=r := by
  classical
  unfold flatTester
  rw [Matrix.rank_diagonal]
  have hn : ((1/Real.sqrt (r:ℝ):ℝ):ℂ)≠0 := by
    exact_mod_cast (one_div_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hr))).ne'
  let e : {i : Fin r // ((1/Real.sqrt (r:ℝ):ℝ):ℂ)≠0} ≃ Fin r :=
    { toFun := Subtype.val, invFun := fun i => ⟨i,hn⟩,
      left_inv := fun i => Subtype.ext rfl, right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin r)

theorem flatTesterNorm (r : ℕ) (hr : 0<r) : testerNormSq (flatTester r)=1 := by
  let a : Fin r → ℝ := fun _ => 1/Real.sqrt (r:ℝ)
  have he : flatTester r=(1:Matrix (Fin r) (Fin r) ℂ)*Matrix.diagonal (fun k => (a k:ℂ))*
    (1:Matrix (Fin r) (Fin r) ℂ)ᴴ := by simp [flatTester,a]
  rw [svdTesterNorm (flatTester r) 1 1 a (by simp) (by simp) he]
  have hpos : 0<(r:ℝ) := by exact_mod_cast hr
  simp only [a,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_pow,Real.sq_sqrt hpos.le,one_pow]
  field_simp [hpos.ne']

theorem flatTesterPaired (r : ℕ) (hr : 0<r) :
    groupedTester (flatTester r) (flatTester r)=
      pairedVector (fun _ : Fin r × Fin r => 1/(r:ℝ)) := by
  have hp : 0<(r:ℝ) := by exact_mod_cast hr
  ext ⟨⟨i,j⟩,⟨k,l⟩⟩
  by_cases hik : i=k <;> by_cases hjl : j=l
  all_goals simp [groupedTester,flatTester,Matrix.diagonal_apply,pairedVector,hik,hjl,Prod.mk.injEq]
  have hs : (Real.sqrt (r:ℝ):ℂ)^2=(r:ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  rw [← pow_two,inv_pow,hs]

theorem identitySeparableOverlap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty m] [Nonempty n] :
    separableOverlap (1:Matrix (m × n) (m × n) ℂ)=1 := by
  obtain ⟨x,y,hx,hy,he⟩ := (separableOverlapGreatest (1:Matrix (m × n) (m × n) ℂ)).1
  rw [productIdentityExpectation,hx,hy,mul_one] at he
  exact he.symm

theorem flatIdentityAttains (r : ℕ) (hr : 0<r) :
    (star (groupedTester (flatTester r) (flatTester r)) ⬝ᵥ
      (Matrix.kronecker (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) 1 *ᵥ
        groupedTester (flatTester r) (flatTester r))).re=1 := by
  rw [flatTesterPaired r hr,pairedExpectation]
  have hpos : 0<(r:ℝ) := by exact_mod_cast hr
  have hh : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
    ((1/(r:ℝ):ℝ):ℂ)*((1/(r:ℝ):ℝ):ℂ)*
      (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) p q*
      (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) p q) =
      ((r:ℂ)*(r:ℂ))*(((1/(r:ℝ):ℝ):ℂ)*((1/(r:ℝ):ℝ):ℂ)) := by
    simp [Matrix.one_apply,Fintype.card_prod] <;> ring
  rw [hh]
  have hn : (r:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have he : ((r:ℂ)*(r:ℂ))*(((1/(r:ℝ):ℝ):ℂ)*((1/(r:ℝ):ℝ):ℂ))=1 := by
    push_cast
    field_simp [hn]
  rw [he]
  norm_num

theorem qutritWernerHolevoOverlap :
    separableOverlap (wernerHolevo (n:=Fin 3))=1 := by
  have hu := (overlapAtMostIffUnit (wernerHolevo (n:=Fin 3)) wernerHolevoHermitian 1).mp
    (by simpa [overlapAtMost] using (wernerHolevoDeficit (n:=Fin 3)))
  obtain ⟨x,y,hx,hy,he⟩ := (separableOverlapGreatest (wernerHolevo (n:=Fin 3))).1
  have hle := hu x y hx hy
  rw [he] at hle
  apply le_antisymm hle
  let x0 : Fin 3 → ℂ := fun i => if i=0 then 1 else 0
  let y1 : Fin 3 → ℂ := fun j => if j=1 then 1 else 0
  have hxy : productVector x0 y1 = fun p : Fin 3 × Fin 3 => if p=(0,1) then 1 else 0 := by
    ext ⟨i,j⟩
    by_cases hi : i=0 <;> by_cases hj : j=1 <;>
      simp [productVector,x0,y1,hi,hj,Prod.mk.injEq]
  have he' : productExpectation (wernerHolevo (n:=Fin 3)) x0 y1=1 := by
    unfold productExpectation
    rw [hxy]
    simp [dotProduct,Matrix.mulVec,wernerHolevo,exchange,Matrix.one_apply]
  exact (separableOverlapGreatest (wernerHolevo (n:=Fin 3))).2
    ⟨x0,y1,basisVectorNorm 0,basisVectorNorm 1,he'⟩

theorem wernerHolevoTranspose {n : Type*} [Fintype n] [DecidableEq n] :
    (wernerHolevo (n:=n))ᵀ=wernerHolevo := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.transpose_apply,wernerHolevo,Matrix.sub_apply,exchange,Matrix.one_apply,Prod.mk.injEq]
  congr 1 <;> congr 1 <;> exact propext (by aesop)

theorem qutritGroupedAttains :
    (star (groupedTester (flatTester 3) (flatTester 3)) ⬝ᵥ
      (Matrix.kronecker (wernerHolevo (n:=Fin 3)) wernerHolevo *ᵥ
        groupedTester (flatTester 3) (flatTester 3))).re=4/3 := by
  rw [flatTesterPaired 3 (by decide),pairedExpectation]
  let J := wernerHolevo (n:=Fin 3)
  have hsym (p q : Fin 3 × Fin 3) : J p q=J q p := by
    exact (congrArg (fun M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ => M q p)
      (wernerHolevoTranspose (n:=Fin 3)))
  have he : (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
    ((1/(3:ℝ):ℝ):ℂ)*((1/(3:ℝ):ℝ):ℂ)*J p q*J p q)=Matrix.trace (J*J)/9 := by
    calc
      _=∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, (J p q*J q p)/9 := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        rw [hsym q p]
        norm_num <;> ring
      _=_ := by
        change (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, (J p q*J q p)/9) =
          (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3, J p q*J q p)/9
        simp only [Finset.sum_div]
  change (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
    ((1/(3:ℝ):ℝ):ℂ)*((1/(3:ℝ):ℝ):ℂ)*J p q*J p q).re=_
  rw [he]
  exact qutritWernerHolevoAttains

/-- Sharpness at rank three for the identical positive pair and actual
normalized unit testers and actual maximum separable overlap. -/
theorem qutritSharpness :
    (flatTester 3).rank=3 ∧ testerNormSq (flatTester 3)=1 ∧
      (wernerHolevo (n:=Fin 3)).PosSemidef ∧
      separableOverlap (wernerHolevo (n:=Fin 3))=1 ∧
      (star (groupedTester (flatTester 3) (flatTester 3)) ⬝ᵥ
        (Matrix.kronecker (wernerHolevo (n:=Fin 3)) wernerHolevo *ᵥ
          groupedTester (flatTester 3) (flatTester 3))).re =
          (4/3)*separableOverlap (wernerHolevo (n:=Fin 3))*separableOverlap (wernerHolevo (n:=Fin 3)) := by
  refine ⟨flatTesterRank 3 (by decide),flatTesterNorm 3 (by decide),wernerHolevoPsd,qutritWernerHolevoOverlap,?_⟩
  rw [qutritWernerHolevoOverlap,mul_one,mul_one]
  exact qutritGroupedAttains

end Sharpness


section UnitaryNormalForm

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem conjugateEntriesCoisometry {r : Type*} [Fintype r] [DecidableEq r]
    (W : Matrix n r ℂ) (hW : W*Wᴴ=1) :
    conjugateEntries W*(conjugateEntries W)ᴴ=1 := by
  ext i j
  have h := congrArg (fun M : Matrix n n ℂ => M j i) hW
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,conjugateEntries,star_star]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,eq_comm,mul_comm] using h

theorem transposeRangeProduct {r : Type*} [Fintype r]
    (A B : Matrix n r ℂ) :
    (A*Bᴴ)ᵀ=conjugateEntries B*(conjugateEntries A)ᴴ := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    conjugateEntries,star_star]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Both normalized compressed operators have the same normal form,
because the explicitly constructed normal form is stable under transpose. -/
theorem rankThreeNormalFormTranspose (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (h : rankThreeNormalForm J) : rankThreeNormalForm Jᵀ := by
  obtain ⟨k,W,hcard,hW1,hV,hdiag,hoff⟩ := h
  let W' := fun i => conjugateEntries (W i)
  refine ⟨k,W',hcard,fun i => conjugateEntriesIsometry _ (hW1 i),?_,?_,?_⟩
  · exact ⟨conjugateEntriesIsometry _ hV.1,conjugateEntriesCoisometry _ hV.2⟩
  · intro i
    have he : operatorBlock Jᵀ i i=(operatorBlock J i i)ᵀ := rfl
    rw [he,hdiag,Matrix.transpose_sub,Matrix.transpose_one,transposeRangeProduct]
  · intro i j hij
    have he : operatorBlock Jᵀ i j=(operatorBlock J j i)ᵀ := rfl
    rw [he,hoff j i (Ne.symm hij),Matrix.transpose_neg,transposeRangeProduct]

/-- All three spectator restrictions are identified by the very same
partial-isometry bases appearing in the normal form. -/
theorem spectatorFilterIntertwines {r : Type*} [Fintype r] [DecidableEq r]
    (C : Matrix n n ℂ) (W : Fin 3 → Matrix n r ℂ)
    (hW : ∀ i, (W i)ᴴ*W i=1)
    (hcomm : ∀ i j, C*(W i*(W j)ᴴ)=(W i*(W j)ᴴ)*C) :
    ∃ T : Matrix r r ℂ, ∀ i, C*W i=W i*T := by
  let T := (W 0)ᴴ*C*W 0
  refine ⟨T,?_⟩
  intro i
  have h := congrArg (fun M : Matrix n n ℂ => M*W 0) (hcomm i 0)
  have h1 : (C*(W i*(W 0)ᴴ))*W 0=C*W i := by
    simp only [Matrix.mul_assoc]
    rw [hW 0,Matrix.mul_one]
  have h2 : ((W i*(W 0)ᴴ)*C)*W 0=W i*T := by
    dsimp [T]
    simp only [Matrix.mul_assoc]
  exact h1.symm.trans (h.trans h2)

set_option maxHeartbeats 4000000 in
/-- The saturating filter has the same spectator restriction on each
of the three orthogonal summands. -/
theorem saturatedSpectatorFilter (a : Fin 3 → ℝ) (b : n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0<b j)
    (han : a 0^2+a 1^2+a 2^2=1) (hbn : ∑ j, b j^2=1)
    (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hJ : J.PosSemidef) (hD : productPositive (1-J))
    (he : tracePair (firstFiltered a (secondFiltered (secondDiagonal b) J))
      (firstFiltered a (secondFiltered (secondDiagonal b) J))=4/3) :
    ∃ (k : ℕ) (W : Fin 3 → Matrix n (Fin k) ℂ) (T : Matrix (Fin k) (Fin k) ℂ),
      Fintype.card n=3*k ∧ (∀ i, (W i)ᴴ*W i=1) ∧
      (let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
       Vᴴ*V=1 ∧ V*Vᴴ=1) ∧
      (∀ i, operatorBlock J i i=1-W i*(W i)ᴴ) ∧
      (∀ i j, i≠j → operatorBlock J i j= -(W j*(W i)ᴴ)) ∧
      (∀ i, secondDiagonal b*W i=W i*T) := by
  obtain ⟨_,k,W,hcard,hW,hV,hdiag,hoff⟩ :=
    saturatedOperatorWernerHolevoBlocks a b ha hb han hbn J hJ hD he
  obtain ⟨_,_,hE,hs,hi,ho,hcom⟩ := saturatedOperatorProjections a b ha hb han hbn J hJ hD he
  have hZ := saturatedOperatorPartialIsometries a b ha hb han hbn J hJ hD he
  have hc (i j : Fin 3) :
      secondDiagonal b*(W i*(W j)ᴴ)=(W i*(W j)ᴴ)*secondDiagonal b := by
    by_cases hij : i=j
    · subst j
      have h := hcom i
      change (1-operatorBlock J i i)*secondDiagonal b=secondDiagonal b*(1-operatorBlock J i i) at h
      rw [hdiag,sub_sub_cancel] at h
      exact h.symm
    · have h := (hZ j i (Ne.symm hij)).2.2.2.2
      rw [hoff j i (Ne.symm hij),Matrix.neg_mul,Matrix.mul_neg] at h
      exact (neg_injective h).symm
  obtain ⟨T,hT⟩ := spectatorFilterIntertwines (secondDiagonal b) W hW hc
  exact ⟨k,W,T,hcard,hW,hV,hdiag,hoff,hT⟩

end UnitaryNormalForm


section CompleteStatement

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

/-- Equality witness with both original compressions explicitly in
Werner–Holevo form and with positive Schmidt coefficients. -/
def rankThreeEqualityWitness (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ) : Prop :=
  ∃ (U : Matrix p (Fin 3) ℂ) (W : Matrix p' (Fin 3) ℂ)
      (V : Matrix q (Fin Y.rank) ℂ) (Z : Matrix q' (Fin Y.rank) ℂ)
      (a : Fin 3 → ℝ) (b : Fin Y.rank → ℝ),
      Uᴴ*U=1 ∧ Wᴴ*W=1 ∧ Vᴴ*V=1 ∧ Zᴴ*Z=1 ∧
      X=U*Matrix.diagonal (fun k => (a k:ℂ))*Wᴴ ∧
      Y=V*Matrix.diagonal (fun k => (b k:ℂ))*Zᴴ ∧
      (∀ j, 0<b j) ∧ (∀ i, a i=1/Real.sqrt 3) ∧
      ((separableOverlap J)⁻¹ • localCompress U V J)ᵀ =
        (separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K ∧
      rankThreeNormalForm ((separableOverlap J)⁻¹ • localCompress U V J) ∧
      rankThreeNormalForm ((separableOverlap K)⁻¹ • localCompress (conjugateEntries W) (conjugateEntries Z) K)

theorem rankThreeEqualityWitnessOfSaturation (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : X.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    rankThreeEqualityWitness X Y J K := by
  obtain ⟨U,W,V,Z,a,b,hU,hW,hV,hZ,hXa,hYb,hb,hf,ht,hw⟩ :=
    sharpRankThreeRigidity X Y hX hY hr J K hJ hK hu hv he
  have hj := rankThreeNormalFormTranspose _ hw
  rw [← ht,Matrix.transpose_transpose] at hj
  exact ⟨U,W,V,Z,a,b,hU,hW,hV,hZ,hXa,hYb,hb,hf,ht,hj,hw⟩

/-- The original rank-three equality theorem without any assumption about
which of the two grouped testers has smaller Schmidt rank. -/
theorem sharpMinimumRankThreeRigidity (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : min X.rank Y.rank=3)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hu : 0 < separableOverlap J) (hv : 0 < separableOverlap K)
    (he : (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re =
      (4/3)*separableOverlap J*separableOverlap K) :
    (X.rank=3 ∧ rankThreeEqualityWitness X Y J K) ∨
    (Y.rank=3 ∧ rankThreeEqualityWitness Y X (swapParties J) (swapParties K)) := by
  by_cases h : X.rank ≤ Y.rank
  · rw [min_eq_left h] at hr
    exact Or.inl ⟨hr,rankThreeEqualityWitnessOfSaturation X Y hX hY hr J K hJ hK hu hv he⟩
  · rw [min_eq_right (le_of_not_ge h)] at hr
    refine Or.inr ⟨hr,rankThreeEqualityWitnessOfSaturation Y X hY hX hr
      (swapParties J) (swapParties K) (swapPartiesPsd J hJ) (swapPartiesPsd K hK) ?_ ?_ ?_⟩
    · simpa only [separableOverlapSwap] using hu
    · simpa only [separableOverlapSwap] using hv
    · rw [groupedSwapExpectation,separableOverlapSwap,separableOverlapSwap]
      exact he

theorem generalMinimumRankAmplification (X : Matrix p p' ℂ) (Y : Matrix q q' ℂ)
    (hX : testerNormSq X=1) (hY : testerNormSq Y=1) (hr : 2 ≤ min X.rank Y.rank)
    (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    (star (groupedTester X Y) ⬝ᵥ (Matrix.kronecker J K *ᵥ groupedTester X Y)).re ≤
      ((min X.rank Y.rank:ℕ):ℝ)/2*separableOverlap J*separableOverlap K := by
  have hu := separableOverlapNonneg J hJ
  have hv := separableOverlapNonneg K hK
  by_cases h : X.rank ≤ Y.rank
  · rw [min_eq_left h] at hr ⊢
    exact groupedGeneralRankBound X Y hX hY hr J K _ _ hu hv hJ hK
      (separableOverlapBound J hJ.isHermitian) (separableOverlapBound K hK.isHermitian)
  · rw [min_eq_right (le_of_not_ge h)] at hr ⊢
    rw [← groupedSwapExpectation X Y J K]
    exact groupedGeneralRankBound Y X hY hX hr (swapParties J) (swapParties K) _ _ hu hv
      (swapPartiesPsd J hJ) (swapPartiesPsd K hK)
      (swapPartiesOverlap J _ (separableOverlapBound J hJ.isHermitian))
      (swapPartiesOverlap K _ (separableOverlapBound K hK.isHermitian))

end CompleteStatement

theorem lowRankIdentitySharpness (r : ℕ) (hr : 0<r) (hr2 : r ≤ 2) :
    (flatTester r).rank=r ∧ testerNormSq (flatTester r)=1 ∧
    (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ).PosSemidef ∧
    (star (groupedTester (flatTester r) (flatTester r)) ⬝ᵥ
      (Matrix.kronecker (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) 1 *ᵥ
        groupedTester (flatTester r) (flatTester r))).re =
      amplificationConstant r*separableOverlap (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ)*
        separableOverlap (1:Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ) := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine ⟨flatTesterRank r hr,flatTesterNorm r hr,Matrix.PosSemidef.one,?_⟩
  rw [identitySeparableOverlap,amplificationConstant,if_pos hr2,mul_one,mul_one]
  exact flatIdentityAttains r hr


section GroupedOverlapCorollary

variable {p p' q q' : Type*} [Fintype p] [DecidableEq p] [Fintype p'] [DecidableEq p']
  [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
variable [Nonempty p] [Nonempty p'] [Nonempty q] [Nonempty q']

def groupedIndex : ((p × p') × (q × q')) ≃ ((p × q) × (p' × q')) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def groupedOperator (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ) :
    Matrix ((p × p') × (q × q')) ((p × p') × (q × q')) ℂ :=
  (Matrix.kronecker J K).submatrix groupedIndex groupedIndex

theorem groupedOperatorPsd (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) : (groupedOperator J K).PosSemidef :=
  (hJ.kronecker hK).submatrix _

theorem vectorMatrixNorm (x : p × p' → ℂ) :
    testerNormSq (fun i j => x (i,j) : Matrix p p' ℂ)=vectorNormSq x := by
  unfold testerNormSq vectorNormSq
  change Complex.reLm (∑ j : p', ∑ i : p, star (x (i,j))*x (i,j)) = _
  simp only [map_sum,Complex.reLm_coe]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp [Complex.mul_re,Complex.star_def,Complex.normSq_apply]

theorem groupedProductExpectation (J : Matrix (p × q) (p × q) ℂ)
    (K : Matrix (p' × q') (p' × q') ℂ) (x : p × p' → ℂ) (y : q × q' → ℂ) :
    productExpectation (groupedOperator J K) x y =
      (star (groupedTester (fun i j => x (i,j)) (fun i j => y (i,j))) ⬝ᵥ
        (Matrix.kronecker J K *ᵥ groupedTester (fun i j => x (i,j)) (fun i j => y (i,j)))).re := by
  unfold productExpectation groupedOperator
  have he : productVector x y =
      groupedTester (fun i j => x (i,j)) (fun i j => y (i,j)) ∘ groupedIndex := rfl
  rw [he,quadraticReindex]

theorem vectorNormSqProduct (x : p → ℂ) (y : p' → ℂ) :
    vectorNormSq (productVector x y)=vectorNormSq x*vectorNormSq y := by
  unfold vectorNormSq
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact Complex.normSq_mul _ _

theorem productVectorDot (x a : p → ℂ) (y b : p' → ℂ) :
    star (productVector x y) ⬝ᵥ productVector a b =
      (star x ⬝ᵥ a)*(star y ⬝ᵥ b) := by
  simp only [dotProduct,productVector,Pi.star_apply,star_mul,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem groupedProductOfProducts (J : Matrix (p × q) (p × q) ℂ)
    (K : Matrix (p' × q') (p' × q') ℂ) (hJ : J.IsHermitian) (hK : K.IsHermitian)
    (x : p → ℂ) (x' : p' → ℂ) (y : q → ℂ) (y' : q' → ℂ) :
    productExpectation (groupedOperator J K) (productVector x x') (productVector y y') =
      productExpectation J x y*productExpectation K x' y' := by
  rw [groupedProductExpectation]
  have he : groupedTester (fun i j => productVector x x' (i,j))
      (fun i j => productVector y y' (i,j)) =
      productVector (productVector x y) (productVector x' y') := by
    ext z
    simp only [groupedTester,productVector]
    ring
  rw [he]
  change (star (productVector (productVector x y) (productVector x' y')) ⬝ᵥ
      (localEmbedding J K *ᵥ productVector (productVector x y) (productVector x' y'))).re=_
  rw [localEmbedding_mulVec,productVectorDot]
  unfold productExpectation
  rw [Complex.mul_re]
  have hz := congrArg Complex.im (hJ.star_dotProduct_mulVec_comm (productVector x y) (productVector x y))
  simp only [Complex.star_def,Complex.conj_im] at hz
  have hz0 : (star (productVector x y) ⬝ᵥ J *ᵥ productVector x y).im=0 := by linarith only [hz]
  rw [hz0,zero_mul,sub_zero]

theorem groupedOverlapLower (J : Matrix (p × q) (p × q) ℂ) (K : Matrix (p' × q') (p' × q') ℂ)
    (hJ : J.PosSemidef) (hK : K.PosSemidef) :
    separableOverlap J*separableOverlap K ≤ separableOverlap (groupedOperator J K) := by
  obtain ⟨x,y,hx,hy,he⟩ := (separableOverlapGreatest J).1
  obtain ⟨x',y',hx',hy',he'⟩ := (separableOverlapGreatest K).1
  apply (separableOverlapGreatest (groupedOperator J K)).2
  refine ⟨productVector x x',productVector y y',?_,?_,?_⟩
  · rw [vectorNormSqProduct,hx,hx',one_mul]
  · rw [vectorNormSqProduct,hy,hy',one_mul]
  · rw [groupedProductOfProducts J K hJ.isHermitian hK.isHermitian,he,he']

/-- Upper bound when one local dimension of either positive operator is
at most three. Rank one and two give exact strong multiplicativity. -/
theorem groupedOverlapDimensionBound (J : Matrix (p × q) (p × q) ℂ)
    (K : Matrix (p' × q') (p' × q') ℂ) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (d : ℕ) (hd : d ≤ 3)
    (hcard : min (min (Fintype.card p) (Fintype.card p'))
      (min (Fintype.card q) (Fintype.card q')) ≤ d) :
    separableOverlap (groupedOperator J K) ≤ amplificationConstant d*separableOverlap J*separableOverlap K := by
  obtain ⟨x,y,hx,hy,he⟩ := (separableOverlapGreatest (groupedOperator J K)).1
  let X : Matrix p p' ℂ := fun i j => x (i,j)
  let Y : Matrix q q' ℂ := fun i j => y (i,j)
  have hX : testerNormSq X=1 := (vectorMatrixNorm x).trans hx
  have hY : testerNormSq Y=1 := (vectorMatrixNorm y).trans hy
  have hXc : X.rank ≤ min (Fintype.card p) (Fintype.card p') :=
    le_min (Matrix.rank_le_card_height X) (Matrix.rank_le_card_width X)
  have hYc : Y.rank ≤ min (Fintype.card q) (Fintype.card q') :=
    le_min (Matrix.rank_le_card_height Y) (Matrix.rank_le_card_width Y)
  have hr := (min_le_min hXc hYc).trans hcard
  have h := sharpLowRankAmplification X Y hX hY J K hJ hK
  rw [← groupedProductExpectation J K x y] at h
  rw [he] at h
  have hc : amplificationConstant (min X.rank Y.rank) ≤ amplificationConstant d := by
    have hrd : min X.rank Y.rank ≤ 3 := hr.trans hd
    interval_cases d <;> interval_cases (min X.rank Y.rank) <;>
      norm_num [amplificationConstant] at *
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (separableOverlapNonneg J hJ)) (separableOverlapNonneg K hK))

theorem qubitStrongMultiplicativity (J : Matrix (p × q) (p × q) ℂ)
    (K : Matrix (p' × q') (p' × q') ℂ) (hJ : J.PosSemidef) (hK : K.PosSemidef)
    (hcard : min (min (Fintype.card p) (Fintype.card p'))
      (min (Fintype.card q) (Fintype.card q')) ≤ 2) :
    separableOverlap (groupedOperator J K)=separableOverlap J*separableOverlap K := by
  refine le_antisymm ?_ (groupedOverlapLower J K hJ hK)
  simpa [amplificationConstant] using groupedOverlapDimensionBound J K hJ hK 2 (by decide) hcard

end GroupedOverlapCorollary


section ExplicitLocalUnitary

variable {n t : Type*} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]

theorem secondLocalCompressBlock (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (V : Matrix n t ℂ)
    (i j : Fin 3) :
    operatorBlock (localCompress (1:Matrix (Fin 3) (Fin 3) ℂ) V J) i j =
      Vᴴ*operatorBlock J i j*V := by
  unfold localCompress
  rw [localEmbeddingAdjoint,Matrix.conjTranspose_one]
  ext k l
  simp only [operatorBlock,localEmbedding,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,one_mul,zero_mul]
  simp [Finset.sum_ite_eq',Finset.sum_ite_eq]

def spectatorIndex (k : ℕ) : Fin 3 × (Fin 3 × Fin k) ≃ (Fin 3 × Fin 3) × Fin k where
  toFun p := ((p.1,p.2.1),p.2.2)
  invFun p := (p.1.1,(p.1.2,p.2))
  left_inv _ := rfl
  right_inv _ := rfl

def spectatorWernerHolevo (k : ℕ) :
    Matrix (Fin 3 × (Fin 3 × Fin k)) (Fin 3 × (Fin 3 × Fin k)) ℂ :=
  (Matrix.kronecker (wernerHolevo (n:=Fin 3)) (1:Matrix (Fin k) (Fin k) ℂ)).submatrix
    (spectatorIndex k) (spectatorIndex k)

set_option maxHeartbeats 4000000 in
/-- Exact local-unitary equivalence to the tensor of the qutrit
Werner–Holevo operator with the spectator identity, in explicit indices. -/
theorem rankThreeNormalFormUnitary (J : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (h : rankThreeNormalForm J) :
    ∃ (k : ℕ) (V : Matrix n (Fin 3 × Fin k) ℂ),
      Fintype.card n=3*k ∧ Vᴴ*V=1 ∧ V*Vᴴ=1 ∧
      localCompress (1:Matrix (Fin 3) (Fin 3) ℂ) V J=spectatorWernerHolevo k := by
  obtain ⟨k,W,hcard,hW,hV,hdiag,hoff⟩ := h
  let V : Matrix n (Fin 3 × Fin k) ℂ := fun x p => W p.1 x p.2
  have hV1 : Vᴴ*V=1 := hV.1
  have hV2 : V*Vᴴ=1 := hV.2
  have horth (i j : Fin 3) (a b : Fin k) :
      ((W i)ᴴ*W j) a b=(1:Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) (i,a) (j,b) :=
    congrArg (fun M : Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ => M (i,a) (j,b)) hV1
  have hprod (i j : Fin 3) (p q : Fin 3 × Fin k) :
      (Vᴴ*(W i*(W j)ᴴ)*V) p q=
      if p.1=i ∧ q.1=j ∧ p.2=q.2 then 1 else 0 := by
    have hA (x : Fin 3 × Fin k) (y : Fin k) :
        (Vᴴ*W i) x y=(1:Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) x (i,y) :=
      horth x.1 i x.2 y
    have hB (x : Fin k) (y : Fin 3 × Fin k) :
        ((W j)ᴴ*V) x y=(1:Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ) (j,x) y :=
      horth j y.1 x y.2
    have he : Vᴴ*(W i*(W j)ᴴ)*V=(Vᴴ*W i)*((W j)ᴴ*V) := by simp only [Matrix.mul_assoc]
    rw [he,Matrix.mul_apply]
    simp_rw [hA,hB,Matrix.one_apply]
    rcases p with ⟨p,a⟩
    rcases q with ⟨q,b⟩
    by_cases hp : p=i <;> by_cases hq : q=j <;> by_cases hab : a=b
    all_goals try (have hpn : i ≠ p := Ne.symm hp)
    all_goals try (have hqn : j ≠ q := Ne.symm hq)
    all_goals simp_all [Prod.mk.injEq,ite_mul,mul_ite,eq_comm]
  refine ⟨k,V,hcard,hV1,hV2,?_⟩
  ext ⟨i,p⟩ ⟨j,q⟩
  change operatorBlock (localCompress (1:Matrix (Fin 3) (Fin 3) ℂ) V J) i j p q =
    spectatorWernerHolevo k (i,p) (j,q)
  rw [secondLocalCompressBlock]
  by_cases hij : i=j
  · subst j
    rw [hdiag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hV1,Matrix.sub_apply,hprod]
    rcases p with ⟨p,a⟩
    rcases q with ⟨q,b⟩
    by_cases hpq : p=q <;> by_cases hp : p=i <;> by_cases hq : q=i <;> by_cases hab : a=b
    all_goals simp_all [spectatorWernerHolevo,spectatorIndex,Matrix.kronecker,Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply,wernerHolevo,exchange,Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq] <;> aesop
  · rw [hoff i j hij,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply,hprod]
    rcases p with ⟨p,a⟩
    rcases q with ⟨q,b⟩
    by_cases hp : p=j <;> by_cases hq : q=i <;> by_cases hab : a=b
    all_goals simp_all [spectatorWernerHolevo,spectatorIndex,Matrix.kronecker,Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply,wernerHolevo,exchange,Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq] <;> aesop

end ExplicitLocalUnitary


section SpectatorDiagonalForm

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- The same orthonormal ranges which identify the extremal operator
also conjugate its Schmidt filter into three identical blocks. -/
theorem spectatorFilterMatrixForm (C : Matrix n n ℂ)
    (W : Fin 3 → Matrix n r ℂ) (T : Matrix r r ℂ)
    (hV : ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)ᴴ*
      ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)=1)
    (hT : ∀ i, C*W i=W i*T) :
    let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
    Vᴴ*C*V=referenceOperator (m:=Fin 3) T := by
  let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
  have h : C*V=V*referenceOperator (m:=Fin 3) T := by
    ext x ⟨i,j⟩
    change (C*W i) x j=_
    rw [hT i]
    change (∑ a, W i x a * T a j) = ∑ p : Fin 3 × r, V x p * referenceOperator T p (i,j)
    simp only [referenceOperator,Fintype.sum_prod_type,V,mul_ite,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      simp [hbi]
    · simp
  change Vᴴ*C*V=_
  rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,hV,Matrix.one_mul]

theorem spectatorFilterSquareForm (C : Matrix n n ℂ) (W : Fin 3 → Matrix n r ℂ)
    (T : Matrix r r ℂ)
    (hV1 : ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)ᴴ*
      ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)=1)
    (hV2 : ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)*
      ((fun x (p : Fin 3 × r) => W p.1 x p.2) : Matrix n (Fin 3 × r) ℂ)ᴴ=1)
    (hT : ∀ i, C*W i=W i*T) :
    let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
    Vᴴ*(C*C)*V=referenceOperator (m:=Fin 3) (T*T) := by
  let V : Matrix n (Fin 3 × r) ℂ := fun x p => W p.1 x p.2
  have h := spectatorFilterMatrixForm C W T hV1 hT
  change Vᴴ*C*V=referenceOperator (m:=Fin 3) T at h
  change V*Vᴴ=1 at hV2
  change Vᴴ*(C*C)*V=_
  calc
    _=Vᴴ*C*(V*Vᴴ)*C*V := by rw [hV2,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _=(Vᴴ*C*V)*(Vᴴ*C*V) := by simp only [Matrix.mul_assoc]
    _=_ := by rw [h,referenceMul]

end SpectatorDiagonalForm

end SharpSeparable
