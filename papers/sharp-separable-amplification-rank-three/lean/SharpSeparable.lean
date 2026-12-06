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


open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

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
    linear_combination h / 2
  · apply sub_eq_zero.mp
    ext i j
    have h := congrArg (fun M : Matrix n n ℂ => M i j) hd
    simp only [Matrix.add_apply, Matrix.zero_apply] at h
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

end ComplexMatrices

end SharpSeparable
