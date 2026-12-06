import Mathlib

/-!
Continuous model and first algebraic / integral reductions.
The final conjecture is a proposition, not an asserted theorem.
-/
namespace HowardContinuum

open Set MeasureTheory

noncomputable section

structure Profile where
  D : ℝ
  U : ℝ → ℝ
  rho : ℝ → ℝ
  N2 : ℝ → ℝ
  D_pos : 0 < D
  U_smooth : ContDiffOn ℝ 2 U (Icc 0 D)
  rho_smooth : ContDiffOn ℝ 2 rho (Icc 0 D)
  N2_cont : ContinuousOn N2 (Icc 0 D)
  rho_pos : ∀ z ∈ Icc 0 D, 0 < rho z
  N2_nonneg : ∀ z ∈ Icc 0 D, 0 ≤ N2 z

def gap (P : Profile) (c : ℂ) (z : ℝ) : ℂ := (P.U z : ℂ) - c

theorem gap_ne_zero (P : Profile) (c : ℂ) (hc : 0 < c.im) (z : ℝ) :
    gap P c z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [gap] at hi
  linarith

def tgJet (r rp A b d n k w w1 w2 : ℂ) : ℂ :=
  r * w2 + rp * w1 - (k^2*r + (rp*b+r*d)/A - r*n/A^2)*w

def howardJet (r rp A b d n k g g1 g2 : ℂ) : ℂ :=
  r*A*g2 + (rp*A+r*b)*g1 -
    ((rp*b+r*d)/2 + k^2*r*A + r*(b^2/4-n)/A)*g

def residual (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  tgJet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
    (W z) (deriv W z) (deriv (deriv W) z)

/-- Nontrivial classical eigenmode with rigid-lid boundary values. -/
def UnstableMode (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ) : Prop :=
  0 < k ∧ 0 < c.im ∧ ContDiffOn ℝ 2 W (Icc 0 P.D) ∧
  W 0 = 0 ∧ W P.D = 0 ∧ (∃ z ∈ Ioo 0 P.D, W z ≠ 0) ∧
  ∀ z ∈ Ioo 0 P.D, residual P k c W z = 0

/-- Quantifier form avoids a supremum over an empty mode set. -/
def HowardStatement (P : Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ k : ℝ, K ≤ k →
    ∀ (c : ℂ) (W : ℝ → ℂ), UnstableMode P k c W → k*c.im < ε

/-- Exact square-root substitution on second jets. The variables q1 and q2
are derivatives of q, and b,d are the corresponding derivatives of q^2.
Deriving these jet conditions for the actual smooth square root is separate. -/
theorem howard_transform_jet (r rp q q1 q2 n k g g1 g2 : ℂ)
    (hq : q ≠ 0) :
    q * tgJet r rp (q^2) (2*q*q1) (2*q1^2+2*q*q2) n k
      (q*g) (q1*g+q*g1) (q2*g+2*q1*g1+q*g2) =
    howardJet r rp (q^2) (2*q*q1) (2*q1^2+2*q*q2) n k g g1 g2 := by
  unfold tgJet howardJet
  field_simp [hq]
  ring

/-- Pointwise potential estimate valid also when the numerator is negative. -/
theorem potential_le (x a B M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hB : B ≤ M) : B / (x^2+a^2) ≤ M/a^2 := by
  have ha2 : 0 < a^2 := by positivity
  have hd : 0 < x^2+a^2 := by positivity
  calc
    B / (x^2+a^2) ≤ M / (x^2+a^2) :=
      div_le_div_of_nonneg_right hB hd.le
    _ ≤ M/a^2 := div_le_div_of_nonneg_left hM ha2 (by nlinarith [sq_nonneg x])

/-- Genuine continuum integral estimate, assuming the integrated energy
identity. The measure can be volume restricted to the physical interval.
It is NOT a derivation of that identity from UnstableMode. -/
theorem continuous_growth_bound {μ : Measure ℝ}
    (k C E : ℝ) (m V : ℝ → ℝ)
    (hm : Integrable m μ) (hvm : Integrable (fun x => V x*m x) μ)
    (hm0 : ∀ x, 0 ≤ m x) (hV : ∀ x, V x ≤ C)
    (hE : 0 ≤ E) (hpos : 0 < ∫ x, m x ∂μ)
    (hidentity : E + k^2*(∫ x, m x ∂μ) = ∫ x, V x*m x ∂μ) :
    k^2 ≤ C := by
  have hle : (∫ x, V x*m x ∂μ) ≤ ∫ x, C*m x ∂μ :=
    integral_mono hvm (hm.const_mul C) (fun x => mul_le_mul_of_nonneg_right (hV x) (hm0 x))
  rw [integral_const_mul] at hle
  have hmul : k^2*(∫ x, m x ∂μ) ≤ C*(∫ x, m x ∂μ) := by linarith
  by_contra hn
  have hstrict : C < k^2 := lt_of_not_ge hn
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hstrict hpos)

/-- Integral localization from a pointwise inside/outside potential bound. -/
theorem continuous_localization {μ : Measure ℝ} (S : Set ℝ)
    (hS : MeasurableSet S) (θ C E : ℝ) (m V : ℝ → ℝ)
    (hm : Integrable m μ) (hvm : Integrable (fun x => V x*m x) μ)
    (hm0 : ∀ x, 0 ≤ m x) (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (hout : ∀ x ∉ S, V x ≤ θ) (hin : ∀ x ∈ S, V x ≤ C)
    (hid : E + (∫ x, m x ∂μ) = ∫ x, V x*m x ∂μ) :
    (1-θ)*(∫ x, m x ∂μ) ≤ C*(∫ x in S, m x ∂μ) := by
  classical
  have hI : Integrable (S.indicator m) μ := hm.indicator hS
  have hi : Integrable (fun x => θ*m x+C*(S.indicator m x)) μ :=
    (hm.const_mul θ).add (hI.const_mul C)
  have hle : (∫ x, V x*m x ∂μ) ≤
      ∫ x, θ*m x+C*(S.indicator m x) ∂μ := by
    apply integral_mono hvm hi
    intro x
    change V x * m x ≤ θ * m x + C * S.indicator m x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have h1 := mul_le_mul_of_nonneg_right (hin x hx) (hm0 x)
      have h2 := mul_nonneg hθ (hm0 x)
      linarith
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hout x hx) (hm0 x)
  rw [integral_add (hm.const_mul θ) (hI.const_mul C),
    integral_const_mul, integral_const_mul, integral_indicator hS] at hle
  linarith

#print axioms gap_ne_zero
#print axioms howard_transform_jet
#print axioms potential_le
#print axioms continuous_growth_bound
#print axioms continuous_localization

end
end HowardContinuum
