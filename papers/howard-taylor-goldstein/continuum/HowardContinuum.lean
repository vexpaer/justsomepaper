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
  field_simp [hq] <;> ring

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

/-!
## Continuous imaginary-flux identity

Write G = u + i v and F = rho (U-c) G' = P + i Q.
With x = U-Re(c), a = Im(c), the transformed equation F' = (A+iB)G
has B = -k² rho a + rho a T/(x²+a²), T = U'²/4 - N².
The following theorem integrates the imaginary part of (F conj G)'.
The hypotheses are genuine real derivatives, not a discrete sum identity.
-/

def energyDensity (rho T x u v du dv : ℝ → ℝ) (a k z : ℝ) : ℝ :=
  rho z * (du z ^ 2 + dv z ^ 2 + k^2*(u z ^ 2 + v z ^ 2))

def potentialDensity (rho T x u v : ℝ → ℝ) (a z : ℝ) : ℝ :=
  rho z * (T z / (x z ^ 2 + a^2)) * (u z ^ 2 + v z ^ 2)

theorem flux_derivative_algebra
    (rho T x a k A u v du dv P Q dP dQ : ℝ)
    (hP : P = rho*(x*du+a*dv))
    (hQ : Q = rho*(x*dv-a*du))
    (hdP : dP = A*u-(-k^2*rho*a+rho*a*(T/(x^2+a^2)))*v)
    (hdQ : dQ = A*v+(-k^2*rho*a+rho*a*(T/(x^2+a^2)))*u) :
    dQ*u+Q*du-(dP*v+P*dv) =
      a*(rho*(T/(x^2+a^2))*(u^2+v^2) -
        rho*(du^2+dv^2+k^2*(u^2+v^2))) := by
  rw [hP,hQ,hdP,hdQ]
  ring

/-- Continuous energy equality obtained from the transformed first-order system.
All differentiability is on the interior; endpoint continuity suffices for FTC.
The bridge from the original classical mode via the square-root transform remains
a separate obligation. -/
theorem integrated_howard_identity
    (D a k : ℝ) (rho T x A u v du dv P Q dP dQ : ℝ → ℝ)
    (hD : 0 < D) (ha : 0 < a)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (huD : u D = 0) (hvD : v D = 0)
    (hflux : ContinuousOn (fun z => Q z*u z-P z*v z) (Icc 0 D))
    (hu : ∀ z ∈ Ioo 0 D, HasDerivAt u (du z) z)
    (hv : ∀ z ∈ Ioo 0 D, HasDerivAt v (dv z) z)
    (hP : ∀ z ∈ Ioo 0 D, HasDerivAt P (dP z) z)
    (hQ : ∀ z ∈ Ioo 0 D, HasDerivAt Q (dQ z) z)
    (hp : ∀ z ∈ Ioo 0 D, P z = rho z*(x z*du z+a*dv z))
    (hq : ∀ z ∈ Ioo 0 D, Q z = rho z*(x z*dv z-a*du z))
    (hdp : ∀ z ∈ Ioo 0 D, dP z = A z*u z-
      (-k^2*rho z*a+rho z*a*(T z/(x z^2+a^2)))*v z)
    (hdq : ∀ z ∈ Ioo 0 D, dQ z = A z*v z+
      (-k^2*rho z*a+rho z*a*(T z/(x z^2+a^2)))*u z)
    (he : IntervalIntegrable (energyDensity rho T x u v du dv a k) volume 0 D)
    (hpint : IntervalIntegrable (potentialDensity rho T x u v a) volume 0 D) :
    (∫ z in (0:ℝ)..D, energyDensity rho T x u v du dv a k z) =
      ∫ z in (0:ℝ)..D, potentialDensity rho T x u v a z := by
  let E := energyDensity rho T x u v du dv a k
  let B := potentialDensity rho T x u v a
  have hder : ∀ z ∈ Ioo 0 D,
      HasDerivAt (fun y => Q y*u y-P y*v y) (a*(B z-E z)) z := by
    intro z hz
    have hd := ((hQ z hz).mul (hu z hz)).sub ((hP z hz).mul (hv z hz))
    have halg := flux_derivative_algebra (rho z) (T z) (x z) a k (A z)
      (u z) (v z) (du z) (dv z) (P z) (Q z) (dP z) (dQ z)
      (hp z hz) (hq z hz) (hdp z hz) (hdq z hz)
    change HasDerivAt (fun y => Q y*u y-P y*v y)
      (a*(rho z*(T z/(x z^2+a^2))*(u z^2+v z^2)-
        rho z*(du z^2+dv z^2+k^2*(u z^2+v z^2)))) z
    rw [← halg]
    exact hd
  have hi : IntervalIntegrable (fun z => a*(B z-E z)) volume 0 D :=
    (hpint.sub he).const_mul a
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hD.le hflux hder hi
  simp only [hu0,hv0,huD,hvD,mul_zero,sub_zero] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hpint he] at h
  have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)
  exact (sub_eq_zero.mp hz).symm

/-- Projection of real-parameter complex derivatives onto the real axis. -/
theorem complex_derivative_re {f : ℝ → ℂ} {d : ℂ} {z : ℝ}
    (h : HasDerivAt f d z) : HasDerivAt (fun y => (f y).re) d.re z := by
  simpa [Function.comp_def] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h

theorem complex_derivative_im {f : ℝ → ℂ} {d : ℂ} {z : ℝ}
    (h : HasDerivAt f d z) : HasDerivAt (fun y => (f y).im) d.im z := by
  simpa [Function.comp_def] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h

/-- The integrated identity for an actual complex first-order system.
The real coefficient A includes the real part of the transformed potential.
Only the imaginary coefficient is relevant to the energy estimate. -/
theorem complex_first_order_energy
    (D a k : ℝ) (rho T x A : ℝ → ℝ)
    (G G1 F F1 : ℝ → ℂ)
    (hD : 0 < D) (ha : 0 < a)
    (h0 : G 0 = 0) (hD0 : G D = 0)
    (hflux : ContinuousOn (fun z => (F z).im*(G z).re-(F z).re*(G z).im) (Icc 0 D))
    (hG : ∀ z ∈ Ioo 0 D, HasDerivAt G (G1 z) z)
    (hF : ∀ z ∈ Ioo 0 D, HasDerivAt F (F1 z) z)
    (hform : ∀ z ∈ Ioo 0 D,
      F z = (rho z : ℂ) * (⟨x z, -a⟩ : ℂ) * G1 z)
    (heq : ∀ z ∈ Ioo 0 D,
      F1 z = (⟨A z, -k^2*rho z*a+rho z*a*(T z/(x z^2+a^2))⟩ : ℂ) * G z)
    (he : IntervalIntegrable
      (energyDensity rho T x (fun z => (G z).re) (fun z => (G z).im)
        (fun z => (G1 z).re) (fun z => (G1 z).im) a k) volume 0 D)
    (hp : IntervalIntegrable
      (potentialDensity rho T x (fun z => (G z).re) (fun z => (G z).im) a) volume 0 D) :
    (∫ z in (0:ℝ)..D, energyDensity rho T x (fun z => (G z).re) (fun z => (G z).im)
        (fun z => (G1 z).re) (fun z => (G1 z).im) a k z) =
      ∫ z in (0:ℝ)..D, potentialDensity rho T x (fun z => (G z).re) (fun z => (G z).im) a z := by
  apply integrated_howard_identity D a k rho T x A
    (fun z => (G z).re) (fun z => (G z).im)
    (fun z => (G1 z).re) (fun z => (G1 z).im)
    (fun z => (F z).re) (fun z => (F z).im)
    (fun z => (F1 z).re) (fun z => (F1 z).im)
    hD ha
  · simp [h0]
  · simp [h0]
  · simp [hD0]
  · simp [hD0]
  · exact hflux
  · exact fun z hz => complex_derivative_re (hG z hz)
  · exact fun z hz => complex_derivative_im (hG z hz)
  · exact fun z hz => complex_derivative_re (hF z hz)
  · exact fun z hz => complex_derivative_im (hF z hz)
  · intro z hz
    rw [hform z hz]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · intro z hz
    rw [hform z hz]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · intro z hz
    change (F1 z).re = _
    rw [heq z hz]
    rfl
  · intro z hz
    change (F1 z).im = _
    rw [heq z hz]
    rfl
  · exact he
  · exact hp

#print axioms complex_derivative_re
#print axioms complex_derivative_im
#print axioms complex_first_order_energy

#print axioms flux_derivative_algebra
#print axioms integrated_howard_identity

#print axioms gap_ne_zero
#print axioms howard_transform_jet
#print axioms potential_le
#print axioms continuous_growth_bound
#print axioms continuous_localization

end
end HowardContinuum
