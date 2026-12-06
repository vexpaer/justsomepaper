module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
Continuous model and first algebraic / integral reductions.
The final conjecture is a proposition, not an asserted theorem.
-/
namespace HowardContinuum

open Set MeasureTheory Filter
open scoped Topology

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
    simp only [Complex.mul_re, Complex.mul_im]
  · intro z hz
    change (F1 z).im = _
    rw [heq z hz]
    simp only [Complex.mul_re, Complex.mul_im]
  · exact he
  · exact hp

/-! ## Smooth root and second-jet bridge -/

def root (A : ℂ) : ℂ := A ^ ((2 : ℂ)⁻¹)

theorem root_sq (A : ℂ) : root A ^ 2 = A := by
  simp [root]

theorem root_ne_zero {A : ℂ} (h : A ≠ 0) : root A ≠ 0 := by
  intro hz
  apply h
  rw [← root_sq A, hz]
  simp

theorem gap_slit (P : Profile) (c : ℂ) (hc : 0 < c.im) (z : ℝ) :
    gap P c z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  simp [gap, ne_of_gt hc]

/-- The real-parameter derivative of the principal square root, obtained
from the complex derivative and the exact square identity. -/
theorem root_hasDerivAt {A : ℝ → ℂ} {b : ℂ} {z : ℝ}
    (hA : HasDerivAt A b z) (hs : A z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => root (A y)) (b/(2*root (A z))) z := by
  have hC := (Complex.hasStrictDerivAt_cpow_const (c := (2 : ℂ)⁻¹) hs).hasDerivAt
  have h := hC.complexToReal_fderiv.comp_hasDerivAt z hA
  let q := root (A z)
  have hq : q ≠ 0 := root_ne_zero (Complex.slitPlane_ne_zero hs)
  have he : HasDerivAt (fun y => root (A y))
      (((2:ℂ)⁻¹ * A z ^ ((2:ℂ)⁻¹-1)) * b) z := by
    simpa [root, Function.comp_def, smul_eq_mul] using h
  have hsq := he.mul he
  have hh : (fun y => root (A y)) * (fun y => root (A y)) = A := by
    funext y
    change root (A y) * root (A y) = A y
    rw [← pow_two, root_sq]
  rw [hh] at hsq
  have hd := hsq.unique hA
  have hcalc : ((2:ℂ)⁻¹ * A z ^ ((2:ℂ)⁻¹-1)) * b = b/(2*root (A z)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hq)).2
    linear_combination hd
  rw [← hcalc]
  exact he

/-- Differentiating the square-root derivative once more. -/
theorem root_second_deriv {A B : ℝ → ℂ} {d : ℂ} {z : ℝ}
    (hA : HasDerivAt A (B z) z) (hB : HasDerivAt B d z)
    (hs : A z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => B y/(2*root (A y)))
      ((d-2*(B z/(2*root (A z)))^2)/(2*root (A z))) z := by
  have hq := root_hasDerivAt hA hs
  have hn := root_ne_zero (Complex.slitPlane_ne_zero hs)
  have hd := hB.div (hq.const_mul 2) (mul_ne_zero (by norm_num) hn)
  convert hd using 1 <;> field_simp [hn] <;> ring

/-- W = q G at the level of true first and second derivatives.
The derivatives of G are obtained by quotient/product differentiation. -/
theorem quotient_first_jet {W q : ℝ → ℂ} {w1 q1 : ℂ} {z : ℝ}
    (hW : HasDerivAt W w1 z) (hq : HasDerivAt q q1 z) (hn : q z ≠ 0) :
    HasDerivAt (fun y => W y/q y)
      ((w1-q1*(W z/q z))/q z) z := by
  convert hW.div hq hn using 1 <;> field_simp [hn] <;> ring

theorem quotient_second_jet {W W1 q q1 : ℝ → ℂ} {w2 q2 : ℂ} {z : ℝ}
    (hW : HasDerivAt W (W1 z) z) (hW1 : HasDerivAt W1 w2 z)
    (hq : HasDerivAt q (q1 z) z) (hq1 : HasDerivAt q1 q2 z)
    (hn : q z ≠ 0) :
    HasDerivAt (fun y => (W1 y-q1 y*(W y/q y))/q y)
      ((w2-q2*(W z/q z)-2*q1 z*((W1 z-q1 z*(W z/q z))/q z))/q z) z := by
  have hG := quotient_first_jet hW hq hn
  have hd := (hW1.sub (hq1.mul hG)).div hq hn
  convert hd using 1 <;> simp only [Pi.sub_apply, Pi.mul_apply] <;> field_simp [hn] <;> ring

/-- Pointwise transformation of actual original jets, not an assumption
that the transformed residual is zero. -/
theorem original_to_howard_jet
    (r rp A b d n k w w1 w2 q : ℂ)
    (hq : q^2 = A) (hn : q ≠ 0)
    (hTG : tgJet r rp A b d n k w w1 w2 = 0) :
    let q1 := b/(2*q)
    let q2 := (d-2*q1^2)/(2*q)
    let g := w/q
    let g1 := (w1-q1*g)/q
    let g2 := (w2-q2*g-2*q1*g1)/q
    howardJet r rp A b d n k g g1 g2 = 0 := by
  dsimp only
  let q1 := b/(2*q)
  let q2 := (d-2*q1^2)/(2*q)
  let g := w/q
  let g1 := (w1-q1*g)/q
  let g2 := (w2-q2*g-2*q1*g1)/q
  change howardJet r rp A b d n k g g1 g2 = 0
  have hb : 2*q*q1 = b := by dsimp [q1]; field_simp [hn] <;> ring
  have hd : 2*q1^2+2*q*q2 = d := by dsimp [q2]; field_simp [hn] <;> ring
  have hw : q*g = w := by dsimp [g]; field_simp [hn] <;> ring
  have hw1 : q1*g+q*g1 = w1 := by dsimp [g1]; field_simp [hn] <;> ring
  have hw2 : q2*g+2*q1*g1+q*g2 = w2 := by dsimp [g2]; field_simp [hn] <;> ring
  have h := howard_transform_jet r rp q q1 q2 n k g g1 g2 hn
  rw [hq,hb,hd,hw,hw1,hw2,hTG,mul_zero] at h
  exact h.symm

/-- The transformed coefficient in divergence form. -/
def howardCoefficient (r rp A b d n k : ℂ) : ℂ :=
  (rp*b+r*d)/2 + k^2*r*A + r*(b^2/4-n)/A

theorem howardCoefficient_im (r rp x a b d n k : ℝ) :
    (howardCoefficient r rp (⟨x,-a⟩ : ℂ) b d n k).im =
      -k^2*r*a + r*a*((b^2/4-n)/(x^2+a^2)) := by
  unfold howardCoefficient
  simp [Complex.add_im, Complex.mul_im, Complex.div_im, Complex.normSq_apply,
    Complex.mul_re, Complex.sub_re, Complex.sub_im, pow_two]
  ring

/-- From the physical transformed second-order residual to the divergence-form
first-order flux equation. Differentiation is over the real parameter. -/
theorem howard_flux_from_jets
    {r A G G1 : ℝ → ℂ} {rp b d n k G2 : ℂ} {z : ℝ}
    (hr : HasDerivAt r rp z) (hA : HasDerivAt A b z)
    (hG : HasDerivAt G (G1 z) z) (hG1 : HasDerivAt G1 G2 z)
    (hODE : howardJet (r z) rp (A z) b d n k (G z) (G1 z) G2 = 0) :
    HasDerivAt (fun y => r y*A y*G1 y)
      (howardCoefficient (r z) rp (A z) b d n k * G z) z := by
  have h := (hr.mul hA).mul hG1
  convert h using 1
  unfold howardJet at hODE
  unfold howardCoefficient
  simp only [Pi.mul_apply]
  linear_combination -hODE

/-- The root is never zero for an unstable phase speed; division preserves
rigid-lid values and pointwise nontriviality. -/
theorem transformed_boundary_nontrivial (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (h : UnstableMode P k c W) :
    let G := fun z => W z/root (gap P c z)
    G 0 = 0 ∧ G P.D = 0 ∧ ∃ z ∈ Ioo 0 P.D, G z ≠ 0 := by
  rcases h with ⟨hk,hc,hs,h0,hD,⟨z,hz,hn⟩,hODE⟩
  dsimp only
  refine ⟨by simp [h0], by simp [hD], z, hz, ?_⟩
  exact div_ne_zero hn (root_ne_zero (gap_ne_zero P c hc z))

/-- The actual transformed mode and its explicit interior derivative. -/
def physicalG (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  W z / root (gap P c z)

def physicalQ1 (P : Profile) (c : ℂ) (z : ℝ) : ℂ :=
  (deriv P.U z : ℝ) / (2*root (gap P c z))

def physicalG1 (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (deriv W z-physicalQ1 P c z*physicalG P c W z)/root (gap P c z)

def physicalFlux (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (P.rho z : ℂ) * gap P c z * physicalG1 P c W z

def physicalCoefficient (P : Profile) (k : ℝ) (c : ℂ) (z : ℝ) : ℂ :=
  howardCoefficient (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k

/-- The first-order flux equation follows from the classical Taylor–Goldstein
mode assumptions on every interior point, with no additional ODE assumption. -/
theorem physical_flux_interior (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) (z : ℝ) (hz : z ∈ Ioo 0 P.D) :
    HasDerivAt (physicalG P c W) (physicalG1 P c W z) z ∧
    HasDerivAt (physicalFlux P c W)
      (physicalCoefficient P k c z * physicalG P c W z) z := by
  rcases hm with ⟨hk,hc,hWs,h0,hD,hnm,hODE⟩
  have hnh : Icc (0:ℝ) P.D ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  have hU := P.U_smooth.contDiffAt hnh
  have hR := P.rho_smooth.contDiffAt hnh
  have hW := hWs.contDiffAt hnh
  have hU1 : HasDerivAt P.U (deriv P.U z) z :=
    (hU.differentiableAt (by norm_num)).hasDerivAt
  have hU2 : HasDerivAt (deriv P.U) (deriv (deriv P.U) z) z :=
    ((hU.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hW1 : HasDerivAt W (deriv W z) z :=
    (hW.differentiableAt (by norm_num)).hasDerivAt
  have hW2 : HasDerivAt (deriv W) (deriv (deriv W) z) z :=
    ((hW.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hR1 : HasDerivAt (fun y => (P.rho y : ℂ)) ((deriv P.rho z : ℝ) : ℂ) z :=
    (hR.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hA : HasDerivAt (gap P c) ((deriv P.U z : ℝ) : ℂ) z := by
    change HasDerivAt (fun y => (P.U y : ℂ) - c) ((deriv P.U z : ℝ) : ℂ) z
    exact hU1.ofReal_comp.sub_const c
  have hs := gap_slit P c hc z
  have hn := root_ne_zero (gap_ne_zero P c hc z)
  have hq : HasDerivAt (fun y => root (gap P c y)) (physicalQ1 P c z) z :=
    root_hasDerivAt hA hs
  let q2 := (((deriv (deriv P.U) z : ℝ) : ℂ)-2*(physicalQ1 P c z)^2) /
    (2*root (gap P c z))
  have hq1 : HasDerivAt (physicalQ1 P c) q2 z :=
    root_second_deriv hA hU2.ofReal_comp hs
  have hg : HasDerivAt (physicalG P c W) (physicalG1 P c W z) z :=
    quotient_first_jet hW1 hq hn
  let g2 := (deriv (deriv W) z-q2*physicalG P c W z-
    2*physicalQ1 P c z*physicalG1 P c W z)/root (gap P c z)
  have hg1 : HasDerivAt (physicalG1 P c W) g2 z :=
    quotient_second_jet hW1 hW2 hq hq1 hn
  have ht : howardJet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
      (physicalG P c W z) (physicalG1 P c W z) g2 = 0 := by
    exact original_to_howard_jet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
      ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
      (W z) (deriv W z) (deriv (deriv W) z) (root (gap P c z))
      (root_sq _) hn (hODE z hz)
  exact ⟨hg, howard_flux_from_jets hR1 hA hg hg1 ht⟩

/-- Closed-interval derivatives are needed at the endpoints. Ordinary deriv
may depend on an arbitrary extension outside the physical interval. -/
def physicalG1Closed (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (derivWithin W (Icc 0 P.D) z -
    ((derivWithin P.U (Icc 0 P.D) z : ℝ) : ℂ)/(2*root (gap P c z)) *
      physicalG P c W z)/root (gap P c z)

def physicalFluxClosed (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (P.rho z : ℂ)*gap P c z*physicalG1Closed P c W z

def physicalT (P : Profile) (z : ℝ) : ℝ :=
  (derivWithin P.U (Icc 0 P.D) z)^2/4-P.N2 z

def physicalX (P : Profile) (c : ℂ) (z : ℝ) : ℝ := P.U z-c.re

theorem physicalG1Closed_eq (P : Profile) (c : ℂ) (W : ℝ → ℂ)
    {z : ℝ} (hz : z ∈ Ioo 0 P.D) :
    physicalG1Closed P c W z = physicalG1 P c W z := by
  have hn : Icc (0:ℝ) P.D ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  simp [physicalG1Closed, physicalG1, physicalQ1, derivWithin_of_mem_nhds hn]

theorem gap_components (P : Profile) (c : ℂ) (z : ℝ) :
    gap P c z = (⟨physicalX P c z,-c.im⟩ : ℂ) := by
  apply Complex.ext <;> simp [gap, physicalX]

theorem physicalCoefficient_im (P : Profile) (k : ℝ) (c : ℂ) {z : ℝ}
    (hz : z ∈ Ioo 0 P.D) :
    (physicalCoefficient P k c z).im =
      -k^2*P.rho z*c.im+P.rho z*c.im*
        (physicalT P z/(physicalX P c z^2+c.im^2)) := by
  have hn : Icc (0:ℝ) P.D ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  unfold physicalCoefficient physicalT
  rw [derivWithin_of_mem_nhds hn, gap_components]
  exact howardCoefficient_im _ _ _ _ _ _ _ _

set_option maxHeartbeats 2000000 in
/-- All regularity at rigid lids is supplied by the original C² assumptions.
This avoids requiring the arbitrary global extension to be smooth. -/
theorem physical_continuous (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) :
    ContinuousOn (physicalG P c W) (Icc 0 P.D) ∧
    ContinuousOn (physicalG1Closed P c W) (Icc 0 P.D) ∧
    ContinuousOn (physicalFluxClosed P c W) (Icc 0 P.D) ∧
    ContinuousOn (physicalT P) (Icc 0 P.D) := by
  rcases hm with ⟨hk,hc,hWs,h0,hD,hnm,hODE⟩
  have hU := P.U_smooth.continuousOn
  have hR := P.rho_smooth.continuousOn
  have hU1 := P.U_smooth.continuousOn_derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num)
  have hW1 := hWs.continuousOn_derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num)
  have hUc : ContinuousOn (fun z => (P.U z : ℂ)) (Icc 0 P.D) :=
    Complex.continuous_ofReal.comp_continuousOn hU
  have hA : ContinuousOn (gap P c) (Icc 0 P.D) := hUc.sub continuousOn_const
  have hq : ContinuousOn (fun z => root (gap P c z)) (Icc 0 P.D) := by
    exact hA.cpow_const (fun z _ => gap_slit P c hc z)
  have hn : ∀ z ∈ Icc 0 P.D, root (gap P c z) ≠ 0 :=
    fun z _ => root_ne_zero (gap_ne_zero P c hc z)
  have hG : ContinuousOn (physicalG P c W) (Icc 0 P.D) :=
    hWs.continuousOn.div hq hn
  have hQ1 : ContinuousOn (fun z =>
      ((derivWithin P.U (Icc 0 P.D) z : ℝ) : ℂ)/(2*root (gap P c z))) (Icc 0 P.D) := by
    have hUc1 : ContinuousOn (fun z => ((derivWithin P.U (Icc 0 P.D) z : ℝ) : ℂ)) (Icc 0 P.D) :=
      Complex.continuous_ofReal.comp_continuousOn hU1
    have h2q : ContinuousOn (fun z => (2:ℂ)*root (gap P c z)) (Icc 0 P.D) :=
      continuousOn_const.mul hq
    exact hUc1.div h2q (fun z hz => mul_ne_zero (by norm_num) (hn z hz))
  have hG1 : ContinuousOn (physicalG1Closed P c W) (Icc 0 P.D) := by
    exact (hW1.sub (hQ1.mul hG)).div hq hn
  have hF : ContinuousOn (physicalFluxClosed P c W) (Icc 0 P.D) := by
    have hRc : ContinuousOn (fun z => (P.rho z : ℂ)) (Icc 0 P.D) :=
      Complex.continuous_ofReal.comp_continuousOn hR
    exact (hRc.mul hA).mul hG1
  have hT : ContinuousOn (physicalT P) (Icc 0 P.D) := by
    exact ((hU1.pow 2).div_const 4).sub P.N2_cont
  exact ⟨hG,hG1,hF,hT⟩

set_option maxHeartbeats 2000000 in
/-- The full integrated Howard identity for the physical unstable eigenmode.
No transformed equation, extra smoothness, or integration identity is assumed. -/
theorem physical_energy_identity (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) :
    let G := physicalG P c W
    let G1 := physicalG1Closed P c W
    (∫ z in (0:ℝ)..P.D, energyDensity P.rho (physicalT P) (physicalX P c)
        (fun z => (G z).re) (fun z => (G z).im)
        (fun z => (G1 z).re) (fun z => (G1 z).im) c.im k z) =
      ∫ z in (0:ℝ)..P.D, potentialDensity P.rho (physicalT P) (physicalX P c)
        (fun z => (G z).re) (fun z => (G z).im) c.im z := by
  let G := physicalG P c W
  let G1 := physicalG1Closed P c W
  let F := physicalFluxClosed P c W
  let F1 := fun z => physicalCoefficient P k c z * G z
  let A := fun z => (physicalCoefficient P k c z).re
  let T := physicalT P
  let x := physicalX P c
  have hc : 0 < c.im := hm.2.1
  obtain ⟨hG0,hGD,hGn⟩ := transformed_boundary_nontrivial P k c W hm
  obtain ⟨hG,hG1,hF,hT⟩ := physical_continuous P k c W hm
  have hx : ContinuousOn x (Icc 0 P.D) := by
    have hU := P.U_smooth.continuousOn
    exact hU.sub continuousOn_const
  have hR := P.rho_smooth.continuousOn
  have hu : ContinuousOn (fun z => (G z).re) (Icc 0 P.D) :=
    Complex.continuous_re.comp_continuousOn hG
  have hv : ContinuousOn (fun z => (G z).im) (Icc 0 P.D) :=
    Complex.continuous_im.comp_continuousOn hG
  have hdu : ContinuousOn (fun z => (G1 z).re) (Icc 0 P.D) :=
    Complex.continuous_re.comp_continuousOn hG1
  have hdv : ContinuousOn (fun z => (G1 z).im) (Icc 0 P.D) :=
    Complex.continuous_im.comp_continuousOn hG1
  have hf : ContinuousOn (fun z => (F z).im*(G z).re-(F z).re*(G z).im) (Icc 0 P.D) := by
    have hfR : ContinuousOn (fun z => (F z).re) (Icc 0 P.D) :=
      Complex.continuous_re.comp_continuousOn hF
    have hfI : ContinuousOn (fun z => (F z).im) (Icc 0 P.D) :=
      Complex.continuous_im.comp_continuousOn hF
    exact (hfI.mul hu).sub (hfR.mul hv)
  have he : IntervalIntegrable (energyDensity P.rho T x
        (fun z => (G z).re) (fun z => (G z).im)
        (fun z => (G1 z).re) (fun z => (G1 z).im) c.im k) volume 0 P.D := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le P.D_pos.le]
    exact hR.mul (((hdu.pow 2).add (hdv.pow 2)).add
      (continuousOn_const.mul ((hu.pow 2).add (hv.pow 2))))
  have hpot : ContinuousOn (fun z => T z/(x z^2+c.im^2)) (Icc 0 P.D) := by
    exact hT.div ((hx.pow 2).add continuousOn_const)
      (fun z _ => ne_of_gt (by positivity : 0 < x z^2+c.im^2))
  have hp : IntervalIntegrable (potentialDensity P.rho T x
        (fun z => (G z).re) (fun z => (G z).im) c.im) volume 0 P.D := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le P.D_pos.le]
    unfold potentialDensity
    exact (hR.mul hpot).mul ((hu.pow 2).add (hv.pow 2))
  change (∫ z in (0:ℝ)..P.D, energyDensity P.rho T x
        (fun z => (G z).re) (fun z => (G z).im)
        (fun z => (G1 z).re) (fun z => (G1 z).im) c.im k z) =
      ∫ z in (0:ℝ)..P.D, potentialDensity P.rho T x
        (fun z => (G z).re) (fun z => (G z).im) c.im z
  apply complex_first_order_energy P.D c.im k P.rho T x A G G1 F F1
    P.D_pos hc hG0 hGD hf
  · intro z hz
    rw [show G1 z = physicalG1 P c W z from physicalG1Closed_eq P c W hz]
    exact (physical_flux_interior P k c W hm z hz).1
  · intro z hz
    have hf' := (physical_flux_interior P k c W hm z hz).2
    apply hf'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
    simp [F, physicalFluxClosed, physicalFlux, physicalG1Closed_eq P c W hy]
  · intro z hz
    simp [F, physicalFluxClosed, G1, gap_components, x]
  · intro z hz
    change physicalCoefficient P k c z * G z = _
    have hh : physicalCoefficient P k c z =
        (⟨A z,-k^2*P.rho z*c.im+P.rho z*c.im*(T z/(x z^2+c.im^2))⟩ : ℂ) := by
      apply Complex.ext
      · rfl
      · exact physicalCoefficient_im P k c hz
    rw [hh]
  · exact he
  · exact hp

/-! ## Real monotone-flux exclusion: finite interval core -/

/-- Sector coercivity and the product estimate force a pointwise positive
lower bound after any positive constant rescaling. -/
theorem flux_pointwise_lower (c lam m e f df : ℝ)
    (hc : 0 < c) (hl : 0 < lam) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hf : 0 < f) (hd : c*e ≤ df) (hprod : f^2 ≤ e*m) :
    min 1 c ≤ lam*m+lam⁻¹*(df/f^2) := by
  have hdf : 0 ≤ df := (mul_nonneg hc.le he).trans hd
  have hf2 : 0 < f^2 := by positivity
  have h1 : c*f^2 ≤ m*df := by
    calc
      c*f^2 ≤ c*(e*m) := mul_le_mul_of_nonneg_left hprod hc.le
      _ = m*(c*e) := by ring
      _ ≤ m*df := mul_le_mul_of_nonneg_left hd hm
  have h2 : c ≤ m*(df/f^2) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hf2).2 h1
  have hv : 0 ≤ lam⁻¹*(df/f^2) := by positivity
  have hu : 0 ≤ lam*m := mul_nonneg hl.le hm
  have hp : c ≤ (lam*m)*(lam⁻¹*(df/f^2)) := by
    calc
      c ≤ m*(df/f^2) := h2
      _ = (lam*m)*(lam⁻¹*(df/f^2)) := by
        field_simp [ne_of_gt hl]
  by_cases h : 1 ≤ lam*m
  · have hm1 : min 1 c ≤ 1 := min_le_left _ _
    linarith
  · have hm1 : min 1 c ≤ c := min_le_right _ _
    have h3 := mul_le_mul_of_nonneg_right (le_of_not_ge h) hv
    linarith

/-- An ordinary finite interval estimate, using the derivative of the
negative reciprocal of a strictly positive flux. -/
theorem finite_flux_bound (R lam f0 c : ℝ) (F dF m e : ℝ → ℝ)
    (hR : 0 < R) (hl : 0 < lam) (hf0 : 0 < f0) (hc : 0 < c)
    (hF : ContinuousOn F (Icc R (2*R)))
    (hdF : ContinuousOn dF (Icc R (2*R)))
    (hm : ContinuousOn m (Icc R (2*R)))
    (hder : ∀ s ∈ Ioo R (2*R), HasDerivAt F (dF s) s)
    (hpos : ∀ s ∈ Icc R (2*R), f0 ≤ F s)
    (hm0 : ∀ s ∈ Icc R (2*R), 0 ≤ m s)
    (he0 : ∀ s ∈ Icc R (2*R), 0 ≤ e s)
    (hcoer : ∀ s ∈ Icc R (2*R), c*e s ≤ dF s)
    (hprod : ∀ s ∈ Icc R (2*R), F s^2 ≤ e s*m s) :
    min 1 c * R ≤ lam*(∫ s in R..(2*R), m s)+lam⁻¹*f0⁻¹ := by
  have hab : R ≤ 2*R := by linarith
  let H := fun s => -(F s)⁻¹
  let D := fun s => dF s/(F s)^2
  have hn : ∀ s ∈ Icc R (2*R), F s ≠ 0 :=
    fun s hs => ne_of_gt (hf0.trans_le (hpos s hs))
  have hH : ContinuousOn H (Icc R (2*R)) := (hF.inv₀ hn).neg
  have hD : ContinuousOn D (Icc R (2*R)) :=
    hdF.div (hF.pow 2) (fun s hs => pow_ne_zero _ (hn s hs))
  have hdH : ∀ s ∈ Ioo R (2*R), HasDerivAt H (D s) s := by
    intro s hs
    have hh := (hasDerivAt_const s (-1:ℝ)).div (hder s hs) (hn s (Ioo_subset_Icc_self hs))
    change HasDerivAt (fun x => (-1:ℝ)/F x)
      ((0*F s-(-1)*dF s)/(F s)^2) s at hh
    have hfun : (fun x => (-1:ℝ)/F x) = H := by
      funext x
      simp [H, div_eq_mul_inv]
    rw [hfun] at hh
    simpa [D] using hh
  have hiD : IntervalIntegrable D volume R (2*R) :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hD)
  have him : IntervalIntegrable m volume R (2*R) :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hm)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hH hdH hiD
  have hDR : (∫ s in R..(2*R), D s) ≤ f0⁻¹ := by
    rw [hFTC]
    have ha := hpos R ⟨le_rfl,hab⟩
    have hb := hpos (2*R) ⟨hab,le_rfl⟩
    have h1 : (F R)⁻¹ ≤ f0⁻¹ := (inv_le_inv₀ (hf0.trans_le ha) hf0).2 ha
    have h2 : 0 ≤ (F (2*R))⁻¹ := inv_nonneg.mpr (hf0.le.trans hb)
    dsimp [H]
    linarith
  have hsum : IntervalIntegrable (fun s => lam*m s+lam⁻¹*D s) volume R (2*R) :=
    (him.const_mul lam).add (hiD.const_mul lam⁻¹)
  have hle := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := min 1 c)) hsum
    (fun s hs => flux_pointwise_lower c lam (m s) (e s) (F s) (dF s)
      hc hl (hm0 s hs) (he0 s hs) (hf0.trans_le (hpos s hs)) (hcoer s hs) (hprod s hs))
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (him.const_mul lam) (hiD.const_mul lam⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  have h4 := mul_le_mul_of_nonneg_left hDR (inv_nonneg.mpr hl.le)
  simp only [smul_eq_mul] at hle
  nlinarith

/-- No positive flux on a right tail of linearly bounded dyadic mass.
The hypotheses express actual continuous derivatives and finite interval
integrals, not a postulated limiting exclusion theorem. -/
theorem no_positive_flux_tail (R0 B f0 c : ℝ) (F dF m e : ℝ → ℝ)
    (hR0 : 0 < R0) (hB : 0 ≤ B) (hf0 : 0 < f0) (hc : 0 < c)
    (hF : ContinuousOn F (Ici R0))
    (hdF : ContinuousOn dF (Ici R0))
    (hm : ContinuousOn m (Ici R0))
    (hder : ∀ s > R0, HasDerivAt F (dF s) s)
    (hpos : ∀ s ≥ R0, f0 ≤ F s)
    (hm0 : ∀ s ≥ R0, 0 ≤ m s)
    (he0 : ∀ s ≥ R0, 0 ≤ e s)
    (hcoer : ∀ s ≥ R0, c*e s ≤ dF s)
    (hprod : ∀ s ≥ R0, F s^2 ≤ e s*m s)
    (hmass : ∀ R ≥ R0, (∫ s in R..(2*R), m s) ≤ B*R) : False := by
  let d := min 1 c
  have hd : 0 < d := lt_min zero_lt_one hc
  let lam := d/(2*(B+1))
  have hden : 0 < 2*(B+1) := by linarith
  have hl : 0 < lam := div_pos hd hden
  have hsmall : lam*B ≤ d/2 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    linarith [show d/2*(2*(B+1)) = d*B+d by ring]
  let R := max R0 (2*(lam⁻¹*f0⁻¹)/d)+1
  have hRge : R0 ≤ R := by dsimp [R]; linarith [le_max_left R0 (2*(lam⁻¹*f0⁻¹)/d)]
  have hR : 0 < R := hR0.trans_le hRge
  have hRbig : 2*(lam⁻¹*f0⁻¹)/d < R := by
    dsimp [R]
    linarith [le_max_right R0 (2*(lam⁻¹*f0⁻¹)/d)]
  have hRbig' := (div_lt_iff₀ hd).1 hRbig
  have hs : Icc R (2*R) ⊆ Ici R0 := fun s hs => hRge.trans hs.1
  have hbound := finite_flux_bound R lam f0 c F dF m e hR hl hf0 hc
    (hF.mono hs) (hdF.mono hs) (hm.mono hs)
    (fun s hs' => hder s (hRge.trans_lt hs'.1))
    (fun s hs' => hpos s (hs hs')) (fun s hs' => hm0 s (hs hs'))
    (fun s hs' => he0 s (hs hs')) (fun s hs' => hcoer s (hs hs'))
    (fun s hs' => hprod s (hs hs'))
  have hm' := mul_le_mul_of_nonneg_left (hmass R hRge) hl.le
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hR.le
  change d*R ≤ _ at hbound
  nlinarith

#print axioms flux_pointwise_lower
#print axioms finite_flux_bound
#print axioms no_positive_flux_tail

/-! ## General constant-power transform for the direct finite-cover proof -/

def realPower (p : ℝ) (A : ℂ) : ℂ := A ^ (p : ℂ)

theorem realPower_ne_zero (p : ℝ) {A : ℂ} (hA : A ≠ 0) :
    realPower p A ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl hA)

theorem realPower_hasDerivAt (p : ℝ) {A : ℝ → ℂ} {b : ℂ} {z : ℝ}
    (hA : HasDerivAt A b z) (hs : A z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => realPower p (A y))
      ((p:ℂ)*realPower p (A z)*b/A z) z := by
  have hC := (Complex.hasStrictDerivAt_cpow_const (c := (p:ℂ)) hs).hasDerivAt
  have h := hC.complexToReal_fderiv.comp_hasDerivAt z hA
  have he : HasDerivAt (fun y => realPower p (A y))
      ((p:ℂ)*A z ^ ((p:ℂ)-1)*b) z := by
    simpa [realPower, Function.comp_def, smul_eq_mul] using h
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hs), Complex.cpow_one] at he
  convert he using 1
  unfold realPower
  ring

theorem realPower_second_deriv (p : ℝ) {A B : ℝ → ℂ} {d : ℂ} {z : ℝ}
    (hA : HasDerivAt A (B z) z) (hB : HasDerivAt B d z)
    (hs : A z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => (p:ℂ)*realPower p (A y)*B y/A y)
      ((p:ℂ)*realPower p (A z)*d/A z +
       (p:ℂ)*((p:ℂ)-1)*realPower p (A z)*(B z)^2/(A z)^2) z := by
  have hn := Complex.slitPlane_ne_zero hs
  have hd := (((realPower_hasDerivAt p hA hs).const_mul (p:ℂ)).mul hB).div hA hn
  convert hd using 1 <;> simp only [Pi.mul_apply] <;> field_simp [hn] <;> ring

def powerCoefficient (r rp A b d n k p q : ℂ) : ℂ :=
  q^2*(k^2*r+(1-p)*(rp*b+r*d)/A-r*(n-p*(1-p)*b^2)/A^2)

def powerJet (r rp A b d n k p q v v1 v2 : ℂ) : ℂ :=
  r*q^2*v2+(rp*q^2+2*r*q^2*p*b/A)*v1-
    powerCoefficient r rp A b d n k p q*v

/-- Exact transformation for every constant power, before any coercivity bound. -/
theorem constant_power_jet (r rp A b d n k p q v v1 v2 : ℂ)
    (hA : A ≠ 0) :
    let q1 := p*q*b/A
    let q2 := p*q*d/A+p*(p-1)*q*b^2/A^2
    q*tgJet r rp A b d n k (q*v) (q1*v+q*v1)
      (q2*v+2*q1*v1+q*v2) =
      powerJet r rp A b d n k p q v v1 v2 := by
  dsimp only
  unfold tgJet powerJet powerCoefficient
  field_simp [hA] <;> ring

theorem original_to_power_jet (r rp A b d n k p q w w1 w2 : ℂ)
    (hA : A ≠ 0) (hq : q ≠ 0)
    (hTG : tgJet r rp A b d n k w w1 w2 = 0) :
    let q1 := p*q*b/A
    let q2 := p*q*d/A+p*(p-1)*q*b^2/A^2
    let v := w/q
    let v1 := (w1-q1*v)/q
    let v2 := (w2-q2*v-2*q1*v1)/q
    powerJet r rp A b d n k p q v v1 v2 = 0 := by
  dsimp only
  let q1 := p*q*b/A
  let q2 := p*q*d/A+p*(p-1)*q*b^2/A^2
  let v := w/q
  let v1 := (w1-q1*v)/q
  let v2 := (w2-q2*v-2*q1*v1)/q
  change powerJet r rp A b d n k p q v v1 v2 = 0
  have hw : q*v = w := by dsimp [v]; field_simp [hq] <;> ring
  have hw1 : q1*v+q*v1 = w1 := by dsimp [v1]; field_simp [hq] <;> ring
  have hw2 : q2*v+2*q1*v1+q*v2 = w2 := by dsimp [v2]; field_simp [hq] <;> ring
  have h := constant_power_jet r rp A b d n k p q v v1 v2 hA
  change q*tgJet r rp A b d n k (q*v) (q1*v+q*v1)
      (q2*v+2*q1*v1+q*v2) = _ at h
  rw [hw,hw1,hw2,hTG,mul_zero] at h
  exact h.symm

theorem power_flux_from_jets {r A q V V1 : ℝ → ℂ}
    {rp b d n k p V2 : ℂ} {z : ℝ}
    (hr : HasDerivAt r rp z)
    (hq : HasDerivAt q (p*q z*b/A z) z)
    (hV1 : HasDerivAt V1 V2 z)
    (hODE : powerJet (r z) rp (A z) b d n k p (q z) (V z) (V1 z) V2 = 0) :
    HasDerivAt (fun y => r y*(q y)^2*V1 y)
      (powerCoefficient (r z) rp (A z) b d n k p (q z)*V z) z := by
  have h := (hr.mul (hq.pow 2)).mul hV1
  convert h using 1
  unfold powerJet at hODE
  simp only [Pi.mul_apply, Pi.pow_apply]
  norm_num
  linear_combination -hODE

def powerRotation (p : ℝ) : ℂ := Complex.exp ((Real.pi*p : ℝ) * Complex.I)

theorem powerRotation_norm (p : ℝ) : ‖powerRotation p‖ = 1 := by
  unfold powerRotation
  rw [Complex.norm_exp]
  simp

theorem sector_cos_positive (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1/2) :
    0 < Real.cos (Real.pi*p) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h := mul_nonneg Real.pi_pos.le hp
    linarith [Real.pi_pos]
  · nlinarith [mul_lt_mul_of_pos_left hp2 Real.pi_pos]

/-- Rotation puts the whole lower half-plane power into a strictly
coercive sector of width less than pi. -/
theorem rotated_power_sector (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1/2)
    (Z : ℂ) (hZ : Z.im < 0) :
    Real.cos (Real.pi*p)*‖powerRotation p*(realPower p Z)^2‖ ≤
      (powerRotation p*(realPower p Z)^2).re := by
  have hn : Z ≠ 0 := by
    intro hz
    rw [hz] at hZ
    simp at hZ
  let E : ℂ := (Real.pi*p : ℝ)*Complex.I + Complex.log Z*(2*p : ℝ)
  have he : powerRotation p*(realPower p Z)^2 = Complex.exp E := by
    unfold powerRotation realPower
    rw [Complex.cpow_def_of_ne_zero hn, pow_two, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [E]
    push_cast
    ring
  have hEim : E.im = Real.pi*p+2*p*Z.arg := by
    simp [E, Complex.add_im, Complex.mul_im, Complex.log_im]
    ring
  have ha0 : Z.arg < 0 := Complex.arg_neg_iff.2 hZ
  have ha1 := Complex.neg_pi_lt_arg Z
  have habs : |E.im| ≤ Real.pi*p := by
    rw [abs_le, hEim]
    constructor
    · have h := mul_nonneg hp (show 0 ≤ Z.arg+Real.pi by linarith)
      nlinarith
    · have h := mul_nonpos_of_nonneg_of_nonpos hp ha0.le
      nlinarith
  have hpi : Real.pi*p ≤ Real.pi := by
    have h := mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith) Real.pi_pos.le
    simpa using h
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg E.im) hpi habs
  rw [Real.cos_abs] at hcos
  rw [he, Complex.norm_exp, Complex.exp_re]
  linarith [mul_le_mul_of_nonneg_left hcos (Real.exp_nonneg E.re)]

#print axioms realPower_hasDerivAt
#print axioms realPower_second_deriv
#print axioms constant_power_jet
#print axioms original_to_power_jet
#print axioms power_flux_from_jets
#print axioms rotated_power_sector

/-! ## Direct finite-cover proof: local cutoff energy estimate -/

theorem cross_term_bound (sigma x y f e m : ℝ)
    (hs : 0 < sigma) (he : 0 ≤ e) (hm : 0 ≤ m) (hf : f^2 ≤ e*m) :
    0 ≤ sigma/2*x^2*e+2*x*y*f+(2/sigma)*y^2*m := by
  by_cases h0 : e = 0
  · have hf0 : f = 0 := by rw [h0,zero_mul] at hf; nlinarith [sq_nonneg f]
    rw [h0,hf0]
    simp only [mul_zero, add_zero, zero_add]
    positivity
  · have hep : 0 < e := lt_of_le_of_ne he (Ne.symm h0)
    let t := sigma*e/2
    have ht : 0 < t := by dsimp [t]; positivity
    have hcalc :
        t*(sigma/2*x^2*e+2*x*y*f+(2/sigma)*y^2*m) =
          (t*x+y*f)^2+y^2*(e*m-f^2) := by
      dsimp [t]
      field_simp [ne_of_gt hs] <;> ring
    have hnn : 0 ≤ t*(sigma/2*x^2*e+2*x*y*f+(2/sigma)*y^2*m) := by
      rw [hcalc]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hf))
    exact (mul_nonneg_iff_of_pos_left ht).mp hnn

/-- The pointwise cutoff flux derivative inequality, with residual control
needed only at points where the cutoff is nonzero. -/
theorem cutoff_flux_pointwise (sigma k x y f df e m : ℝ)
    (hs : 0 < sigma) (he : 0 ≤ e) (hm : 0 ≤ m) (hf : f^2 ≤ e*m)
    (hcoer : x ≠ 0 → sigma*e+(sigma/2)*k^2*m ≤ df) :
    (sigma/2)*k^2*x^2*m-(2/sigma)*y^2*m ≤ 2*x*y*f+x^2*df := by
  by_cases hx : x = 0
  · rw [hx]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  · have h1 := cross_term_bound sigma x y f e m hs he hm hf
    have h2 := mul_le_mul_of_nonneg_left (hcoer hx) (sq_nonneg x)
    have h3 : 0 ≤ (sigma/2)*x^2*e := by positivity
    nlinarith

set_option maxHeartbeats 2000000 in
/-- Local rotated-power cutoff estimate on the physical closed interval.
It follows by the real FTC applied to chi² times the flux. -/
theorem local_cutoff_energy (D sigma k : ℝ) (chi dchi F dF m e : ℝ → ℝ)
    (hD : 0 < D) (hs : 0 < sigma)
    (hchi : ContinuousOn chi (Icc 0 D)) (hdchi : ContinuousOn dchi (Icc 0 D))
    (hF : ContinuousOn F (Icc 0 D)) (hdF : ContinuousOn dF (Icc 0 D))
    (hm : ContinuousOn m (Icc 0 D))
    (hderchi : ∀ z ∈ Ioo 0 D, HasDerivAt chi (dchi z) z)
    (hderF : ∀ z ∈ Ioo 0 D, HasDerivAt F (dF z) z)
    (h0 : (chi 0)^2*F 0 = 0) (hD0 : (chi D)^2*F D = 0)
    (hm0 : ∀ z ∈ Ioo 0 D, 0 ≤ m z)
    (he0 : ∀ z ∈ Ioo 0 D, 0 ≤ e z)
    (hprod : ∀ z ∈ Ioo 0 D, (F z)^2 ≤ e z*m z)
    (hcoer : ∀ z ∈ Ioo 0 D, chi z ≠ 0 → sigma*e z+(sigma/2)*k^2*m z ≤ dF z) :
    ((sigma/2)*k^2)*(∫ z in (0:ℝ)..D, (chi z)^2*m z) ≤
      (2/sigma)*(∫ z in (0:ℝ)..D, (dchi z)^2*m z) := by
  let H := fun z => (chi z)^2*F z
  let H1 := fun z => 2*chi z*dchi z*F z+(chi z)^2*dF z
  let M := fun z => (chi z)^2*m z
  let N := fun z => (dchi z)^2*m z
  have hH : ContinuousOn H (Icc 0 D) := (hchi.pow 2).mul hF
  have hH1 : ContinuousOn H1 (Icc 0 D) :=
    (((continuousOn_const.mul hchi).mul hdchi).mul hF).add ((hchi.pow 2).mul hdF)
  have hM : ContinuousOn M (Icc 0 D) := (hchi.pow 2).mul hm
  have hN : ContinuousOn N (Icc 0 D) := (hdchi.pow 2).mul hm
  have hderH : ∀ z ∈ Ioo 0 D, HasDerivAt H (H1 z) z := by
    intro z hz
    have hh := ((hderchi z hz).pow 2).mul (hderF z hz)
    convert hh using 1
    simp [H1, Pi.pow_apply] <;> ring
  have hI : IntervalIntegrable H1 volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hH1)
  have hMI : IntervalIntegrable M volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hM)
  have hNI : IntervalIntegrable N volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hN)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hD.le hH hderH hI
  have hz : (∫ z in (0:ℝ)..D, H1 z) = 0 := by
    rw [hFTC]
    change (chi D)^2*F D-(chi 0)^2*F 0 = 0
    rw [h0,hD0,sub_zero]
  have hi : IntervalIntegrable (fun z => ((sigma/2)*k^2)*M z-(2/sigma)*N z) volume 0 D :=
    (hMI.const_mul _).sub (hNI.const_mul _)
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hD.le hi hI (fun z h =>
    by simpa [M,N,H1,mul_assoc] using
      cutoff_flux_pointwise sigma k (chi z) (dchi z) (F z) (dF z) (e z) (m z)
        hs (he0 z h) (hm0 z h) (hprod z h) (hcoer z h))
  rw [intervalIntegral.integral_sub (hMI.const_mul _) (hNI.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hz] at hle
  exact sub_nonpos.mp hle


/-- Finite-cover assembly, without normalization or passage to subsequences.
Local estimates and a pointwise partition bound imply an explicit global bound. -/
theorem finite_cutoff_assembly {ι : Type*} (s : Finset ι)
    (D k C E : ℝ) (m V : ℝ → ℝ) (χ : ι → ℝ → ℝ) (B : ι → ℝ)
    (hD : 0 < D) (hk : 0 < k) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hm : ContinuousOn m (Icc 0 D))
    (hvm : ContinuousOn (fun z => V z*m z) (Icc 0 D))
    (hm0 : ∀ z ∈ Ioo 0 D, 0 ≤ m z)
    (hpos : 0 < ∫ z in (0:ℝ)..D, m z)
    (hchi : ∀ i ∈ s, ContinuousOn (χ i) (Icc 0 D))
    (hV : ∀ z ∈ Ioo 0 D, V z ≤ k^2/2+C*k^2*(∑ i ∈ s, (χ i z)^2))
    (hid : E+k^2*(∫ z in (0:ℝ)..D, m z) = ∫ z in (0:ℝ)..D, V z*m z)
    (hlocal : ∀ i ∈ s, k*(∫ z in (0:ℝ)..D, (χ i z)^2*m z) ≤
      B i*(∫ z in (0:ℝ)..D, m z)) :
    k ≤ 2*C*(∑ i ∈ s, B i) := by
  classical
  let N := fun z => ∑ i ∈ s, (χ i z)^2*m z
  have hN : ContinuousOn N (Icc 0 D) :=
    continuousOn_finsetSum s (fun i hi => ((hchi i hi).pow 2).mul hm)
  have hmi : IntervalIntegrable m volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hm)
  have hvi : IntervalIntegrable (fun z => V z*m z) volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hvm)
  have hNi : IntervalIntegrable N volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hN)
  have hci : ∀ i ∈ s, IntervalIntegrable (fun z => (χ i z)^2*m z) volume 0 D :=
    fun i hi => ContinuousOn.intervalIntegrable
      (uIcc_of_le hD.le ▸ (((hchi i hi).pow 2).mul hm))
  have hupper := intervalIntegral.integral_mono_on_of_le_Ioo hD.le hvi
    ((hmi.const_mul (k^2/2)).add (hNi.const_mul (C*k^2))) (fun z hz => by
      have h := mul_le_mul_of_nonneg_right (hV z hz) (hm0 z hz)
      dsimp [N]
      rw [← Finset.sum_mul]
      convert h using 1 <;> ring)
  rw [intervalIntegral.integral_add (hmi.const_mul _) (hNi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hupper
  have hsumI : (∫ z in (0:ℝ)..D, N z) =
      ∑ i ∈ s, ∫ z in (0:ℝ)..D, (χ i z)^2*m z := by
    exact intervalIntegral.integral_finsetSum hci
  rw [hsumI, ← hid] at hupper
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hk.le)
  have htarget : k*(k*(∫ z in (0:ℝ)..D, m z)) ≤
      (2*C*(∑ i ∈ s, B i))*(k*(∫ z in (0:ℝ)..D, m z)) := by
    nlinarith
  by_contra! hh
  exact (not_lt_of_ge htarget) (mul_lt_mul_of_pos_right hh (mul_pos hk hpos))


def powerMode (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  W z / realPower p (gap P c z)

def powerModeQ1 (P : Profile) (p : ℝ) (c : ℂ) (z : ℝ) : ℂ :=
  (p:ℂ)*realPower p (gap P c z)*((deriv P.U z : ℝ) : ℂ)/gap P c z

def powerModeD (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (deriv W z-powerModeQ1 P p c z*powerMode P p c W z)/realPower p (gap P c z)

def powerModeFlux (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (P.rho z : ℂ)*(realPower p (gap P c z))^2*powerModeD P p c W z

def powerModeCoef (P : Profile) (p k : ℝ) (c : ℂ) (z : ℝ) : ℂ :=
  powerCoefficient (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
    (p:ℂ) (realPower p (gap P c z))

theorem physical_power_flux_interior (P : Profile) (p k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) (z : ℝ) (hz : z ∈ Ioo 0 P.D) :
    HasDerivAt (powerMode P p c W) (powerModeD P p c W z) z ∧
    HasDerivAt (powerModeFlux P p c W)
      (powerModeCoef P p k c z * powerMode P p c W z) z := by
  rcases hm with ⟨hk,hc,hWs,h0,hD,hnm,hODE⟩
  have hnh : Icc (0:ℝ) P.D ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  have hU := P.U_smooth.contDiffAt hnh
  have hR := P.rho_smooth.contDiffAt hnh
  have hW := hWs.contDiffAt hnh
  have hU1 : HasDerivAt P.U (deriv P.U z) z :=
    (hU.differentiableAt (by norm_num)).hasDerivAt
  have hU2 : HasDerivAt (deriv P.U) (deriv (deriv P.U) z) z :=
    ((hU.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hW1 : HasDerivAt W (deriv W z) z :=
    (hW.differentiableAt (by norm_num)).hasDerivAt
  have hW2 : HasDerivAt (deriv W) (deriv (deriv W) z) z :=
    ((hW.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hR1 : HasDerivAt (fun y => (P.rho y : ℂ)) ((deriv P.rho z : ℝ) : ℂ) z :=
    (hR.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
  have hA : HasDerivAt (gap P c) ((deriv P.U z : ℝ) : ℂ) z := by
    change HasDerivAt (fun y => (P.U y : ℂ) - c) ((deriv P.U z : ℝ) : ℂ) z
    exact hU1.ofReal_comp.sub_const c
  have hs := gap_slit P c hc z
  have hn := realPower_ne_zero p (gap_ne_zero P c hc z)
  have hq : HasDerivAt (fun y => realPower p (gap P c y)) (powerModeQ1 P p c z) z :=
    realPower_hasDerivAt p hA hs
  let q2 := (p:ℂ)*realPower p (gap P c z)*((deriv (deriv P.U) z : ℝ) : ℂ)/gap P c z +
    (p:ℂ)*((p:ℂ)-1)*realPower p (gap P c z)*((deriv P.U z : ℝ) : ℂ)^2/(gap P c z)^2
  have hq1 : HasDerivAt (powerModeQ1 P p c) q2 z :=
    realPower_second_deriv p hA hU2.ofReal_comp hs
  have hg : HasDerivAt (powerMode P p c W) (powerModeD P p c W z) z :=
    quotient_first_jet hW1 hq hn
  let g2 := (deriv (deriv W) z-q2*powerMode P p c W z-
    2*powerModeQ1 P p c z*powerModeD P p c W z)/realPower p (gap P c z)
  have hg1 : HasDerivAt (powerModeD P p c W) g2 z :=
    quotient_second_jet hW1 hW2 hq hq1 hn
  have ht : powerJet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
      (p:ℂ) (realPower p (gap P c z)) (powerMode P p c W z) (powerModeD P p c W z) g2 = 0 := by
    exact original_to_power_jet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
      ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
      (p:ℂ) (realPower p (gap P c z)) (W z) (deriv W z) (deriv (deriv W) z) 
      (gap_ne_zero P c hc z) hn (hODE z hz)
  exact ⟨hg, power_flux_from_jets hR1 hq hg1 ht⟩


/-- Real flux derivative of a complex divergence-form equation. -/
theorem real_power_flux_derivative {V V1 F F1 : ℝ → ℂ} {z : ℝ}
    (hV : HasDerivAt V (V1 z) z) (hF : HasDerivAt F (F1 z) z) :
    HasDerivAt (fun y => (F y).re*(V y).re+(F y).im*(V y).im)
      ((F1 z).re*(V z).re+(F z).re*(V1 z).re+
       ((F1 z).im*(V z).im+(F z).im*(V1 z).im)) z := by
  exact ((complex_derivative_re hF).mul (complex_derivative_re hV)).add
    ((complex_derivative_im hF).mul (complex_derivative_im hV))

/-- Pointwise complex flux coercivity: residual errors smaller than half the
principal rotated coefficient preserve the positive mass and derivative terms. -/
theorem rotated_flux_coercivity (A R v dv : ℂ) (sigma k : ℝ)
    (hs : 0 < sigma) (hA : sigma*‖A‖ ≤ A.re)
    (hR : ‖R‖ ≤ (sigma/2)*k^2) :
    sigma*(‖A‖*‖dv‖^2)+(sigma/2)*k^2*(‖A‖*‖v‖^2) ≤
      (A*(k^2+R)*v).re*v.re+(A*dv).re*dv.re+
      ((A*(k^2+R)*v).im*v.im+(A*dv).im*dv.im) := by
  have hAR : -(‖A‖*‖R‖) ≤ (A*R).re := by
    have h := Complex.abs_re_le_norm (A*R)
    rw [norm_mul] at h
    exact (abs_le.mp h).1
  have hcoeff : (sigma/2)*k^2*‖A‖ ≤ (A*(k^2+R)).re := by
    have h1 := mul_le_mul_of_nonneg_left hR (norm_nonneg A)
    have h2 := mul_le_mul_of_nonneg_left hA (sq_nonneg k)
    have he : (A*(k^2+R)).re = k^2*A.re+(A*R).re := by
      push_cast
      rw [mul_add, Complex.add_re]
      simp [Complex.mul_re, pow_two] <;> ring
    rw [he]
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hA (sq_nonneg ‖dv‖)
  have h2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)
  calc
    _ ≤ A.re*‖dv‖^2 + (A*(k^2+R)).re*‖v‖^2 := by
      have h := add_le_add h1 h2
      convert h using 1 <;> ring
    _ = _ := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im]
      ring

#print axioms real_power_flux_derivative
#print axioms rotated_flux_coercivity


/-- The local residual is small compared to the principal term whenever
the phase gap is bounded below by delta/k and the local Richardson error
is at most sigma*delta²/4. -/
theorem local_residual_norm_bound (B H Z : ℂ) (sigma delta k L : ℝ)
    (hs : 0 < sigma) (hd : 0 < delta) (hk : 0 < k) (hL : 0 ≤ L)
    (hZ : delta/k ≤ ‖Z‖) (hB : ‖B‖ ≤ L)
    (hH : ‖H‖ ≤ sigma*delta^2/4)
    (hK : 4*L ≤ sigma*delta*k) :
    ‖B/Z-H/Z^2‖ ≤ (sigma/2)*k^2 := by
  have hz : 0 < ‖Z‖ := (div_pos hd hk).trans_le hZ
  have hgap : delta ≤ k*‖Z‖ := by
    have h := (div_le_iff₀ hk).mp hZ
    linarith
  have hfirst : ‖B/Z‖ ≤ sigma*k^2/4 := by
    rw [norm_div]
    apply (div_le_iff₀ hz).2
    have h1 := mul_le_mul_of_nonneg_right hK hk.le
    have h2 := mul_le_mul_of_nonneg_left hgap (mul_nonneg hs.le hk.le)
    nlinarith
  have hsecond : ‖H/Z^2‖ ≤ sigma*k^2/4 := by
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hz)).2
    have h1 := mul_le_mul hgap hgap hd.le (mul_nonneg hk.le hz.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    nlinarith
  calc
    ‖B/Z-H/Z^2‖ ≤ ‖B/Z‖+‖H/Z^2‖ := norm_sub_le _ _
    _ ≤ (sigma/2)*k^2 := by linarith


/-! ## Closed-interval coefficients and physical local energy -/

def profileU1 (P : Profile) := derivWithin P.U (Icc 0 P.D)
def profileU2 (P : Profile) := derivWithin (profileU1 P) (Icc 0 P.D)
def profileR1 (P : Profile) := derivWithin P.rho (Icc 0 P.D)

theorem profile_deriv_continuous (P : Profile) :
    ContinuousOn (profileU1 P) (Icc 0 P.D) ∧
    ContinuousOn (profileU2 P) (Icc 0 P.D) ∧
    ContinuousOn (profileR1 P) (Icc 0 P.D) := by
  have hu : ContDiffOn ℝ 1 (profileU1 P) (Icc 0 P.D) :=
    P.U_smooth.derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num)
  exact ⟨hu.continuousOn,
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num),
    P.rho_smooth.continuousOn_derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num)⟩

theorem profile_deriv_interior (P : Profile) {z : ℝ} (hz : z ∈ Ioo 0 P.D) :
    profileU1 P z = deriv P.U z ∧
    profileU2 P z = deriv (deriv P.U) z ∧
    profileR1 P z = deriv P.rho z := by
  have hn : Icc (0:ℝ) P.D ∈ 𝓝 z := Icc_mem_nhds hz.1 hz.2
  refine ⟨derivWithin_of_mem_nhds hn, ?_, derivWithin_of_mem_nhds hn⟩
  unfold profileU2
  rw [derivWithin_of_mem_nhds hn]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)

def rotatedA (P : Profile) (p : ℝ) (c : ℂ) (z : ℝ) : ℂ :=
  powerRotation p * ((P.rho z : ℂ) * (realPower p (gap P c z))^2)

def powerDClosed (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  (derivWithin W (Icc 0 P.D) z -
    ((p:ℂ)*realPower p (gap P c z)*(profileU1 P z : ℂ)/gap P c z) *
      powerMode P p c W z)/realPower p (gap P c z)

def residualB (P : Profile) (p : ℝ) (z : ℝ) : ℝ :=
  (1-p)*(profileR1 P z*profileU1 P z+P.rho z*profileU2 P z)/P.rho z

def residualH (P : Profile) (p : ℝ) (z : ℝ) : ℝ :=
  P.N2 z-p*(1-p)*(profileU1 P z)^2

def rotatedR (P : Profile) (p : ℝ) (c : ℂ) (z : ℝ) : ℂ :=
  (residualB P p z : ℂ)/gap P c z-(residualH P p z : ℂ)/(gap P c z)^2

def modeMass (P : Profile) (W : ℝ → ℂ) (z : ℝ) : ℝ := P.rho z*‖W z‖^2

theorem physical_power_closed_eq (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ)
    {z : ℝ} (hz : z ∈ Ioo 0 P.D) :
    powerDClosed P p c W z = powerModeD P p c W z := by
  simp [powerDClosed, powerModeD, powerModeQ1, (profile_deriv_interior P hz).1,
    derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]

theorem rotated_coefficient_eq (P : Profile) (p k : ℝ) (c : ℂ) {z : ℝ}
    (hc : 0 < c.im) (hz : z ∈ Ioo 0 P.D) :
    powerRotation p * powerModeCoef P p k c z =
      rotatedA P p c z*((k:ℂ)^2+rotatedR P p c z) := by
  obtain ⟨h1,h2,h3⟩ := profile_deriv_interior P hz
  have hr : (P.rho z : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (P.rho_pos z (Ioo_subset_Icc_self hz)))
  have hg := gap_ne_zero P c hc z
  unfold powerModeCoef powerCoefficient rotatedA rotatedR residualB residualH
  rw [h1,h2,h3]
  push_cast
  field_simp [hr,hg] <;> ring

theorem rotatedA_sector (P : Profile) (p : ℝ) (c : ℂ) {z : ℝ}
    (hp : 0 ≤ p) (hp2 : p < 1/2) (hc : 0 < c.im) (hz : z ∈ Icc 0 P.D) :
    Real.cos (Real.pi*p)*‖rotatedA P p c z‖ ≤ (rotatedA P p c z).re := by
  have hr := P.rho_pos z hz
  have hi : (gap P c z).im < 0 := by simp [gap]; linarith
  have h := rotated_power_sector p hp hp2 (gap P c z) hi
  have he : rotatedA P p c z =
      (P.rho z : ℂ)*(powerRotation p*(realPower p (gap P c z))^2) := by
    unfold rotatedA; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left h hr.le]

theorem rotated_mass_eq (P : Profile) (p : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hc : 0 < c.im) {z : ℝ} (hz : z ∈ Icc 0 P.D) :
    ‖rotatedA P p c z‖*‖powerMode P p c W z‖^2 = modeMass P W z := by
  have hn : 0 < ‖realPower p (gap P c z)‖ :=
    norm_pos_iff.mpr (realPower_ne_zero p (gap_ne_zero P c hc z))
  unfold rotatedA powerMode modeMass
  rw [norm_mul,powerRotation_norm,one_mul,norm_mul,norm_pow,norm_div,div_pow,
    Complex.norm_real,Real.norm_of_nonneg (P.rho_pos z hz).le]
  field_simp [ne_of_gt hn]

theorem flux_product_bound (A v d : ℂ) :
    ((A*d).re*v.re+(A*d).im*v.im)^2 ≤ (‖A‖*‖d‖^2)*(‖A‖*‖v‖^2) := by
  have h : ((A*d).re*v.re+(A*d).im*v.im)^2 ≤ ‖A*d‖^2*‖v‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg ((A*d).re*v.im-(A*d).im*v.re)]
  rw [norm_mul,mul_pow] at h
  convert h using 1 <;> ring

theorem residual_continuous (P : Profile) (p : ℝ) :
    ContinuousOn (residualB P p) (Icc 0 P.D) ∧
    ContinuousOn (residualH P p) (Icc 0 P.D) := by
  obtain ⟨h1,h2,h3⟩ := profile_deriv_continuous P
  have hr := P.rho_smooth.continuousOn
  refine ⟨?_, ?_⟩
  · exact (continuousOn_const.mul ((h3.mul h1).add (hr.mul h2))).div hr
      (fun z hz => ne_of_gt (P.rho_pos z hz))
  · exact P.N2_cont.sub (continuousOn_const.mul (h1.pow 2))

set_option maxHeartbeats 3000000 in
theorem power_closed_continuity (P : Profile) (p k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) :
    ContinuousOn (powerMode P p c W) (Icc 0 P.D) ∧
    ContinuousOn (powerDClosed P p c W) (Icc 0 P.D) ∧
    ContinuousOn (rotatedA P p c) (Icc 0 P.D) ∧
    ContinuousOn (rotatedR P p c) (Icc 0 P.D) := by
  have hc := hm.2.1
  have hW := hm.2.2.1
  obtain ⟨hU1,hU2,hR1⟩ := profile_deriv_continuous P
  have hZ : ContinuousOn (gap P c) (Icc 0 P.D) :=
    (Complex.continuous_ofReal.comp_continuousOn P.U_smooth.continuousOn).sub continuousOn_const
  have hq : ContinuousOn (fun z => realPower p (gap P c z)) (Icc 0 P.D) :=
    hZ.cpow_const (fun z _ => gap_slit P c hc z)
  have hn : ∀ z ∈ Icc 0 P.D, realPower p (gap P c z) ≠ 0 :=
    fun z _ => realPower_ne_zero p (gap_ne_zero P c hc z)
  have hv : ContinuousOn (powerMode P p c W) (Icc 0 P.D) :=
    hW.continuousOn.div hq hn
  have hq1 : ContinuousOn (fun z => (p:ℂ)*realPower p (gap P c z)*(profileU1 P z : ℂ)/gap P c z)
      (Icc 0 P.D) :=
    ((continuousOn_const.mul hq).mul (Complex.continuous_ofReal.comp_continuousOn hU1)).div hZ
      (fun z _ => gap_ne_zero P c hc z)
  have hd : ContinuousOn (powerDClosed P p c W) (Icc 0 P.D) :=
    ((hW.continuousOn_derivWithin (uniqueDiffOn_Icc P.D_pos) (by norm_num)).sub
      (hq1.mul hv)).div hq hn
  have hA : ContinuousOn (rotatedA P p c) (Icc 0 P.D) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn P.rho_smooth.continuousOn).mul (hq.pow 2))
  obtain ⟨hB,hH⟩ := residual_continuous P p
  have hRR : ContinuousOn (rotatedR P p c) (Icc 0 P.D) :=
    ((Complex.continuous_ofReal.comp_continuousOn hB).div hZ (fun z _ => gap_ne_zero P c hc z)).sub
      ((Complex.continuous_ofReal.comp_continuousOn hH).div (hZ.pow 2)
        (fun z _ => pow_ne_zero _ (gap_ne_zero P c hc z)))
  exact ⟨hv,hd,hA,hRR⟩

set_option maxHeartbeats 3000000 in
theorem physical_local_cutoff (P : Profile) (p k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) (hp : 0 ≤ p) (hp2 : p < 1/2)
    (chi dchi : ℝ → ℝ)
    (hchi : ContinuousOn chi (Icc 0 P.D)) (hdchi : ContinuousOn dchi (Icc 0 P.D))
    (hderchi : ∀ z ∈ Ioo 0 P.D, HasDerivAt chi (dchi z) z)
    (hsmall : ∀ z ∈ Ioo 0 P.D, chi z ≠ 0 →
      ‖rotatedR P p c z‖ ≤ (Real.cos (Real.pi*p)/2)*k^2) :
    ((Real.cos (Real.pi*p)/2)*k^2)*(∫ z in (0:ℝ)..P.D, (chi z)^2*modeMass P W z) ≤
      (2/Real.cos (Real.pi*p))*(∫ z in (0:ℝ)..P.D, (dchi z)^2*modeMass P W z) := by
  let V := powerMode P p c W
  let dV := powerDClosed P p c W
  let A := rotatedA P p c
  let R := rotatedR P p c
  let F := fun z => A z*dV z
  let F1 := fun z => A z*((k:ℂ)^2+R z)*V z
  let f := fun z => (F z).re*(V z).re+(F z).im*(V z).im
  let df := fun z => (F1 z).re*(V z).re+(F z).re*(dV z).re+
    ((F1 z).im*(V z).im+(F z).im*(dV z).im)
  let m := fun z => ‖A z‖*‖V z‖^2
  let e := fun z => ‖A z‖*‖dV z‖^2
  have hc := hm.2.1
  have hs := sector_cos_positive p hp hp2
  obtain ⟨hv,hdv,hA,hR⟩ := power_closed_continuity P p k c W hm
  have hF : ContinuousOn F (Icc 0 P.D) := hA.mul hdv
  have hF1 : ContinuousOn F1 (Icc 0 P.D) :=
    (hA.mul (continuousOn_const.add hR)).mul hv
  have hrV := Complex.continuous_re.comp_continuousOn hv
  have hiV := Complex.continuous_im.comp_continuousOn hv
  have hrD := Complex.continuous_re.comp_continuousOn hdv
  have hiD := Complex.continuous_im.comp_continuousOn hdv
  have hrF := Complex.continuous_re.comp_continuousOn hF
  have hiF := Complex.continuous_im.comp_continuousOn hF
  have hrF1 := Complex.continuous_re.comp_continuousOn hF1
  have hiF1 := Complex.continuous_im.comp_continuousOn hF1
  have hf : ContinuousOn f (Icc 0 P.D) := (hrF.mul hrV).add (hiF.mul hiV)
  have hdf : ContinuousOn df (Icc 0 P.D) :=
    ((hrF1.mul hrV).add (hrF.mul hrD)).add ((hiF1.mul hiV).add (hiF.mul hiD))
  have hmass : ContinuousOn m (Icc 0 P.D) := hA.norm.mul (hv.norm.pow 2)
  have hder : ∀ z ∈ Ioo 0 P.D, HasDerivAt f (df z) z := by
    intro z hz
    obtain ⟨hv',hF'⟩ := physical_power_flux_interior P p k c W hm z hz
    have hd' : HasDerivAt V (dV z) z := by
      rw [show dV z = powerModeD P p c W z from physical_power_closed_eq P p c W hz]
      exact hv'
    have hF'' : HasDerivAt F (F1 z) z := by
      have hh := hF'.const_mul (powerRotation p)
      have hval : powerRotation p*(powerModeCoef P p k c z*V z) = F1 z := by
        rw [← mul_assoc,rotated_coefficient_eq P p k c hc hz]
      rw [hval] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      simp [F,A,rotatedA,dV,physical_power_closed_eq P p c W hy,powerModeFlux,Pi.mul_apply,mul_assoc]
    exact real_power_flux_derivative hd' hF''
  have h0 : V 0 = 0 := by simp [V,powerMode,hm.2.2.2.1]
  have hD0 : V P.D = 0 := by simp [V,powerMode,hm.2.2.2.2.1]
  have he := local_cutoff_energy P.D (Real.cos (Real.pi*p)) k chi dchi f df m e
    P.D_pos hs hchi hdchi hf hdf hmass hderchi hder
    (by simp [f,h0]) (by simp [f,hD0])
    (fun z _ => by dsimp [m]; positivity) (fun z _ => by dsimp [e]; positivity)
    (fun z _ => flux_product_bound (A z) (V z) (dV z))
    (fun z hz hn => rotated_flux_coercivity (A z) (R z) (V z) (dV z)
      (Real.cos (Real.pi*p)) k hs (rotatedA_sector P p c hp hp2 hc (Ioo_subset_Icc_self hz)) (hsmall z hz hn))
  have hEq : ∀ z ∈ Icc 0 P.D, m z = modeMass P W z :=
    fun z hz => rotated_mass_eq P p c W hc hz
  have hI : (∫ z in (0:ℝ)..P.D, (chi z)^2*m z) =
      ∫ z in (0:ℝ)..P.D, (chi z)^2*modeMass P W z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le P.D_pos.le]
    intro z hz
    simp only [hEq z hz]
  have hJ : (∫ z in (0:ℝ)..P.D, (dchi z)^2*m z) =
      ∫ z in (0:ℝ)..P.D, (dchi z)^2*modeMass P W z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le P.D_pos.le]
    intro z hz
    simp only [hEq z hz]
  rwa [hI,hJ] at he

#print axioms physical_local_cutoff
#print axioms rotated_mass_eq
#print axioms profile_deriv_interior


/-! ## Positive physical mass and phase-gap bounds -/

def howardMass (P : Profile) (c : ℂ) (W : ℝ → ℂ) :=
  modeMass P (physicalG P c W)

def howardGrad (P : Profile) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) :=
  P.rho z*‖physicalG1Closed P c W z‖^2

def howardPotential (P : Profile) (c : ℂ) (z : ℝ) :=
  physicalT P z / (physicalX P c z^2+c.im^2)

theorem gap_norm_sq (P : Profile) (c : ℂ) (z : ℝ) :
    ‖gap P c z‖^2 = physicalX P c z^2+c.im^2 := by
  rw [gap_components,Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]

theorem gap_norm_lower (P : Profile) (c : ℂ) (hc : 0 < c.im) (z : ℝ) :
    c.im ≤ ‖gap P c z‖ := by
  have h := gap_norm_sq P c z
  by_contra! h'
  nlinarith [mul_pos (sub_pos.mpr h') (add_pos_of_pos_of_nonneg hc (norm_nonneg (gap P c z))),
    sq_nonneg (physicalX P c z)]

theorem howard_mass_relation (P : Profile) (c : ℂ) (W : ℝ → ℂ)
    (hc : 0 < c.im) (z : ℝ) :
    modeMass P W z = ‖gap P c z‖*howardMass P c W z := by
  have hq : ‖root (gap P c z)‖^2 = ‖gap P c z‖ := by
    rw [← norm_pow,root_sq]
  have hn := root_ne_zero (gap_ne_zero P c hc z)
  unfold howardMass modeMass physicalG
  rw [norm_div,div_pow,← hq]
  field_simp [norm_ne_zero_iff.mpr hn] <;> ring

set_option maxHeartbeats 2000000 in
theorem physical_mass_identity (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) :
    ContinuousOn (howardMass P c W) (Icc 0 P.D) ∧
    ContinuousOn (howardGrad P c W) (Icc 0 P.D) ∧
    ContinuousOn (howardPotential P c) (Icc 0 P.D) ∧
    (0 < ∫ z in (0:ℝ)..P.D, howardMass P c W z) ∧
    (0 ≤ ∫ z in (0:ℝ)..P.D, howardGrad P c W z) ∧
    ((∫ z in (0:ℝ)..P.D, howardGrad P c W z)+
      k^2*(∫ z in (0:ℝ)..P.D, howardMass P c W z) =
      ∫ z in (0:ℝ)..P.D, howardPotential P c z*howardMass P c W z) := by
  let m := howardMass P c W
  let e := howardGrad P c W
  let V := howardPotential P c
  obtain ⟨hG,hG1,_,hT⟩ := physical_continuous P k c W hm
  have hr := P.rho_smooth.continuousOn
  have hc := hm.2.1
  have hx : ContinuousOn (physicalX P c) (Icc 0 P.D) :=
    P.U_smooth.continuousOn.sub continuousOn_const
  have hmC : ContinuousOn m (Icc 0 P.D) := hr.mul (hG.norm.pow 2)
  have heC : ContinuousOn e (Icc 0 P.D) := hr.mul (hG1.norm.pow 2)
  have hVC : ContinuousOn V (Icc 0 P.D) :=
    hT.div ((hx.pow 2).add continuousOn_const) (fun z _ => ne_of_gt (by positivity))
  have hm0 : ∀ z ∈ Icc 0 P.D, 0 ≤ m z := fun z hz =>
    mul_nonneg (P.rho_pos z hz).le (sq_nonneg _)
  have he0 : ∀ z ∈ Icc 0 P.D, 0 ≤ e z := fun z hz =>
    mul_nonneg (P.rho_pos z hz).le (sq_nonneg _)
  obtain ⟨_,_,z,hz,hn⟩ := transformed_boundary_nontrivial P k c W hm
  have hpos : 0 < ∫ z in (0:ℝ)..P.D, m z := by
    apply intervalIntegral.integral_pos P.D_pos hmC
    · exact fun z hz => hm0 z ⟨hz.1.le,hz.2⟩
    · exact ⟨z,Ioo_subset_Icc_self hz,mul_pos (P.rho_pos z (Ioo_subset_Icc_self hz))
        (sq_pos_of_pos (norm_pos_iff.mpr hn))⟩
  have hepos : 0 ≤ ∫ z in (0:ℝ)..P.D, e z :=
    intervalIntegral.integral_nonneg P.D_pos.le he0
  have hiM : IntervalIntegrable m volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ hmC)
  have hiE : IntervalIntegrable e volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ heC)
  have hid := physical_energy_identity P k c W hm
  have hL : (∫ z in (0:ℝ)..P.D, energyDensity P.rho (physicalT P) (physicalX P c)
      (fun z => (physicalG P c W z).re) (fun z => (physicalG P c W z).im)
      (fun z => (physicalG1Closed P c W z).re) (fun z => (physicalG1Closed P c W z).im) c.im k z) =
      ∫ z in (0:ℝ)..P.D, e z+k^2*m z := by
    apply intervalIntegral.integral_congr
    intro z _
    unfold e m howardGrad howardMass modeMass energyDensity
    dsimp only
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hR : (∫ z in (0:ℝ)..P.D, potentialDensity P.rho (physicalT P) (physicalX P c)
      (fun z => (physicalG P c W z).re) (fun z => (physicalG P c W z).im) c.im z) =
      ∫ z in (0:ℝ)..P.D, V z*m z := by
    apply intervalIntegral.integral_congr
    intro z _
    unfold V m howardPotential howardMass modeMass potentialDensity
    dsimp only
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  dsimp only at hid
  rw [hL,hR,intervalIntegral.integral_add hiE (hiM.const_mul _),
    intervalIntegral.integral_const_mul] at hid
  exact ⟨hmC,heC,hVC,hpos,hepos,hid⟩

theorem interval_growth_bound (D k C E : ℝ) (m V : ℝ → ℝ)
    (hD : 0 < D) (hm : ContinuousOn m (Icc 0 D))
    (hV : ContinuousOn V (Icc 0 D))
    (hm0 : ∀ z ∈ Icc 0 D, 0 ≤ m z)
    (hupper : ∀ z ∈ Icc 0 D, V z ≤ C)
    (hE : 0 ≤ E) (hpos : 0 < ∫ z in (0:ℝ)..D, m z)
    (hid : E+k^2*(∫ z in (0:ℝ)..D, m z) = ∫ z in (0:ℝ)..D, V z*m z) :
    k^2 ≤ C := by
  have hiM : IntervalIntegrable m volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ hm)
  have hiV : IntervalIntegrable (fun z => V z*m z) volume 0 D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hD.le ▸ (hV.mul hm))
  have h := intervalIntegral.integral_mono_on hD.le hiV (hiM.const_mul C)
    (fun z hz => mul_le_mul_of_nonneg_right (hupper z hz) (hm0 z hz))
  rw [intervalIntegral.integral_const_mul,← hid] at h
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) hpos]

set_option maxHeartbeats 2000000 in
theorem uniform_phase_gap (P : Profile) (k M L : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hm : UnstableMode P k c W) (hk : 1 ≤ k) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (hT : ∀ z ∈ Icc 0 P.D, physicalT P z ≤ M)
    (hU : ∀ z ∈ Icc 0 P.D, |P.U z| ≤ L) :
    ∀ z ∈ Icc 0 P.D, ‖gap P c z‖ ≤ 2*L+2*M := by
  obtain ⟨hmC,_,hVC,hpos,hepos,hid⟩ := physical_mass_identity P k c W hm
  have hc := hm.2.1
  have hm0 : ∀ z ∈ Icc 0 P.D, 0 ≤ howardMass P c W z :=
    fun z hz => mul_nonneg (P.rho_pos z hz).le (sq_nonneg _)
  have hG := interval_growth_bound P.D k (M/c.im^2) _ (howardMass P c W) (howardPotential P c)
    P.D_pos hmC hVC hm0 (fun z hz => potential_le _ _ _ _ hc (by linarith) (hT z hz)) hepos hpos hid
  have ha : c.im ≤ M := by
    have h := (le_div_iff₀ (sq_pos_of_pos hc)).1 hG
    have hk2 : 1 ≤ k^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hk2 (sq_nonneg c.im)
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < c.im+M by linarith)]
  have hcr : |c.re| ≤ L+M := by
    by_contra! hn
    let b := |c.re|-L
    have hb : M < b := by dsimp [b]; linarith
    have hb0 : 0 < b := by linarith
    have hupper : ∀ z ∈ Icc 0 P.D, howardPotential P c z ≤ M/b^2 := by
      intro z hz
      have hx : b ≤ |physicalX P c z| := by
        have h := abs_sub_abs_le_abs_sub c.re (P.U z)
        rw [abs_sub_comm] at h
        unfold physicalX
        dsimp [b]
        linarith [hU z hz]
      have hx2 : b^2 ≤ physicalX P c z^2 := by
        have h := mul_le_mul hx hx hb0.le (abs_nonneg _)
        simpa [← pow_two, sq_abs] using h
      unfold howardPotential
      have hden : 0 < physicalX P c z^2+c.im^2 := by positivity
      calc
        _ ≤ M/(physicalX P c z^2+c.im^2) := div_le_div_of_nonneg_right (hT z hz) hden.le
        _ ≤ M/b^2 := div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hb0) (by linarith [sq_nonneg c.im])
    have h := interval_growth_bound P.D k (M/b^2) _ (howardMass P c W) (howardPotential P c)
      P.D_pos hmC hVC hm0 hupper hepos hpos hid
    have hh := (le_div_iff₀ (sq_pos_of_pos hb0)).1 h
    have hk2 : 1 ≤ k^2 := by nlinarith
    have hh2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg b)
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < b+M by linarith)]
  intro z hz
  have hx : |physicalX P c z| ≤ 2*L+M := by
    unfold physicalX
    linarith [abs_sub (P.U z) c.re,hU z hz]
  have hx0 := abs_nonneg (physicalX P c z)
  have hsum : ‖gap P c z‖ ≤ |physicalX P c z|+c.im := by
    have h := gap_norm_sq P c z
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖gap P c z‖+ (|physicalX P c z|+c.im) by positivity),
      sq_abs (physicalX P c z),mul_nonneg hx0 hc.le]
  linarith

#print axioms physical_mass_identity
#print axioms uniform_phase_gap
#print axioms howard_mass_relation


/-! ## Local patch construction and estimates -/

theorem continuous_abs_bound (D : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 D)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z ∈ Icc 0 D, |f z| ≤ L := by
  obtain ⟨L,hL⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) D)).bddAbove_image hf.abs
  exact ⟨max 1 L,le_max_left _ _,fun z hz => (hL ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

def activeSet (P : Profile) (delta : ℝ) : Set ℝ :=
  {z | z ∈ Icc 0 P.D ∧ delta^2/2 ≤ physicalT P z}

theorem activeSet_compact (P : Profile) (delta : ℝ) : IsCompact (activeSet P delta) := by
  have hT : ContinuousOn (physicalT P) (Icc 0 P.D) := by
    exact (((profile_deriv_continuous P).1.pow 2).div_const 4).sub P.N2_cont
  let S := {z : Icc (0:ℝ) P.D | delta^2/2 ≤ physicalT P z}
  letI : CompactSpace (Icc (0:ℝ) P.D) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hS : IsClosed S := isClosed_le continuous_const hT.domRestrict
  have hI := hS.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : Icc (0:ℝ) P.D → ℝ))
  have he : (Subtype.val : Icc (0:ℝ) P.D → ℝ) '' S = activeSet P delta := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · intro hz
      exact ⟨⟨z,hz.1⟩,hz.2,rfl⟩
  rwa [he] at hI

theorem local_exponent_exists (P : Profile) (delta : ℝ) (hd : 0 < delta)
    {x : ℝ} (hx : x ∈ activeSet P delta) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1/2 ∧ residualH P p x = 0 := by
  let u := profileU1 P x
  let n := P.N2 x
  have hn : 0 ≤ n := P.N2_nonneg x hx.1
  have ht : delta^2/2 ≤ u^2/4-n := hx.2
  have hu : 0 < u^2 := by nlinarith [sq_pos_of_pos hd]
  let j := n/u^2
  have hj : 0 ≤ j := div_nonneg hn hu.le
  have hj4 : j < 1/4 := by
    apply (div_lt_iff₀ hu).2
    nlinarith [sq_pos_of_pos hd]
  let s := Real.sqrt (1-4*j)
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hsq : s^2 = 1-4*j := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < s+1 by linarith)]
  let p := (1-s)/2
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp2 : p < 1/2 := by dsimp [p]; linarith
  have hpj : p*(1-p) = j := by dsimp [p]; nlinarith
  refine ⟨p,hp,hp2,?_⟩
  change n-p*(1-p)*u^2 = 0
  rw [hpj]
  dsimp [j]
  have hun : u ≠ 0 := by intro h; simp [h] at hu
  field_simp [hun] <;> ring

structure LocalPatch (P : Profile) (delta x : ℝ) where
  p : ℝ
  p_nonneg : 0 ≤ p
  p_lt : p < 1/2
  bump : ContDiffBump x
  B : ℝ
  B_pos : 1 ≤ B
  B_bound : ∀ z ∈ Icc 0 P.D, |residualB P p z| ≤ B
  H_bound : ∀ z ∈ Icc 0 P.D, bump z ≠ 0 →
    |residualH P p z| ≤ Real.cos (Real.pi*p)*delta^2/4
  L : ℝ
  L_pos : 1 ≤ L
  L_bound : ∀ z ∈ Icc 0 P.D, |deriv (fun y => bump y) z| ≤ L

theorem local_patch_exists (P : Profile) (delta : ℝ) (hd : 0 < delta)
    {x : ℝ} (hx : x ∈ activeSet P delta) :
    Nonempty (LocalPatch P delta x) := by
  obtain ⟨p,hp,hp2,hzero⟩ := local_exponent_exists P delta hd hx
  have hs := sector_cos_positive p hp hp2
  obtain ⟨hB,hH⟩ := residual_continuous P p
  obtain ⟨B,hB1,hBb⟩ := continuous_abs_bound P.D _ hB
  have ht : 0 < Real.cos (Real.pi*p)*delta^2/4 := by positivity
  obtain ⟨r,hr,hnear⟩ := (Metric.continuousWithinAt_iff.mp (hH x hx.1)) _ ht
  let b : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  have hbc : ContDiff ℝ 2 (fun y => b y) := b.contDiff
  have hbd : Continuous (deriv (fun y => b y)) :=
    hbc.continuous_deriv (by norm_num)
  obtain ⟨L,hL1,hLb⟩ := continuous_abs_bound P.D _ hbd.continuousOn
  refine ⟨⟨p,hp,hp2,b,B,hB1,hBb,?_,L,hL1,hLb⟩⟩
  intro z hz hn
  have hmem : z ∈ Function.support b := hn
  rw [b.support_eq] at hmem
  have hdist : dist z x < r := hmem
  have h := hnear hz hdist
  rw [hzero,Real.dist_eq,sub_zero] at h
  exact h.le

def LocalPatch.threshold {P : Profile} {delta x : ℝ} (b : LocalPatch P delta x) : ℝ :=
  4*b.B/(Real.cos (Real.pi*b.p)*delta)

def LocalPatch.constant {P : Profile} {delta x : ℝ} (b : LocalPatch P delta x) (Q : ℝ) : ℝ :=
  4*Q*b.L^2/((Real.cos (Real.pi*b.p))^2*delta)

set_option maxHeartbeats 3000000 in
theorem local_patch_estimate (P : Profile) (delta k Q : ℝ) (c : ℂ) (W : ℝ → ℂ)
    (hd : 0 < delta) (hQ : 0 ≤ Q) (hm : UnstableMode P k c W)
    (hbad : delta ≤ k*c.im)
    (hgap : ∀ z ∈ Icc 0 P.D, ‖gap P c z‖ ≤ Q)
    {x : ℝ} (b : LocalPatch P delta x) (hK : b.threshold ≤ k) :
    k*(∫ z in (0:ℝ)..P.D, (b.bump z)^2*howardMass P c W z) ≤
      b.constant Q*(∫ z in (0:ℝ)..P.D, howardMass P c W z) := by
  let p := b.p
  let sigma := Real.cos (Real.pi*p)
  let chi := fun z => b.bump z
  let dchi := deriv chi
  let m := howardMass P c W
  let w := modeMass P W
  have hk := hm.1
  have hc := hm.2.1
  have hs : 0 < sigma := sector_cos_positive p b.p_nonneg b.p_lt
  have hden : 0 < sigma*delta := mul_pos hs hd
  have hK' : 4*b.B ≤ sigma*delta*k := by
    have h := (div_le_iff₀ hden).1 hK
    linarith
  have hlow : delta/k ≤ c.im := (div_le_iff₀ hk).2 (by linarith)
  have hbc : ContDiff ℝ 2 chi := b.bump.contDiff
  have hdc : Continuous dchi := hbc.continuous_deriv (by norm_num)
  have hlocal := physical_local_cutoff P p k c W hm b.p_nonneg b.p_lt chi dchi
    hbc.continuous.continuousOn hdc.continuousOn
    (fun z _ => (hbc.differentiable (by norm_num) z).hasDerivAt)
    (fun z hz hn => by
      apply local_residual_norm_bound _ _ _ sigma delta k b.B hs hd hk (by linarith [b.B_pos])
      · exact hlow.trans (gap_norm_lower P c hc z)
      · simpa using b.B_bound z (Ioo_subset_Icc_self hz)
      · simpa using b.H_bound z (Ioo_subset_Icc_self hz) hn
      · exact hK')
  obtain ⟨hmC,_,_,_,_,_⟩ := physical_mass_identity P k c W hm
  have hwC : ContinuousOn w (Icc 0 P.D) :=
    P.rho_smooth.continuousOn.mul (hm.2.2.1.continuousOn.norm.pow 2)
  have hm0 : ∀ z ∈ Icc 0 P.D, 0 ≤ m z :=
    fun z hz => mul_nonneg (P.rho_pos z hz).le (sq_nonneg _)
  have hiM : IntervalIntegrable m volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ hmC)
  have hiC : IntervalIntegrable (fun z => (chi z)^2*m z) volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ ((hbc.continuous.continuousOn.pow 2).mul hmC))
  have hiW : IntervalIntegrable (fun z => (chi z)^2*w z) volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ ((hbc.continuous.continuousOn.pow 2).mul hwC))
  have hiD : IntervalIntegrable (fun z => (dchi z)^2*w z) volume 0 P.D :=
    ContinuousOn.intervalIntegrable (uIcc_of_le P.D_pos.le ▸ ((hdc.continuousOn.pow 2).mul hwC))
  have h1 := intervalIntegral.integral_mono_on P.D_pos.le (hiC.const_mul (delta/k)) hiW
    (fun z hz => by
      change delta/k*((chi z)^2*m z) ≤ (chi z)^2*w z
      rw [show w z = ‖gap P c z‖*m z from howard_mass_relation P c W hc z]
      have h := mul_le_mul_of_nonneg_right (hlow.trans (gap_norm_lower P c hc z))
        (mul_nonneg (sq_nonneg (chi z)) (hm0 z hz))
      convert h using 1 <;> ring)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := intervalIntegral.integral_mono_on P.D_pos.le hiD (hiM.const_mul (Q*b.L^2))
    (fun z hz => by
      change (dchi z)^2*w z ≤ (Q*b.L^2)*m z
      rw [show w z = ‖gap P c z‖*m z from howard_mass_relation P c W hc z]
      have ha : (dchi z)^2 ≤ b.L^2 := by
        have h := b.L_bound z hz
        have h' := mul_le_mul h h (abs_nonneg _) (by linarith [b.L_pos])
        simpa [← pow_two, sq_abs] using h'
      have hh := mul_le_mul ha (hgap z hz) (norm_nonneg _) (sq_nonneg b.L)
      have h' := mul_le_mul_of_nonneg_right hh (hm0 z hz)
      convert h' using 1 <;> ring)
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (sigma/2)*k^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2/sigma by positivity)
  have h5 := h3.trans (hlocal.trans h4)
  have hcalc : (sigma/2)*k^2*(delta/k*(∫ z in (0:ℝ)..P.D, (chi z)^2*m z)) =
      (sigma*delta/2)*(k*(∫ z in (0:ℝ)..P.D, (chi z)^2*m z)) := by
    field_simp [ne_of_gt hk] <;> ring
  rw [hcalc] at h5
  have h6 : (sigma*delta/2)*(b.constant Q*(∫ z in (0:ℝ)..P.D, m z)) =
      (2/sigma)*(Q*b.L^2*(∫ z in (0:ℝ)..P.D, m z)) := by
    unfold LocalPatch.constant
    change (sigma*delta/2)*(4*Q*b.L^2/(sigma^2*delta)*(∫ z in (0:ℝ)..P.D, m z)) = _
    field_simp [ne_of_gt hs,ne_of_gt hd] <;> ring
  rw [← h6] at h5
  by_contra! hn
  exact (not_lt_of_ge h5) (mul_lt_mul_of_pos_left hn (by positivity))

#print axioms local_patch_exists
#print axioms local_patch_estimate
#print axioms activeSet_compact


/-! ## End-to-end Howard theorem -/

theorem potential_scaled_bound (P : Profile) (c : ℂ) (k delta M : ℝ) (z : ℝ)
    (hc : 0 < c.im) (hk : 0 < k) (hd : 0 < delta) (hM : 0 ≤ M)
    (hbad : delta ≤ k*c.im) (hT : physicalT P z ≤ M) :
    howardPotential P c z ≤ (M/delta^2)*k^2 := by
  have h := potential_le (physicalX P c z) c.im (physicalT P z) M hc hM hT
  apply h.trans
  have ha := sq_pos_of_pos hc
  have hd2 := sq_pos_of_pos hd
  have hsq : delta^2 ≤ (k*c.im)^2 := by
    have hh := mul_le_mul hbad hbad hd.le (mul_nonneg hk.le hc.le)
    simpa [pow_two] using hh
  apply (div_le_iff₀ ha).2
  have hh := mul_le_mul_of_nonneg_left hsq hM
  have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hM hd2.le)
  have he : M/delta^2*delta^2 = M := by field_simp [ne_of_gt hd]
  rw [he] at hmul
  calc
    M ≤ (M/delta^2)*(k*c.im)^2 := hmul
    _ = (M/delta^2)*k^2*c.im^2 := by ring
  
set_option maxHeartbeats 6000000 in
/-- Howard's conjecture for the classical finite-interval Taylor–Goldstein model.
The proof uses no conditional spectral or compactness hypotheses. -/
theorem howard_end_to_end (P : Profile) : HowardStatement P := by
  classical
  intro delta hd
  have hTcont : ContinuousOn (physicalT P) (Icc 0 P.D) :=
    (((profile_deriv_continuous P).1.pow 2).div_const 4).sub P.N2_cont
  obtain ⟨M,hM,hMb⟩ := continuous_abs_bound P.D _ hTcont
  obtain ⟨L,hL,hLb⟩ := continuous_abs_bound P.D _ P.U_smooth.continuousOn
  have hTb : ∀ z ∈ Icc 0 P.D, physicalT P z ≤ M :=
    fun z hz => (le_abs_self _).trans (hMb z hz)
  let Q := 2*L+2*M
  let C := M/delta^2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hC : 0 ≤ C := div_nonneg (by linarith) (sq_nonneg _)
  let S := activeSet P delta
  let b : (x : S) → LocalPatch P delta x :=
    fun x => Classical.choice (local_patch_exists P delta hd x.property)
  let O : S → Set ℝ := fun x => Metric.ball (x:ℝ) (b x).bump.rIn
  have hO : ∀ x : S, IsOpen (O x) := fun _ => Metric.isOpen_ball
  have hcover : S ⊆ ⋃ x : S, O x := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    change dist x x < (b ⟨x,hx⟩).bump.rIn
    rw [dist_self]
    exact (b ⟨x,hx⟩).bump.rIn_pos
  obtain ⟨s,hs⟩ := (activeSet_compact P delta).elim_finite_subcover O hO hcover
  let chi : S → ℝ → ℝ := fun x z => (b x).bump z
  let B : S → ℝ := fun x => (b x).constant Q
  let T : S → ℝ := fun x => (b x).threshold
  have hT0 : ∀ x : S, 0 ≤ T x := by
    intro x
    unfold T LocalPatch.threshold
    have hh := sector_cos_positive (b x).p (b x).p_nonneg (b x).p_lt
    exact div_nonneg (by linarith [(b x).B_pos]) (mul_nonneg hh.le hd.le)
  have hB0 : ∀ x : S, 0 ≤ B x := by
    intro x
    unfold B LocalPatch.constant
    positivity
  have hsumT : 0 ≤ ∑ x ∈ s, T x := Finset.sum_nonneg (fun x _ => hT0 x)
  have hsumB : 0 ≤ ∑ x ∈ s, B x := Finset.sum_nonneg (fun x _ => hB0 x)
  let K := 1+(∑ x ∈ s, T x)+2*C*(∑ x ∈ s, B x)
  have hK1 : 1 ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC hsumB]
  have hKbig : 2*C*(∑ x ∈ s, B x) < K := by dsimp [K]; linarith
  refine ⟨K,?_⟩
  intro k hk c W hm
  by_contra! hbad
  have hk1 := hK1.trans hk
  have hgap := uniform_phase_gap P k M L c W hm hk1 hM (by linarith) hTb hLb
  have hkpos := hm.1
  have hc := hm.2.1
  obtain ⟨hmC,_,hVC,hpos,hepos,hid⟩ := physical_mass_identity P k c W hm
  have hchi : ∀ x ∈ s, ContinuousOn (chi x) (Icc 0 P.D) :=
    fun x _ => (b x).bump.continuous.continuousOn
  have hV : ∀ z ∈ Ioo 0 P.D, howardPotential P c z ≤
      k^2/2+C*k^2*(∑ x ∈ s, (chi x z)^2) := by
    intro z hz
    have hz' := Ioo_subset_Icc_self hz
    by_cases hactive : z ∈ S
    · have hzO := hs hactive
      obtain ⟨x,hx⟩ := mem_iUnion.mp hzO
      obtain ⟨hxs,hzx⟩ := mem_iUnion.mp hx
      have hone : chi x z = 1 :=
        (b x).bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hzx)
      have hsum : 1 ≤ ∑ y ∈ s, (chi y z)^2 := by
        have h := Finset.single_le_sum (f := fun y => (chi y z)^2)
          (fun y _ => sq_nonneg (chi y z)) hxs
        simpa [hone] using h
      have h := potential_scaled_bound P c k delta M z hc hkpos hd (by linarith) hbad (hTb z hz')
      have hh := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (sq_nonneg k))
      change howardPotential P c z ≤ k^2/2+C*k^2*(∑ x ∈ s, (chi x z)^2)
      nlinarith [sq_nonneg k]
    · have ht : physicalT P z ≤ delta^2/2 := by
        by_contra! hn
        exact hactive ⟨hz',hn.le⟩
      have h := potential_scaled_bound P c k delta (delta^2/2) z hc hkpos hd (by positivity) hbad ht
      have h' : delta^2/2/delta^2*k^2 = k^2/2 := by
        field_simp [ne_of_gt hd] <;> ring
      rw [h'] at h
      have hsum : 0 ≤ ∑ x ∈ s, (chi x z)^2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg k)) hsum]
  have hlocal : ∀ x ∈ s, k*(∫ z in (0:ℝ)..P.D, (chi x z)^2*howardMass P c W z) ≤
      B x*(∫ z in (0:ℝ)..P.D, howardMass P c W z) := by
    intro x hx
    have h := Finset.single_le_sum (f := T) (fun y _ => hT0 y) hx
    have hth : (b x).threshold ≤ k := by
      change T x ≤ k
      have h' : (∑ y ∈ s, T y) ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC hsumB]
      exact h.trans (h'.trans hk)
    exact local_patch_estimate P delta k Q c W hd hQ hm hbad hgap (b x) hth
  have hbound := finite_cutoff_assembly s P.D k C
    (∫ z in (0:ℝ)..P.D, howardGrad P c W z)
    (howardMass P c W) (howardPotential P c) chi B P.D_pos hkpos hC hepos
    hmC (hVC.mul hmC)
    (fun z hz => mul_nonneg (P.rho_pos z (Ioo_subset_Icc_self hz)).le (sq_nonneg _))
    hpos hchi hV hid hlocal
  exact (not_lt_of_ge hbound) (hKbig.trans_le hk)

#print axioms howard_end_to_end

#print axioms local_residual_norm_bound

#print axioms physical_power_flux_interior

#print axioms finite_cutoff_assembly

#print axioms cross_term_bound
#print axioms cutoff_flux_pointwise
#print axioms local_cutoff_energy

#print axioms physical_energy_identity

#print axioms physical_flux_interior

#print axioms howardCoefficient_im
#print axioms howard_flux_from_jets
#print axioms transformed_boundary_nontrivial

#print axioms root_hasDerivAt
#print axioms root_second_deriv
#print axioms quotient_first_jet
#print axioms quotient_second_jet
#print axioms original_to_howard_jet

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
