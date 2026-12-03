module

public import VortexDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace KiteDynamics
open Finset

noncomputable section

/-- The position of the base vortices is expressed relative to their midpoint.
The base has been rotated to the horizontal axis. -/
def gaugeChart (q x X y Y : ℝ) : Configuration 4 :=
  ![(-q, 0), (q, 0), (x, y), (X, Y)]

/-- Instantaneous angular speed of the base line in the horizontal chart. -/
def gaugeSpin (q : ℝ) (b₀ b₁ : ℝ) : ℝ := (b₁-b₀)/(2*q)

/-- Velocity of a point in the translating, rotating base-line frame.
The angular subtraction uses J(x,y)=(-y,x). -/
def gaugeRelativeVelocity (q : ℝ) (v : Fin 4 → ℝ × ℝ) (p : ℝ × ℝ)
    (i : Fin 4) : ℝ × ℝ :=
  ((v i).1 - ((v 0).1 + (v 1).1)/2 + gaugeSpin q (v 0).2 (v 1).2 * p.2,
   (v i).2 - ((v 0).2 + (v 1).2)/2 - gaugeSpin q (v 0).2 (v 1).2 * p.1)

/-- The actual rational vortex field evaluated in this frame, with no
fixed-impulse relation imposed on the half-width in this definition. -/
def gaugeVelocity (γ : Fin 4 → ℝ) (q x X y Y : ℝ) (i : Fin 4) : ℝ × ℝ :=
  let z := gaugeChart q x X y Y
  gaugeRelativeVelocity q (velocity γ z) (z i) i

/-- The spin formula is forced by making the transformed relative vertical
velocity of the two base vortices zero. -/
theorem gauge_spin_unique {q : ℝ} (hq : q ≠ 0) (v : Fin 4 → ℝ × ℝ) (a : ℝ) :
    (v 1).2 - a*q = (v 0).2 - a*(-q) ↔ a = gaugeSpin q (v 0).2 (v 1).2 := by
  unfold gaugeSpin
  have h2 : (2:ℝ)*q ≠ 0 := mul_ne_zero (by norm_num) hq
  rw [eq_div_iff h2]
  constructor <;> intro h <;> linarith

/-- The base-line rotation derivative, including the derivative of its length.
The normalization q(0)=1 avoids division by a base-length factor. -/
theorem gauge_spin_hasDerivAt {q b₀ b₁ : ℝ → ℝ} {dq d₀ d₁ : ℝ}
    (hq : HasDerivAt q dq 0) (hq₀ : q 0 = 1)
    (h₀ : HasDerivAt b₀ d₀ 0) (h₁ : HasDerivAt b₁ d₁ 0) :
    HasDerivAt (fun t => gaugeSpin (q t) (b₀ t) (b₁ t))
      ((d₁-d₀)/2 - gaugeSpin (q 0) (b₀ 0) (b₁ 0)*dq) 0 := by
  have hd : (fun t => 2*q t) 0 ≠ 0 := by simp [hq₀]
  have H := (h₁.sub h₀).div (hq.const_mul 2) hd
  unfold gaugeSpin
  convert H using 1
  change (d₁-d₀)/2-(b₁ 0-b₀ 0)/(2*q 0)*dq =
    ((d₁-d₀)*(2*q 0)-(b₁ 0-b₀ 0)*(2*dq))/(2*q 0)^2
  rw [hq₀]
  ring

/-- Differentiate the frame subtraction for arbitrary differentiable paths.
This is a chain/product rule and does not assume spectral properties. -/
theorem gauge_relative_hasDerivAt
    {q : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    {dq : ℝ} {dv : Fin 4 → ℝ × ℝ} {dp : ℝ × ℝ} (i : Fin 4)
    (hq : HasDerivAt q dq 0) (hq₀ : q 0 = 1)
    (hv : ∀ j, HasDerivAt (fun t => (v t j).1) (dv j).1 0 ∧
      HasDerivAt (fun t => (v t j).2) (dv j).2 0)
    (hpx : HasDerivAt (fun t => (p t).1) dp.1 0)
    (hpy : HasDerivAt (fun t => (p t).2) dp.2 0) :
    let ω := gaugeSpin (q 0) (v 0 0).2 (v 0 1).2
    let dω := ((dv 1).2-(dv 0).2)/2-ω*dq
    HasDerivAt (fun t => (gaugeRelativeVelocity (q t) (v t) (p t) i).1)
      ((dv i).1-((dv 0).1+(dv 1).1)/2+ω*dp.2+dω*(p 0).2) 0 ∧
    HasDerivAt (fun t => (gaugeRelativeVelocity (q t) (v t) (p t) i).2)
      ((dv i).2-((dv 0).2+(dv 1).2)/2-ω*dp.1-dω*(p 0).1) 0 := by
  dsimp only
  have hs := gauge_spin_hasDerivAt hq hq₀ (hv 0).2 (hv 1).2
  have hx := (hv i).1.sub (((hv 0).1.add (hv 1).1).div_const 2)
  have hy := (hv i).2.sub (((hv 0).2.add (hv 1).2).div_const 2)
  constructor
  · convert hx.add (hs.mul hpy) using 1 <;> try rfl
    ring
  · convert hy.sub (hs.mul hpx) using 1 <;> try rfl
    ring

/-- The derivative of fixed-impulse half-width, written directly using
the entries of the translated quadratic form. -/
theorem gauge_fixed_impulse_width_slope
    {q x X y Y : ℝ → ℝ} {dq dx dX dy dY g₁₁ g₁₂ g₂₂ k l I : ℝ}
    (hq : HasDerivAt q dq 0) (hq₀ : q 0 = 1)
    (hx : HasDerivAt x dx 0) (hX : HasDerivAt X dX 0)
    (hy : HasDerivAt y dy 0) (hY : HasDerivAt Y dY 0)
    (hx₀ : x 0 = 0) (hX₀ : X 0 = 0) (hy₀ : y 0 = -k) (hY₀ : Y 0 = l)
    (hI : ∀ᶠ t in nhds (0 : ℝ), 2*(q t)^2 +
      (g₁₁*((x t)^2+(y t)^2) + 2*g₁₂*(x t*X t+y t*Y t) +
        g₂₂*((X t)^2+(Y t)^2)) = I) :
    dq = ((g₁₁*k-g₁₂*l)*dy+(g₁₂*k-g₂₂*l)*dY)/2 := by
  let F (t : ℝ) := 2*(q t)^2 +
    (g₁₁*((x t)^2+(y t)^2) + 2*g₁₂*(x t*X t+y t*Y t) +
      g₂₂*((X t)^2+(Y t)^2))
  have H := ((hq.pow 2).const_mul 2).add
    (((((hx.pow 2).add (hy.pow 2)).const_mul g₁₁).add
      (((hx.mul hX).add (hy.mul hY)).const_mul (2*g₁₂))).add
      (((hX.pow 2).add (hY.pow 2)).const_mul g₂₂))
  change HasDerivAt F _ 0 at H
  have HH := (hasDerivAt_const (0:ℝ) I).congr_of_eventuallyEq hI
  have h := H.unique HH
  simp only [hq₀, hx₀, hX₀, hy₀, hY₀, Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
  ring_nf at h ⊢
  linarith

/-- Tangent of the horizontal chart along a differentiable path. -/
theorem gauge_chart_hasDerivAt
    {q x X y Y : ℝ → ℝ} {dq dx dX dy dY : ℝ}
    (hq : HasDerivAt q dq 0) (hx : HasDerivAt x dx 0) (hX : HasDerivAt X dX 0)
    (hy : HasDerivAt y dy 0) (hY : HasDerivAt Y dY 0) (j : Fin 4) :
    HasDerivAt (fun t => (gaugeChart (q t) (x t) (X t) (y t) (Y t) j).1)
      (gaugeChart dq dx dX dy dY j).1 0 ∧
    HasDerivAt (fun t => (gaugeChart (q t) (x t) (X t) (y t) (Y t) j).2)
      (gaugeChart dq dx dX dy dY j).2 0 := by
  fin_cases j
  · exact ⟨hq.neg, hasDerivAt_const _ _⟩
  · exact ⟨hq, hasDerivAt_const _ _⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hX, hY⟩

/-- Directional derivative of the *original* vortex velocity in the
instantaneous rotating gauge. The angular-velocity and midpoint terms are
derived from the physical field, not supplied as free derivatives. -/
theorem gauge_velocity_hasDerivAt
    (γ : Fin 4 → ℝ) {q x X y Y : ℝ → ℝ} {dq dx dX dy dY : ℝ}
    (hq : HasDerivAt q dq 0) (hq₀ : q 0 = 1)
    (hx : HasDerivAt x dx 0) (hX : HasDerivAt X dX 0)
    (hy : HasDerivAt y dy 0) (hY : HasDerivAt Y dY 0)
    (hz : CollisionFree (gaugeChart (q 0) (x 0) (X 0) (y 0) (Y 0))) (i : Fin 4) :
    let z := gaugeChart (q 0) (x 0) (X 0) (y 0) (Y 0)
    let w := gaugeChart dq dx dX dy dY
    let D (r : Fin 4) : ℝ × ℝ :=
      (∑ j, γ j * (pairDerivative z w r j).1, ∑ j, γ j * (pairDerivative z w r j).2)
    let v := velocity γ z
    let ω := gaugeSpin (q 0) (v 0).2 (v 1).2
    let dω := ((D 1).2-(D 0).2)/2 - ω*dq
    HasDerivAt (fun t => (gaugeVelocity γ (q t) (x t) (X t) (y t) (Y t) i).1)
      ((D i).1-((D 0).1+(D 1).1)/2+ω*(w i).2+dω*(z i).2) 0 ∧
    HasDerivAt (fun t => (gaugeVelocity γ (q t) (x t) (X t) (y t) (Y t) i).2)
      ((D i).2-((D 0).2+(D 1).2)/2-ω*(w i).1-dω*(z i).1) 0 := by
  have hchart := gauge_chart_hasDerivAt hq hx hX hy hY
  let Z (t : ℝ) := gaugeChart (q t) (x t) (X t) (y t) (Y t)
  let w := gaugeChart dq dx dX dy dY
  let D (r : Fin 4) : ℝ × ℝ :=
    (∑ j, γ j * (pairDerivative (Z 0) w r j).1, ∑ j, γ j * (pairDerivative (Z 0) w r j).2)
  exact gauge_relative_hasDerivAt (v := fun t => velocity γ (Z t)) (dv := D)
    (p := fun t => Z t i) (dp := w i) i hq hq₀
    (fun j => path_velocity_hasDerivAt γ hz hchart j) (hchart i).1 (hchart i).2

/-- Quadratic part of the angular impulse after translating to its center. -/
def gaugeImpulseShape (g₁₁ g₁₂ g₂₂ x X y Y : ℝ) : ℝ :=
  g₁₁*(x^2+y^2)+2*g₁₂*(x*X+y*Y)+g₂₂*(X^2+Y^2)

/-- Positive branch of the fixed-impulse half-width normalized to one at
the reference shape. -/
def gaugeFixedWidth (g₁₁ g₁₂ g₂₂ k l x X y Y : ℝ) : ℝ :=
  Real.sqrt (1-(gaugeImpulseShape g₁₁ g₁₂ g₂₂ x X y Y -
    gaugeImpulseShape g₁₁ g₁₂ g₂₂ 0 0 (-k) l)/2)

theorem gauge_fixed_width_path {g₁₁ g₁₂ g₂₂ k l dx dX dy dY : ℝ} :
    HasDerivAt (fun t : ℝ =>
      gaugeFixedWidth g₁₁ g₁₂ g₂₂ k l (t*dx) (t*dX) (-k+t*dy) (l+t*dY))
      (((g₁₁*k-g₁₂*l)*dy+(g₁₂*k-g₂₂*l)*dY)/2) 0 := by
  have hx (a : ℝ) : HasDerivAt (fun t : ℝ => t*a) a 0 := by
    have H := (hasDerivAt_id (0:ℝ)).mul_const a
    change HasDerivAt (fun t : ℝ => t*a) (1*a) 0 at H
    simpa only [one_mul] using H
  have hy (b a : ℝ) : HasDerivAt (fun t : ℝ => b+t*a) a 0 := by
    have H := (hasDerivAt_const (0:ℝ) b).add (hx a)
    change HasDerivAt (fun t : ℝ => b+t*a) (0+a) 0 at H
    simpa only [zero_add] using H
  have H := ((((hx dx).pow 2).add ((hy (-k) dy).pow 2)).const_mul g₁₁).add
    ((((hx dx).mul (hx dX)).add ((hy (-k) dy).mul (hy l dY))).const_mul (2*g₁₂)) |>.add
    ((((hx dX).pow 2).add ((hy l dY).pow 2)).const_mul g₂₂)
  let Q := gaugeImpulseShape g₁₁ g₁₂ g₂₂ 0 0 (-k) l
  let R (t : ℝ) := 1-(gaugeImpulseShape g₁₁ g₁₂ g₂₂ (t*dx) (t*dX)
    (-k+t*dy) (l+t*dY)-Q)/2
  have hr : R 0 = 1 := by simp [R, Q]
  have hd := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((H.sub_const Q).div_const 2)
  have hroot := (Real.hasDerivAt_sqrt (x := R 0) (by rw [hr]; norm_num)).comp 0 hd
  unfold gaugeFixedWidth
  convert hroot using 1
  · rfl
  · rw [hr]
    simp only [Real.sqrt_one, zero_mul, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring



/-- Center of circulation in the midpoint chart when the total strength is
nonzero. -/
def gaugeCentroid (m x X y Y : ℝ) : ℝ × ℝ :=
  ((x+m*X)/(m+3), (y+m*Y)/(m+3))

/-- The fixed-impulse section uses the actual conserved vortex impulse,
rather than an independent quadratic model. -/
theorem gauge_centered_angularImpulse (m q x X y Y : ℝ) (hm : m+3 ≠ 0) :
    angularImpulse (fourCirculations m) (gaugeCentroid m x X y Y)
      (gaugeChart q x X y Y) =
    2*q^2 + gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3)) x X y Y := by
  simp [angularImpulse, fourCirculations, gaugeCentroid, gaugeChart, gaugeImpulseShape,
    Fin.sum_univ_succ]
  field_simp [hm]
  ring

/-- The C1 chart's fixed-impulse width, using the three entries of the
physical reduced quadratic form. -/
def c1FixedWidth (m k l x X y Y : ℝ) : ℝ :=
  gaugeFixedWidth ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3)) k l x X y Y

theorem c1_base_spin (m k l : ℝ) :
    gaugeSpin 1 (velocity (fourCirculations m) (kite k l) 0).2
      (velocity (fourCirculations m) (kite k l) 1).2 = kiteOmega m k l := by
  norm_num [gaugeSpin, velocity, Fin.sum_univ_succ, fourCirculations, pairY,
    distanceSq, kite, kiteOmega]
  ring

/-- The two physical velocity derivatives on a straight direction of the
four-dimensional C1 section, with the positive square-root width inserted.
The rank-one correction in dω is inherited from the moving base line. -/
theorem c1_fixed_section_hasDerivAt (m k l dx dX dy dY : ℝ)
    (hz : CollisionFree (kite k l)) (i : Fin 4) :
    let q (t : ℝ) := c1FixedWidth m k l (t*dx) (t*dX) (-k+t*dy) (l+t*dY)
    let dq := ((((m+2)/(m+3))*k-(-m/(m+3))*l)*dy +
      ((-m/(m+3))*k-(3*m/(m+3))*l)*dY)/2
    let w := gaugeChart dq dx dX dy dY
    let D (r : Fin 4) : ℝ × ℝ :=
      (∑ j, fourCirculations m j * (pairDerivative (kite k l) w r j).1,
       ∑ j, fourCirculations m j * (pairDerivative (kite k l) w r j).2)
    let ω := kiteOmega m k l
    let dω := ((D 1).2-(D 0).2)/2 - ω*dq
    HasDerivAt (fun t => (gaugeVelocity (fourCirculations m) (q t)
      (t*dx) (t*dX) (-k+t*dy) (l+t*dY) i).1)
      ((D i).1-((D 0).1+(D 1).1)/2+ω*(w i).2+dω*(kite k l i).2) 0 ∧
    HasDerivAt (fun t => (gaugeVelocity (fourCirculations m) (q t)
      (t*dx) (t*dX) (-k+t*dy) (l+t*dY) i).2)
      ((D i).2-((D 0).2+(D 1).2)/2-ω*(w i).1-dω*(kite k l i).1) 0 := by
  dsimp only
  let q (t : ℝ) := c1FixedWidth m k l (t*dx) (t*dX) (-k+t*dy) (l+t*dY)
  have hq : q 0 = 1 := by simp [q, c1FixedWidth, gaugeFixedWidth]
  have hbase : gaugeChart (q 0) (0*dx) (0*dX) (-k+0*dy) (l+0*dY) = kite k l := by
    simp only [hq, zero_mul, add_zero]
    rfl
  have hd (a : ℝ) : HasDerivAt (fun t : ℝ => t*a) a 0 := by
    have H := (hasDerivAt_id (0:ℝ)).mul_const a
    change HasDerivAt (fun t : ℝ => t*a) (1*a) 0 at H
    simpa only [one_mul] using H
  have hd' (b a : ℝ) : HasDerivAt (fun t : ℝ => b+t*a) a 0 := by
    have H := (hasDerivAt_const (0:ℝ) b).add (hd a)
    change HasDerivAt (fun t : ℝ => b+t*a) (0+a) 0 at H
    simpa only [zero_add] using H
  have h := gauge_velocity_hasDerivAt (fourCirculations m) (q := q)
    (gauge_fixed_width_path (g₁₁ := (m+2)/(m+3)) (g₁₂ := -m/(m+3)) (g₂₂ := 3*m/(m+3))
      (k := k) (l := l) (dx := dx) (dX := dX) (dy := dy) (dY := dY)) hq
    (hd dx) (hd dX) (hd' (-k) dy) (hd' l dY) (by rwa [hbase]) i
  dsimp only at h
  rw [hbase, hq, c1_base_spin] at h
  exact h


end
end KiteDynamics
