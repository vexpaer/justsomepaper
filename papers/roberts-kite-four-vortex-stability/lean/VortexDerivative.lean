module

public import KiteDynamics

@[expose] public section

namespace KiteDynamics
open Finset

noncomputable section

/-- The straight-line variation of the original configuration. -/
def affineVariation {n : ℕ} (z w : Configuration n) (t : ℝ) : Configuration n :=
  fun i => ((z i).1+t*(w i).1, (z i).2+t*(w i).2)

/-- The two entries in the differentiated reciprocal-distance kernel.
The diagonal contribution is zero, as in the original velocity. -/
def pairDerivative {n : ℕ} (z w : Configuration n) (i j : Fin n) : ℝ × ℝ :=
  let a := (z i).1-(z j).1
  let b := (z i).2-(z j).2
  let u := (w i).1-(w j).1
  let v := (w i).2-(w j).2
  let re := (a*a-b*b)/(a*a+b*b)^2
  let im := 2*a*b/(a*a+b*b)^2
  (im*u-re*v,-(re*u+im*v))

private theorem hasDerivAt_affine_zero (a u : ℝ) :
    HasDerivAt (fun t : ℝ => a+t*u) u 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const u)
  change HasDerivAt (fun t : ℝ => a+t*u) (0+1*u) 0 at h
  simpa only [zero_add,one_mul] using h

private theorem planar_pair_derivative {a b u v : ℝ} (h : a^2+b^2 ≠ 0) :
    HasDerivAt (fun t : ℝ => -(b+t*v)/((a+t*u)^2+(b+t*v)^2))
      (2*a*b/((a*a+b*b)^2)*u-(a*a-b*b)/((a*a+b*b)^2)*v) 0 ∧
    HasDerivAt (fun t : ℝ => (a+t*u)/((a+t*u)^2+(b+t*v)^2))
      (-((a*a-b*b)/((a*a+b*b)^2)*u+2*a*b/((a*a+b*b)^2)*v)) 0 := by
  have ha := hasDerivAt_affine_zero a u
  have hb := hasDerivAt_affine_zero b v
  have hd : HasDerivAt (fun t : ℝ => (a+t*u)^2+(b+t*v)^2) (2*a*u+2*b*v) 0 := by
    have h := (ha.pow 2).add (hb.pow 2)
    change HasDerivAt (fun t : ℝ => (a+t*u)^2+(b+t*v)^2) _ 0 at h
    simpa using h
  have hd₀ : (fun t : ℝ => (a+t*u)^2+(b+t*v)^2) 0 ≠ 0 := by simpa using h
  have hbn := hb.neg
  change HasDerivAt (fun t : ℝ => -(b+t*v)) (-v) 0 at hbn
  constructor
  · convert hbn.div hd hd₀ using 1
    simp only [zero_mul, add_zero, ← pow_two]
    field_simp [h]
    ring
  · convert ha.div hd hd₀ using 1
    simp only [zero_mul, add_zero, ← pow_two]
    field_simp [h]
    ring

/-- Exact directional derivative of the original vortex pair field, including
the self-interaction entry (identically zero). -/
theorem affine_pair_hasDerivAt {n : ℕ} {z : Configuration n}
    (hz : CollisionFree z) (w : Configuration n) (i j : Fin n) :
    HasDerivAt (fun t => pairX (affineVariation z w t) i j) (pairDerivative z w i j).1 0 ∧
    HasDerivAt (fun t => pairY (affineVariation z w t) i j) (pairDerivative z w i j).2 0 := by
  by_cases he : i = j
  · subst j
    simp only [pairX,pairY,pairDerivative,distanceSq,sub_self,neg_zero,zero_div,mul_zero,add_zero]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · let a := (z i).1-(z j).1
    let b := (z i).2-(z j).2
    let u := (w i).1-(w j).1
    let v := (w i).2-(w j).2
    have hn : a^2+b^2 ≠ 0 := by
      intro h0
      have ha : a = 0 := by nlinarith only [h0,sq_nonneg a,sq_nonneg b]
      have hb : b = 0 := by nlinarith only [h0,sq_nonneg a,sq_nonneg b]
      exact he (hz (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)))
    have hX (t : ℝ) : (affineVariation z w t i).1-(affineVariation z w t j).1 = a+t*u := by
      unfold affineVariation a u
      dsimp
      ring
    have hY (t : ℝ) : (affineVariation z w t i).2-(affineVariation z w t j).2 = b+t*v := by
      unfold affineVariation b v
      dsimp
      ring
    have h := planar_pair_derivative (u := u) (v := v) hn
    simpa only [pairX,pairY,distanceSq,hX,hY,pairDerivative,a,b,u,v] using h

/-- Taking a finite circulation-weighted sum gives the true ODE velocity
derivative. This precedes, and does not assume, the rotating-gauge reduction. -/
theorem affine_velocity_hasDerivAt {n : ℕ} (γ : Fin n → ℝ) {z : Configuration n}
    (hz : CollisionFree z) (w : Configuration n) (i : Fin n) :
    HasDerivAt (fun t => (velocity γ (affineVariation z w t) i).1)
      (∑ j, γ j * (pairDerivative z w i j).1) 0 ∧
    HasDerivAt (fun t => (velocity γ (affineVariation z w t) i).2)
      (∑ j, γ j * (pairDerivative z w i j).2) 0 := by
  unfold velocity
  constructor
  · exact HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ =>
      (affine_pair_hasDerivAt hz w i j).1.const_mul (γ j)
  · exact HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ =>
      (affine_pair_hasDerivAt hz w i j).2.const_mul (γ j)

/-- The same physical derivative along any componentwise differentiable
configuration path. Its dependence is only on the position and tangent. -/
theorem path_velocity_hasDerivAt {n : ℕ} (γ : Fin n → ℝ)
    {z : ℝ → Configuration n} (hz : CollisionFree (z 0)) {w : Configuration n}
    (hw : ∀ j, HasDerivAt (fun t => (z t j).1) (w j).1 0 ∧
      HasDerivAt (fun t => (z t j).2) (w j).2 0) (i : Fin n) :
    HasDerivAt (fun t => (velocity γ (z t) i).1)
      (∑ j, γ j * (pairDerivative (z 0) w i j).1) 0 ∧
    HasDerivAt (fun t => (velocity γ (z t) i).2)
      (∑ j, γ j * (pairDerivative (z 0) w i j).2) 0 := by
  have hp (j : Fin n) :
      HasDerivAt (fun t => pairX (z t) i j) (pairDerivative (z 0) w i j).1 0 ∧
      HasDerivAt (fun t => pairY (z t) i j) (pairDerivative (z 0) w i j).2 0 := by
    by_cases he : i = j
    · subst j
      simp only [pairX,pairY,pairDerivative,distanceSq,sub_self,neg_zero,zero_div,mul_zero,add_zero]
      exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
    · let a (t : ℝ) := (z t i).1-(z t j).1
      let b (t : ℝ) := (z t i).2-(z t j).2
      let u := (w i).1-(w j).1
      let v := (w i).2-(w j).2
      have ha : HasDerivAt a u 0 := (hw i).1.sub (hw j).1
      have hb : HasDerivAt b v 0 := (hw i).2.sub (hw j).2
      have hn : a 0 ^ 2 + b 0 ^ 2 ≠ 0 := by
        intro h0
        have ha₀ : a 0 = 0 := by nlinarith only [h0,sq_nonneg (a 0),sq_nonneg (b 0)]
        have hb₀ : b 0 = 0 := by nlinarith only [h0,sq_nonneg (a 0),sq_nonneg (b 0)]
        exact he (hz (Prod.ext (sub_eq_zero.mp ha₀) (sub_eq_zero.mp hb₀)))
      have hd : HasDerivAt (fun t => a t ^ 2 + b t ^ 2)
          (2*a 0*u+2*b 0*v) 0 := by
        have H := (ha.pow 2).add (hb.pow 2)
        change HasDerivAt (fun t => a t ^ 2 + b t ^ 2) _ 0 at H
        simpa using H
      have hn₀ : (fun t => a t ^ 2 + b t ^ 2) 0 ≠ 0 := hn
      constructor
      · have h := hb.neg.div hd hn₀
        change HasDerivAt (fun t => -(b t)/(a t^2+b t^2)) _ 0
        convert h using 1
        change 2*a 0*b 0/(a 0*a 0+b 0*b 0)^2*u -
          (a 0*a 0-b 0*b 0)/(a 0*a 0+b 0*b 0)^2*v =
          (-v*(a 0^2+b 0^2)-(-b 0)*(2*a 0*u+2*b 0*v))/(a 0^2+b 0^2)^2
        simp only [← pow_two (a 0), ← pow_two (b 0)]
        field_simp [hn]
        ring
      · have h := ha.div hd hn₀
        change HasDerivAt (fun t => a t/(a t^2+b t^2)) _ 0
        convert h using 1
        change -((a 0*a 0-b 0*b 0)/(a 0*a 0+b 0*b 0)^2*u +
          2*a 0*b 0/(a 0*a 0+b 0*b 0)^2*v) =
          (u*(a 0^2+b 0^2)-a 0*(2*a 0*u+2*b 0*v))/(a 0^2+b 0^2)^2
        simp only [← pow_two (a 0), ← pow_two (b 0)]
        field_simp [hn]
        ring
  unfold velocity
  exact ⟨HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ => (hp j).1.const_mul (γ j),
    HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ => (hp j).2.const_mul (γ j)⟩

end

end KiteDynamics
