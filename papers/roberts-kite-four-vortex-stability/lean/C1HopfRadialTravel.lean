import C1HopfRegularIntegrals
import C1HopfPoleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KiteDynamics

open Real Set
open scoped Topology ContDiff

/-- A single phase parametrizes both legs of radial travel. -/
noncomputable def c1_hopf_travel_u (y z t : ℝ) : ℝ :=
  y * cos t ^ 2 + z * sin t ^ 2

noncomputable def c1_hopf_travel_v (y z t : ℝ) : ℝ :=
  2 * (z-y) * sin t * cos t

theorem c1_hopf_travel_u_bounds {y z : ℝ} (hyz : y ≤ z) (t : ℝ) :
    y ≤ c1_hopf_travel_u y z t ∧ c1_hopf_travel_u y z t ≤ z := by
  unfold c1_hopf_travel_u
  have h₁ := mul_nonneg (sub_nonneg.mpr hyz) (sq_nonneg (sin t))
  have h₂ := mul_nonneg (sub_nonneg.mpr hyz) (sq_nonneg (cos t))
  constructor <;> nlinarith [sin_sq_add_cos_sq t,
    congrArg (fun q : ℝ => y*q) (sin_sq_add_cos_sq t),
    congrArg (fun q : ℝ => z*q) (sin_sq_add_cos_sq t)]

theorem c1_hopf_travel_u_hasDerivAt (y z t : ℝ) :
    HasDerivAt (c1_hopf_travel_u y z) (c1_hopf_travel_v y z t) t := by
  unfold c1_hopf_travel_u c1_hopf_travel_v
  convert (((hasDerivAt_cos t).pow 2).const_mul y).add
    (((hasDerivAt_sin t).pow 2).const_mul z) using 1
  ring

theorem c1_hopf_travel_v_sq (y z t : ℝ) :
    c1_hopf_travel_v y z t ^ 2 =
    4 * (c1_hopf_travel_u y z t-y) * (z-c1_hopf_travel_u y z t) := by
  have hs := sin_sq_add_cos_sq t
  have h₁ : c1_hopf_travel_u y z t-y = (z-y)*sin t^2 := by
    unfold c1_hopf_travel_u
    linear_combination y * hs
  have h₂ : z-c1_hopf_travel_u y z t = (z-y)*cos t^2 := by
    unfold c1_hopf_travel_u
    linear_combination -z * hs
  rw [h₁,h₂]
  unfold c1_hopf_travel_v
  ring

/-- Clock time per unit phase, with no degeneracy at either turning point. -/
noncomputable def c1_hopf_travel_clock (a s x y z t : ℝ) : ℝ :=
  s / (√(2*a*s^3) * √(c1_hopf_travel_u y z t-x))

noncomputable def c1_hopf_travel_radius (s y z t : ℝ) : ℝ :=
  √(s*c1_hopf_travel_u y z t)

noncomputable def c1_hopf_travel_momentum (a s x y z t : ℝ) : ℝ :=
  √(2*a*s^3) * √(c1_hopf_travel_u y z t-x) * c1_hopf_travel_v y z t /
    (2*c1_hopf_travel_radius s y z t)

theorem c1_hopf_travel_clock_pos {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hxy : x < y) (hyz : y ≤ z) (t : ℝ) :
    0 < c1_hopf_travel_clock a s x y z t := by
  have hu := (c1_hopf_travel_u_bounds hyz t).1
  unfold c1_hopf_travel_clock
  exact div_pos hs (mul_pos (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by linarith)))

theorem c1_hopf_travel_radius_pos {s y z : ℝ} (hs : 0 < s) (hy : 0 < y)
    (hyz : y ≤ z) (t : ℝ) : 0 < c1_hopf_travel_radius s y z t := by
  unfold c1_hopf_travel_radius
  exact sqrt_pos.2 (mul_pos hs (hy.trans_le (c1_hopf_travel_u_bounds hyz t).1))

theorem c1_hopf_travel_radius_hasDerivAt {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hxy : x < y) (hy : 0 < y) (hyz : y ≤ z) (t : ℝ) :
    HasDerivAt (c1_hopf_travel_radius s y z)
      (c1_hopf_travel_clock a s x y z t * c1_hopf_travel_momentum a s x y z t) t := by
  have hu := (c1_hopf_travel_u_bounds hyz t).1
  have hp : 0 < s*c1_hopf_travel_u y z t := mul_pos hs (hy.trans_le hu)
  have hd : 0 < √(2*a*s^3) := sqrt_pos.2 (by positivity)
  have he : 0 < √(c1_hopf_travel_u y z t-x) := sqrt_pos.2 (by linarith)
  have hr := ((c1_hopf_travel_u_hasDerivAt y z t).const_mul s).sqrt hp.ne'
  convert hr using 1
  · rfl
  ·
    unfold c1_hopf_travel_clock c1_hopf_travel_momentum c1_hopf_travel_radius
    field_simp [hd.ne', he.ne', (sqrt_pos.2 hp).ne']

/-- Along the entire phase curve, not just the open legs, the polar
truncation has the prescribed radial energy. -/
theorem c1_hopf_travel_energy {a b s j x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y < z)
    (hfac : ∀ u, c1_hopf_turning_cubic (b*j/(a*s)) (j^2/(2*a*s^3)) u =
      (u-x)*(u-y)*(u-z)) (t : ℝ) :
    let r := c1_hopf_travel_radius s y z t
    let p := c1_hopf_travel_momentum a s x y z t
    p^2/2 + a*r^4 + b*j*r^2 + j^2/(2*r^2) = a*s^2 := by
  dsimp only
  set u := c1_hopf_travel_u y z t
  set r := c1_hopf_travel_radius s y z t
  have hu : 0 < u := hy.trans_le (c1_hopf_travel_u_bounds hyz.le t).1
  have hux : 0 ≤ u-x := by linarith
  have hr := c1_hopf_travel_radius_pos hs hy hyz.le t
  have hr2 : r^2 = s*u := sq_sqrt (mul_nonneg hs.le hu.le)
  have hh := c1_hopf_turning_scaled (u := u) (b := b) (j := j) ha hs rfl
  rw [hfac] at hh
  have hp2 : c1_hopf_travel_momentum a s x y z t ^ 2 =
      (2*a*s^3)*(u-x)*(4*(u-y)*(z-u))/(4*r^2) := by
    unfold c1_hopf_travel_momentum
    rw [div_pow, mul_pow, mul_pow, sq_sqrt (by positivity : 0 ≤ 2*a*s^3),
      sq_sqrt hux, c1_hopf_travel_v_sq]
    ring
  rw [hp2, show r^4 = (r^2)^2 by ring, hr2]
  field_simp [hs.ne', hu.ne']
  linear_combination -(1/4 : ℝ) * hh

private theorem travel_v_hasDerivAt (y z t : ℝ) :
    HasDerivAt (c1_hopf_travel_v y z) (2*(z-y)*(cos t^2-sin t^2)) t := by
  unfold c1_hopf_travel_v
  convert (((hasDerivAt_sin t).const_mul (2*(z-y))).mul (hasDerivAt_cos t)) using 1
  ring

private theorem travel_v_dense {y z : ℝ} (hyz : y < z) :
    Dense {t : ℝ | c1_hopf_travel_v y z t ≠ 0} := by
  have hh : interior {t : ℝ | c1_hopf_travel_v y z t = 0} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 t] c1_hopf_travel_v y z :=
      Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp ht) fun _ h => h.symm
    have hzero : c1_hopf_travel_v y z t = 0 := interior_subset ht
    have hder := ((travel_v_hasDerivAt y z t).congr_of_eventuallyEq hev).unique
      (hasDerivAt_const t (0 : ℝ))
    have hfactor : 2*(z-y) ≠ 0 := by positivity
    have hsc : sin t * cos t = 0 := by
      unfold c1_hopf_travel_v at hzero
      apply (mul_eq_zero.mp ?_).resolve_left hfactor
      linear_combination hzero
    have heq : cos t^2 - sin t^2 = 0 := (mul_eq_zero.mp hder).resolve_left hfactor
    rcases mul_eq_zero.mp hsc with h | h <;>
      nlinarith [sin_sq_add_cos_sq t, congrArg (fun q : ℝ => q^2) h]
  simpa only [compl_ofPred, not_not] using interior_eq_empty_iff_dense_compl.mp hh

/-- The force of the exact polar quartic truncation, holding angular momentum fixed. -/
noncomputable def c1_hopf_travel_force (a b j r : ℝ) : ℝ :=
  j^2/r^3 - 4*a*r^3 - 2*b*j*r

/-- The radial Hamilton equation extends through both turning points.
Energy first identifies it where momentum is nonzero; continuity removes the restriction. -/
theorem c1_hopf_travel_momentum_hasDerivAt {a b s j x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y < z)
    (hfac : ∀ u, c1_hopf_turning_cubic (b*j/(a*s)) (j^2/(2*a*s^3)) u =
      (u-x)*(u-y)*(u-z)) (t : ℝ) :
    HasDerivAt (c1_hopf_travel_momentum a s x y z)
      (c1_hopf_travel_clock a s x y z t *
        c1_hopf_travel_force a b j (c1_hopf_travel_radius s y z t)) t := by
  let r := c1_hopf_travel_radius s y z
  let p := c1_hopf_travel_momentum a s x y z
  let C := c1_hopf_travel_clock a s x y z
  have hxy : x < y := hx.trans hy
  have hr (u : ℝ) := c1_hopf_travel_radius_pos hs hy hyz.le u
  have hc (u : ℝ) : 0 < c1_hopf_travel_u y z u-x :=
    sub_pos.mpr (hxy.trans_le (c1_hopf_travel_u_bounds hyz.le u).1)
  have hr0 (u : ℝ) : 0 < s*c1_hopf_travel_u y z u :=
    mul_pos hs (hy.trans_le (c1_hopf_travel_u_bounds hyz.le u).1)
  have hsmooth : ContDiff ℝ 1 p := by
    unfold p c1_hopf_travel_momentum
    have hr' (u : ℝ) : 0 < r u := hr u
    have hden (u : ℝ) : 2*r u ≠ 0 := mul_ne_zero (by norm_num) (hr u).ne'
    apply ContDiff.div _ _ hden
    · have hroot : ContDiff ℝ 1 (fun u => √(c1_hopf_travel_u y z u-x)) :=
        ContDiff.sqrt (by unfold c1_hopf_travel_u; fun_prop) fun u => (hc u).ne'
      have hv : ContDiff ℝ 1 (c1_hopf_travel_v y z) := by unfold c1_hopf_travel_v; fun_prop
      fun_prop
    · have hsqrt : ContDiff ℝ 1 r := by
        unfold r c1_hopf_travel_radius
        exact ContDiff.sqrt (by unfold c1_hopf_travel_u; fun_prop) fun u => (hr0 u).ne'
      fun_prop
  have hrD (u : ℝ) : HasDerivAt r (C u*p u) u :=
    c1_hopf_travel_radius_hasDerivAt ha hs hxy hy hyz.le u
  let F : ℝ → ℝ := fun u => C u * c1_hopf_travel_force a b j (r u)
  have hF : Continuous F := by
    have hrc : Continuous r := continuous_iff_continuousAt.mpr fun u => (hrD u).continuousAt
    have huc : Continuous (c1_hopf_travel_u y z) := by unfold c1_hopf_travel_u; fun_prop
    have hCden (u : ℝ) : √(2*a*s^3)*√(c1_hopf_travel_u y z u-x) ≠ 0 :=
      mul_ne_zero (sqrt_pos.2 (by positivity)).ne' (sqrt_pos.2 (hc u)).ne'
    have hC : Continuous C := by
      unfold C c1_hopf_travel_clock
      exact continuous_const.div (continuous_const.mul (continuous_sqrt.comp (huc.sub continuous_const))) hCden
    change Continuous (fun u => C u * (j^2/(r u)^3 - 4*a*(r u)^3 - 2*b*j*r u))
    have hdiv : Continuous (fun u => j^2/(r u)^3) :=
      continuous_const.div (hrc.pow 3) (fun u => pow_ne_zero 3 (hr u).ne')
    exact hC.mul ((hdiv.sub (continuous_const.mul (hrc.pow 3))).sub (continuous_const.mul hrc))
  have heq : EqOn (deriv p) F {u : ℝ | c1_hopf_travel_v y z u ≠ 0} := by
    intro u hv
    have hp : p u ≠ 0 := by
      unfold p c1_hopf_travel_momentum
      apply div_ne_zero _ (mul_ne_zero (by norm_num) (hr u).ne')
      exact mul_ne_zero (mul_ne_zero (sqrt_pos.2 (by positivity)).ne'
        (sqrt_pos.2 (hc u)).ne') hv
    have hpD : HasDerivAt p (deriv p u) u := (hsmooth.differentiable (by norm_num) u).hasDerivAt
    have hden : 2*(r u)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (hr u).ne')
    have hder := ((((hpD.pow 2).div_const 2).add (((hrD u).pow 4).const_mul a)).add
      (((hrD u).pow 2).const_mul (b*j))).add
      ((hasDerivAt_const u (j^2)).div (((hrD u).pow 2).const_mul 2) hden)
    have hen : ∀ v, p v^2/2 + a*(r v)^4 + (b*j)*(r v)^2 + j^2/(2*(r v)^2) = a*s^2 :=
      c1_hopf_travel_energy ha hs hx hy hyz hfac
    have hev : (fun _ : ℝ => a*s^2) =ᶠ[𝓝 u]
        (fun v => p v^2/2 + a*(r v)^4 + (b*j)*(r v)^2 + j^2/(2*(r v)^2)) :=
      Filter.Eventually.of_forall fun v => (hen v).symm
    have hzero := (hder.congr_of_eventuallyEq hev).unique (hasDerivAt_const u (a*s^2))
    change deriv p u = C u * (j^2/(r u)^3 - 4*a*(r u)^3 - 2*b*j*r u)
    have hz : (deriv p u - C u * (j^2/(r u)^3 - 4*a*(r u)^3 - 2*b*j*r u)) * p u = 0 := by
      convert hzero using 1
      simp only [Pi.pow_apply]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
      have hrne : r u ≠ 0 := (hr u).ne'
      generalize hR : r u = R at hrne ⊢
      field_simp [hrne]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp)
  have he := heq.closure hsmooth.continuous_deriv_one hF (travel_v_dense hyz t)
  change HasDerivAt p (F t) t
  rw [← he]
  exact (hsmooth.differentiable (by norm_num) t).hasDerivAt

/-- A globally positive phase speed with a uniform lower bound gives a
global physical-time coordinate; its inverse is differentiable everywhere. -/
theorem c1_hopf_travel_inverse_clock {T C : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hbound : ∀ t, m ≤ C t)
    (hT : ∀ t, HasDerivAt T (C t) t) :
    ∃ I : ℝ ≃o ℝ, (∀ t, I t = T t) ∧
      ∀ t, HasDerivAt (I.symm : ℝ → ℝ) (C (I.symm t))⁻¹ t := by
  have hpos (t : ℝ) := hm.trans_le (hbound t)
  have hmono : StrictMono T := strictMono_of_deriv_pos fun t => by rw [(hT t).deriv]; exact hpos t
  let L : ℝ → ℝ := fun t => T t - m*t
  have hL (t : ℝ) : HasDerivAt L (C t-m) t := by
    convert (hT t).sub ((hasDerivAt_id t).const_mul m) using 1
    · rfl
    · simp
  have hLm : Monotone L := monotone_of_deriv_nonneg (fun t => (hL t).differentiableAt)
    fun t => by rw [(hL t).deriv]; exact sub_nonneg.mpr (hbound t)
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun t => (hT t).continuousAt
  have hsurj : Function.Surjective T := by
    intro t
    let v := (t-T 0)/m
    let lo := min v 0
    let hi := max v 0
    have hlo : lo ≤ 0 := min_le_right _ _
    have hhi : 0 ≤ hi := le_max_right _ _
    have hv₁ : lo ≤ v := min_le_left _ _
    have hv₂ : v ≤ hi := le_max_left _ _
    have hmul : m*v = t - T 0 := by
      dsimp [v]
      field_simp [hm.ne']
    have hlow := hLm hlo
    have hhigh := hLm hhi
    change T lo - m*lo ≤ T 0 - m*0 at hlow
    change T 0 - m*0 ≤ T hi - m*hi at hhigh
    have ht : t ∈ Icc (T lo) (T hi) := by
      constructor
      · linarith [mul_le_mul_of_nonneg_left hv₁ hm.le]
      · linarith [mul_le_mul_of_nonneg_left hv₂ hm.le]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (hlo.trans hhi) hTc.continuousOn ht
    exact ⟨u, hu⟩
  let I := hmono.orderIsoOfSurjective T hsurj
  have hi (t : ℝ) : I t = T t := rfl
  refine ⟨I, hi, fun t => ?_⟩
  apply HasDerivAt.of_local_left_inverse I.symm.continuous.continuousAt (hT _)
    (hpos _).ne'
  exact Filter.Eventually.of_forall fun v => (hi _).symm.trans (I.apply_symm_apply v)

/-- No finite phase limit corresponds to infinite time, or conversely. -/
theorem c1_hopf_travel_clock_lower {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hxy : x < y) (hyz : y ≤ z) :
    ∃ m > 0, ∀ t, m ≤ c1_hopf_travel_clock a s x y z t := by
  have hA : 0 < √(2*a*s^3) := sqrt_pos.2 (by positivity)
  have hz : 0 < √(z-x) := sqrt_pos.2 (by linarith)
  refine ⟨s/(√(2*a*s^3)*√(z-x)), div_pos hs (mul_pos hA hz), fun t => ?_⟩
  obtain ⟨hu, hv⟩ := c1_hopf_travel_u_bounds hyz t
  have hD : 0 < √(2*a*s^3)*√(c1_hopf_travel_u y z t-x) :=
    mul_pos hA (sqrt_pos.2 (by linarith))
  unfold c1_hopf_travel_clock
  exact div_le_div_of_nonneg_left hs.le hD
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hA.le)

noncomputable def c1_hopf_travel_time (a s x y z t₀ t : ℝ) : ℝ :=
  ∫ u in t₀..t, c1_hopf_travel_clock a s x y z u

noncomputable def c1_hopf_travel_angle (a b c omega s j x y z t₀ t : ℝ) : ℝ :=
  ∫ u in t₀..t, c1_hopf_travel_clock a s x y z u *
    (omega+2*c*j+b*(s*c1_hopf_travel_u y z u)+j/(s*c1_hopf_travel_u y z u))

private theorem travel_clock_continuous {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hxy : x < y) (hyz : y ≤ z) :
    Continuous (c1_hopf_travel_clock a s x y z) := by
  have hU : Continuous (c1_hopf_travel_u y z) := by unfold c1_hopf_travel_u; fun_prop
  unfold c1_hopf_travel_clock
  refine continuous_const.div (continuous_const.mul (continuous_sqrt.comp
    (hU.sub continuous_const))) fun t => ?_
  have hu := (c1_hopf_travel_u_bounds hyz t).1
  exact mul_ne_zero (sqrt_pos.2 (by positivity)).ne' (sqrt_pos.2 (by linarith)).ne'

theorem c1_hopf_travel_time_hasDerivAt {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hxy : x < y) (hyz : y ≤ z) (t₀ t : ℝ) :
    HasDerivAt (c1_hopf_travel_time a s x y z t₀) (c1_hopf_travel_clock a s x y z t) t := by
  have h := travel_clock_continuous ha hs hxy hyz
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem c1_hopf_travel_angle_hasDerivAt {a s x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y ≤ z) (b c omega j t₀ t : ℝ) :
    HasDerivAt (c1_hopf_travel_angle a b c omega s j x y z t₀)
      (c1_hopf_travel_clock a s x y z t *
        (omega+2*c*j+b*(c1_hopf_travel_radius s y z t)^2+j/(c1_hopf_travel_radius s y z t)^2)) t := by
  let U : ℝ → ℝ := fun v => s*c1_hopf_travel_u y z v
  have hU : Continuous U := by unfold U c1_hopf_travel_u; fun_prop
  have hup (v : ℝ) : 0 < U v :=
    mul_pos hs (hy.trans_le (c1_hopf_travel_u_bounds hyz v).1)
  have hc : Continuous (fun u => c1_hopf_travel_clock a s x y z u *
    (omega+2*c*j+b*U u+j/U u)) :=
    (travel_clock_continuous ha hs (hx.trans hy) hyz).mul
      ((continuous_const.add (continuous_const.mul hU)).add
        (continuous_const.div hU fun u => (hup u).ne'))
  rw [show (c1_hopf_travel_radius s y z t)^2 = U t from sq_sqrt (hup t).le]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Reparametrizing by the inverse clock gives a global real-time solution
of the polar quartic truncation at constant angular momentum j. The angle
is a real lift, and the radial solution is smooth through its two turns. -/
theorem c1_hopf_travel_real_time {a b c omega s j x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y < z)
    (hfac : ∀ u, c1_hopf_turning_cubic (b*j/(a*s)) (j^2/(2*a*s^3)) u =
      (u-x)*(u-y)*(u-z)) (t₀ : ℝ) :
    ∃ I : ℝ ≃o ℝ, (∀ u, I u = c1_hopf_travel_time a s x y z t₀ u) ∧
      let r := fun t => c1_hopf_travel_radius s y z (I.symm t)
      let p := fun t => c1_hopf_travel_momentum a s x y z (I.symm t)
      let φ := fun t => c1_hopf_travel_angle a b c omega s j x y z t₀ (I.symm t)
      ∀ t, 0 < r t ∧ HasDerivAt r (p t) t ∧
        HasDerivAt p (c1_hopf_travel_force a b j (r t)) t ∧
        HasDerivAt φ (omega+2*c*j+b*(r t)^2+j/(r t)^2) t ∧
        p t^2/2 + a*(r t)^4 + b*j*(r t)^2 + j^2/(2*(r t)^2) = a*s^2 := by
  obtain ⟨m, hm, hbound⟩ := c1_hopf_travel_clock_lower ha hs (hx.trans hy) hyz.le
  obtain ⟨I, hI, hD⟩ := c1_hopf_travel_inverse_clock hm hbound
    (c1_hopf_travel_time_hasDerivAt ha hs (hx.trans hy) hyz.le t₀)
  refine ⟨I, hI, fun t => ?_⟩
  have hn := (c1_hopf_travel_clock_pos ha hs (hx.trans hy) hyz.le (I.symm t)).ne'
  have hcancel (k : ℝ) :
      c1_hopf_travel_clock a s x y z (I.symm t) * k *
        (c1_hopf_travel_clock a s x y z (I.symm t))⁻¹ = k := by
    field_simp
  refine ⟨c1_hopf_travel_radius_pos hs hy hyz.le _, ?_, ?_, ?_,
    c1_hopf_travel_energy ha hs hx hy hyz hfac _⟩
  · simpa only [Function.comp_def, hcancel] using
      (c1_hopf_travel_radius_hasDerivAt ha hs (hx.trans hy) hy hyz.le _).comp t (hD t)
  · simpa only [Function.comp_def, hcancel] using
      (c1_hopf_travel_momentum_hasDerivAt ha hs hx hy hyz hfac _).comp t (hD t)
  · simpa only [Function.comp_def, hcancel] using
      (c1_hopf_travel_angle_hasDerivAt ha hs hx hy hyz.le b c omega j t₀ _).comp t (hD t)

/-- The upper radial section returns after exactly one phase advance π,
with no earlier hit of the same section. -/
theorem c1_hopf_travel_first_upper_section {y z : ℝ} (hyz : y < z) :
    c1_hopf_travel_u y z (π/2) = z ∧ c1_hopf_travel_v y z (π/2) = 0 ∧
    c1_hopf_travel_u y z (π+π/2) = z ∧ c1_hopf_travel_v y z (π+π/2) = 0 ∧
    ∀ t ∈ Ioo (π/2) (π+π/2), c1_hopf_travel_u y z t < z := by
  refine ⟨by simp [c1_hopf_travel_u], by simp [c1_hopf_travel_v],
    by simp [c1_hopf_travel_u, add_comm π, cos_add_pi, sin_add_pi],
    by simp [c1_hopf_travel_v, add_comm π, cos_add_pi, sin_add_pi], ?_⟩
  intro t ht
  have hcos := cos_neg_of_pi_div_two_lt_of_lt ht.1 ht.2
  have hpos : 0 < (z-y)*cos t^2 := mul_pos (sub_pos.mpr hyz) (sq_pos_of_ne_zero hcos.ne)
  change y*cos t^2+z*sin t^2 < z
  have hsum := congrArg (fun u : ℝ => z*u) (sin_sq_add_cos_sq t)
  linarith [show z-(y*cos t^2+z*sin t^2)-(z-y)*cos t^2 = 0 by
    linear_combination -hsum]

/-- Integrating a function of the squared-radius interpolation over one
upper-to-upper return doubles its integral from the lower to upper root. -/
theorem c1_hopf_travel_integral_double (g : ℝ → ℝ) (y z : ℝ)
    (hg : Continuous (fun t => g (c1_hopf_travel_u y z t))) :
    (∫ t in (π/2)..(π+π/2), g (c1_hopf_travel_u y z t)) =
      2 * (∫ t in 0..(π/2), g (c1_hopf_travel_u y z t)) := by
  let G : ℝ → ℝ := fun t => g (c1_hopf_travel_u y z t)
  change (∫ t in (π/2)..(π+π/2), G t) = 2 * (∫ t in 0..(π/2), G t)
  have hshift : ∀ t, G (t+π) = G t := by
    intro t
    simp [G, c1_hopf_travel_u, cos_add_pi, sin_add_pi]
  have hflip : ∀ t, G (π-t) = G t := by
    intro t
    simp [G, c1_hopf_travel_u, cos_pi_sub, sin_pi_sub]
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) G π
  simp only [hflip, sub_zero, show π-π/2=π/2 by ring] at h₁
  have h₂ := intervalIntegral.integral_comp_add_right (a := 0) (b := π/2) G π
  simp only [hshift, zero_add, add_comm (π/2) π] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (π/2) π) (hg.intervalIntegrable π (π+π/2)),
    ← h₁, ← h₂]
  ring

/-- Exact radial section return in physical time, with the angle lift
evaluated at the end of that return. -/
theorem c1_hopf_travel_physical_section {a s x y z : ℝ}
    (hs : 0 < s) (hy : 0 < y) (hyz : y < z)
    {I : ℝ ≃o ℝ} (hI : ∀ u, I u = c1_hopf_travel_time a s x y z (π/2) u) :
    let t₁ := c1_hopf_travel_time a s x y z (π/2) (π+π/2)
    let r := fun t => c1_hopf_travel_radius s y z (I.symm t)
    let p := fun t => c1_hopf_travel_momentum a s x y z (I.symm t)
    0 < t₁ ∧ r 0 = √(s*z) ∧ p 0 = 0 ∧ r t₁ = √(s*z) ∧ p t₁ = 0 ∧
      ∀ t ∈ Ioo 0 t₁, r t < √(s*z) := by
  dsimp only
  have h0 : I (π/2) = 0 := by rw [hI]; simp [c1_hopf_travel_time]
  have h1 := hI (π+π/2)
  have hi0 : I.symm 0 = π/2 := by rw [← h0, OrderIso.symm_apply_apply]
  have hi1 : I.symm (c1_hopf_travel_time a s x y z (π/2) (π+π/2)) = π+π/2 := by
    rw [← h1, OrderIso.symm_apply_apply]
  obtain ⟨hu0, hv0, hu1, hv1, hinner⟩ := c1_hopf_travel_first_upper_section hyz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1, ← h0]
    exact I.strictMono (by linarith [pi_pos])
  · simp [hi0, c1_hopf_travel_radius, hu0]
  · simp [hi0, c1_hopf_travel_momentum, hv0]
  · simp [hi1, c1_hopf_travel_radius, hu1]
  · simp [hi1, c1_hopf_travel_momentum, hv1]
  · intro t ht
    have hL := I.symm.strictMono ht.1
    have hR := I.symm.strictMono ht.2
    rw [hi0] at hL
    rw [hi1] at hR
    have hU := hinner (I.symm t) ⟨hL,hR⟩
    exact sqrt_lt_sqrt (mul_nonneg hs.le
      (hy.trans_le (c1_hopf_travel_u_bounds hyz.le _).1).le) (mul_lt_mul_of_pos_left hU hs)

/-- The exact return angle of the polar quartic truncation is the regularized
three-integral expression, plus the signed centrifugal π. -/
theorem c1_hopf_travel_return_angle {a b c omega s j x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y < z)
    (hj : j ≠ 0) (hprod : x*y*z = -(j^2/(2*a*s^3))) :
    let P : C1HopfRootCoordinates := (x,y,z)
    let M := 2*s/√(2*a*s^3)
    c1_hopf_travel_angle a b c omega s j x y z (π/2) (π+π/2) =
      M*((omega+2*c*j)*c1_hopf_regular_integral .period P +
        b*s*c1_hopf_regular_integral .radius P +
        (j/s)*c1_hopf_regular_integral .poleRemainder P) + π*(j/|j|) := by
  let U := c1_hopf_travel_u y z
  let D : ℝ → ℝ := fun t => √(U t-x)
  let M := 2*s/√(2*a*s^3)
  let F : ℝ → ℝ := fun t => 1/D t
  let G : ℝ → ℝ := fun t => U t/D t
  let L : ℝ → ℝ := fun t => 1/(U t*D t)
  have hU : Continuous U := by unfold U c1_hopf_travel_u; fun_prop
  have hUpos (t : ℝ) := hy.trans_le (c1_hopf_travel_u_bounds hyz.le t).1
  have hDpos (t : ℝ) : 0 < D t := sqrt_pos.2 (sub_pos.mpr (hx.trans (hUpos t)))
  have hD : Continuous D := continuous_sqrt.comp (hU.sub continuous_const)
  have hF : Continuous F := continuous_const.div hD fun t => (hDpos t).ne'
  have hG : Continuous G := hU.div hD fun t => (hDpos t).ne'
  have hL : Continuous L :=
    continuous_const.div (hU.mul hD) fun t => mul_ne_zero (hUpos t).ne' (hDpos t).ne'
  let g : ℝ → ℝ := fun u => (s/(√(2*a*s^3)*√(u-x))) *
    (omega+2*c*j+b*(s*u)+j/(s*u))
  let A : ℝ → ℝ := fun t => (omega+2*c*j)*F t + (b*s)*G t + (j/s)*L t
  have hA : Continuous A :=
    ((continuous_const.mul hF).add (continuous_const.mul hG)).add (continuous_const.mul hL)
  have heq (t : ℝ) : g (U t) = (s/√(2*a*s^3))*A t := by
    have hz : √(2*a*s^3) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    change s/(√(2*a*s^3)*D t)*(omega+2*c*j+b*(s*U t)+j/(s*U t)) = _
    unfold A F G L
    field_simp [hz, (hDpos t).ne', (hUpos t).ne', hs.ne']
  have hgf : Continuous (fun t => g (U t)) := by
    simp only [heq]
    exact continuous_const.mul hA
  have hhalf := c1_hopf_travel_integral_double g y z hgf
  change (∫ t in (π/2)..(π+π/2), g (U t)) = _
  have hquarter : (∫ t in 0..(π/2), g (U t)) =
      (s/√(2*a*s^3)) * (∫ t in 0..(π/2), A t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => heq t
  rw [hhalf]
  change 2*(∫ t in 0..(π/2),g (U t)) = _
  rw [hquarter]
  have hsf : (2*s/√(2*a*s^3)) = 2*(s/√(2*a*s^3)) := by ring
  rw [← mul_assoc, ← hsf]
  unfold A
  rw [intervalIntegral.integral_add
    (f := fun t => (omega+2*c*j)*F t + (b*s)*G t) (g := fun t => (j/s)*L t)
    (((continuous_const.mul hF).add (continuous_const.mul hG)).intervalIntegrable _ _)
    ((continuous_const.mul hL).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun t => (omega+2*c*j)*F t) (g := fun t => (b*s)*G t)
    ((continuous_const.mul hF).intervalIntegrable _ _)
    ((continuous_const.mul hG).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]
  have hsplit := c1_hopf_pole_integral_split hx hy (hy.trans hyz) ha hs hj hprod
  have hL' : M * (j/s) * (∫ t in 0..π/2, L t) =
      π*(j/|j|) + M*(j/s)*c1_hopf_regular_integral .poleRemainder (x,y,z) := by
    dsimp only at hsplit
    have hk : M * (j/s) = (2*s/√(2*a*s^3))*j/s := by unfold M; ring
    rw [hk]
    exact hsplit
  change M*((omega+2*c*j)*c1_hopf_regular_integral .period (x,y,z) +
    (b*s)*c1_hopf_regular_integral .radius (x,y,z) +
    (j/s)*(∫ t in 0..π/2, L t)) = _
  linear_combination hL'

end KiteDynamics
