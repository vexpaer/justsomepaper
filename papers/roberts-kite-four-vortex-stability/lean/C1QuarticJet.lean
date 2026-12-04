module

public import C1EnergyAnalytic
public import VortexHamiltonian
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

namespace KiteDynamics

open Asymptotics Filter Finset Polynomial
open scoped Topology

noncomputable section

/-- Agreement through quartic order along a real line: the difference
is bounded by a constant times the fifth power near the origin. -/
def QuarticEq (f g : ℝ → ℝ) : Prop :=
  (fun t => f t - g t) =O[𝓝 0] fun t => t^5

namespace QuarticEq

theorem refl (f : ℝ → ℝ) : QuarticEq f f := by
  unfold QuarticEq
  simpa using (isBigO_zero (fun t : ℝ => t^5) (𝓝 0) : _)

theorem trans {f g h : ℝ → ℝ} (hf : QuarticEq f g) (hg : QuarticEq g h) :
    QuarticEq f h :=
  (IsBigO.add hf hg).congr_left (fun _ => by ring)

theorem add {f g F G : ℝ → ℝ} (hf : QuarticEq f F) (hg : QuarticEq g G) :
    QuarticEq (fun t => f t + g t) (fun t => F t + G t) :=
  (IsBigO.add hf hg).congr_left (fun _ => by ring)

theorem sub {f g F G : ℝ → ℝ} (hf : QuarticEq f F) (hg : QuarticEq g G) :
    QuarticEq (fun t => f t - g t) (fun t => F t - G t) :=
  (IsBigO.sub hf hg).congr_left (fun _ => by ring)

theorem const_mul {f F : ℝ → ℝ} (hf : QuarticEq f F) (a : ℝ) :
    QuarticEq (fun t => a * f t) (fun t => a * F t) :=
  (IsBigO.const_mul_left hf a).congr_left (fun _ => by ring)

theorem mul {f g F G : ℝ → ℝ} (hf : QuarticEq f F) (hg : QuarticEq g G)
    (hF : ContinuousAt F 0) (hg' : ContinuousAt g 0) :
    QuarticEq (fun t => f t * g t) (fun t => F t * G t) := by
  have Tb (u : ℝ → ℝ) (hu : ContinuousAt u 0) : u =O[𝓝 (0:ℝ)] fun _ => (1:ℝ) :=
    hu.isBigO
  have h1 := IsBigO.mul hf (Tb g hg')
  have h2 := IsBigO.mul (Tb F hF) hg
  have h1' : (fun t => (f t - F t)*g t) =O[𝓝 0] fun t => t^5 := by simpa using h1
  have h2' : (fun t => F t*(g t-G t)) =O[𝓝 0] fun t => t^5 := by simpa using h2
  exact (h1'.add h2').congr_left (fun _ => by ring)

theorem pow {f F : ℝ → ℝ} (hf : QuarticEq f F) (hF : ContinuousAt F 0)
    (hf' : ContinuousAt f 0) (n : ℕ) :
    QuarticEq (fun t => f t ^ n) (fun t => F t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using refl (fun _ => (1 : ℝ))
  | succ n ih => simpa only [pow_succ] using mul ih hf (hF.pow n) hf'

theorem sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, QuarticEq (f i) (g i)) :
    QuarticEq (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  unfold QuarticEq
  simpa only [← Finset.sum_sub_distrib] using
    (IsBigO.fun_sum (fun i hi => h i hi) :
      (fun t => ∑ i ∈ s, (f i t - g i t)) =O[𝓝 0] fun t => t^5)

end QuarticEq

def sqrtJet4 (t : ℝ) : ℝ := 1 + t/2 - t^2/8 + t^3/16 - 5*t^4/128

def logJet4 (t : ℝ) : ℝ := t - t^2/2 + t^3/3 - t^4/4

/-- The square-root truncation with a genuine two-sided remainder. The
factorization avoids invoking a formal Taylor expansion as an assumption. -/
theorem sqrt_quartic_remainder : QuarticEq (fun t => Real.sqrt (1+t)) sqrtJet4 := by
  let R := fun t : ℝ => (896-224*t+80*t^2-25*t^3)/16384
  let D := fun t : ℝ => Real.sqrt (1+t) + sqrtJet4 t
  have hD : ContinuousAt D 0 := by unfold D sqrtJet4; fun_prop
  have hDn : D 0 ≠ 0 := by norm_num [D,sqrtJet4]
  have hR : ContinuousAt (fun t => R t / D t) 0 :=
    (by unfold R; fun_prop : ContinuousAt R 0).div hD hDn
  have h := (isBigO_refl (fun t : ℝ => t^5) (𝓝 0)).mul
    (hR.isBigO : (fun t => R t / D t) =O[𝓝 0] fun _ => (1:ℝ))
  unfold QuarticEq
  refine h.congr' ?_ (Eventually.of_forall fun t => mul_one _)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t := by
    have hc : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
    exact hc.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hD.eventually (isOpen_ne.mem_nhds hDn),hpos] with t ht hp
  have hs := Real.sq_sqrt hp.le
  rw [← mul_div_assoc, div_eq_iff ht]
  change t^5 * R t = (Real.sqrt (1+t)-sqrtJet4 t)*(Real.sqrt (1+t)+sqrtJet4 t)
  rw [mul_comm (Real.sqrt (1+t)-sqrtJet4 t),← sq_sub_sq,hs]
  unfold R sqrtJet4
  ring

/-- The logarithmic truncation with an order-five error bound, valid on
both sides of zero. -/
theorem log_quartic_remainder : QuarticEq (fun t => Real.log (1+t)) logJet4 := by
  unfold QuarticEq
  refine isBigO_iff.mpr ⟨2, ?_⟩
  have hh : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/2 := by
    have hc : ContinuousAt (fun t : ℝ => |t|) 0 := continuous_abs.continuousAt
    exact hc.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hh] with t ht
  have hbound := Real.abs_log_sub_add_sum_range_le
    (show |-t| < 1 by rw [abs_neg]; linarith) 4
  norm_num [Finset.sum_range_succ,abs_neg] at hbound
  have hb : |Real.log (1+t)-logJet4 t| ≤ |t|^5/(1-|t|) := by
    convert hbound using 2
    unfold logJet4
    ring
  simp only [Real.norm_eq_abs, abs_pow]
  refine hb.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg t) 5)
    (show 0 ≤ 1-2*|t| by linarith)]

/-- Substitution into a remainder is sound for a differentiable function
vanishing at zero: it is locally of order one in the line parameter. -/
theorem QuarticEq.comp_zero {f g u : ℝ → ℝ} (h : QuarticEq f g)
    (hu : DifferentiableAt ℝ u 0) (hu0 : u 0 = 0) :
    QuarticEq (fun t => f (u t)) (fun t => g (u t)) := by
  have hb : u =O[𝓝 0] (fun t => t) := by
    simpa only [hu0,sub_zero] using hu.hasDerivAt.isBigO_sub
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by
    have hh := hu.continuousAt.tendsto
    rwa [hu0] at hh
  exact (IsBigO.comp_tendsto h ht).trans (hb.pow 5)

theorem quarticEq_eval_truncate (P : ℝ[X]) :
    QuarticEq (fun t => P.eval t) (fun t => (P %ₘ X^5).eval t) := by
  have hc : (fun t : ℝ => (P /ₘ X^5).eval t) =O[𝓝 0] fun _ => (1:ℝ) :=
    (P /ₘ X^5).continuousAt.isBigO
  have h := (isBigO_refl (fun t : ℝ => t^5) (𝓝 0)).mul hc
  unfold QuarticEq
  apply h.congr (fun t => ?_) (fun t => mul_one _)
  change t^5 * (P /ₘ X^5).eval t = P.eval t-(P %ₘ X^5).eval t
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,eval_pow,eval_X]
  ring

def c1RadDeltaPoly (m k l : ℝ) (w : Fin 4 → ℝ) : ℝ[X] :=
  let x := C (w 0)*X
  let u := C (w 1)*X
  let y := C (-k)+C (w 2)*X
  let v := C l+C (w 3)*X
  let a := (m+2)/(m+3)
  let b := -m/(m+3)
  let c := 3*m/(m+3)
  C (-1/2) * (C a*(x^2+y^2) + C (2*b)*(x*u+y*v) + C c*(u^2+v^2) -
    C (gaugeImpulseShape a b c 0 0 (-k) l))

theorem c1RadDeltaPoly_eval (m k l : ℝ) (w : Fin 4 → ℝ) (t : ℝ) :
    (c1RadDeltaPoly m k l w).eval t = c1SectionRadicand m k l (t • w)-1 := by
  simp only [c1RadDeltaPoly,c1SectionRadicand,gaugeImpulseShape,eval_C,eval_X,eval_add,
    eval_mul,eval_pow,eval_sub,Pi.smul_apply,smul_eq_mul]
  ring

def c1WidthPoly (m k l : ℝ) (w : Fin 4 → ℝ) : ℝ[X] :=
  let A := c1RadDeltaPoly m k l w
  C 1 + C (1/2)*A - C (1/8)*A^2 + C (1/16)*A^3 - C (5/128)*A^4

theorem c1_width_quartic (m k l : ℝ) (w : Fin 4 → ℝ) :
    QuarticEq (fun t => Real.sqrt (c1SectionRadicand m k l (t • w)))
      (fun t => (c1WidthPoly m k l w).eval t) := by
  let u := fun t : ℝ => c1SectionRadicand m k l (t • w)-1
  have hu : DifferentiableAt ℝ u 0 := by unfold u c1SectionRadicand gaugeImpulseShape; fun_prop
  have hu0 : u 0 = 0 := by simp [u]
  have h := sqrt_quartic_remainder.comp_zero hu hu0
  unfold QuarticEq at *
  apply h.congr_left
  intro t
  have he : 1+u t = c1SectionRadicand m k l (t • w) := by unfold u; ring
  change Real.sqrt (1+u t)-sqrtJet4 (u t) =
    Real.sqrt (c1SectionRadicand m k l (t • w))-(c1WidthPoly m k l w).eval t
  rw [he]
  simp only [c1WidthPoly,sqrtJet4,eval_C,eval_add,eval_sub,eval_mul,eval_pow,u,
    c1RadDeltaPoly_eval]
  ring

/-- Position polynomials along a fixed line in the real reduced coordinates. -/
def c1PositionPoly (m k l : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ[X] × ℝ[X] :=
  let Q := c1WidthPoly m k l w
  ![(-Q,0),(Q,0),(C (w 0)*X,C (-k)+C (w 2)*X),
    (C (w 1)*X,C l+C (w 3)*X)]

def c1DistancePoly (m k l : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) : ℝ[X] :=
  let A := c1PositionPoly m k l w i
  let B := c1PositionPoly m k l w j
  (A.1-B.1)^2+(A.2-B.2)^2

private theorem c1_distance_line_analytic {m k l : ℝ} (w : Fin 4 → ℝ) (i j : Fin 4) :
    AnalyticAt ℝ (fun t : ℝ => distanceSq (c1SectionLift m k l (t • w)) i j) 0 := by
  let L : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
  have hL : AnalyticAt ℝ (fun t : ℝ => c1SectionLift m k l (t • w)) 0 :=
    (c1_section_lift_analytic (by simp : 0 < c1SectionRadicand m k l (L 0))).comp
      (L.analyticAt 0)
  have hx (r : Fin 4) : AnalyticAt ℝ (fun t : ℝ => (c1SectionLift m k l (t • w) r).1) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (analyticAt_pi_iff.mp hL r)
  have hy (r : Fin 4) : AnalyticAt ℝ (fun t : ℝ => (c1SectionLift m k l (t • w) r).2) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (analyticAt_pi_iff.mp hL r)
  exact (((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2)

private theorem c1_distance_quartic (m k l : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) :
    QuarticEq (fun t => distanceSq (c1SectionLift m k l (t • w)) i j)
      (fun t => (c1DistancePoly m k l w i j).eval t) := by
  let L : ℝ → Configuration 4 := fun t => c1SectionLift m k l (t • w)
  let P := c1PositionPoly m k l w
  have hQ := c1_width_quartic m k l w
  have hx (r : Fin 4) : QuarticEq (fun t => (L t r).1) (fun t => (P r).1.eval t) := by
    fin_cases r
    · change QuarticEq (fun t => -Real.sqrt (c1SectionRadicand m k l (t • w)))
        (fun t => (-(c1WidthPoly m k l w)).eval t)
      simpa only [eval_neg, neg_one_mul] using hQ.const_mul (-1)
    · exact hQ
    · change QuarticEq (fun t => t*w 0) (fun t => (C (w 0)*X).eval t)
      simpa only [eval_mul,eval_X,eval_C,mul_comm] using QuarticEq.refl (fun t => t*w 0)
    · change QuarticEq (fun t => t*w 1) (fun t => (C (w 1)*X).eval t)
      simpa only [eval_mul,eval_X,eval_C,mul_comm] using QuarticEq.refl (fun t => t*w 1)
  have hy (r : Fin 4) : QuarticEq (fun t => (L t r).2) (fun t => (P r).2.eval t) := by
    fin_cases r
    · change QuarticEq (fun _ => 0) (fun t => (0 : ℝ[X]).eval t)
      simp only [eval_zero]
      exact QuarticEq.refl _
    · change QuarticEq (fun _ => 0) (fun t => (0 : ℝ[X]).eval t)
      simp only [eval_zero]
      exact QuarticEq.refl _
    · change QuarticEq (fun t => -k+t*w 2) (fun t => (C (-k)+C (w 2)*X).eval t)
      simpa only [eval_add,eval_mul,eval_X,eval_C,mul_comm] using
        QuarticEq.refl (fun t => -k+t*w 2)
    · change QuarticEq (fun t => l+t*w 3) (fun t => (C l+C (w 3)*X).eval t)
      simpa only [eval_add,eval_mul,eval_X,eval_C,mul_comm] using
        QuarticEq.refl (fun t => l+t*w 3)
  have hL : ContinuousAt L 0 := by
    let S : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
    exact ((c1_section_lift_analytic (by simp : 0 < c1SectionRadicand m k l (S 0))).comp
      (S.analyticAt 0)).continuousAt
  have cL (r : Fin 4) : ContinuousAt (fun t => L t r) 0 := by
    have hc : Continuous (fun z : Configuration 4 => z r) := continuous_apply r
    exact hc.continuousAt.comp hL
  have cX (r : Fin 4) : ContinuousAt (fun t => (L t r).1) 0 := (cL r).fst
  have cY (r : Fin 4) : ContinuousAt (fun t => (L t r).2) 0 := (cL r).snd
  have x := ((hx i).sub (hx j)).pow ((P i).1.continuousAt.sub (P j).1.continuousAt)
    ((cX i).sub (cX j)) 2
  have y := ((hy i).sub (hy j)).pow ((P i).2.continuousAt.sub (P j).2.continuousAt)
    ((cY i).sub (cY j)) 2
  simpa only [distanceSq,c1DistancePoly,eval_add,eval_pow,eval_sub] using x.add y

private theorem logJet4_congr {f F : ℝ → ℝ} (h : QuarticEq f F)
    (hf : ContinuousAt f 0) (hF : ContinuousAt F 0) :
    QuarticEq (fun t => logJet4 (f t)) (fun t => logJet4 (F t)) := by
  have h2 := (h.pow hF hf 2).const_mul (1/2)
  have h3 := (h.pow hF hf 3).const_mul (1/3)
  have h4 := (h.pow hF hf 4).const_mul (1/4)
  have h' := ((h.sub h2).add h3).sub h4
  unfold QuarticEq at *
  apply h'.congr_left
  intro t
  unfold logJet4
  ring

/-- Pair logarithm polynomials. The diagonal contribution to the real
Hamiltonian is literally zero; it is never evaluated at a log singularity. -/
def c1LogDistancePoly (m k l : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) : ℝ[X] :=
  if i = j then 0 else
    let d := distanceSq (kite k l) i j
    let B := C d⁻¹ * (c1DistancePoly m k l w i j-C d)
    C (Real.log d) + B - C (1/2)* B^2 + C (1/3)* B^3 - C (1/4)* B^4

private theorem c1_log_distance_quartic {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) (i j : Fin 4) :
    QuarticEq (fun t => Real.log (distanceSq (c1SectionLift m k l (t • w)) i j))
      (fun t => (c1LogDistancePoly m k l w i j).eval t) := by
  by_cases h : i = j
  · subst j
    simpa [c1LogDistancePoly,distanceSq] using QuarticEq.refl (fun _ => (0 : ℝ))
  let d := distanceSq (kite k l) i j
  let f := fun t : ℝ => distanceSq (c1SectionLift m k l (t • w)) i j
  let F := fun t : ℝ => (c1DistancePoly m k l w i j).eval t
  let A := fun t : ℝ => d⁻¹ * (f t-d)
  let B := fun t : ℝ => d⁻¹ * (F t-d)
  have hd : 0 < d := by
    unfold d distanceSq
    by_cases he : (kite k l i).1 = (kite k l j).1
    · have hY : (kite k l i).2 ≠ (kite k l j).2 := fun e => h (hz (Prod.ext he e))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hY))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (sq_nonneg _)
  have hf0 : f 0 = d := by simp [f,d]
  have hA0 : A 0 = 0 := by simp [A,hf0]
  have hf := (c1_distance_line_analytic (m := m) (k := k) (l := l) w i j).differentiableAt
  have hA : DifferentiableAt ℝ A 0 := (hf.sub_const d).const_mul _
  have hB : ContinuousAt B 0 := ((c1DistancePoly m k l w i j).continuousAt.sub
    continuousAt_const).const_mul _
  have hAB : QuarticEq A B :=
    ((c1_distance_quartic m k l w i j).sub (QuarticEq.refl (fun _ => d))).const_mul _
  have hlog := (log_quartic_remainder.comp_zero hA hA0).trans
    (logJet4_congr hAB hA.continuousAt hB)
  have hscale : (fun t => Real.log (f t)) =ᶠ[𝓝 0]
      fun t => Real.log d + Real.log (1+A t) := by
    have hac : ContinuousAt (fun t => 1+A t) 0 := continuousAt_const.add hA.continuousAt
    have hh := hac.eventually (lt_mem_nhds (by simp [hA0] : 0 < 1+A 0))
    filter_upwards [hh] with t ht
    rw [← Real.log_mul hd.ne' ht.ne']
    congr 1
    unfold A
    field_simp [hd.ne']
    ring
  have he (t : ℝ) : (c1LogDistancePoly m k l w i j).eval t = Real.log d + logJet4 (B t) := by
    simp only [c1LogDistancePoly,ite_eq_right h,d,B,F,eval_C,eval_add,eval_mul,eval_sub,
      eval_pow,logJet4]
    ring
  unfold QuarticEq at *
  refine hlog.congr' ?_ EventuallyEq.rfl
  filter_upwards [hscale] with t ht
  change Real.log (1+A t)-logJet4 (B t) =
    Real.log (f t)-(c1LogDistancePoly m k l w i j).eval t
  rw [he,ht]
  ring

def c1RawEnergyPoly (m k l : ℝ) (w : Fin 4 → ℝ) : ℝ[X] :=
  C (-(1/4)) * ∑ i, ∑ j, C (fourCirculations m i * fourCirculations m j) *
    c1LogDistancePoly m k l w i j

/-- The degree-four polynomial of the actual reduced vortex energy along
the line of displacement `t • w`. All discarded terms are order five. -/
def c1EnergyJet4 (m k l : ℝ) (w : Fin 4 → ℝ) : ℝ[X] :=
  c1RawEnergyPoly m k l w %ₘ X^5

theorem c1_energy_jet4_degree (m k l : ℝ) (w : Fin 4 → ℝ) :
    (c1EnergyJet4 m k l w).natDegree ≤ 4 := by
  have h := natDegree_modByMonic_lt (c1RawEnergyPoly m k l w)
    (monic_X_pow (n := 5) (R := ℝ)) (by intro e; have h := congrArg natDegree e; simp at h)
  simpa [c1EnergyJet4, Nat.lt_succ_iff] using h

theorem c1_energy_quartic {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) :
    QuarticEq (fun t => c1SectionEnergy m k l (t • w))
      (fun t => (c1EnergyJet4 m k l w).eval t) := by
  have hP : QuarticEq (fun t => c1SectionEnergy m k l (t • w))
      (fun t => (c1RawEnergyPoly m k l w).eval t) := by
    have hterm (i j : Fin 4) := (c1_log_distance_quartic hz w i j (m := m)).const_mul
      (fourCirculations m i * fourCirculations m j)
    have hs := QuarticEq.sum (univ : Finset (Fin 4)) (fun i _ =>
      QuarticEq.sum (univ : Finset (Fin 4)) (fun j _ => hterm i j))
    have hev (t : ℝ) : (c1RawEnergyPoly m k l w).eval t =
        -(1/4) * ∑ i, ∑ j, fourCirculations m i * fourCirculations m j *
          (c1LogDistancePoly m k l w i j).eval t := by
      unfold c1RawEnergyPoly
      change (evalRingHom t) (_ * ∑ i, ∑ j, _ * _) = _
      simp only [map_mul,map_sum,coe_evalRingHom,eval_C]
    simpa only [c1SectionEnergy,hamiltonian,hev] using hs.const_mul (-(1/4))
  exact hP.trans (quarticEq_eval_truncate _)


/-- An analytic remainder bounded by the fifth power has zero derivatives
through order four. Its first nonzero term would otherwise be too large. -/
theorem analytic_iteratedDeriv_zero_of_quarticError {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (h : f =O[𝓝 0] fun t => t^5)
    {n : ℕ} (hn : n < 5) : iteratedDeriv n f 0 = 0 := by
  have horder : (5 : ℕ∞) ≤ analyticOrderAt f 0 := by
    by_contra! hlt
    let j := (analyticOrderAt f 0).toNat
    have hjtop : analyticOrderAt f 0 ≠ ⊤ := ne_of_lt (hlt.trans_le le_top)
    have hj : (j : ℕ∞) = analyticOrderAt f 0 := ENat.natCast_toNat hjtop
    have hj5 : j < 5 := by exact_mod_cast (hj ▸ hlt)
    obtain ⟨g,hg,hg0,he⟩ := hf.analyticOrderAt_eq_natCast.mp hj.symm
    have hgc : (fun t => (g t)⁻¹) =O[𝓝 0] fun _ => (1:ℝ) :=
      (hg.continuousAt.inv₀ hg0).isBigO
    have hreg := h.mul hgc
    have hb : (fun t : ℝ => t^j) =O[𝓝 0] fun t => t^5 := by
      refine hreg.congr' ?_ (Eventually.of_forall fun t => mul_one _)
      filter_upwards [he,hg.continuousAt.eventually (isOpen_ne.mem_nhds hg0)] with t ht ht0
      change f t * (g t)⁻¹ = t^j
      rw [ht,sub_zero,smul_eq_mul,mul_assoc,mul_inv_cancel₀ ht0,mul_one]
    have hfreq : ∃ᶠ t : ℝ in 𝓝 0, t^5 ≠ 0 := by
      have hne : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
      exact ((hne.mono fun t ht => pow_ne_zero 5 ht).frequently).filter_mono nhdsWithin_le_nhds
    exact (isLittleO_pow_pow (𝕜 := ℝ) hj5).not_isBigO hfreq hb
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp horder n hn

private theorem polynomial_eval_iteratedDeriv (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun t => P.eval t) = fun t => ((derivative^[n]) P).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext t
    exact ((derivative^[n]) P).deriv

/-- Every coefficient, not just the polynomial as an approximation, is
identified with the Taylor coefficient of the exact restricted energy. -/
theorem c1_energy_jet4_coeff {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) {n : ℕ} (hn : n ≤ 4) :
    iteratedDeriv n (fun t : ℝ => c1SectionEnergy m k l (t • w)) 0 =
      (n.factorial : ℝ) * (c1EnergyJet4 m k l w).coeff n := by
  let f : ℝ → ℝ := fun t => c1SectionEnergy m k l (t • w)
  let P := c1EnergyJet4 m k l w
  let S : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
  have hf0 : AnalyticAt ℝ (c1SectionEnergy m k l) (S 0) := by
    simpa only [map_zero] using c1_section_energy_analytic_at_kite (m := m) hz
  have hf : AnalyticAt ℝ f 0 := hf0.comp (S.analyticAt 0)
  have hp : AnalyticAt ℝ (fun t => P.eval t) 0 := AnalyticOnNhd.eval_polynomial P 0 (Set.mem_univ _)
  have h := analytic_iteratedDeriv_zero_of_quarticError (hf.fun_sub hp)
    (c1_energy_quartic (m := m) hz w) (show n < 5 by omega)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hp.contDiffAt, polynomial_eval_iteratedDeriv] at h
  change iteratedDeriv n f 0 - ((derivative^[n]) P).eval 0 = 0 at h
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative] at h
  simpa [Nat.descFactorial_self,nsmul_eq_mul] using sub_eq_zero.mp h

/-- At an actual rotating equilibrium the linear Taylor coefficient vanishes
in all directions, by the exact Hamiltonian identity. -/
theorem c1_energy_jet4_linear_zero {m k l ω : ℝ} {c : ℝ × ℝ} (hm : m+3 ≠ 0)
    (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω) (w : Fin 4 → ℝ) :
    (c1EnergyJet4 m k l w).coeff 1 = 0 := by
  have hstat := c1_rotating_kite_section_equilibrium hm hz hrot
  have hH := c1_section_hamiltonian_deriv hm
    (p := (0 : Fin 4 → ℝ)) (by simp) (by simpa using hz) w
  have hD : HasDerivAt (fun t : ℝ => c1SectionEnergy m k l (t • w)) 0 0 := by
    simpa [c1SectionEnergy,hstat,c1SectionTwoForm] using hH
  have h := c1_energy_jet4_coeff (m := m) hz w (n := 1) (by decide)
  simpa [iteratedDeriv_succ, hD.deriv] using h.symm

end
end KiteDynamics
