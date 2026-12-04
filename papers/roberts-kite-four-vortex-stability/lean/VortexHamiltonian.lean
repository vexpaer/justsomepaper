module

public import VortexScaling
public import C1SectionGeometry

@[expose] public section

namespace KiteDynamics

open Finset Filter
open scoped Topology

noncomputable section

/-- The circulation-weighted alternating form with the convention
Ω(X_H, v) = dH(v). -/
def vortexTwoForm {n : ℕ} (γ : Fin n → ℝ) (u v : Configuration n) : ℝ :=
  ∑ i, γ i * ((u i).1 * (v i).2 - (u i).2 * (v i).1)

private def energyPair {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (v : Configuration n) (i j : Fin n) : ℝ :=
  γ i * γ j * (pairY z i j * (v i).1 - pairX z i j * (v i).2)

private theorem pairEnergy_deriv {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} {v : Configuration n} (hz : CollisionFree (z t))
    (h : ∀ i, HasDerivAt (fun s => (z s i).1) (v i).1 t ∧
      HasDerivAt (fun s => (z s i).2) (v i).2 t) (i j : Fin n) :
    HasDerivAt (fun s => γ i * γ j * Real.log (distanceSq (z s) i j))
      (2 * (energyPair γ (z t) v i j +
            energyPair γ (z t) v j i)) t := by
  by_cases hij : i = j
  · subst j
    simp only [distanceSq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.log_zero,
      mul_zero, zero_mul, energyPair, pairX, pairY, neg_zero, zero_div]
    exact hasDerivAt_const t (0 : ℝ)
  · have dx := (h i).1.sub (h j).1
    have dy := (h i).2.sub (h j).2
    have hd := (dx.pow 2).add (dy.pow 2)
    have hne : distanceSq (z t) i j ≠ 0 := by
      intro hzero
      apply hij (hz (Prod.ext _ _))
      all_goals
        unfold distanceSq at hzero
        nlinarith only [hzero, sq_nonneg ((z t i).1 - (z t j).1),
          sq_nonneg ((z t i).2 - (z t j).2)]
    have hlog := (hd.log hne).const_mul (γ i * γ j)
    convert hlog using 1
    · rfl
    · unfold energyPair pairY pairX
      rw [distanceSq_comm (z t) j i]
      unfold distanceSq
      norm_num
      ring

/-- The exact Hamiltonian identity along any differentiable test path, rather
than only conservation along solutions of the vortex equations. -/
theorem hamiltonian_path_deriv {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} {v : Configuration n}
    (hz : CollisionFree (z t))
    (h : ∀ i, HasDerivAt (fun s => (z s i).1) (v i).1 t ∧
      HasDerivAt (fun s => (z s i).2) (v i).2 t) :
    HasDerivAt (fun s => hamiltonian γ (z s))
      (vortexTwoForm γ (velocity γ (z t)) v) t := by
  have hd := (HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun i _ =>
    HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ =>
      pairEnergy_deriv (γ := γ) hz h i j).const_mul (-(1/4 : ℝ))
  unfold hamiltonian
  convert hd using 1
  have hsum : (∑ i, ∑ j, energyPair γ (z t) v i j) =
      -(vortexTwoForm γ (velocity γ (z t)) v) := by
    unfold vortexTwoForm
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    change _ = -(γ i * ((∑ j, γ j * pairX (z t) i j) * (v i).2 -
      (∑ j, γ j * pairY (z t) i j) * (v i).1))
    simp only [sum_mul, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    unfold energyPair
    ring
  simp only [← mul_sum, sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => energyPair γ (z t) v j i), hsum]
  ring

/-- The infinitesimal rotation about a fixed center. -/
def rotationGenerator {n : ℕ} (c : ℝ × ℝ) (z : Configuration n) : Configuration n :=
  fun i => (c.2 - (z i).2, (z i).1 - c.1)

/-- Against a tangent to fixed angular impulse, the infinitesimal rotating
frame correction contributes zero to the Hamiltonian identity. -/
theorem rotation_twoForm_zero_of_impulse_tangent {n : ℕ} {γ : Fin n → ℝ}
    {c : ℝ × ℝ} {z : ℝ → Configuration n} {t : ℝ} {v : Configuration n}
    (h : ∀ i, HasDerivAt (fun s => (z s i).1) (v i).1 t ∧
      HasDerivAt (fun s => (z s i).2) (v i).2 t)
    (hI : HasDerivAt (fun s => angularImpulse γ c (z s)) 0 t) :
    vortexTwoForm γ (rotationGenerator c (z t)) v = 0 := by
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun i _ =>
    ((((h i).1.sub_const c.1).pow 2).add
      (((h i).2.sub_const c.2).pow 2)).const_mul (γ i)
  have hd' : HasDerivAt (fun s => angularImpulse γ c (z s))
      (-2 * vortexTwoForm γ (rotationGenerator c (z t)) v) t := by
    unfold angularImpulse
    convert hd using 1
    simp only [vortexTwoForm, rotationGenerator, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have e := hI.unique hd'
  linarith

/-- The horizontal chart recentered at the circulation centroid. The same
linear formula describes its tangent vectors. -/
def circulationGauge (m q x X y Y : ℝ) : Configuration 4 :=
  shiftConfiguration (-gaugeCentroid m x X y Y) (gaugeChart q x X y Y)

/-- After centering and fixing the base angle, the two-form is the constant
block `G`, with no half-width terms. Consequently substituting a variable
half-width on a fixed-impulse level does not change this form. -/
theorem vortexTwoForm_circulationGauge {m : ℝ} (hm : m + 3 ≠ 0)
    (q x X y Y r u U v V : ℝ) :
    vortexTwoForm (fourCirculations m) (circulationGauge m q x X y Y)
      (circulationGauge m r u U v V) =
      ((m+2)/(m+3)) * (x*v-y*u) + (-m/(m+3)) * (x*V+X*v-y*U-Y*u) +
        (3*m/(m+3)) * (X*V-Y*U) := by
  norm_num [vortexTwoForm,fourCirculations,circulationGauge,shiftConfiguration,
    gaugeCentroid,gaugeChart,Fin.sum_univ_succ]
  field_simp [hm]
  ring

theorem circulationGauge_form_det {m : ℝ} (hm : m + 3 ≠ 0) :
    ((m+2)/(m+3)) * (3*m/(m+3)) - (-m/(m+3))^2 = 2*m/(m+3) := by
  field_simp [hm]
  ring

/-- In the centered, horizontal chart the physical velocity minus the base
rotation is precisely the centered lift of the four moving-frame components
and the horizontal base-width velocity. -/
theorem circulationGauge_rotating_velocity {m q : ℝ} (hm : m+3 ≠ 0) (hq : q ≠ 0)
    (x X y Y : ℝ) :
    let γ := fourCirculations m
    let Z := circulationGauge m q x X y Y
    let v := velocity γ (gaugeChart q x X y Y)
    let w := gaugeVelocity γ q x X y Y
    let ω := gaugeSpin q (v 0).2 (v 1).2
    velocity γ Z - ω • rotationGenerator (0,0) Z =
      circulationGauge m (((v 1).1-(v 0).1)/2) (w 2).1 (w 3).1 (w 2).2 (w 3).2 := by
  dsimp only
  generalize hZ : gaugeChart q x X y Y = z
  generalize hV : velocity (fourCirculations m) z = v
  have fx := linearImpulseX_flux (fourCirculations m) z
  have fy := linearImpulseY_flux (fourCirculations m) z
  rw [hV] at fx fy
  norm_num [fourCirculations,Fin.sum_univ_succ] at fx fy
  have hT : velocity (fourCirculations m) (circulationGauge m q x X y Y) = v := by
    funext i
    unfold circulationGauge
    rw [velocity_shift,hZ,hV]
  rw [hT]
  simp only [gaugeVelocity,hZ,hV]
  rw [← hZ]
  funext i
  fin_cases i <;> ext <;>
    norm_num [circulationGauge,shiftConfiguration,gaugeChart,gaugeCentroid,
      gaugeRelativeVelocity,rotationGenerator,gaugeSpin] <;>
    field_simp [hm,hq]
  all_goals first
    | (linear_combination (2*q) * fx)
    | (linear_combination (2*q) * fy)

theorem circulationGauge_hasDerivAt
    {m : ℝ} {q x X y Y : ℝ → ℝ} {dq dx dX dy dY : ℝ}
    (hq : HasDerivAt q dq 0) (hx : HasDerivAt x dx 0) (hX : HasDerivAt X dX 0)
    (hy : HasDerivAt y dy 0) (hY : HasDerivAt Y dY 0) (i : Fin 4) :
    HasDerivAt (fun t => (circulationGauge m (q t) (x t) (X t) (y t) (Y t) i).1)
      (circulationGauge m dq dx dX dy dY i).1 0 ∧
    HasDerivAt (fun t => (circulationGauge m (q t) (x t) (X t) (y t) (Y t) i).2)
      (circulationGauge m dq dx dX dy dY i).2 0 := by
  have h := gauge_chart_hasDerivAt hq hx hX hy hY i
  have hcX := (hx.add (hX.const_mul m)).div_const (m+3)
  have hcY := (hy.add (hY.const_mul m)).div_const (m+3)
  constructor
  · convert h.1.sub hcX using 1
    · funext t
      simp only [circulationGauge,shiftConfiguration,gaugeCentroid,Prod.fst_neg,
        sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    · simp only [circulationGauge,shiftConfiguration,gaugeCentroid,Prod.fst_neg,
        sub_eq_add_neg]
  · convert h.2.sub hcY using 1
    · funext t
      simp only [circulationGauge,shiftConfiguration,gaugeCentroid,Prod.snd_neg,
        sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    · simp only [circulationGauge,shiftConfiguration,gaugeCentroid,Prod.snd_neg,
        sub_eq_add_neg]

theorem vortexTwoForm_sub_smul {n : ℕ} (γ : Fin n → ℝ) (a : ℝ)
    (u r v : Configuration n) :
    vortexTwoForm γ (u-a • r) v = vortexTwoForm γ u v - a * vortexTwoForm γ r v := by
  simp only [vortexTwoForm,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.smul_apply,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

theorem hamiltonian_shift {n : ℕ} (γ : Fin n → ℝ) (d : ℝ × ℝ) (z : Configuration n) :
    hamiltonian γ (shiftConfiguration d z) = hamiltonian γ z := by
  simp only [hamiltonian,distanceSq_shift]

theorem angularImpulse_circulationGauge (m q x X y Y : ℝ) :
    angularImpulse (fourCirculations m) (0,0) (circulationGauge m q x X y Y) =
      centeredAngularImpulse (fourCirculations m) (gaugeChart q x X y Y) := by
  have hcenter : circulationCenter (fourCirculations m) (gaugeChart q x X y Y) =
      gaugeCentroid m x X y Y := by
    unfold circulationCenter
    rw [totalCirculation_four]
    ext <;> norm_num [gaugeChart,fourCirculations,Fin.sum_univ_succ,gaugeCentroid]
  simp only [centeredAngularImpulse,hcenter,circulationGauge,angularImpulse,
    shiftConfiguration,Prod.fst_neg,Prod.snd_neg,sub_eq_add_neg,neg_zero,add_zero]

/-- The constant alternating form on the four fixed-impulse coordinates. -/
def c1SectionTwoForm (m : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ((m+2)/(m+3)) * (u 0*v 2-u 2*v 0) +
  (-m/(m+3)) * (u 0*v 3+u 1*v 2-u 2*v 1-u 3*v 0) +
  (3*m/(m+3)) * (u 1*v 3-u 3*v 1)

/-- The real nonlinear C1 section itself is Hamiltonian, with constant form
`c1SectionTwoForm` and the restriction of the actual logarithmic energy.
The identity holds for every direction, not only along solutions. -/
theorem c1_section_hamiltonian_deriv {m k l : ℝ} (hm : m+3 ≠ 0)
    {p : Fin 4 → ℝ} (hp : 0 < c1SectionRadicand m k l p)
    (hz : CollisionFree (c1SectionLift m k l p)) (w : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ => hamiltonian (fourCirculations m)
      (c1SectionLift m k l (p+t • w)))
      (c1SectionTwoForm m (c1SectionField m k l p) w) 0 := by
  let γ := fourCirculations m
  let P := fun t : ℝ => p+t • w
  have hP : P 0 = p := by simp [P]
  let Q := fun t => Real.sqrt (c1SectionRadicand m k l (P t))
  have hpos : 0 < c1SectionRadicand m k l (P 0) := by rwa [hP]
  have hqpos : 0 < Q 0 := Real.sqrt_pos.2 hpos
  have hr : DifferentiableAt ℝ (fun t => c1SectionRadicand m k l (P t)) 0 := by
    unfold c1SectionRadicand gaugeImpulseShape P
    fun_prop
  have hq : DifferentiableAt ℝ Q 0 :=
    ((Real.contDiffAt_sqrt (n := 1) hpos.ne').differentiableAt (by norm_num)).comp 0 hr
  let Z := fun t => circulationGauge m (Q t) (P t 0) (P t 1) (-k+P t 2) (l+P t 3)
  let dZ := circulationGauge m (deriv Q 0) (w 0) (w 1) (w 2) (w 3)
  have hD (i : Fin 4) : HasDerivAt (fun t => P t i) (w i) 0 := by
    simpa only [P,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using
      (((hasDerivAt_id (0:ℝ)).mul_const (w i)).const_add (p i))
  have hZ (i : Fin 4) : HasDerivAt (fun t => (Z t i).1) (dZ i).1 0 ∧
      HasDerivAt (fun t => (Z t i).2) (dZ i).2 0 :=
    circulationGauge_hasDerivAt hq.hasDerivAt (hD 0) (hD 1)
      ((hD 2).const_add (-k)) ((hD 3).const_add l) i
  have hI : HasDerivAt (fun t => angularImpulse γ (0,0) (Z t)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (centeredAngularImpulse γ (kite k l))).congr_of_eventuallyEq
    have hn := hr.continuousAt.eventually (lt_mem_nhds hpos)
    filter_upwards [hn] with t ht
    change 0 < c1SectionRadicand m k l (P t) at ht
    dsimp only [Z]
    rw [angularImpulse_circulationGauge _ _ _ _ _ _]
    exact c1_section_lift_impulse hm ht.le
  have hcol : CollisionFree (Z 0) := by
    intro i j hij
    apply hz
    change shiftConfiguration (-gaugeCentroid m (P 0 0) (P 0 1) (-k+P 0 2) (l+P 0 3))
       (c1SectionLift m k l (P 0)) i =
      shiftConfiguration (-gaugeCentroid m (P 0 0) (P 0 1) (-k+P 0 2) (l+P 0 3))
       (c1SectionLift m k l (P 0)) j at hij
    rw [hP] at hij
    exact Prod.ext (by simpa [shiftConfiguration] using congrArg Prod.fst hij)
      (by simpa [shiftConfiguration] using congrArg Prod.snd hij)
  have hRot := rotation_twoForm_zero_of_impulse_tangent hZ hI
  let z0 := c1SectionLift m k l (P 0)
  let v := velocity γ z0
  let ω := gaugeSpin (Q 0) (v 0).2 (v 1).2
  have hf := circulationGauge_rotating_velocity hm hqpos.ne'
    (P 0 0) (P 0 1) (-k+P 0 2) (l+P 0 3)
  change velocity γ (Z 0) - ω • rotationGenerator (0,0) (Z 0) =
      circulationGauge m (((v 1).1-(v 0).1)/2)
        (c1SectionField m k l (P 0) 0) (c1SectionField m k l (P 0) 1)
        (c1SectionField m k l (P 0) 2) (c1SectionField m k l (P 0) 3) at hf
  have hForm : vortexTwoForm γ (velocity γ (Z 0)) dZ =
      c1SectionTwoForm m (c1SectionField m k l p) w := by
    have h := congrArg (fun u => vortexTwoForm γ u dZ) hf
    simp only [vortexTwoForm_sub_smul,hRot,mul_zero,sub_zero] at h
    rw [h,hP]
    exact vortexTwoForm_circulationGauge hm _ _ _ _ _ _ _ _ _ _
  have hH := hamiltonian_path_deriv (γ := γ) hcol hZ
  rw [hForm] at hH
  convert hH using 1
  funext t
  exact (hamiltonian_shift γ _ (c1SectionLift m k l (P t))).symm

/-- The reduced form has trivial left kernel when the moving vortex
has nonzero strength and the circulation centroid is defined. -/
theorem c1_section_twoForm_nondegenerate {m : ℝ} (hm : m+3 ≠ 0) (hm0 : m ≠ 0)
    {u : Fin 4 → ℝ} (h : ∀ v, c1SectionTwoForm m u v = 0) : u = 0 := by
  let a := (m+2)/(m+3)
  let b := -m/(m+3)
  let c := 3*m/(m+3)
  have hdet : a*c-b^2 ≠ 0 := by
    change ((m+2)/(m+3)) * (3*m/(m+3)) - (-m/(m+3))^2 ≠ 0
    rw [circulationGauge_form_det hm]
    exact div_ne_zero (mul_ne_zero (by norm_num) hm0) hm
  have e2 : a*u 0+b*u 1 = 0 := by
    simpa [c1SectionTwoForm,a,b] using h (![0,0,1,0])
  have e3 : b*u 0+c*u 1 = 0 := by
    simpa [c1SectionTwoForm,b,c,add_comm] using h (![0,0,0,1])
  have e0 : -(a*u 2+b*u 3) = 0 := by
    convert h (![1,0,0,0]) using 1
    norm_num [c1SectionTwoForm,a,b,c]
    ring
  have e1 : -(b*u 2+c*u 3) = 0 := by
    convert h (![0,1,0,0]) using 1
    norm_num [c1SectionTwoForm,a,b,c]
    ring
  have hA : (a*c-b^2)*u 0 = 0 := by linear_combination c*e2-b*e3
  have hB : (a*c-b^2)*u 1 = 0 := by linear_combination a*e3-b*e2
  have hC : (a*c-b^2)*u 2 = 0 := by linear_combination b*e1-c*e0
  have hD : (a*c-b^2)*u 3 = 0 := by linear_combination b*e0-a*e1
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp hA).resolve_left hdet
  · exact (mul_eq_zero.mp hB).resolve_left hdet
  · exact (mul_eq_zero.mp hC).resolve_left hdet
  · exact (mul_eq_zero.mp hD).resolve_left hdet

end
end KiteDynamics
