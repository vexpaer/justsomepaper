module

public import C1Trajectory
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace KiteDynamics
open Set Filter Topology
noncomputable section

/-- Positive square-root section, with (p=0) the reference kite. -/
def c1SectionLift (m k l : ℝ) (p : Fin 4 → ℝ) : Configuration 4 :=
  let x := p 0
  let X := p 1
  let y := -k + p 2
  let Y := l + p 3
  gaugeChart (c1FixedWidth m k l x X y Y) x X y Y

def c1SectionRadicand (m k l : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  1 - (gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3))
      (p 0) (p 1) (-k+p 2) (l+p 3) -
    gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3)) 0 0 (-k) l) / 2

@[simp] theorem c1_section_radicand_zero (m k l : ℝ) :
    c1SectionRadicand m k l 0 = 1 := by
  simp [c1SectionRadicand]

@[simp] theorem c1_section_lift_zero (m k l : ℝ) :
    c1SectionLift m k l 0 = kite k l := by
  change gaugeChart (Real.sqrt (c1SectionRadicand m k l 0)) 0 0 (-k+0) (l+0) = _
  simp [kite, gaugeChart]

theorem c1_section_shape_lift {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) :
    c1ShapeDisplacement k l (c1SectionLift m k l p) = p := by
  have hw : 0 < c1FixedWidth m k l (p 0) (p 1) (-k + p 2) (l + p 3) :=
    Real.sqrt_pos.2 hp
  unfold c1ShapeDisplacement c1SectionLift
  dsimp only
  rw [baseFrame_gaugeChart hw]
  funext i
  fin_cases i <;> simp [gaugeChart]

theorem c1_section_lift_impulse {m k l : ℝ} {p : Fin 4 → ℝ}
    (hm : m+3 ≠ 0) (hp : 0 ≤ c1SectionRadicand m k l p) :
    centeredAngularImpulse (fourCirculations m) (c1SectionLift m k l p) =
      centeredAngularImpulse (fourCirculations m) (kite k l) := by
  unfold c1SectionLift
  dsimp only
  change centeredAngularImpulse (fourCirculations m)
      (gaugeChart (Real.sqrt (c1SectionRadicand m k l p)) (p 0) (p 1) (-k+p 2) (l+p 3)) =
    centeredAngularImpulse (fourCirculations m) (gaugeChart 1 0 0 (-k) l)
  rw [centeredAngularImpulse_chart _ _ _ _ _ _ hm,
      centeredAngularImpulse_chart _ _ _ _ _ _ hm, Real.sq_sqrt hp]
  unfold c1SectionRadicand
  ring

theorem c1_section_radicand_smooth (m k l : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (c1SectionRadicand m k l) := by
  unfold c1SectionRadicand gaugeImpulseShape
  fun_prop

theorem c1_section_lift_smooth {m k l : ℝ} {p : Fin 4 → ℝ} (n : WithTop ℕ∞)
    (hp : c1SectionRadicand m k l p ≠ 0) :
    ContDiffAt ℝ n (c1SectionLift m k l) p := by
  have hq : ContDiffAt ℝ n (fun v => Real.sqrt (c1SectionRadicand m k l v)) p :=
    (Real.contDiffAt_sqrt hp).comp p (c1_section_radicand_smooth m k l n).contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ n (fun q => (-Real.sqrt (c1SectionRadicand m k l q), (0 : ℝ))) p
    exact hq.neg.prodMk contDiffAt_const
  · change ContDiffAt ℝ n (fun q => (Real.sqrt (c1SectionRadicand m k l q), (0 : ℝ))) p
    exact hq.prodMk contDiffAt_const
  · change ContDiffAt ℝ n (fun q : Fin 4 → ℝ => (q 0, -k+q 2)) p
    fun_prop
  · change ContDiffAt ℝ n (fun q : Fin 4 → ℝ => (q 1, l+q 3)) p
    fun_prop

/-- Collision-free configurations form an open subset of the whole
configuration space, including non-symmetric perturbations. -/
theorem isOpen_collisionFree (n : ℕ) :
    IsOpen {z : Configuration n | CollisionFree z} := by
  classical
  have h (i j : Fin n) : IsOpen {z : Configuration n | i ≠ j → z i ≠ z j} := by
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j) :
          IsOpen {z : Configuration n | z i ≠ z j})
  have heq : {z : Configuration n | CollisionFree z} =
      ⋂ i : Fin n, ⋂ j : Fin n, {z : Configuration n | i ≠ j → z i ≠ z j} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, CollisionFree, Function.Injective]
    constructor <;> intro H i j a
    · exact fun h => a (H h)
    · exact of_not_not fun hij => H i j hij a
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => h i j

theorem c1_section_lifts_nearby {m k l : ℝ} (hm : m+3 ≠ 0)
    (hz : CollisionFree (kite k l)) :
    ∀ᶠ p in nhds (0 : Fin 4 → ℝ),
      CollisionFree (c1SectionLift m k l p) ∧
      c1ShapeDisplacement k l (c1SectionLift m k l p) = p ∧
      centeredAngularImpulse (fourCirculations m) (c1SectionLift m k l p) =
        centeredAngularImpulse (fourCirculations m) (kite k l) := by
  have hr : ContinuousAt (c1SectionRadicand m k l) (0 : Fin 4 → ℝ) :=
    (c1_section_radicand_smooth m k l 1).continuous.continuousAt
  have hp : ∀ᶠ p in nhds (0 : Fin 4 → ℝ), 0 < c1SectionRadicand m k l p :=
    hr.eventually (lt_mem_nhds (by simp))
  have hc : ContinuousAt (c1SectionLift m k l) (0 : Fin 4 → ℝ) :=
    (c1_section_lift_smooth 1 (by simp)).continuousAt
  have hfree : ∀ᶠ p in nhds (0 : Fin 4 → ℝ), CollisionFree (c1SectionLift m k l p) :=
    hc.eventually ((isOpen_collisionFree 4).mem_nhds (by simpa using hz))
  filter_upwards [hp, hfree] with p hp hfree
  exact ⟨hfree, c1_section_shape_lift hp, c1_section_lift_impulse hm hp.le⟩


/-- For distinct vortices the rational denominators are nonzero; the
self-interaction is identically zero, not a quotient to differentiate. -/
theorem vortex_velocity_smooth {N : ℕ} (γ : Fin N → ℝ) {z : Configuration N}
    (hz : CollisionFree z) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (velocity γ) z := by
  have hne (i j : Fin N) (hij : i ≠ j) : distanceSq z i j ≠ 0 := by
    intro h
    apply hij (hz (Prod.ext _ _))
    · unfold distanceSq at h
      nlinarith only [h, sq_nonneg ((z i).1-(z j).1), sq_nonneg ((z i).2-(z j).2)]
    · unfold distanceSq at h
      nlinarith only [h, sq_nonneg ((z i).1-(z j).1), sq_nonneg ((z i).2-(z j).2)]
  have hdist (i j : Fin N) : ContDiffAt ℝ n
      (fun w : Configuration N => distanceSq w i j) z := by
    unfold distanceSq
    fun_prop
  have hx (i j : Fin N) : ContDiffAt ℝ n (fun w : Configuration N => pairX w i j) z := by
    by_cases hij : i = j
    · subst j
      simpa [pairX] using (contDiffAt_const : ContDiffAt ℝ n (fun _ : Configuration N => (0 : ℝ)) z)
    · exact (show ContDiffAt ℝ n (fun w : Configuration N => -((w i).2-(w j).2)) z by
        fun_prop).div (hdist i j) (hne i j hij)
  have hy (i j : Fin N) : ContDiffAt ℝ n (fun w : Configuration N => pairY w i j) z := by
    by_cases hij : i = j
    · subst j
      simpa [pairY] using (contDiffAt_const : ContDiffAt ℝ n (fun _ : Configuration N => (0 : ℝ)) z)
    · exact (show ContDiffAt ℝ n (fun w : Configuration N => (w i).1-(w j).1) z by
        fun_prop).div (hdist i j) (hne i j hij)
  apply contDiffAt_pi.mpr
  intro i
  unfold velocity
  apply ContDiffAt.prodMk
  · exact ContDiffAt.sum fun j _ => contDiffAt_const.mul (hx i j)
  · exact ContDiffAt.sum fun j _ => contDiffAt_const.mul (hy i j)

theorem c1_section_field_smooth {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : c1SectionRadicand m k l p > 0) (hz : CollisionFree (c1SectionLift m k l p))
    (n : WithTop ℕ∞) : ContDiffAt ℝ n (c1SectionField m k l) p := by
  let q (v : Fin 4 → ℝ) : ℝ := Real.sqrt (c1SectionRadicand m k l v)
  let V (v : Fin 4 → ℝ) := velocity (fourCirculations m) (c1SectionLift m k l v)
  let spin (v : Fin 4 → ℝ) := gaugeSpin (q v) (V v 0).2 (V v 1).2
  have hq : ContDiffAt ℝ n q p :=
    (Real.contDiffAt_sqrt hp.ne').comp p (c1_section_radicand_smooth m k l n).contDiffAt
  have hV : ContDiffAt ℝ n V p :=
    (vortex_velocity_smooth (fourCirculations m) hz n).comp p (c1_section_lift_smooth n hp.ne')
  have hVi (i : Fin 4) : ContDiffAt ℝ n (fun v => V v i) p := contDiffAt_pi.mp hV i
  have hd : (2:ℝ) * q p ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hp).ne'
  have hs : ContDiffAt ℝ n spin p :=
    ((hVi 1).snd.sub (hVi 0).snd).div (contDiffAt_const.mul hq) hd
  have hl := contDiffAt_pi.mp (c1_section_lift_smooth n hp.ne')
  have hg (i : Fin 4) : ContDiffAt ℝ n
      (fun v => gaugeRelativeVelocity (q v) (V v) (c1SectionLift m k l v i) i) p := by
    change ContDiffAt ℝ n
      (fun v => ((V v i).1-((V v 0).1+(V v 1).1)/2 + spin v*(c1SectionLift m k l v i).2,
        (V v i).2-((V v 0).2+(V v 1).2)/2 - spin v*(c1SectionLift m k l v i).1)) p
    exact (((hVi i).fst.sub (((hVi 0).fst.add (hVi 1).fst).div_const 2)).add
      (hs.mul (hl i).snd)).prodMk
      (((hVi i).snd.sub (((hVi 0).snd.add (hVi 1).snd).div_const 2)).sub (hs.mul (hl i).fst))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (hg 2).fst
  · exact (hg 3).fst
  · exact (hg 2).snd
  · exact (hg 3).snd

/-- The analytic Fréchet derivative has precisely the previously certified
physical matrix entries; these are not just unrelated directional limits. -/
theorem c1_section_fderiv_matrix {k l : ℝ} (hz : CollisionFree (kite k l))
    (i j : Fin 4) :
    fderiv ℝ (c1SectionField (kiteCirculation k l) k l) 0 (c1Basis j) i =
      c1PhysicalMatrix k l i j := by
  let F := c1SectionField (kiteCirculation k l) k l
  have hF : ContDiffAt ℝ 1 F 0 := c1_section_field_smooth (by simp) (by simpa using hz) 1
  have h := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have hv : HasDerivAt (fun t : ℝ => t • c1Basis j) (c1Basis j) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const (c1Basis j)
  have hd := h.comp_hasDerivAt_of_eq 0 hv (by simp)
  exact ((hasDerivAt_pi.mp hd i).deriv).symm


/-- Local existence for the actual point-vortex ODE in the physical
configuration space, not just for the reduced coordinates. -/
theorem vortex_local_exists {N : ℕ} (γ : Fin N → ℝ) {z₀ : Configuration N}
    (hz : CollisionFree z₀) :
    ∃ z : ℝ → Configuration N, z 0 = z₀ ∧ ∀ᶠ t in nhds (0 : ℝ), SolvesAt γ z t := by
  obtain ⟨z, hz₀, ε, hε, hd⟩ :=
    (vortex_velocity_smooth γ hz 1).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h0 : (0 : ℝ) ∈ Ioo (0-ε) (0+ε) := by constructor <;> linarith
  have hd' : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt z (velocity γ (z t)) t :=
    Filter.eventually_of_mem (Ioo_mem_nhds h0.1 h0.2) hd
  have hc : ∀ᶠ t in nhds (0 : ℝ), CollisionFree (z t) :=
    (hd 0 h0).continuousAt.eventually ((isOpen_collisionFree N).mem_nhds (by simpa [hz₀] using hz))
  refine ⟨z, hz₀, ?_⟩
  filter_upwards [hc, hd'] with t hfree h
  exact ⟨hfree, fun i => ⟨(hasDerivAt_pi.mp h i).fst, (hasDerivAt_pi.mp h i).snd⟩⟩

/-- Every sufficiently small reduced initial datum is realized by a
physical trajectory on the reference impulse level, with its shape
obeying the reduced ODE through the reference initial time. -/
theorem c1_lifts_local_trajectory {m k l : ℝ} (hm : m+3 ≠ 0)
    (hz : CollisionFree (kite k l)) :
    ∀ᶠ p in nhds (0 : Fin 4 → ℝ),
      ∃ z : ℝ → Configuration 4, z 0 = c1SectionLift m k l p ∧
        c1ShapeDisplacement k l (z 0) = p ∧ ∀ᶠ t in nhds (0 : ℝ),
          SolvesAt (fourCirculations m) z t ∧
          centeredAngularImpulse (fourCirculations m) (z t) =
            centeredAngularImpulse (fourCirculations m) (kite k l) ∧
          HasDerivAt (fun u => c1ShapeDisplacement k l (z u))
            (c1SectionField m k l (c1ShapeDisplacement k l (z t))) t := by
  filter_upwards [c1_section_lifts_nearby hm hz] with p hp
  obtain ⟨z, h0, hsol⟩ := vortex_local_exists (fourCirculations m) hp.1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hsol
  let J := Icc (-r/2) (r/2)
  have hJ₀ : (0:ℝ) ∈ J := by
    dsimp [J]
    constructor <;> linarith
  have hJs (t : ℝ) (ht : t ∈ J) : SolvesAt (fourCirculations m) z t := by
    apply hball
    rw [Real.ball_eq_Ioo]
    have h₁ := ht.1
    have h₂ := ht.2
    constructor <;> linarith
  have hJ : J ∈ nhds (0:ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨z, h0, h0 ▸ hp.2.1, ?_⟩
  filter_upwards [hJ] with t ht
  have hI := (centeredAngularImpulse_constantOn hJs ht hJ₀).trans (h0 ▸ hp.2.2)
  exact ⟨hJs t ht, hI, hasDerivAt_pi.mpr (c1_solution_satisfies_section_at hm (hJs t ht) hI)⟩


/-- The reduced ODE's local solution germ is unique. -/
theorem c1_section_local_unique {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p)
    (hz : CollisionFree (c1SectionLift m k l p))
    {f g : ℝ → Fin 4 → ℝ}
    (hf : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt f (c1SectionField m k l (f t)) t)
    (hg : ∀ᶠ t in nhds (0 : ℝ), HasDerivAt g (c1SectionField m k l (g t)) t)
    (hf₀ : f 0 = p) (hg₀ : g 0 = p) : f =ᶠ[nhds (0 : ℝ)] g := by
  obtain ⟨K, s, hs, hL⟩ := (c1_section_field_smooth hp hz 1).exists_lipschitzOnWith
  have hfs : ∀ᶠ t in nhds (0 : ℝ), f t ∈ s :=
    (hf.self_of_nhds).continuousAt.eventually (hf₀ ▸ hs)
  have hgs : ∀ᶠ t in nhds (0 : ℝ), g t ∈ s :=
    (hg.self_of_nhds).continuousAt.eventually (hg₀ ▸ hs)
  exact ODE_solution_unique_of_eventually (s := fun _ => s) (v := fun _ => c1SectionField m k l)
    (Filter.Eventually.of_forall (fun _ => hL)) (hf.and hfs) (hg.and hgs) (hf₀.trans hg₀.symm)

/-- Every solution germ of the reduced ODE with sufficiently small initial
datum agrees with the shape of a solution of the physical ODE. -/
theorem c1_local_solution_realized {m k l : ℝ} (hm : m+3 ≠ 0)
    (hz : CollisionFree (kite k l)) :
    ∀ᶠ p in nhds (0 : Fin 4 → ℝ), ∀ f : ℝ → Fin 4 → ℝ, f 0 = p →
      (∀ᶠ t in nhds (0 : ℝ), HasDerivAt f (c1SectionField m k l (f t)) t) →
      ∃ z : ℝ → Configuration 4, z 0 = c1SectionLift m k l p ∧
        (∀ᶠ t in nhds (0 : ℝ), SolvesAt (fourCirculations m) z t ∧
          centeredAngularImpulse (fourCirculations m) (z t) =
            centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
        (fun t => c1ShapeDisplacement k l (z t)) =ᶠ[nhds (0 : ℝ)] f := by
  have hr : ContinuousAt (c1SectionRadicand m k l) (0 : Fin 4 → ℝ) :=
    (c1_section_radicand_smooth m k l 1).continuous.continuousAt
  have hp : ∀ᶠ p in nhds (0 : Fin 4 → ℝ), 0 < c1SectionRadicand m k l p :=
    hr.eventually (lt_mem_nhds (by simp))
  filter_upwards [hp, c1_section_lifts_nearby hm hz, c1_lifts_local_trajectory hm hz]
    with p hp hw htr
  intro f hf₀ hf
  obtain ⟨z, hz₀, hshape, hsol⟩ := htr
  exact ⟨z, hz₀, hsol.mono (fun _ h => ⟨h.1,h.2.1⟩),
    c1_section_local_unique hp hw.1 (hsol.mono (fun _ h => h.2.2)) hf hshape hf₀⟩

end
end KiteDynamics
