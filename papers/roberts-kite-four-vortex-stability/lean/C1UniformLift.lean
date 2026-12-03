module

public import C1LocalFlow

@[expose] public section

open Filter Metric Set Topology

set_option maxHeartbeats 1000000

namespace KiteDynamics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A local autonomous flow can remain in any prescribed open
neighborhood of the initial state for a common positive time,
uniformly for nearby initial states. -/
theorem autonomous_uniform_local_flow {F : X → X} {x₀ : X} {s : Set X}
    (hf : ContDiffAt ℝ 1 F x₀) (hs : IsOpen s) (hx₀ : x₀ ∈ s) :
    ∃ T > (0 : ℝ), ∃ φ : X → ℝ → X,
      ContinuousAt (fun pt : X × ℝ => φ pt.1 pt.2) (x₀, 0) ∧
      ∀ᶠ p in 𝓝 x₀, φ p 0 = p ∧ ∀ t ∈ Icc (-T) T,
        HasDerivAt (φ p) (F (φ p t)) t ∧ φ p t ∈ s := by
  obtain ⟨e, he, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, hα, hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0 < (r : ℝ) := hr
  have hmem : closedBall x₀ (r : ℝ) ×ˢ Icc (0-e) (0+e) ∈ 𝓝 (x₀, (0:ℝ)) := by
    rw [nhds_prod_eq]
    apply Filter.prod_mem_prod
    · exact closedBall_mem_nhds _ hr'
    · exact Icc_mem_nhds (by linarith) (by linarith)
  have hct : ContinuousAt α (x₀, 0) :=
    (hc _ (mem_of_mem_nhds hmem)).continuousAt hmem
  have hinit : α (x₀, 0) = x₀ := (hα x₀ (mem_closedBall_self hr'.le)).1
  have hk : ∀ᶠ pt in 𝓝 (x₀, (0:ℝ)), α pt ∈ s :=
    hct.eventually (hs.mem_nhds (by simpa [hinit] using hx₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hk
  let T := min e δ / 2
  have hT : 0 < T := half_pos (lt_min he hδ)
  have hTe : T < e := (half_lt_self (lt_min he hδ)).trans_le (min_le_left _ _)
  have hTδ : T < δ := (half_lt_self (lt_min he hδ)).trans_le (min_le_right _ _)
  refine ⟨T, hT, fun p t => α (p,t), hct, ?_⟩
  filter_upwards [closedBall_mem_nhds x₀ hr', ball_mem_nhds x₀ hδ] with p hp hpδ
  refine ⟨(hα p hp).1, fun t ht => ⟨?_, ?_⟩⟩
  · have ht' : t ∈ Ioo (0-e) (0+e) := ⟨by linarith only [ht.1,hTe], by linarith only [ht.2,hTe]⟩
    exact ((hα p hp).2 t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  · apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hpδ, by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ht).trans_lt hTδ⟩

/-- Initial shapes near a collision-free kite are realized by actual
vortex trajectories on a common time interval, not merely by germs
with a duration that could shrink to zero with the perturbation. -/
theorem c1_uniform_physical_lift {m k l : ℝ} (hm : m + 3 ≠ 0)
    (hz : CollisionFree (kite k l)) :
    ∃ T > (0 : ℝ), ∃ z : (Fin 4 → ℝ) → ℝ → Configuration 4,
      ContinuousAt (fun pt : (Fin 4 → ℝ) × ℝ => z pt.1 pt.2) (0,0) ∧
      ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), z p 0 = c1SectionLift m k l p ∧
        c1ShapeDisplacement k l (z p 0) = p ∧ ∀ t ∈ Icc (-T) T,
          SolvesAt (fourCirculations m) (z p) t ∧
          centeredAngularImpulse (fourCirculations m) (z p t) =
            centeredAngularImpulse (fourCirculations m) (kite k l) ∧
          HasDerivAt (fun u => c1ShapeDisplacement k l (z p u))
            (c1SectionField m k l (c1ShapeDisplacement k l (z p t))) t := by
  obtain ⟨T, hT, φ, hc, hφ⟩ := autonomous_uniform_local_flow
    (vortex_velocity_smooth (fourCirculations m) hz 1) (isOpen_collisionFree 4) hz
  have hL : ContinuousAt (c1SectionLift m k l) (0 : Fin 4 → ℝ) :=
    (c1_section_lift_smooth 1 (by simp)).continuousAt
  have hsmall : ∀ᶠ p in 𝓝 (0:Fin 4 → ℝ),
      φ (c1SectionLift m k l p) 0 = c1SectionLift m k l p ∧
      ∀ t ∈ Icc (-T) T,
        HasDerivAt (φ (c1SectionLift m k l p))
          (velocity (fourCirculations m) (φ (c1SectionLift m k l p) t)) t ∧
        CollisionFree (φ (c1SectionLift m k l p) t) :=
    hL.eventually (by simpa only [c1_section_lift_zero] using hφ)
  refine ⟨T, hT, fun p => φ (c1SectionLift m k l p), ?_, ?_⟩
  · have hpair : ContinuousAt (fun pt : (Fin 4 → ℝ) × ℝ =>
        (c1SectionLift m k l pt.1, pt.2)) (0,0) :=
      ((hL.comp_of_eq (continuous_fst.continuousAt :
        ContinuousAt (Prod.fst : (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ)) (0,0)) rfl)).prodMk
          continuous_snd.continuousAt
    exact hc.comp_of_eq hpair (by simp)
  · filter_upwards [hsmall, c1_section_lifts_nearby hm hz] with p hp hpL
    refine ⟨hp.1, by rw [hp.1]; exact hpL.2.1, ?_⟩
    have hq (t : ℝ) (ht : t ∈ Icc (-T) T) : SolvesAt (fourCirculations m)
        (φ (c1SectionLift m k l p)) t := by
      obtain ⟨hd, hcf⟩ := hp.2 t ht
      exact ⟨hcf, fun i => ⟨(hasDerivAt_pi.mp hd i).fst, (hasDerivAt_pi.mp hd i).snd⟩⟩
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
    have hi : centeredAngularImpulse (fourCirculations m) (φ (c1SectionLift m k l p) t) =
        centeredAngularImpulse (fourCirculations m) (kite k l) :=
      (centeredAngularImpulse_constantOn hq ht h0).trans ((congrArg _ hp.1).trans hpL.2.2)
    exact ⟨hq t ht, hi, hasDerivAt_pi.mpr (c1_solution_satisfies_section_at hm (hq t ht) hi)⟩

theorem c1_shape_continuousAt {k l : ℝ} {z₀ : Configuration 4} (hz : CollisionFree z₀) :
    ContinuousAt (c1ShapeDisplacement k l) z₀ := by
  have hr : Continuous (fun z : Configuration 4 => halfBaseNorm (halfBaseX z) (halfBaseY z)) := by
    unfold halfBaseNorm halfBaseX halfBaseY
    fun_prop
  have hz' := ((baseFrame_chart z₀ hz).1).ne'
  have ha : ContinuousAt (fun z : Configuration 4 =>
      halfBaseX z / halfBaseNorm (halfBaseX z) (halfBaseY z)) z₀ :=
    (show Continuous (halfBaseX) by unfold halfBaseX; fun_prop).continuousAt.div hr.continuousAt hz'
  have hb : ContinuousAt (fun z : Configuration 4 =>
      halfBaseY z / halfBaseNorm (halfBaseX z) (halfBaseY z)) z₀ :=
    (show Continuous (halfBaseY) by unfold halfBaseY; fun_prop).continuousAt.div hr.continuousAt hz'
  have hx (i : Fin 4) : Continuous (fun z => rawMidpointX z i) := by unfold rawMidpointX; fun_prop
  have hy (i : Fin 4) : Continuous (fun z => rawMidpointY z i) := by unfold rawMidpointY; fun_prop
  have hX (i : Fin 4) : ContinuousAt (fun z => (baseFrame z i).1) z₀ :=
    (ha.mul (hx i).continuousAt).add (hb.mul (hy i).continuousAt)
  have hY (i : Fin 4) : ContinuousAt (fun z => (baseFrame z i).2) z₀ :=
    (ha.mul (hy i).continuousAt).sub (hb.mul (hx i).continuousAt)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hX 2
  · exact hX 3
  · exact (hY 2).add continuousAt_const
  · exact (hY 3).sub continuousAt_const

theorem c1_shape_at_kite (k l : ℝ) : c1ShapeDisplacement k l (kite k l) = 0 := by
  unfold c1ShapeDisplacement
  have he : baseFrame (kite k l) = kite k l :=
    baseFrame_gaugeChart (by norm_num : (0:ℝ) < 1)
  rw [he]
  funext i
  fin_cases i <;> simp [kite]

/-- There is one common short interval on which a genuine collision-free
physical flow and a solution of the section ODE match for every perturbation
in a neighborhood of the reference shape. -/
theorem c1_uniform_matched_flows_with_linearization {m k l : ℝ} (hm : m + 3 ≠ 0) (hz : CollisionFree (kite k l)) :
    ∃ T > (0 : ℝ),
      ∃ z : (Fin 4 → ℝ) → ℝ → Configuration 4,
      ∃ φ : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ),
      (∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ),
        z p 0 = c1SectionLift m k l p ∧ φ p 0 = p ∧ ∀ t ∈ Icc (-T) T,
          SolvesAt (fourCirculations m) (z p) t ∧
          centeredAngularImpulse (fourCirculations m) (z p t) =
            centeredAngularImpulse (fourCirculations m) (kite k l) ∧
          HasDerivAt (φ p) (c1SectionField m k l (φ p t)) t ∧
          c1ShapeDisplacement k l (z p t) = φ p t) ∧
      (c1SectionField m k l 0 = 0 → φ 0 T = 0 ∧
        HasFDerivAt (fun p => φ p T)
          (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)) 0) := by
  obtain ⟨U, hU, z, hzc, hzp⟩ := c1_uniform_physical_lift hm hz
  let F := c1SectionField m k l
  have hF : ContDiffAt ℝ 1 F 0 := c1_section_field_smooth (by simp) (by simpa using hz) 1
  obtain ⟨K, s, hs, hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨V, hV, φ, _, hφ⟩ := autonomous_uniform_local_flow hF isOpen_ball (mem_ball_self hr)
  have hz0 : z 0 0 = kite k l := by
    rw [hzp.self_of_nhds.1, c1_section_lift_zero]
  have hzc' : ContinuousAt (fun pt : (Fin 4 → ℝ) × ℝ =>
      c1ShapeDisplacement k l (z pt.1 pt.2)) (0,0) :=
    (c1_shape_continuousAt hz).comp_of_eq hzc hz0
  have hnear : ∀ᶠ pt : (Fin 4 → ℝ) × ℝ in 𝓝 (0,0),
      c1ShapeDisplacement k l (z pt.1 pt.2) ∈ ball 0 r :=
    hzc'.eventually (by
      change ball 0 r ∈ 𝓝 (c1ShapeDisplacement k l (z 0 0))
      rw [hz0,c1_shape_at_kite]
      exact ball_mem_nhds _ hr)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let T := min (min U V) d / 2
  have hTp : 0 < min (min U V) d := lt_min (lt_min hU hV) hd
  have hT : 0 < T := half_pos hTp
  have hTU : T ≤ U := (half_lt_self hTp).le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTV : T ≤ V := (half_lt_self hTp).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hTd : T < d := (half_lt_self hTp).trans_le (min_le_right _ _)
  have hdata : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ),
      z p 0 = c1SectionLift m k l p ∧ φ p 0 = p ∧ ∀ t ∈ Icc (-T) T,
        SolvesAt (fourCirculations m) (z p) t ∧
        centeredAngularImpulse (fourCirculations m) (z p t) =
          centeredAngularImpulse (fourCirculations m) (kite k l) ∧
        HasDerivAt (φ p) (F (φ p t)) t ∧
        c1ShapeDisplacement k l (z p t) = φ p t ∧ φ p t ∈ s := by
    filter_upwards [hzp,hφ,ball_mem_nhds (0 : Fin 4 → ℝ) hd] with p hzp hφp hpd
    let ψ := fun t => c1ShapeDisplacement k l (z p t)
    have hpz (t : ℝ) (ht : t ∈ Icc (-T) T) := hzp.2.2 t
      ⟨(neg_le_neg hTU).trans ht.1, ht.2.trans hTU⟩
    have hpr (t : ℝ) (ht : t ∈ Icc (-T) T) := hφp.2 t
      ⟨(neg_le_neg hTV).trans ht.1, ht.2.trans hTV⟩
    have hps (t : ℝ) (ht : t ∈ Icc (-T) T) : ψ t ∈ s := by
      have hp₂ : (p,t) ∈ ball ((0 : Fin 4 → ℝ),(0:ℝ)) d := by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hpd, by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr ht).trans_lt hTd⟩
      exact hsub (hball (p,t) hp₂)
    have hEq : EqOn ψ (φ p) (Icc (-T) T) := by
      refine ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => s) (K := K)
        (f := ψ) (g := φ p) (a := -T) (b := T) (t₀ := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => hLip
      · exact ⟨by linarith, hT⟩
      · exact fun t ht => (hpz t ht).2.2.continuousAt.continuousWithinAt
      · exact fun t ht => (hpz t (Ioo_subset_Icc_self ht)).2.2
      · exact fun t ht => hps t (Ioo_subset_Icc_self ht)
      · exact fun t ht => (hpr t ht).1.continuousAt.continuousWithinAt
      · exact fun t ht => (hpr t (Ioo_subset_Icc_self ht)).1
      · exact fun t ht => hsub (hpr t (Ioo_subset_Icc_self ht)).2
      · exact hzp.2.1.trans hφp.1.symm
    exact ⟨hzp.1,hφp.1,fun t ht => ⟨(hpz t ht).1,(hpz t ht).2.1,(hpr t ht).1,hEq ht,hsub (hpr t ht).2⟩⟩


  refine ⟨T,hT,z,φ,hdata.mono (fun p hp => ⟨hp.1,hp.2.1,fun t ht =>
    ⟨(hp.2.2 t ht).1,(hp.2.2 t ht).2.1,(hp.2.2 t ht).2.2.1,(hp.2.2 t ht).2.2.2.1⟩⟩),?_⟩
  intro hF0
  have hF0' : F 0 = 0 := hF0
  have hφb : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), φ p 0 = p ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt (φ p) (F (φ p t)) t ∧ ‖φ p t‖ ≤ Real.exp ((K:ℝ)*T) * ‖p‖ := by
    filter_upwards [hdata] with p hp
    have h (t : ℝ) (ht : t ∈ Icc 0 T) := hp.2.2 t
      ⟨(neg_nonpos.mpr hT.le).trans ht.1,ht.2⟩
    have hd0 (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : Fin 4 → ℝ)) (F 0) t := by
      rw [hF0']
      exact hasDerivAt_const t _
    have hd := dist_le_of_trajectories_ODE_of_mem
      (v := fun _ => F) (s := fun _ => s) (K := K) (f := φ p) (g := fun _ => 0)
      (a := 0) (b := T) (δ := ‖p‖)
      (fun _ _ => hLip)
      (fun t ht => (h t ht).2.2.1.continuousAt.continuousWithinAt)
      (fun t ht => (h t ⟨ht.1,ht.2.le⟩).2.2.1.hasDerivWithinAt)
      (fun t ht => (h t ⟨ht.1,ht.2.le⟩).2.2.2.2)
      continuousOn_const (fun t _ => (hd0 t).hasDerivWithinAt)
      (fun _ _ => mem_of_mem_nhds hs) (by simp [hp.2.1])
    refine ⟨hp.2.1, fun t ht => ⟨(h t ht).2.2.1,?_⟩⟩
    have hb := hd t ht
    rw [dist_zero_right,sub_zero] at hb
    calc
      _ ≤ ‖p‖ * Real.exp ((K:ℝ)*t) := hb
      _ ≤ ‖p‖ * Real.exp ((K:ℝ)*T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨?_, ?_⟩
  · apply norm_le_zero_iff.mp
    simpa using (hφb.self_of_nhds.2 T ⟨hT.le,le_rfl⟩).2
  change HasFDerivAt (fun p => φ p T) (NormedSpace.exp (T • fderiv ℝ F 0)) 0
  apply flow_time_hasFDerivAt_zero (E := fun t => NormedSpace.exp (t • fderiv ℝ F 0))
    hF0' (hF.differentiableAt (by norm_num)).hasFDerivAt hT.le (Real.exp_nonneg _) hφb
  · simp; rfl
  · intro p t
    have hx := hasDerivAt_exp_smul_const' (fderiv ℝ F 0) t
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ (Fin 4 → ℝ) p).hasFDerivAt.comp_hasDerivAt t hx

theorem c1_uniform_matched_flows {m k l : ℝ} (hm : m + 3 ≠ 0) (hz : CollisionFree (kite k l)) :
    ∃ T > (0 : ℝ),
      ∃ z : (Fin 4 → ℝ) → ℝ → Configuration 4,
      ∃ φ : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ),
      ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ),
        z p 0 = c1SectionLift m k l p ∧ φ p 0 = p ∧ ∀ t ∈ Icc (-T) T,
          SolvesAt (fourCirculations m) (z p) t ∧
          centeredAngularImpulse (fourCirculations m) (z p t) =
            centeredAngularImpulse (fourCirculations m) (kite k l) ∧
          HasDerivAt (φ p) (c1SectionField m k l (φ p t)) t ∧
          c1ShapeDisplacement k l (z p t) = φ p t := by
  obtain ⟨T,hT,z,φ,h,_⟩ := c1_uniform_matched_flows_with_linearization hm hz
  exact ⟨T,hT,z,φ,h⟩

/-- The gauge lift of the shape of any physical state on the reference
impulse level is exactly that state's intrinsic rigid representative. -/
theorem c1_shape_lift_eq_baseFrame {m k l : ℝ} (hm : m+3 ≠ 0) {q : Configuration 4}
    (hq : CollisionFree q)
    (hi : centeredAngularImpulse (fourCirculations m) q =
      centeredAngularImpulse (fourCirculations m) (kite k l)) :
    c1SectionLift m k l (c1ShapeDisplacement k l q) = baseFrame q := by
  obtain ⟨_, hq'⟩ := baseFrame_chart q hq
  have hw := c1_width_on_actual_impulse hm hq hi
  dsimp only at hw
  unfold c1SectionLift c1ShapeDisplacement
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [Matrix.head_cons, Matrix.tail_cons]
  rw [show -k+((baseFrame q 2).2+k) = (baseFrame q 2).2 by ring,
      show l+((baseFrame q 3).2-l) = (baseFrame q 3).2 by ring, ← hw]
  exact hq'.symm

theorem rotateAbout_origin_inverse (θ : ℝ) (p : ℝ × ℝ) :
    rotateAbout (0,0) (-θ) (rotateAbout (0,0) θ p) = p := by
  apply Prod.ext
  · simp only [rotateAbout,rotateVector,Real.cos_neg,Real.sin_neg,zero_add,sub_zero]
    linear_combination p.1 * Real.sin_sq_add_cos_sq θ
  · simp only [rotateAbout,rotateVector,Real.cos_neg,Real.sin_neg,zero_add,sub_zero]
    linear_combination p.2 * Real.sin_sq_add_cos_sq θ

/-- The matched section flow continues from an arbitrary physical
representative of the same shape, for the same common time, by a single
constant rigid transformation of the whole trajectory. -/
theorem c1_uniform_restart_with_linearization {m k l : ℝ} (hm : m + 3 ≠ 0) (hz : CollisionFree (kite k l)) :
    ∃ T > (0 : ℝ), ∃ φ : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ),
      (∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ),
        φ p 0 = p ∧ (∀ t ∈ Icc (-T) T, HasDerivAt (φ p) (c1SectionField m k l (φ p t)) t) ∧
        ∀ q : Configuration 4, CollisionFree q →
          centeredAngularImpulse (fourCirculations m) q =
            centeredAngularImpulse (fourCirculations m) (kite k l) →
          c1ShapeDisplacement k l q = p →
          ∃ w : ℝ → Configuration 4, w 0 = q ∧ ∀ t ∈ Icc (-T) T,
            SolvesAt (fourCirculations m) w t ∧
            centeredAngularImpulse (fourCirculations m) (w t) =
              centeredAngularImpulse (fourCirculations m) (kite k l) ∧
            c1ShapeDisplacement k l (w t) = φ p t) ∧
      (c1SectionField m k l 0 = 0 → φ 0 T = 0 ∧
        HasFDerivAt (fun p => φ p T)
          (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)) 0) := by
  obtain ⟨T, hT, z, φ, h, hD⟩ := c1_uniform_matched_flows_with_linearization hm hz
  refine ⟨T,hT,φ,?_,hD⟩
  filter_upwards [h] with p hp
  refine ⟨hp.2.1, fun t ht => (hp.2.2 t ht).2.2.1, ?_⟩
  intro q hq hi hqp
  obtain ⟨d, θ, hbase⟩ := baseFrame_eq_fixed_rigid q hq
  let w : ℝ → Configuration 4 := fun t =>
    shiftConfiguration (-d) (fun j => rotateAbout (0,0) (-θ) (z p t j))
  have hzp : z p 0 = baseFrame q := by
    rw [hp.1, ← hqp, c1_shape_lift_eq_baseFrame hm hq hi]
  have h0 : w 0 = q := by
    funext j
    change shiftConfiguration (-d) (fun i => rotateAbout (0,0) (-θ) (z p 0 i)) j = q j
    rw [hzp,hbase]
    simp [shiftConfiguration,rotateAbout_origin_inverse]
  have hsol (t : ℝ) (ht : t ∈ Icc (-T) T) : SolvesAt (fourCirculations m) w t :=
    solvesAt_shift (solvesAt_rotate (hp.2.2 t ht).1 (0,0) (-θ)) (-d)
  refine ⟨w,h0,?_⟩
  intro t ht
  have hIt := (centeredAngularImpulse_constantOn hsol ht ⟨by linarith,hT.le⟩).trans
    ((congrArg _ h0).trans hi)
  refine ⟨hsol t ht,hIt,?_⟩
  have hSh : c1ShapeDisplacement k l (w t) = c1ShapeDisplacement k l (z p t) := by
    simp [w,c1ShapeDisplacement,baseFrame_shift,baseFrame_rotate]
  exact hSh.trans (hp.2.2 t ht).2.2.2

theorem c1_uniform_restart {m k l : ℝ} (hm : m + 3 ≠ 0) (hz : CollisionFree (kite k l)) :
    ∃ T > (0 : ℝ), ∃ φ : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ),
      ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ),
        φ p 0 = p ∧ (∀ t ∈ Icc (-T) T, HasDerivAt (φ p) (c1SectionField m k l (φ p t)) t) ∧
        ∀ q : Configuration 4, CollisionFree q →
          centeredAngularImpulse (fourCirculations m) q =
            centeredAngularImpulse (fourCirculations m) (kite k l) →
          c1ShapeDisplacement k l q = p →
          ∃ w : ℝ → Configuration 4, w 0 = q ∧ ∀ t ∈ Icc (-T) T,
            SolvesAt (fourCirculations m) w t ∧
            centeredAngularImpulse (fourCirculations m) (w t) =
              centeredAngularImpulse (fourCirculations m) (kite k l) ∧
            c1ShapeDisplacement k l (w t) = φ p t := by
  obtain ⟨T,hT,φ,h,_⟩ := c1_uniform_restart_with_linearization hm hz
  exact ⟨T,hT,φ,h⟩

/-- Every configuration made sufficiently close to the reference by
a common planar rigid motion has small intrinsic shape. The radius
is independent of both the translation and the rotation. -/
theorem c1_shape_uniform_near_rigid_orbit {k l : ℝ} (hz : CollisionFree (kite k l)) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (q : Configuration 4) (d : ℝ × ℝ) (θ : ℝ),
      ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (q i)) - kite k l‖ < δ →
      ‖c1ShapeDisplacement k l q‖ < ε := by
  intro ε hε
  have h : ∀ᶠ q in 𝓝 (kite k l), c1ShapeDisplacement k l q ∈ ball 0 ε :=
    (c1_shape_continuousAt hz).eventually (by
      change ball 0 ε ∈ 𝓝 (c1ShapeDisplacement k l (kite k l))
      rw [c1_shape_at_kite]
      exact ball_mem_nhds _ hε)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp h
  refine ⟨δ,hδ,?_⟩
  intro q d θ hq
  have h' := h _ (by simpa only [mem_ball,dist_eq_norm] using hq)
  simpa only [mem_ball,dist_zero_right,c1ShapeDisplacement,baseFrame_shift,baseFrame_rotate] using h'

end KiteDynamics
