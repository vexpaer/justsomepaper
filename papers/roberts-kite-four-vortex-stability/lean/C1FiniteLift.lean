module

public import C1UniformLift
public import C1ConeEscape

@[expose] public section

open Filter Metric Set Topology

namespace KiteDynamics

/-- Two physical solutions meeting at the same configuration can be joined,
including at the seam: their one-sided derivatives are the same velocity. -/
theorem solvesAt_join {n : ℕ} {γ : Fin n → ℝ} {z w : ℝ → Configuration n}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hjoin : z a = w 0)
    (hz : ∀ t ∈ Icc 0 a, SolvesAt γ z t) (hw : ∀ t ∈ Icc 0 b, SolvesAt γ w t) :
    ∀ t ∈ Icc 0 (a+b), SolvesAt γ (fun s => if s ≤ a then z s else w (s-a)) t := by
  let y : ℝ → Configuration n := fun s => if s ≤ a then z s else w (s-a)
  have hleft (s : ℝ) (hs : s ≤ a) : y s = z s := ite_eq_left hs
  have hright (s : ℝ) (hs : a ≤ s) : y s = w (s-a) := by
    rcases hs.eq_or_lt with h | h
    · subst s
      simpa [y] using hjoin
    · exact ite_eq_right h.not_ge
  have hshift (t : ℝ) (ht : t-a ∈ Icc 0 b) : SolvesAt γ (fun s => w (s-a)) t := by
    obtain ⟨hc, hd⟩ := hw (t-a) ht
    refine ⟨hc, fun i => ⟨?_, ?_⟩⟩
    · simpa [Function.comp_def] using
        ((hd i).1.comp t ((hasDerivAt_id' t).sub_const a))
    · simpa [Function.comp_def] using
        ((hd i).2.comp t ((hasDerivAt_id' t).sub_const a))
  intro t ht
  change SolvesAt γ y t
  rcases lt_trichotomy t a with h | hmid | h
  · obtain ⟨hc,hd⟩ := hz t ⟨ht.1,h.le⟩
    rw [← hleft t h.le] at hc
    refine ⟨hc, fun i => ⟨?_, ?_⟩⟩ <;> rw [hleft t h.le]
    · exact (hd i).1.congr_of_eventuallyEq
        ((gt_mem_nhds h).mono (fun s hs => congrArg (fun q : Configuration n => (q i).1) (hleft s hs.le)))
    · exact (hd i).2.congr_of_eventuallyEq
        ((gt_mem_nhds h).mono (fun s hs => congrArg (fun q : Configuration n => (q i).2) (hleft s hs.le)))
  · subst t
    obtain ⟨hc,hd⟩ := hz a ⟨ha,le_rfl⟩
    have he := hshift a (by simpa using hb)
    have hay := hleft a le_rfl
    have har := hright a le_rfl
    refine ⟨hay ▸ hc, fun i => ⟨?_, ?_⟩⟩
    · have hL := (hd i).1.hasDerivWithinAt.congr_of_mem
        (s := Iic a) (fun s hs => congrArg (fun q : Configuration n => (q i).1) (hleft s hs))
        (show a ∈ Iic a from le_rfl)
      have hR := (he.2 i).1.hasDerivWithinAt.congr_of_mem
        (s := Ici a) (fun s hs => congrArg (fun q : Configuration n => (q i).1) (hright s hs))
        (show a ∈ Ici a from le_rfl)
      rw [← hay] at hL
      change HasDerivWithinAt _ (velocity γ (w (a-a)) i).1 _ _ at hR
      rw [← har] at hR
      exact (hL.union hR).hasDerivAt (by simp)
    · have hL := (hd i).2.hasDerivWithinAt.congr_of_mem
        (s := Iic a) (fun s hs => congrArg (fun q : Configuration n => (q i).2) (hleft s hs))
        (show a ∈ Iic a from le_rfl)
      have hR := (he.2 i).2.hasDerivWithinAt.congr_of_mem
        (s := Ici a) (fun s hs => congrArg (fun q : Configuration n => (q i).2) (hright s hs))
        (show a ∈ Ici a from le_rfl)
      rw [← hay] at hL
      change HasDerivWithinAt _ (velocity γ (w (a-a)) i).2 _ _ at hR
      rw [← har] at hR
      exact (hL.union hR).hasDerivAt (by simp)
  · obtain ⟨hc,hd⟩ := hshift t ⟨sub_nonneg.mpr h.le,by linarith only [ht.2]⟩
    change CollisionFree (w (t-a)) at hc
    refine ⟨hright t h.le ▸ hc, fun i => ⟨?_, ?_⟩⟩ <;> rw [hright t h.le]
    · exact (hd i).1.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono (fun s hs => congrArg (fun q : Configuration n => (q i).1) (hright s hs.le)))
    · exact (hd i).2.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono (fun s hs => congrArg (fun q : Configuration n => (q i).2) (hright s hs.le)))

/-- If one time step can be realized from every admissible physical state,
any finite sequence of steps prior to exit is realized by one actual
trajectory. No admissibility of the final reduced iterate is required. -/
theorem finite_physical_iterates {n : ℕ} {γ : Fin n → ℝ}
    {X : Type*} {f : X → X} {shape : Configuration n → X} {S : Set X}
    {P : Configuration n → Prop} {T : ℝ} (hT : 0 < T)
    (hstep : ∀ q, CollisionFree q → P q → shape q ∈ S →
      ∃ w : ℝ → Configuration n, w 0 = q ∧
        (∀ t ∈ Icc 0 T, SolvesAt γ w t ∧ P (w t)) ∧ shape (w T) = f (shape q))
    {q : Configuration n} (hq : CollisionFree q) (hP : P q) (N : ℕ) :
    (∀ j < N, (f^[j]) (shape q) ∈ S) →
    ∃ z : ℝ → Configuration n, z 0 = q ∧
      (∀ t ∈ Icc 0 ((N:ℝ)*T), SolvesAt γ z t ∧ P (z t)) ∧
      ∀ j ≤ N, shape (z ((j:ℝ)*T)) = (f^[j]) (shape q) := by
  induction N with
  | zero =>
    intro _
    refine ⟨fun t => q + t • velocity γ q, by simp, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by simpa using ht
      subst t
      have hinit : q + (0:ℝ) • velocity γ q = q := by simp
      refine ⟨⟨by simpa using hq, fun i => ⟨?_,?_⟩⟩, by simpa using hP⟩
      · change HasDerivAt (fun t => (q i).1 + t * (velocity γ q i).1)
          (velocity γ (q + (0:ℝ) • velocity γ q) i).1 0
        rw [hinit]
        simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (velocity γ q i).1).const_add (q i).1)
      · change HasDerivAt (fun t => (q i).2 + t * (velocity γ q i).2)
          (velocity γ (q + (0:ℝ) • velocity γ q) i).2 0
        rw [hinit]
        simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (velocity γ q i).2).const_add (q i).2)
    · intro j hj
      have hj0 : j = 0 := by omega
      simp [hj0]
  | succ N ih =>
    intro hS
    obtain ⟨z,hz0,hz,hzi⟩ := ih (fun j hj => hS j (by omega))
    let a := (N:ℝ)*T
    have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hT.le
    have hza := hz a ⟨ha,le_rfl⟩
    have hs : shape (z a) ∈ S := by
      rw [hzi N le_rfl]
      exact hS N (by omega)
    obtain ⟨w,hw0,hw,hwi⟩ := hstep (z a) hza.1.1 hza.2 hs
    let y : ℝ → Configuration n := fun t => if t ≤ a then z t else w (t-a)
    have hNs : ((N.succ:ℕ):ℝ)*T = a+T := by rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨y, by simpa [y,ha] using hz0, ?_, ?_⟩
    · intro t ht
      rw [hNs] at ht
      refine ⟨solvesAt_join ha hT.le hw0.symm (fun u hu => (hz u hu).1)
        (fun u hu => (hw u hu).1) t ht, ?_⟩
      by_cases h : t ≤ a
      · simpa [y,h] using (hz t ⟨ht.1,h⟩).2
      · simpa [y,h] using (hw (t-a) ⟨by linarith,by linarith only [ht.2]⟩).2
    · intro j hj
      rcases lt_or_eq_of_le hj with hj' | rfl
      · have hjN : j ≤ N := by omega
        have hja : (j:ℝ)*T ≤ a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hT.le
        simpa [y,hja] using hzi j hjN
      · have hgt : ¬ a+T ≤ a := by linarith
        rw [hNs, show y (a+T) = w T by simp [y,hgt], hwi, hzi N le_rfl,
          Function.iterate_succ_apply']


/-- Escape of the true reduced time map gives physical orbital escape:
arbitrarily small collision-free perturbations on the same impulse
level reach a uniform positive distance from the entire rigid orbit. -/
theorem c1_reduced_escape_realized {m k l T : ℝ} (hm : m+3 ≠ 0)
    (hz : CollisionFree (kite k l)) (hT : 0 < T) {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hL : ∀ᶠ p in 𝓝 (0 : Fin 4 → ℝ), ∀ q : Configuration 4, CollisionFree q →
      centeredAngularImpulse (fourCirculations m) q =
        centeredAngularImpulse (fourCirculations m) (kite k l) →
      c1ShapeDisplacement k l q = p →
      ∃ w : ℝ → Configuration 4, w 0 = q ∧
        (∀ t ∈ Icc 0 T, SolvesAt (fourCirculations m) w t ∧
          centeredAngularImpulse (fourCirculations m) (w t) =
            centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
        c1ShapeDisplacement k l (w T) = f p)
    {r : ℝ} (hr : 0 < r)
    (hesc : ∀ η > (0:ℝ), ∃ p : Fin 4 → ℝ, ‖p‖ < η ∧
      ∃ N : ℕ, r ≤ ‖(f^[N]) p‖) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  obtain ⟨ρ,hρ,hB⟩ := Metric.eventually_nhds_iff_ball.mp hL
  let R := min r ρ
  have hR : 0 < R := lt_min hr hρ
  obtain ⟨ε,hε,hε'⟩ := c1_shape_uniform_near_rigid_orbit hz R hR
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  have hCL : ContinuousAt (c1SectionLift m k l) (0 : Fin 4 → ℝ) :=
    (c1_section_lift_smooth 1 (by simp)).continuousAt
  have hδ' : ∀ᶠ p : Fin 4 → ℝ in 𝓝 0, ‖c1SectionLift m k l p - kite k l‖ < δ := by
    have h := hCL.eventually (ball_mem_nhds (c1SectionLift m k l 0) hδ)
    simpa [mem_ball,dist_eq_norm,c1_section_lift_zero] using h
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff_ball.mp
    (hδ'.and (c1_section_lifts_nearby hm hz))
  obtain ⟨p,hp,N,hN⟩ := hesc (min η R) (lt_min hη hR)
  have hpη : p ∈ ball 0 η := by
    rw [mem_ball,dist_zero_right]
    exact hp.trans_le (min_le_left _ _)
  obtain ⟨hclose,hq,hqp,hi⟩ := hη' p hpη
  let Pred := fun j : ℕ => R ≤ ‖(f^[j]) p‖
  have hex : ∃ j, Pred j := ⟨N,(min_le_left _ _).trans hN⟩
  classical
  let J := Nat.find hex
  have hJ : R ≤ ‖(f^[J]) p‖ := Nat.find_spec hex
  have hJpos : 0 < J := by
    by_contra! h
    have h0 : J = 0 := by omega
    rw [h0,Function.iterate_zero_apply] at hJ
    exact (hp.trans_le (min_le_right _ _)).not_ge hJ
  have hpre : ∀ j < J, (f^[j]) (c1ShapeDisplacement k l (c1SectionLift m k l p)) ∈ ball 0 R := by
    intro j hj
    rw [hqp,mem_ball,dist_zero_right]
    exact lt_of_not_ge (Nat.find_min hex hj)
  obtain ⟨z,hz0,hzt,hzi⟩ := finite_physical_iterates
    (f := f) (shape := c1ShapeDisplacement k l) (S := ball 0 R) hT
    (fun q hq hi hS =>
      hB (c1ShapeDisplacement k l q) (ball_subset_ball (min_le_right _ _) hS) q hq hi rfl)
    hq hi J hpre
  refine ⟨z,(J:ℝ)*T,mul_pos (Nat.cast_pos.mpr hJpos) hT,by rwa [hz0],hzt,?_⟩
  intro d θ
  apply le_of_not_gt
  intro hnear
  have hsmall := hε' (z ((J:ℝ)*T)) d θ hnear
  rw [hzi J le_rfl, hqp] at hsmall
  exact hsmall.not_ge hJ


/-- A separated expanding block of the exponential of the actual section
derivative is sufficient for orbital instability of the original vortices.
The block certificate is the only remaining spectral input. -/
theorem c1_orbital_instability_of_exp_blocks {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω)
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : (Fin 4 → ℝ) ≃L[ℝ] U × V) {u : U} (hu : u ≠ 0)
    (hblock : ∀ T > (0:ℝ), ∃ (A : U →L[ℝ] U) (B : V →L[ℝ] V) (a b : ℝ),
      1 < a ∧ 0 ≤ b ∧ b < a ∧ (∀ x, a * ‖x‖ ≤ ‖A x‖) ∧ (∀ y, ‖B y‖ ≤ b * ‖y‖) ∧
      (e : (Fin 4 → ℝ) →L[ℝ] U × V).comp
        ((NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)).comp
          (e.symm : U × V →L[ℝ] (Fin 4 → ℝ))) = A.prodMap B) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  obtain ⟨T,hT,φ,hφ,hLin⟩ := c1_uniform_restart_with_linearization hm hz
  obtain ⟨hφ0,hD⟩ := hLin (c1_rotating_kite_section_equilibrium hm hz hrot)
  obtain ⟨A,B,a,b,ha,hb,hab,hA,hB,hOp⟩ := hblock T hT
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p => φ p T
  let g : U × V → U × V := fun x => e (f (e.symm x))
  have hDf : HasFDerivAt f (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)) 0 := hD
  have hDg : HasFDerivAt g (A.prodMap B) 0 := by
    rw [← hOp]
    have hin := (e.symm : U × V →L[ℝ] (Fin 4 → ℝ)).hasFDerivAt (x := 0)
    have hmid : HasFDerivAt f (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0))
        ((e.symm : U × V →L[ℝ] (Fin 4 → ℝ)) 0) := by
      simpa only [map_zero] using hDf
    have hpre := hmid.comp 0 hin
    have hout := (e : (Fin 4 → ℝ) →L[ℝ] U × V).hasFDerivAt
      (x := (f ∘ ⇑(e.symm : U × V →L[ℝ] (Fin 4 → ℝ))) 0)
    simpa only [g,Function.comp_def,ContinuousLinearEquiv.coe_coe] using hout.comp 0 hpre
  have hg0 : g 0 = 0 := by simp [g,f,hφ0]
  obtain ⟨r,hr,hg⟩ := unstable_of_block_fderiv ha hb hab hu hg0 hDg hA hB
  have he : ∀ᶠ x : Fin 4 → ℝ in 𝓝 0, e x ∈ ball 0 r :=
    e.continuous.continuousAt.eventually (show ball 0 r ∈ 𝓝 (e 0) by
      rw [map_zero]
      exact ball_mem_nhds _ hr)
  obtain ⟨R,hR,hER⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine c1_reduced_escape_realized hm hz hT (f := f) ?_ hR ?_
  · filter_upwards [hφ] with p hp
    intro q hq hi hqp
    obtain ⟨w,hw0,hw⟩ := hp.2.2 q hq hi hqp
    have hsub (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc (-T) T :=
      ⟨(neg_nonpos.mpr hT.le).trans ht.1,ht.2⟩
    exact ⟨w,hw0,fun t ht => ⟨(hw t (hsub t ht)).1,(hw t (hsub t ht)).2.1⟩,
      (hw T ⟨by linarith,le_rfl⟩).2.2⟩
  · intro η hη
    have he' : ∀ᶠ x : U × V in 𝓝 0, e.symm x ∈ ball 0 η :=
      e.symm.continuous.continuousAt.eventually
        (show ball 0 η ∈ 𝓝 (e.symm 0) by
          rw [map_zero]
          exact ball_mem_nhds _ hη)
    obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff_ball.mp he'
    obtain ⟨x,_,hx,N,hN⟩ := hg ρ hρ
    have hx' := hρ' x (by simpa [mem_ball,dist_zero_right] using hx)
    refine ⟨e.symm x,by simpa [mem_ball,dist_zero_right] using hx',N,?_⟩
    have hcomm : Function.Semiconj e f g := by
      intro p
      simp [g]
    apply le_of_not_gt
    intro hnear
    have hu' := hER _ (by simpa [mem_ball,dist_zero_right] using hnear)
    rw [(hcomm.iterate_right N) (e.symm x),e.apply_symm_apply] at hu'
    exact (show ‖(g^[N]) x‖ < r by simpa [mem_ball,dist_zero_right] using hu').not_ge hN

end KiteDynamics
