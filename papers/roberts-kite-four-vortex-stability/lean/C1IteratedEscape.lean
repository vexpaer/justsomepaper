module

public import C1FiniteLift

@[expose] public noncomputable section

open Filter Metric Set Topology

namespace KiteDynamics

/-- Fixed-impulse orbital escape only needs a separated exponential block
after some multiple of the local flow time. A large iterate can produce
the norm gap even when small-time estimates do not. -/
theorem c1_orbital_escape_of_iterated_blocks {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω)
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : (Fin 4 → ℝ) ≃L[ℝ] U × V) {u : U} (hu : u ≠ 0)
    (hblock : ∀ T > (0:ℝ), ∃ (q : ℕ) (A : U →L[ℝ] U) (B : V →L[ℝ] V) (a b : ℝ),
      1 < a ∧ 0 ≤ b ∧ b < a ∧ (∀ x, a * ‖x‖ ≤ ‖A x‖) ∧ (∀ y, ‖B y‖ ≤ b * ‖y‖) ∧
      (e : (Fin 4 → ℝ) →L[ℝ] U × V).comp
        ((NormedSpace.exp ((q • T) • fderiv ℝ (c1SectionField m k l) 0)).comp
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
  obtain ⟨q,A,B,a,b,ha,hb,hab,hA,hB,hOp⟩ := hblock T hT
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p => φ p T
  let g : U × V → U × V := fun x => e ((f^[q]) (e.symm x))
  have hDf : HasFDerivAt f (NormedSpace.exp (T • fderiv ℝ (c1SectionField m k l) 0)) 0 := hD
  have hf0 : f 0 = 0 := hφ0
  have hDq : HasFDerivAt f^[q]
      (NormedSpace.exp ((q • T) • fderiv ℝ (c1SectionField m k l) 0)) 0 := by
    have heq : q • (T • fderiv ℝ (c1SectionField m k l) 0) =
        (q • T) • fderiv ℝ (c1SectionField m k l) 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ q (T • fderiv ℝ (c1SectionField m k l) 0),
        ← Nat.cast_smul_eq_nsmul ℝ q T, smul_assoc]
    letI : NormedAlgebra ℚ ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← heq, NormedSpace.exp_nsmul]
    exact hDf.iterate hf0 q
  have hfix (n : ℕ) : (f^[n]) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hf0]
  have hDg : HasFDerivAt g (A.prodMap B) 0 := by
    rw [← hOp]
    have hin := (e.symm : U × V →L[ℝ] (Fin 4 → ℝ)).hasFDerivAt (x := 0)
    have hmid : HasFDerivAt f^[q] (NormedSpace.exp ((q • T) • fderiv ℝ (c1SectionField m k l) 0))
        ((e.symm : U × V →L[ℝ] (Fin 4 → ℝ)) 0) := by
      simpa only [map_zero] using hDq
    have hpre := hmid.comp 0 hin
    have hout := (e : (Fin 4 → ℝ) →L[ℝ] U × V).hasFDerivAt
      (x := (f^[q] ∘ ⇑(e.symm : U × V →L[ℝ] (Fin 4 → ℝ))) 0)
    simpa only [g,Function.comp_def,ContinuousLinearEquiv.coe_coe] using hout.comp 0 hpre
  have hg0 : g 0 = 0 := by simp [g,hfix]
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
    refine ⟨e.symm x,by simpa [mem_ball,dist_zero_right] using hx',q*N,?_⟩
    have hcomm : Function.Semiconj e f^[q] g := by
      intro p
      simp [g]
    apply le_of_not_gt
    intro hnear
    have hu' := hER _ (by simpa [mem_ball,dist_zero_right] using hnear)
    rw [Function.iterate_mul, (hcomm.iterate_right N) (e.symm x),e.apply_symm_apply] at hu'
    exact (show ‖(g^[N]) x‖ < r by simpa [mem_ball,dist_zero_right] using hu').not_ge hN

end KiteDynamics
