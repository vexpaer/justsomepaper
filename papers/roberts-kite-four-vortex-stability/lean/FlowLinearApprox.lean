module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace KiteDynamics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A fixed-time map of solutions has the linear time map as its Fréchet
derivative, provided the nonlinear flow stays uniformly O(‖p‖) over the
time interval from the small initial perturbation p. The proof compares
the nonlinear trajectory and the exact linear one by Grönwall. -/
theorem flow_time_hasFDerivAt_zero {F : X → X} {A : X →L[ℝ] X}
    (hf0 : F 0 = 0) (hA : HasFDerivAt F A 0)
    {φ : X → ℝ → X} {E : ℝ → X →L[ℝ] X} {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hφ : ∀ᶠ p in 𝓝 (0 : X), φ p 0 = p ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (φ p) (F (φ p t)) t ∧ ‖φ p t‖ ≤ C * ‖p‖)
    (hE0 : E 0 = ContinuousLinearMap.id ℝ X)
    (hE : ∀ p t, HasDerivAt (fun s => E s p) (A (E t p)) t) :
    HasFDerivAt (fun p => φ p T) (E T) 0 := by
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hφ0 : φ 0 T = 0 := by
    apply norm_le_zero_iff.mp
    simpa using (hφ.self_of_nhds.2 T ht).2
  let K : ℝ≥0 := ‖A‖₊
  let G : ℝ := if (K : ℝ) = 0 then T else
    (Real.exp ((K : ℝ) * T) - 1) / (K : ℝ)
  have hG : 0 ≤ G := by
    dsimp [G]
    split
    · exact hT
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hT))) K.coe_nonneg
  have hscale (d : ℝ) : gronwallBound 0 K d T = G*d := by
    by_cases hk : (K : ℝ) = 0
    · rw [hk, gronwallBound_K0]
      simp [G, hk, mul_comm]
    · rw [gronwallBound_of_K_ne_0 hk]
      dsimp [G]
      rw [ite_eq_right hk]
      ring
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let d : ℝ := ε / (G*C+1)
  have hd : 0 < d := div_pos hε (by positivity)
  have hsmall : G * (d*C) ≤ ε := by
    have hden : 0 < G*C+1 := by positivity
    have hEq : d * (G*C+1) = ε := div_mul_cancel₀ _ hden.ne'
    nlinarith only [hEq, hd]
  have hr : ∀ᶠ x in 𝓝 (0 : X), ‖F x - A x‖ ≤ d * ‖x‖ := by
    simpa only [hf0, sub_zero] using hA.isLittleO.bound hd
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hr
  have hC1 : 0 < C+1 := by linarith
  have hp : ∀ᶠ p in 𝓝 (0 : X), p ∈ ball 0 (r/(C+1)) :=
    Metric.ball_mem_nhds _ (div_pos hr hC1)
  filter_upwards [hp, hφ] with p hp hpφ
  have hpn : ‖p‖ < r/(C+1) := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hnear (t : ℝ) (htt : t ∈ Icc 0 T) : φ p t ∈ ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hn := (lt_div_iff₀ hC1).mp hpn
    linarith only [hn, (hpφ.2 t htt).2, norm_nonneg p]
  have hcomp := dist_le_of_approx_trajectories_ODE
    (v := fun _ => A) (K := K) (f := φ p) (g := fun t => E t p)
    (f' := fun t => F (φ p t)) (g' := fun t => A (E t p))
    (a := 0) (b := T) (δ := 0) (εf := (d*C)*‖p‖) (εg := 0)
    (fun _ => A.lipschitzWith)
    (fun t h => (hpφ.2 t h).1.continuousAt.continuousWithinAt)
    (fun t h => (hpφ.2 t ⟨h.1,h.2.le⟩).1.hasDerivWithinAt)
    (by
      intro t h
      have ht' : t ∈ Icc 0 T := ⟨h.1,h.2.le⟩
      rw [dist_eq_norm]
      calc
        _ ≤ d * ‖φ p t‖ := hr' _ (hnear _ ht')
        _ ≤ d * (C * ‖p‖) := mul_le_mul_of_nonneg_left (hpφ.2 t ht').2 hd.le
        _ = _ := by ring)
    (fun t _ => (hE p t).continuousAt.continuousWithinAt)
    (fun t _ => (hE p t).hasDerivWithinAt)
    (by simp)
    (by simp [hpφ.1,hE0])
    T ht
  rw [dist_eq_norm, add_zero, sub_zero, hscale] at hcomp
  rw [hφ0, sub_zero, sub_zero]
  calc
    _ ≤ G * ((d*C) * ‖p‖) := hcomp
    _ = (G*(d*C))*‖p‖ := by ring
    _ ≤ ε * ‖p‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- A C¹ autonomous field in a Banach space has a common local time map
at an equilibrium, whose derivative there is exactly the operator
exponential of the field derivative. -/
theorem local_flow_time_exp [CompleteSpace X] {F : X → X}
    (hf0 : F 0 = 0) (hf : ContDiffAt ℝ 1 F 0) :
    ∃ T > (0:ℝ), ∃ φ : X → ℝ → X, (∀ t ∈ Icc 0 T, φ 0 t = 0) ∧
      (∀ᶠ p in 𝓝 (0 : X), φ p 0 = p ∧
        ∀ t ∈ Icc 0 T, HasDerivAt (φ p) (F (φ p t)) t) ∧
      HasFDerivAt (fun p => φ p T) (NormedSpace.exp (T • fderiv ℝ F 0)) 0 := by
  obtain ⟨eps, heps, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨φ, hφ, D, hD⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hr' : (0:ℝ) < (r:ℝ) := hr
  have hu : (0:X) ∈ closedBall (0:X) (r:ℝ) := mem_closedBall_self hr'.le
  have hd (p : X) (hp : p ∈ closedBall (0:X) (r:ℝ)) (t : ℝ)
      (ht : t ∈ Ioo (0-eps) (0+eps)) : HasDerivAt (φ p) (F (φ p t)) t :=
    ((hφ p hp).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have htime : Ioo (0-eps) (0+eps) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hd0 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (φ 0) (F (φ 0 t)) t :=
    Filter.eventually_of_mem htime (hd 0 hu)
  have hφ0 : φ 0 0 = 0 := (hφ 0 hu).1
  obtain ⟨K', s, hs, hLip⟩ := hf.exists_lipschitzOnWith
  have hφs : ∀ᶠ t in 𝓝 (0:ℝ), φ 0 t ∈ s :=
    hd0.self_of_nhds.continuousAt.eventually (show s ∈ 𝓝 (φ 0 0) by simpa only [hφ0] using hs)
  have hzderiv : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun _ : ℝ => (0:X)) (F 0) t ∧ (0:X) ∈ s :=
    Filter.Eventually.of_forall fun t => ⟨by rw [hf0]; exact hasDerivAt_const t (0:X), mem_of_mem_nhds hs⟩
  have hfix : φ 0 =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) :=
    ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => s)
      (Filter.Eventually.of_forall fun _ => hLip) (hd0.and hφs) hzderiv hφ0
  obtain ⟨e, he, hzero⟩ := Metric.eventually_nhds_iff_ball.mp hfix
  let T := min eps e / 2
  have hT : 0 < T := half_pos (lt_min heps he)
  have hTe : T < eps := (half_lt_self (lt_min heps he)).trans_le (min_le_left _ _)
  have hTe' : T < e := (half_lt_self (lt_min heps he)).trans_le (min_le_right _ _)
  have hI (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Ioo (0-eps) (0+eps) :=
    ⟨by linarith only [heps,ht.1], by linarith only [ht.2,hTe]⟩
  have hZ (t : ℝ) (ht : t ∈ Icc 0 T) : φ 0 t = 0 :=
    hzero t (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hTe')
  have hsmall : ∀ᶠ p in 𝓝 (0:X), p ∈ closedBall (0:X) (r:ℝ) :=
    closedBall_mem_nhds _ hr'
  have hfull : ∀ᶠ p in 𝓝 (0:X), φ p 0 = p ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (φ p) (F (φ p t)) t ∧ ‖φ p t‖ ≤ (D:ℝ)*‖p‖ := by
    filter_upwards [hsmall] with p hp
    refine ⟨(hφ p hp).1, fun t ht => ⟨hd p hp t (hI t ht), ?_⟩⟩
    have ht' := Ioo_subset_Icc_self (hI t ht)
    have hh := (hD t ht').dist_le_mul p hp 0 hu
    simpa only [hZ t ht,dist_zero_right] using hh
  refine ⟨T,hT,φ,hZ,hfull.mono (fun _ h => ⟨h.1, fun _ ht => (h.2 _ ht).1⟩), ?_⟩
  apply flow_time_hasFDerivAt_zero (E := fun t => NormedSpace.exp (t • fderiv ℝ F 0))
    hf0 (hf.differentiableAt (by norm_num)).hasFDerivAt hT.le D.coe_nonneg hfull
  · simp; rfl
  · intro p t
    have hx := hasDerivAt_exp_smul_const' (fderiv ℝ F 0) t
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ X p).hasFDerivAt.comp_hasDerivAt t hx

end KiteDynamics
