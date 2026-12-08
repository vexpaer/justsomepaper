module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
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


/-- Finite-time comparison of exact solutions of two different fields on
a common domain. No global Lipschitz extension is needed. -/
theorem flow_compare_local {F G : X → X} {U : Set X}
    {f g : ℝ → X} {T ε δ : ℝ} {K : ℝ≥0}
    (hLip : LipschitzOnWith K G U)
    (hf : ∀ t ∈ Icc 0 T, f t ∈ U ∧ HasDerivAt f (F (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, g t ∈ U ∧ HasDerivAt g (G (g t)) t)
    (hpert : ∀ x ∈ U, ‖F x - G x‖ ≤ ε)
    (hinit : dist (f 0) (g 0) ≤ δ) :
    ∀ t ∈ Icc 0 T, dist (f t) (g t) ≤ gronwallBound δ K ε t := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => G) (s := fun _ => U)
    (f := f) (g := g) (f' := fun t => F (f t)) (g' := fun t => G (g t))
    (K := K) (a := 0) (b := T) (δ := δ) (εf := ε) (εg := 0)
    (fun _ _ => hLip)
    (fun t ht => (hf t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1,ht.2.le⟩).2.hasDerivWithinAt)
    (fun t ht => by rw [dist_eq_norm]; exact hpert _ (hf t ⟨ht.1,ht.2.le⟩).1)
    (fun t ht => (hf t ⟨ht.1,ht.2.le⟩).1)
    (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).2.hasDerivWithinAt)
    (by simp)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).1)
    hinit
  simpa only [add_zero,sub_zero] using h

/-- Compare the variational equations along two actual trajectories.
The operator mismatch is evaluated on the two trajectories, rather than
at a common state; it is multiplied by a uniform bound on the varied
solution. This supplies the second Grönwall estimate for C¹ comparison. -/
theorem flow_compare_variations {A B : ℝ → X →L[ℝ] X}
    {u v : ℝ → X} {T ε M δ : ℝ} {K : ℝ≥0}
    (hB : ∀ t ∈ Icc 0 T, LipschitzWith K (B t))
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A t (u t)) t ∧ ‖u t‖ ≤ M)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (B t (v t)) t)
    (hA : ∀ t ∈ Icc 0 T, ‖A t - B t‖ ≤ ε)
    (hε : 0 ≤ ε) (hinit : dist (u 0) (v 0) ≤ δ) :
    ∀ t ∈ Icc 0 T, dist (u t) (v t) ≤ gronwallBound δ K (ε*M) t := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun t => B t) (s := fun _ => Set.univ)
    (f := u) (g := v) (f' := fun t => A t (u t)) (g' := fun t => B t (v t))
    (K := K) (a := 0) (b := T) (δ := δ) (εf := ε*M) (εg := 0)
    (fun t ht => (hB t ⟨ht.1,ht.2.le⟩).lipschitzOnWith)
    (fun t ht => (hu t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1,ht.2.le⟩).1.hasDerivWithinAt)
    (by
      intro t ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.le⟩
      rw [dist_eq_norm]
      change ‖(A t - B t) (u t)‖ ≤ ε*M
      calc
        _ ≤ ‖A t - B t‖ * ‖u t‖ := (A t - B t).le_opNorm _
        _ ≤ ε * ‖u t‖ := mul_le_mul_of_nonneg_right (hA t ht') (norm_nonneg _)
        _ ≤ ε*M := mul_le_mul_of_nonneg_left (hu t ht').2 hε)
    (by simp)
    (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hv t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (by simp)
    (by simp)
    hinit
  simpa only [add_zero,sub_zero] using h

/-- An operator perturbation at a common point plus a Lipschitz bound
on the reference Jacobian yields the mismatch along distinct states.
This uses the full operator norm, including transverse variations. -/
theorem flow_jacobian_mismatch {F G : X → X} {U : Set X}
    {x y : X} {ε : ℝ} {L : ℝ≥0}
    (hF : ∀ z ∈ U, ‖fderiv ℝ F z - fderiv ℝ G z‖ ≤ ε)
    (hG : LipschitzOnWith L (fderiv ℝ G) U)
    (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ F x - fderiv ℝ G y‖ ≤ ε + L * dist x y := by
  have h := hG.dist_le_mul x hx y hy
  rw [dist_eq_norm] at h
  calc
    ‖fderiv ℝ F x - fderiv ℝ G y‖ =
        ‖(fderiv ℝ F x - fderiv ℝ G x) +
          (fderiv ℝ G x - fderiv ℝ G y)‖ := by
      congr 1
      abel
    _ ≤ ‖fderiv ℝ F x - fderiv ℝ G x‖ +
        ‖fderiv ℝ G x - fderiv ℝ G y‖ := norm_add_le _ _
    _ ≤ ε + L * dist x y := add_le_add (hF x hx) h



/-- Quantitative transversality on a closed time interval. A positive
lower bound on the normal velocity gives a lower bound on the change
of the scalar section function. -/
theorem section_time_slope {g : ℝ → ℝ} {a b μ : ℝ}
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (hμ : ∀ t ∈ Icc a b, μ ≤ deriv g t) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      μ * (y-x) ≤ g y - g x := by
  have hcont : ContinuousOn g (Icc a b) :=
    fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hint : interior (Icc a b) ⊆ Icc a b := interior_subset
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont
    (fun t ht => (hg t (hint ht)).differentiableWithinAt)
    (fun t ht => hμ t (hint ht))

/-- Existence, uniqueness and displacement of a transverse crossing
under a uniform error in the scalar section function. Both crossings
are on the given interval. No global return-map assertion is needed. -/
theorem section_crossing_perturbation {f g : ℝ → ℝ}
    {a b t₀ μ ν ε : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hg0 : g t₀ = 0)
    (hμ : 0 < μ) (hν : 0 < ν)
    (hg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (hg' : ∀ t ∈ Icc a b, μ ≤ deriv g t)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hf' : ∀ t ∈ Icc a b, ν ≤ deriv f t)
    (herr : ∀ t ∈ Icc a b, |f t - g t| ≤ ε)
    (hleft : ε < μ*(t₀-a)) (hright : ε < μ*(b-t₀)) :
    ∃ t ∈ Icc a b, f t = 0 ∧ |t-t₀| ≤ ε/μ ∧
      ∀ u ∈ Icc a b, f u = 0 → u = t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hga := section_time_slope hg hg' a ha t₀ ht₀ ht₀.1
  have hgb := section_time_slope hg hg' t₀ ht₀ b hb ht₀.2
  rw [hg0] at hga hgb
  have hfa : f a < 0 := by
    have he := (abs_le.mp (herr a ha)).2
    linarith
  have hfb : 0 < f b := by
    have he := (abs_le.mp (herr b hb)).1
    linarith
  have hcont : ContinuousOn f (Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hzero⟩ := intermediate_value_Icc hab hcont
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨hfa.le,hfb.le⟩)
  have he := herr t ht
  rw [hzero,zero_sub,abs_neg] at he
  have hdist : |t-t₀| ≤ ε/μ := by
    apply (le_div_iff₀ hμ).2
    rcases le_total t₀ t with h | h
    · have hh := section_time_slope hg hg' t₀ ht₀ t ht h
      rw [hg0,sub_zero] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hge := (abs_le.mp he).2
      linarith
    · have hh := section_time_slope hg hg' t ht t₀ ht₀ h
      rw [hg0,zero_sub] at hh
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hge := (abs_le.mp he).1
      linarith
  refine ⟨t,ht,hzero,hdist,?_⟩
  intro u hu hu0
  rcases lt_trichotomy u t with h | h | h
  · have hh := section_time_slope hf hf' u hu t ht h.le
    rw [hu0,hzero,sub_self] at hh
    exact False.elim ((not_le_of_gt (mul_pos hν (sub_pos.mpr h))) hh)
  · exact h
  · have hh := section_time_slope hf hf' t ht u hu h.le
    rw [hu0,hzero,sub_self] at hh
    exact False.elim ((not_le_of_gt (mul_pos hν (sub_pos.mpr h))) hh)

/-- Return-point displacement consists of the equal-time trajectory
error plus the speed bound times the crossing-time error. -/
theorem section_return_point_compare {f g : ℝ → X}
    {a b t t₀ ε V d : ℝ}
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    (hclose : dist (f t) (g t) ≤ ε)
    (hV : 0 ≤ V)
    (hg : ∀ s ∈ Icc a b, DifferentiableAt ℝ g s)
    (hvg : ∀ s ∈ Icc a b, ‖deriv g s‖ ≤ V)
    (htime : |t-t₀| ≤ d) :
    dist (f t) (g t₀) ≤ ε + V*d := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hg hvg ht₀ ht
  have hgdist : dist (g t) (g t₀) ≤ V*|t-t₀| := by
    rw [dist_eq_norm]
    simpa only [Real.norm_eq_abs] using h
  exact (dist_triangle (f t) (g t) (g t₀)).trans
    (add_le_add hclose (hgdist.trans (mul_le_mul_of_nonneg_left htime hV)))



/-- Finite-time comparison of a time-dependent perturbed field with a
reference field, with uniform local error on a common domain. -/
theorem flow_compare_time_dependent {F : ℝ → X → X} {G : X → X} {U : Set X}
    {f g : ℝ → X} {T ε δ : ℝ} {K : ℝ≥0}
    (hLip : LipschitzOnWith K G U)
    (hf : ∀ t ∈ Icc 0 T, f t ∈ U ∧ HasDerivAt f (F t (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, g t ∈ U ∧ HasDerivAt g (G (g t)) t)
    (hpert : ∀ t ∈ Icc 0 T, ∀ x ∈ U, ‖F t x - G x‖ ≤ ε)
    (hinit : dist (f 0) (g 0) ≤ δ) :
    ∀ t ∈ Icc 0 T, dist (f t) (g t) ≤ gronwallBound δ K ε t := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => G) (s := fun _ => U)
    (f := f) (g := g) (f' := fun t => F t (f t)) (g' := fun t => G (g t))
    (K := K) (a := 0) (b := T) (δ := δ) (εf := ε) (εg := 0)
    (fun _ _ => hLip)
    (fun t ht => (hf t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hf t ⟨ht.1,ht.2.le⟩).2.hasDerivWithinAt)
    (fun t ht => by rw [dist_eq_norm]; exact hpert t ⟨ht.1,ht.2.le⟩ _ (hf t ⟨ht.1,ht.2.le⟩).1)
    (fun t ht => (hf t ⟨ht.1,ht.2.le⟩).1)
    (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).2.hasDerivWithinAt)
    (by simp)
    (fun t ht => (hg t ⟨ht.1,ht.2.le⟩).1)
    hinit
  simpa only [add_zero,sub_zero] using h

/-- For a fixed finite slow-time horizon the Grönwall error for equal
initial conditions is bounded by one finite constant times the error.
This isolates the scale-dependent factor from the time horizon. -/
theorem gronwall_equal_initial_uniform {K : ℝ≥0} {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 ≤ ε →
      ∀ t ∈ Icc 0 T, gronwallBound 0 K ε t ≤ D*ε := by
  let D := if (K : ℝ) = 0 then T else
    (Real.exp ((K : ℝ)*T)-1)/(K : ℝ)
  have hD : 0 ≤ D := by
    unfold D
    split
    · exact hT
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hT))) K.coe_nonneg
  refine ⟨D,hD,?_⟩
  intro ε hε t ht
  by_cases hk : (K : ℝ) = 0
  · rw [hk,gronwallBound_K0]
    simp only [D,hk,if_true,zero_add]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht.2 hε
  · rw [gronwallBound_of_K_ne_0 hk]
    dsimp [D]
    rw [if_neg hk,zero_mul,zero_add]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
    calc
      ε / (K:ℝ) * (Real.exp ((K:ℝ)*t)-1) ≤
          ε / (K:ℝ) * (Real.exp ((K:ℝ)*T)-1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) (div_nonneg hε K.coe_nonneg)
      _ = _ := by ring



/-- A continuous scalar trajectory which reaches a barrier has a
first hitting time. Compactness, rather than an unproved choice of
the first crossing, gives the minimal time. -/
theorem continuous_first_crossing {F : ℝ → ℝ} {T M : ℝ}
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T))
    (h0 : F 0 < M) (hT' : M ≤ F T) :
    ∃ t ∈ Icc 0 T, F t = M ∧ ∀ u ∈ Icc 0 t, F u ≤ M := by
  let S := Icc (0:ℝ) T ∩ F ⁻¹' ({M} : Set ℝ)
  have hSclosed : IsClosed S :=
    hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed inter_subset_left
  obtain ⟨v,hv,hve⟩ := intermediate_value_Icc hT hF
    (show M ∈ Icc (F 0) (F T) from ⟨h0.le,hT'⟩)
  have hvS : v ∈ S := ⟨hv,by simpa using hve⟩
  obtain ⟨t,ht,hmin⟩ := hSc.exists_isMinOn ⟨v,hvS⟩ continuous_id.continuousOn
  have htI : t ∈ Icc 0 T := ht.1
  have htM : F t = M := by simpa using ht.2
  refine ⟨t,htI,htM,?_⟩
  intro u hu
  by_contra! hbad
  have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans htI.2⟩
  have hFu : ContinuousOn F (Icc 0 u) :=
    hF.mono (Icc_subset_Icc le_rfl huT.2)
  obtain ⟨w,hw,hwe⟩ := intermediate_value_Icc hu.1 hFu
    (show M ∈ Icc (F 0) (F u) from ⟨h0.le,hbad.le⟩)
  have hwS : w ∈ S := ⟨⟨hw.1,hw.2.trans huT.2⟩,by simpa using hwe⟩
  have htw : t ≤ w := hmin hwS
  have hut : u = t := le_antisymm hu.2 (htw.trans hw.2)
  rw [hut,htM] at hbad
  exact lt_irrefl _ hbad

/-- Bootstrap the domain hypothesis in local Grönwall comparison.
If the reference path stays inside a strictly smaller ball, and the
error bound is smaller than the gap, every existing perturbed
trajectory remains in the larger ball for the whole time interval.
No boundedness assumption is imposed on that perturbed path. -/
theorem flow_compare_confined {F : ℝ → X → X} {G : X → X}
    {f g : ℝ → X} {T ε B M : ℝ} {K : ℝ≥0}
    (hT : 0 ≤ T) (hBM : B < M)
    (hLip : LipschitzOnWith K G (closedBall 0 M))
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (F t (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ B ∧ HasDerivAt g (G (g t)) t)
    (hpert : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0:X) M, ‖F t x-G x‖ ≤ ε)
    (hinit : f 0 = g 0)
    (hgap : ∀ t ∈ Icc 0 T, gronwallBound 0 K ε t < M-B) :
    ∀ t ∈ Icc 0 T, ‖f t‖ < M ∧ dist (f t) (g t) ≤ gronwallBound 0 K ε t := by
  have hgmem (t : ℝ) (ht : t ∈ Icc 0 T) : g t ∈ closedBall (0:X) M := by
    rw [mem_closedBall,dist_zero_right]
    exact (hg t ht).1.trans hBM.le
  have hf0 : ‖f 0‖ < M := by
    rw [hinit]
    exact lt_of_le_of_lt (hg 0 ⟨le_rfl,hT⟩).1 hBM
  have hfc : ContinuousOn (fun t => ‖f t‖) (Icc 0 T) :=
    (show ContinuousOn f (Icc 0 T) from fun t ht =>
      (hf t ht).continuousAt.continuousWithinAt).norm
  have hinside (t : ℝ) (ht : t ∈ Icc 0 T) : ‖f t‖ < M := by
    by_contra! hbad
    obtain ⟨u,hu,heq,hprev⟩ := continuous_first_crossing ht.1
      (hfc.mono (Icc_subset_Icc le_rfl ht.2)) hf0 hbad
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    have hsub : Icc (0:ℝ) u ⊆ Icc 0 T := Icc_subset_Icc le_rfl huT.2
    have hcomp := flow_compare_time_dependent (T := u) (δ := 0) (ε := ε)
      hLip
      (fun s hs => ⟨by simpa only [mem_closedBall,dist_zero_right] using hprev s hs,
        hf s (hsub hs)⟩)
      (fun s hs => ⟨hgmem s (hsub hs),(hg s (hsub hs)).2⟩)
      (fun s hs => hpert s (hsub hs))
      (by rw [hinit,dist_self]) u ⟨hu.1,le_rfl⟩
    have hdist : dist (f u) (g u) < M-B := hcomp.trans_lt (hgap u huT)
    have hnorm : ‖f u‖ ≤ dist (f u) (g u)+‖g u‖ := by
      rw [dist_eq_norm]
      calc
        _ = ‖(f u-g u)+g u‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [hnorm,(hg u huT).1]
  have hcomp := flow_compare_time_dependent (δ := 0) (ε := ε)
    hLip
    (fun s hs => ⟨by simpa only [mem_closedBall,dist_zero_right] using (hinside s hs).le,
      hf s hs⟩)
    (fun s hs => ⟨hgmem s hs,(hg s hs).2⟩)
    hpert (by rw [hinit,dist_self])
  exact fun t ht => ⟨hinside t ht,hcomp t ht⟩



/-- A linear differential on state-time space splits into its state and
time contributions. -/
theorem section_prod_differential_split
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : (X × ℝ) →L[ℝ] Y) (u : X) (t : ℝ) :
    D (u,t) = D (u,0) + t • D (0,1) := by
  have hp : (u,t) = (u,0)+(t • ((0,1):X × ℝ)) := by simp
  conv_lhs => rw [hp,map_add,map_smul]

/-- A transverse scalar section admits a local differentiable
crossing-time function by the inverse function theorem on the true
joint state-time map. The inverse triangular differential is constructed
explicitly from the nonzero time derivative. -/
theorem section_implicit_time [CompleteSpace X]
    {G : X × ℝ → ℝ} {D : (X × ℝ) →L[ℝ] ℝ}
    {x : X} {t : ℝ}
    (hG : HasStrictFDerivAt G D (x,t)) (hzero : G (x,t) = 0)
    (htrans : D (0,1) ≠ 0) :
    ∃ τ : X → ℝ, τ x = t ∧
      (∀ᶠ y in 𝓝 x, G (y,τ y) = 0) ∧
      HasStrictFDerivAt τ
        ((-(D (0,1))⁻¹) • (D.comp (ContinuousLinearMap.inl ℝ X ℝ))) x := by
  let Lx := ContinuousLinearMap.fst ℝ X ℝ
  let Lt := ContinuousLinearMap.snd ℝ X ℝ
  let A := D.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let a := D (0,1)
  have ha : a ≠ 0 := htrans
  let T := Lx.prod D
  let Ti := Lx.prod (a⁻¹ • (Lt - A.comp Lx))
  have hsplit (u : X) (s : ℝ) : D (u,s) = A u+s*a := by
    exact section_prod_differential_split D u s
  have hleft : Function.LeftInverse Ti T := by
    rintro ⟨u,s⟩
    apply Prod.ext
    · rfl
    · change a⁻¹*(D (u,s)-A u) = s
      rw [hsplit]
      field_simp [ha] <;> ring
  have hright : Function.RightInverse Ti T := by
    rintro ⟨u,s⟩
    apply Prod.ext
    · rfl
    · change D (u,a⁻¹*(s-A u)) = s
      rw [hsplit]
      field_simp [ha] <;> ring
  let L := ContinuousLinearEquiv.equivOfInverse T Ti hleft hright
  let Ψ : X × ℝ → X × ℝ := fun z => (z.1,G z)
  have hd : HasStrictFDerivAt Ψ (L : (X × ℝ) →L[ℝ] (X × ℝ)) (x,t) :=
    hasStrictFDerivAt_fst.prodMk hG
  let ψ := hd.localInverse Ψ L (x,t)
  have hψ0 : ψ (x,0) = (x,t) := by
    simpa only [ψ,Ψ,hzero] using hd.localInverse_apply_image
  have hψd : HasStrictFDerivAt ψ
      (L.symm : (X × ℝ) →L[ℝ] (X × ℝ)) (x,0) := by
    simpa only [ψ,Ψ,hzero] using hd.to_localInverse
  let τ : X → ℝ := fun y => (ψ (y,0)).2
  have hτ0 : τ x = t := congrArg Prod.snd hψ0
  have hcont : ContinuousAt (fun y : X => (y,(0:ℝ))) x :=
    continuousAt_id.prodMk continuousAt_const
  have hevent : ∀ᶠ p : X × ℝ in 𝓝 (x,(0:ℝ)), Ψ (ψ p) = p := by
    simpa only [ψ,Ψ,hzero] using hd.eventually_right_inverse
  have he : ∀ᶠ y : X in 𝓝 x, Ψ (ψ (y,0)) = (y,0) :=
    hcont.eventually hevent
  have hτ : ∀ᶠ y in 𝓝 x, G (y,τ y) = 0 := by
    filter_upwards [he] with y hy
    have h1 : (ψ (y,0)).1 = y := congrArg Prod.fst hy
    have h2 : G (ψ (y,0)) = 0 := congrArg Prod.snd hy
    change G (y,(ψ (y,0)).2) = 0
    have hp : (y,(ψ (y,0)).2) = ψ (y,0) := Prod.ext h1.symm rfl
    rw [hp]
    exact h2
  refine ⟨τ,hτ0,hτ,?_⟩
  have hi : HasStrictFDerivAt (fun y : X => (y,(0:ℝ)))
      (ContinuousLinearMap.inl ℝ X ℝ) x := by
    have hc : HasStrictFDerivAt (fun _ : X => (0 : ℝ)) 0 x :=
      hasStrictFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
    convert (hasStrictFDerivAt_id x).prodMk hc using 1 <;> try rfl
  have h := (hψd.comp x hi).snd
  change HasStrictFDerivAt τ _ x at h
  convert h using 1
  ext u
  change (-a⁻¹)*A u = a⁻¹*(0-A u)
  ring

/-- The exact derivative of a locally defined Poincaré section map.
The time correction is the rank-one operator dictated by
transversality; it cannot be omitted when comparing return maps. -/
theorem section_implicit_return_map [CompleteSpace X]
    {Φ : X × ℝ → X} {D : (X × ℝ) →L[ℝ] X}
    {x : X} {t : ℝ} (ℓ : X →L[ℝ] ℝ)
    (hΦ : HasStrictFDerivAt Φ D (x,t)) (hzero : ℓ (Φ (x,t)) = 0)
    (htrans : ℓ (D (0,1)) ≠ 0) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X ℝ)
    let v := D (0,1)
    ∃ τ : X → ℝ, τ x = t ∧
      (∀ᶠ y in 𝓝 x, ℓ (Φ (y,τ y)) = 0) ∧
      HasStrictFDerivAt (fun y => Φ (y,τ y))
        (A + (((-(ℓ v)⁻¹) • (ℓ.comp A)).smulRight v)) x := by
  let A := D.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let v := D (0,1)
  let B := (-(ℓ v)⁻¹) • (ℓ.comp A)
  have hG : HasStrictFDerivAt (ℓ ∘ Φ) (ℓ.comp D) (x,t) :=
    ℓ.hasStrictFDerivAt.comp (x,t) hΦ
  obtain ⟨τ,hτ0,hτ,hτD⟩ := section_implicit_time hG hzero htrans
  have hB : HasStrictFDerivAt τ B x := hτD
  refine ⟨τ,hτ0,hτ,?_⟩
  have hΦ' : HasStrictFDerivAt Φ D (x,τ x) := by rw [hτ0]; exact hΦ
  have hi : HasStrictFDerivAt (fun y : X => (y,τ y))
      ((ContinuousLinearMap.id ℝ X).prod B) x :=
    (hasStrictFDerivAt_id x).prodMk hB
  have h := hΦ'.comp x hi
  change HasStrictFDerivAt (fun y => Φ (y,τ y)) _ x at h
  convert h using 1
  ext u
  change D (u,0) + (B u) • D (0,1) = D (u,B u)
  exact (section_prod_differential_split D u (B u)).symm


end KiteDynamics
