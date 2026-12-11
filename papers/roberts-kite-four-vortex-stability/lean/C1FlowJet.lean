module

public import C1FlowSensitivity
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

open Filter Set Metric
open scoped Topology NNReal ContDiff

namespace KiteDynamics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A jet lift is an actual vector field on the product of phase space
and its space of linear operators. Reapplying this construction
provides higher variational systems. -/
noncomputable def c1JetLift (F : X → X) :
    (X × (X →L[ℝ] X)) → (X × (X →L[ℝ] X)) :=
  fun p => (F p.1, (fderiv ℝ F p.1).comp p.2)

theorem c1_jet_lift_regular {F : X → X} {n : ℕ∞ω}
    (hF : ContDiff ℝ (n+1) F) : ContDiff ℝ n (c1JetLift F) := by
  have h0 : ContDiff ℝ n F := hF.of_le (by simp)
  have h1 : ContDiff ℝ n (fderiv ℝ F) := hF.fderiv_right le_rfl
  have ha : ContDiff ℝ n (fun p : X × (X →L[ℝ] X) => F p.1) :=
    h0.comp contDiff_fst
  have hb : ContDiff ℝ n (fun p : X × (X →L[ℝ] X) => fderiv ℝ F p.1) :=
    h1.comp contDiff_fst
  exact ha.prodMk (hb.clm_comp contDiff_snd)

/-- The lifted trajectory is an exact solution of the lifted
differential equation, not merely a formal polynomial jet. -/
theorem c1_jet_lift_solution {F : ℝ → X → X}
    {q : ℝ → X} {U : ℝ → X →L[ℝ] X} {t : ℝ}
    (hq : HasDerivAt q (F t (q t)) t)
    (hU : HasDerivAt U ((fderiv ℝ (F t) (q t)).comp (U t)) t) :
    HasDerivAt (fun s => (q s,U s)) (c1JetLift (F t) (q t,U t)) t := by
  exact hq.prodMk hU

/-- Value-level perturbation in the original and first variational
equations, measured in the product norm. -/
theorem c1_jet_lift_perturbation {F G : X → X}
    {x : X} {U : X →L[ℝ] X} {E D B : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hf : ‖F x-G x‖ ≤ E)
    (hd : ‖fderiv ℝ F x-fderiv ℝ G x‖ ≤ D)
    (hu : ‖U‖ ≤ B) :
    ‖c1JetLift F (x,U)-c1JetLift G (x,U)‖ ≤ max E (D*B) := by
  have hcomp : (fderiv ℝ F x).comp U-(fderiv ℝ G x).comp U =
      (fderiv ℝ F x-fderiv ℝ G x).comp U := by
    ext v
    rfl
  change max ‖F x-G x‖
      ‖(fderiv ℝ F x).comp U-(fderiv ℝ G x).comp U‖ ≤ _
  rw [hcomp]
  exact max_le_max hf ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hd hu (norm_nonneg _) hD))

/-- The first-jet field is uniformly Lipschitz on a bounded operator
chart whenever the base field and its derivative satisfy uniform
Lipschitz bounds. -/
theorem c1_jet_lift_lipschitz {F : X → X} {S : Set X}
    {K L B : ℝ≥0}
    (hF : LipschitzOnWith K F S)
    (hA : ∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ K)
    (hD : LipschitzOnWith L (fderiv ℝ F) S) :
    LipschitzOnWith (K+L*B) (c1JetLift F)
      {p : X × (X →L[ℝ] X) | p.1 ∈ S ∧ ‖p.2‖ ≤ B} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hx : ‖p.1-q.1‖ ≤ ‖p-q‖ := le_max_left _ _
  have hu : ‖p.2-q.2‖ ≤ ‖p-q‖ := le_max_right _ _
  have h0 := hF.dist_le_mul p.1 hp.1 q.1 hq.1
  have h1 := hD.dist_le_mul p.1 hp.1 q.1 hq.1
  simp only [dist_eq_norm] at h0 h1
  have he : (fderiv ℝ F p.1).comp p.2-(fderiv ℝ F q.1).comp q.2 =
      (fderiv ℝ F p.1).comp (p.2-q.2) +
        (fderiv ℝ F p.1-fderiv ℝ F q.1).comp q.2 := by
    ext v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [dist_eq_norm,dist_eq_norm]
  change max ‖F p.1-F q.1‖
      ‖(fderiv ℝ F p.1).comp p.2-(fderiv ℝ F q.1).comp q.2‖ ≤ _
  apply max_le
  · have hLB : 0 ≤ (L : ℝ) * (B : ℝ) :=
      mul_nonneg L.coe_nonneg B.coe_nonneg
    have hK : (K : ℝ) ≤ (K : ℝ) + (L : ℝ) * (B : ℝ) :=
      le_add_of_nonneg_right hLB
    calc
      ‖F p.1-F q.1‖ ≤ (K : ℝ) * ‖p.1-q.1‖ := h0
      _ ≤ (K : ℝ) * ‖p-q‖ := mul_le_mul_of_nonneg_left hx K.coe_nonneg
      _ ≤ ((K : ℝ) + (L : ℝ) * (B : ℝ)) * ‖p-q‖ :=
        mul_le_mul_of_nonneg_right hK (norm_nonneg _)
      _ = _ := by push_cast; rfl
  · rw [he]
    calc
      _ ≤ ‖(fderiv ℝ F p.1).comp (p.2-q.2)‖ +
          ‖(fderiv ℝ F p.1-fderiv ℝ F q.1).comp q.2‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ F p.1‖*‖p.2-q.2‖ +
          ‖fderiv ℝ F p.1-fderiv ℝ F q.1‖*‖q.2‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (K:ℝ)*‖p-q‖+((L:ℝ)*‖p-q‖)*(B:ℝ) := by
        exact add_le_add
          (mul_le_mul (hA p.1 hp.1) hu (norm_nonneg _) K.coe_nonneg)
          (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg))
            hq.2 (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

/-- Differentiating the lifted solution map yields the genuine second
derivative of the original fixed-time map, once the first derivative
has been identified with the variational component on a neighborhood.
No formal Taylor polynomial is substituted for the flow map. -/
theorem c1_second_flow_derivative_from_lift
    {Φ : X → X} {Ψ : X × (X →L[ℝ] X) → X × (X →L[ℝ] X)}
    {p : X} {A : (X × (X →L[ℝ] X)) →L[ℝ] (X × (X →L[ℝ] X))}
    (hΦ : ∀ᶠ x in 𝓝 p, fderiv ℝ Φ x = (Ψ (x,ContinuousLinearMap.id ℝ X)).2)
    (hΨ : HasFDerivAt Ψ A (p,ContinuousLinearMap.id ℝ X)) :
    HasFDerivAt (fderiv ℝ Φ)
      ((ContinuousLinearMap.snd ℝ X (X →L[ℝ] X)).comp
        (A.comp (ContinuousLinearMap.inl ℝ X (X →L[ℝ] X)))) p := by
  have hp : HasFDerivAt (fun x : X => (x,ContinuousLinearMap.id ℝ X))
      (ContinuousLinearMap.inl ℝ X (X →L[ℝ] X)) p :=
    hasFDerivAt_prodMk_left p (ContinuousLinearMap.id ℝ X)
  have h := (ContinuousLinearMap.snd ℝ X (X →L[ℝ] X)).hasFDerivAt.comp p
    (hΨ.comp p hp)
  exact h.congr_of_eventuallyEq hΦ

end KiteDynamics
