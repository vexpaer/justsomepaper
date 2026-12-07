module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Tactic

@[expose] public section

open Filter Set Metric
open scoped Topology NNReal ContDiff

namespace KiteDynamics

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A Lipschitz derivative on a convex domain gives a uniform quadratic
Taylor defect. No compactness of the underlying Banach space is needed. -/
theorem c1_quadratic_taylor_defect {F : X → X} {S : Set X}
    (hS : Convex ℝ S) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : ∀ z ∈ S, ∀ w ∈ S,
      ‖fderiv ℝ F z - fderiv ℝ F w‖ ≤ L * ‖z-w‖)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ‖F y-F x-fderiv ℝ F x (y-x)‖ ≤ L*‖y-x‖^2 := by
  let V := S ∩ closedBall x ‖y-x‖
  have hV : Convex ℝ V := hS.inter (convex_closedBall x _)
  have hxV : x ∈ V := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hyV : y ∈ V := ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩
  have hbound (z : X) (hz : z ∈ V) :
      ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ L*‖y-x‖ := by
    exact (hD z hz.1 x hx).trans (mul_le_mul_of_nonneg_left
      (by simpa [mem_closedBall,dist_eq_norm] using hz.2) hL)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le' (s := V)
    (f := F) (φ := fderiv ℝ F x)
    (fun z hz => hF z hz.1) hbound hV hxV hyV
  calc
    _ ≤ (L*‖y-x‖)*‖y-x‖ := hh
    _ = _ := by ring

/-- Comparison of solutions with different initial states but the same
time-dependent vector field, on a common domain. -/
theorem c1_flow_initial_sensitivity
    {F : ℝ → X → X} {S : Set X} {K : ℝ≥0}
    {T : ℝ} {f g : ℝ → X}
    (hLip : ∀ u ∈ Icc 0 T, LipschitzOnWith K (F u) S)
    (hf : ∀ u ∈ Icc 0 T, f u ∈ S ∧ HasDerivAt f (F u (f u)) u)
    (hg : ∀ u ∈ Icc 0 T, g u ∈ S ∧ HasDerivAt g (F u (g u)) u) :
    ∀ u ∈ Icc 0 T, ‖f u-g u‖ ≤ Real.exp ((K : ℝ)*T)*‖f 0-g 0‖ := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := F) (s := fun _ => S) (K := K) (f := f) (g := g)
    (f' := fun u => F u (f u)) (g' := fun u => F u (g u))
    (a := 0) (b := T) (δ := dist (f 0) (g 0)) (εf := 0) (εg := 0)
    (fun u hu => hLip u ⟨hu.1,hu.2.le⟩)
    (fun u hu => (hf u hu).2.continuousAt.continuousWithinAt)
    (fun u hu => (hf u ⟨hu.1,hu.2.le⟩).2.hasDerivWithinAt)
    (by simp) (fun u hu => (hf u ⟨hu.1,hu.2.le⟩).1)
    (fun u hu => (hg u hu).2.continuousAt.continuousWithinAt)
    (fun u hu => (hg u ⟨hu.1,hu.2.le⟩).2.hasDerivWithinAt)
    (by simp) (fun u hu => (hg u ⟨hu.1,hu.2.le⟩).1) le_rfl
  intro u hu
  have hh := h u hu
  simp only [add_zero,sub_zero,gronwallBound_ε0,dist_eq_norm] at hh
  calc
    _ ≤ ‖f 0-g 0‖ * Real.exp ((K : ℝ)*u) := hh
    _ ≤ ‖f 0-g 0‖ * Real.exp ((K : ℝ)*T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hu.2 K.coe_nonneg)) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The scalar factor in the zero-initial-error Grönwall estimate. -/
theorem c1_sensitivity_gronwall_factor (K E t : ℝ) :
    gronwallBound 0 K E t = E * gronwallBound 0 K 1 t := by
  by_cases hK : K = 0
  · rw [hK,gronwallBound_K0,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 hK,gronwallBound_of_K_ne_0 hK]
    ring

/-- Quantitative differentiability of a time map at an arbitrary
reference trajectory. The derivative is obtained by comparison with
the actual linear variational equation. Uniform existence of the
nearby trajectories and existence of the variational evolution are
explicit hypotheses. -/
theorem c1_flow_time_quadratic_linearization
    {F : ℝ → X → X} {S : Set X} (hS : Convex ℝ S)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (K : ℝ≥0)
    (hF : ∀ u ∈ Icc 0 T, ∀ z ∈ S, DifferentiableAt ℝ (F u) z)
    (hB : ∀ u ∈ Icc 0 T, ∀ z ∈ S, ‖fderiv ℝ (F u) z‖ ≤ K)
    (hD : ∀ u ∈ Icc 0 T, ∀ z ∈ S, ∀ w ∈ S,
      ‖fderiv ℝ (F u) z-fderiv ℝ (F u) w‖ ≤ L*‖z-w‖)
    (f g : ℝ → X)
    (hf : ∀ u ∈ Icc 0 T, f u ∈ S ∧ HasDerivAt f (F u (f u)) u)
    (hg : ∀ u ∈ Icc 0 T, g u ∈ S ∧ HasDerivAt g (F u (g u)) u)
    (U : ℝ → X →L[ℝ] X)
    (hU0 : U 0 = ContinuousLinearMap.id ℝ X)
    (hU : ∀ u ∈ Icc 0 T, HasDerivAt U
      ((fderiv ℝ (F u) (g u)).comp (U u)) u) :
    ∀ u ∈ Icc 0 T,
      ‖f u-g u-U u (f 0-g 0)‖ ≤
        (L*Real.exp ((K : ℝ)*T)^2*gronwallBound 0 K 1 T)*‖f 0-g 0‖^2 := by
  let A u := fderiv ℝ (F u) (g u)
  let h := f 0-g 0
  let C := Real.exp ((K : ℝ)*T)
  let E := L*C^2*‖h‖^2
  have hLip (u : ℝ) (hu : u ∈ Icc 0 T) : LipschitzOnWith K (F u) S := by
    apply hS.lipschitzOnWith_of_nnNorm_fderiv_le (hF u hu)
    intro z hz
    exact_mod_cast hB u hu z hz
  have hclose (u : ℝ) (hu : u ∈ Icc 0 T) : ‖f u-g u‖ ≤ C*‖h‖ :=
    c1_flow_initial_sensitivity hLip hf hg u hu
  have hdef (u : ℝ) (hu : u ∈ Icc 0 T) :
      ‖F u (f u)-F u (g u)-A u (f u-g u)‖ ≤ E := by
    have hh := c1_quadratic_taylor_defect hS hL (hF u hu) (hD u hu)
      (hg u hu).1 (hf u hu).1
    calc
      _ ≤ L*‖f u-g u‖^2 := hh
      _ ≤ L*(C*‖h‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hclose u hu) 2) hL
      _ = E := by dsimp [E]; ring
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun v => f v-g v) (F u (f u)-F u (g u)) u :=
    (hf u hu).2.sub (hg u hu).2
  have hz (u : ℝ) (hu : u ∈ Icc 0 T) :
      HasDerivAt (fun v => U v h) (A u (U u h)) u := by
    simpa [A] using (hU u hu).clm_apply (hasDerivAt_const u h)
  have hAK (u : ℝ) (hu : u ∈ Ico 0 T) : LipschitzWith K (A u) := by
    have hb := hB u ⟨hu.1,hu.2.le⟩ (g u) (hg u ⟨hu.1,hu.2.le⟩).1
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    exact ((A u).le_opNorm (x-y)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y)))
  have hcomp := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun u => A u) (s := fun _ => (Set.univ : Set X)) (K := K)
    (f := fun u => f u-g u) (g := fun u => U u h)
    (f' := fun u => F u (f u)-F u (g u)) (g' := fun u => A u (U u h))
    (a := 0) (b := T) (δ := 0) (εf := E) (εg := 0)
    (fun u hu => (hAK u hu).lipschitzOnWith)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u hu => by simpa only [dist_eq_norm] using hdef u ⟨hu.1,hu.2.le⟩)
    (by simp)
    (fun u hu => (hz u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hz u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by simp) (by simp) (by simp [hU0,h])
  intro u hu
  have hh := hcomp u hu
  rw [dist_eq_norm,add_zero,sub_zero] at hh
  calc
    _ ≤ gronwallBound 0 K E u := hh
    _ ≤ gronwallBound 0 K E T :=
      gronwallBound_mono (by norm_num) (by dsimp [E]; positivity) K.coe_nonneg hu.2
    _ = _ := by
      rw [c1_sensitivity_gronwall_factor]
      dsimp [E,C,h]
      ring

/-- The fixed-time map of the actual solution family is Fréchet
differentiable at a general initial condition, with derivative the
variational evolution. This conclusion uses no differentiability
assumption on the solution family itself. -/
theorem c1_flow_time_hasFDerivAt_variational
    {F : ℝ → X → X} {S : Set X} (hS : Convex ℝ S)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (K : ℝ≥0)
    (hF : ∀ u ∈ Icc 0 T, ∀ z ∈ S, DifferentiableAt ℝ (F u) z)
    (hB : ∀ u ∈ Icc 0 T, ∀ z ∈ S, ‖fderiv ℝ (F u) z‖ ≤ K)
    (hD : ∀ u ∈ Icc 0 T, ∀ z ∈ S, ∀ w ∈ S,
      ‖fderiv ℝ (F u) z-fderiv ℝ (F u) w‖ ≤ L*‖z-w‖)
    (φ : X → ℝ → X) (p : X)
    (hφ : ∀ᶠ x in 𝓝 p, φ x 0 = x ∧
      ∀ u ∈ Icc 0 T, φ x u ∈ S ∧ HasDerivAt (φ x) (F u (φ x u)) u)
    (U : ℝ → X →L[ℝ] X)
    (hU0 : U 0 = ContinuousLinearMap.id ℝ X)
    (hU : ∀ u ∈ Icc 0 T, HasDerivAt U
      ((fderiv ℝ (F u) (φ p u)).comp (U u)) u) :
    HasFDerivAt (fun x => φ x T) (U T) p := by
  let D := L*Real.exp ((K : ℝ)*T)^2*gronwallBound 0 K 1 T
  have hg : 0 ≤ gronwallBound 0 K 1 T := by
    have hh := gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := 1)
      (by norm_num) (by norm_num) K.coe_nonneg hT
    simpa only [gronwallBound_x0] using hh
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hp := hφ.self_of_nhds
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hr : 0 < ε/(D+1) := div_pos hε (by positivity)
  filter_upwards [hφ,Metric.ball_mem_nhds p hr] with x hx hxsmall
  have hh := c1_flow_time_quadratic_linearization hS hT hL K hF hB hD
    (φ x) (φ p) hx.2 hp.2 U hU0 hU T ⟨hT,le_rfl⟩
  rw [hx.1,hp.1] at hh
  have hsmall : ‖x-p‖ < ε/(D+1) := by
    simpa [Metric.mem_ball,dist_eq_norm] using hxsmall
  have hmul : D*‖x-p‖ ≤ ε := by
    have hh := (lt_div_iff₀ (show 0 < D+1 by positivity)).mp hsmall
    nlinarith [norm_nonneg (x-p)]
  calc
    _ ≤ D*‖x-p‖^2 := hh
    _ = (D*‖x-p‖)*‖x-p‖ := by ring
    _ ≤ ε*‖x-p‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

section ReturnSection

variable [CompleteSpace X]

/-- Smooth return time of arbitrary finite or analytic regularity
for a transverse local section in a genuine flow chart. The smoothness
order is inherited from the section equation, without a loss of order. -/
theorem c1_transverse_section_time_regular
    {n : ℕ∞ω} (hn : n ≠ 0) {F : X × ℝ → ℝ} {p : X} {T d : ℝ}
    (hF : ContDiffAt ℝ n F (p,T))
    (hz : F (p,T) = 0)
    (hD : HasDerivAt (fun t => F (p,t)) d T) (hd : d ≠ 0) :
    ∃ τ : X → ℝ, τ p = T ∧ ContDiffAt ℝ n τ p ∧
      (∀ᶠ x in 𝓝 p, F (x,τ x) = 0) ∧
      (∀ᶠ v in 𝓝 (p,T), F v = 0 ↔ τ v.1 = v.2) := by
  let A := fderiv ℝ F (p,T) ∘L ContinuousLinearMap.inr ℝ X ℝ
  let B : ℝ →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hf : HasFDerivAt F (fderiv ℝ F (p,T)) (p,T) :=
    (hF.differentiableAt hn).hasFDerivAt
  have ha : HasFDerivAt (fun t => F (p,t)) A T :=
    hf.comp T (hasFDerivAt_prodMk_right p T)
  have ha1 : A 1 = d := ha.hasDerivAt.unique hD
  have hat (t : ℝ) : A t = t*d := by
    calc
      A t = A (t • (1 : ℝ)) := by simp
      _ = t*d := by rw [map_smul,ha1,smul_eq_mul]
  have hbt (t : ℝ) : B t = d⁻¹*t := rfl
  have hinv : A.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := B)
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hat,hbt]
      field_simp [hd]
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hat,hbt]
      field_simp [hd]
  let τ := hF.implicitFunction hn hinv
  refine ⟨τ,hF.implicitFunction_apply_self hn hinv,
    hF.contDiffAt_implicitFunction hn hinv,?_,?_⟩
  · simpa only [τ,hz] using hF.eventually_apply_implicitFunction hn hinv
  · simpa only [τ,hz] using hF.eventually_apply_eq_iff_implicitFunction hn hinv

/-- Arbitrary-order regularity of a local Poincaré map. This derives
the local return time from transversality; it does not assume the
existence or regularity of a return-time function. -/
theorem c1_local_poincare_map_regular
    {n : ℕ∞ω} (hn : n ≠ 0) {Φ : X × ℝ → X} {σ : X → ℝ}
    {p : X} {T d : ℝ}
    (hΦ : ContDiffAt ℝ n Φ (p,T))
    (hσ : ContDiffAt ℝ n σ (Φ (p,T)))
    (hz : σ (Φ (p,T)) = 0)
    (hD : HasDerivAt (fun t => σ (Φ (p,t))) d T)
    (hd : d ≠ 0) :
    ∃ τ : X → ℝ, ∃ P : X → X, τ p = T ∧ P p = Φ (p,T) ∧
      ContDiffAt ℝ n τ p ∧ ContDiffAt ℝ n P p ∧
      (∀ x, P x = Φ (x,τ x)) ∧
      (∀ᶠ x in 𝓝 p, σ (P x) = 0) ∧
      (∀ᶠ v in 𝓝 (p,T), σ (Φ v) = 0 ↔ τ v.1 = v.2) := by
  have h := hσ.comp (p,T) hΦ
  obtain ⟨τ,hτ,hreg,hzero,hunique⟩ :=
    c1_transverse_section_time_regular hn h hz hD hd
  let P : X → X := fun x => Φ (x,τ x)
  have hp : P p = Φ (p,T) := by simp [P,hτ]
  have hpair : ContDiffAt ℝ n (fun x => (x,τ x)) p :=
    contDiffAt_id.prodMk hreg
  have houter : ContDiffAt ℝ n Φ (p,τ p) := by rw [hτ]; exact hΦ
  have hP : ContDiffAt ℝ n P p := houter.comp p hpair
  exact ⟨τ,P,hτ,hp,hreg,hP,fun _ => rfl,hzero,hunique⟩

end ReturnSection

end KiteDynamics
