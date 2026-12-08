module

public import C1HopfExactFlowChart
public import C1UniformEnergyJet
public import C1Trajectory
public import VortexScaling
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

namespace KiteDynamics
open Set Filter Asymptotics
open scoped Topology

noncomputable section

/-- Stability along existing finite normalized solution segments in a
local domain. This makes no global-existence assumption. -/
def C1CanonicalStableWithin (E : C1Phase → ℝ) (U : Set C1Phase) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (γ : ℝ → C1Phase) (T : ℝ),
    0 ≤ T → ‖γ 0‖ < δ →
    (∀ t ∈ Icc 0 T, γ t ∈ U ∧ HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) →
    ‖γ T‖ < ε

theorem c1_canonical_energy_constant_segment {E : C1Phase → ℝ} {γ : ℝ → C1Phase}
    {T : ℝ} (h : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ E (γ t) ∧
      HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) :
    ∀ t ∈ Icc 0 T, E (γ t) = E (γ 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun u => E (γ u)) 0 t := by
    have he := (h t ht).1.hasFDerivAt.comp_hasDerivAt t (h t ht).2
    rw [←c1_canonical_field_contract E (γ t)] at he
    have hs (u : C1Phase) : c1CanonicalTwoForm u u = 0 := by
      unfold c1CanonicalTwoForm
      ring
    rw [hs] at he
    exact he
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)

/-- If a continuous signed barrier is invariant after a trajectory hits
it, an initially inside trajectory cannot finish on its strictly outside
side. This is the segment-level crossing argument. -/
theorem c1_signed_barrier_no_crossing {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 < 0)
    (hinv : ∀ t ∈ Icc 0 T, f t = 0 → f T = 0) :
    ¬ 0 < f T := by
  intro hbad
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT hc (show (0:ℝ) ∈ Icc (f 0) (f T) from
    ⟨h0.le,hbad.le⟩)
  exact hbad.ne' (hinv t ht he)

/-- Level-wise signed trapping barriers imply actual canonical stability
on existing segments. The existence of those barriers, for example via
a KAM theorem, remains a separate hypothesis. -/
theorem c1_canonical_stable_of_level_barriers
    {E : C1Phase → ℝ} {U : Set C1Phase}
    (hE : ∀ p ∈ U, DifferentiableAt ℝ E p)
    (hbar : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ e : ℝ, ∃ B : C1Phase → ℝ,
      ContinuousOn B {p | p ∈ U ∧ E p = e} ∧
      (∀ p ∈ U, E p = e → ‖p‖ < δ → B p < 0) ∧
      (∀ p ∈ U, E p = e → ε ≤ ‖p‖ → 0 < B p) ∧
      (∀ (γ : ℝ → C1Phase) (T : ℝ),
        (∀ t ∈ Icc 0 T, γ t ∈ U ∧ E (γ t) = e ∧
          HasDerivAt γ (c1CanonicalHamiltonianField E (γ t)) t) →
        ∀ t ∈ Icc 0 T, B (γ t) = 0 → B (γ T) = 0)) :
    C1CanonicalStableWithin E U := by
  intro ε hε
  obtain ⟨δ,hδ,hbar⟩ := hbar ε hε
  refine ⟨δ,hδ,?_⟩
  intro γ T hT hstart hγ
  have hconst := c1_canonical_energy_constant_segment (E := E) (γ := γ) (T := T)
    (fun t ht => ⟨hE (γ t) (hγ t ht).1,(hγ t ht).2⟩)
  set e := E (γ 0)
  obtain ⟨B,hcont,hin,hout,hinv⟩ := hbar e
  have hγC : ContinuousOn γ (Icc 0 T) := fun t ht =>
    (hγ t ht).2.continuousAt.continuousWithinAt
  have hBγ : ContinuousOn (B ∘ γ) (Icc 0 T) :=
    hcont.comp hγC (fun t ht => ⟨(hγ t ht).1,hconst t ht⟩)
  have hB0 := hin (γ 0) (hγ 0 (left_mem_Icc.mpr hT)).1 rfl hstart
  have hBi := hinv γ T (fun t ht => ⟨(hγ t ht).1,hconst t ht,(hγ t ht).2⟩)
  exact lt_of_not_ge (fun hbad =>
    c1_signed_barrier_no_crossing hT hBγ hB0 hBi
      (hout (γ T) (hγ T (right_mem_Icc.mpr hT)).1 (hconst T (right_mem_Icc.mpr hT)) hbad))


/-- Exact section energy conservation, directly from the verified
reduced Poisson identity. -/
theorem c1_section_energy_contract {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) {p : C1Phase}
    (hp : 0 < c1SectionRadicand m k l p)
    (hz : CollisionFree (c1SectionLift m k l p)) (w : C1Phase) :
    c1SectionTwoForm m (c1SectionField m k l p) w =
      fderiv ℝ (c1SectionEnergy m k l) p w := by
  rw [c1_section_field_eq_poisson hm hm₀ hp hz,c1_poisson_contract hm hm₀]
  have hw : (∑ i : Fin 4, w i • Pi.single i (1:ℝ)) = w := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_rhs => rw [←hw]
  rw [map_sum]
  simp only [c1EnergyGradient,map_smul,smul_eq_mul,mul_comm]

theorem c1_section_energy_constant_segment {m k l : ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) {γ : ℝ → C1Phase} {T : ℝ}
    (hγ : ∀ t ∈ Icc 0 T, 0 < c1SectionRadicand m k l (γ t) ∧
      CollisionFree (c1SectionLift m k l (γ t)) ∧
      HasDerivAt γ (c1SectionField m k l (γ t)) t) :
    ∀ t ∈ Icc 0 T, c1SectionEnergy m k l (γ t) = c1SectionEnergy m k l (γ 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun u => c1SectionEnergy m k l (γ u)) 0 t := by
    obtain ⟨hp,hz,h⟩ := hγ t ht
    have he := (c1_section_energy_analytic hp hz).differentiableAt.hasFDerivAt.comp_hasDerivAt t h
    rw [←c1_section_energy_contract hm hm₀ hp hz] at he
    have hs (v : C1Phase) : c1SectionTwoForm m v v = 0 := by
      unfold c1SectionTwoForm
      ring
    rw [hs] at he
    exact he
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)

theorem c1_section_stationary_gradient {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω) :
    fderiv ℝ (c1SectionEnergy m k l) 0 = 0 := by
  ext w
  have hfield := c1_rotating_kite_section_equilibrium hm hz hrot
  have hc := c1_section_energy_contract (k := k) (l := l) hm hm₀
    (p := (0:C1Phase)) (by simp) (by simpa using hz) w
  rw [hfield] at hc
  rw [←hc]
  simp [c1SectionTwoForm]

/-- Strict positive quadratic energy gives a verified local coercive
bound for the exact analytic energy, with its cubic error included. -/
theorem c1_section_positive_hessian_coercive {m k l : ℝ}
    (hz : CollisionFree (kite k l))
    (hstat : fderiv ℝ (c1SectionEnergy m k l) 0 = 0)
    {A : ℝ} (hA : 0 < A)
    (hpos : ∀ w : C1Phase,
      A*‖w‖^2 ≤ ∑ i : Fin 4, c1EnergyHessian m k l 0 w i*w i) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : C1Phase, ‖w‖ < r →
      (A/4)*‖w‖^2 ≤ c1SectionEnergy m k l w-c1SectionEnergy m k l 0 := by
  obtain ⟨C,hC,hbig⟩ := (c1_energy_stationary_quadratic hz hstat).exists_pos
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp (isBigOWith_iff.mp hbig)
  refine ⟨min r (A/(4*C)),lt_min hr (div_pos hA (by positivity)),?_⟩
  intro w hw
  have hwr := lt_of_lt_of_le hw (min_le_left _ _)
  have hwC := lt_of_lt_of_le hw (min_le_right _ _)
  have hraw := hbound (show dist w 0 < r by simpa only [dist_zero_right] using hwr)
  have herr : |c1SectionEnergy m k l w -
      (c1SectionEnergy m k l 0 + MvPolynomial.eval w (c1EnergyHomogeneous m k l 2))|
      ≤ C*‖w‖^3 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg w) _)] using hraw
  have hquad := c1_hessian_quadratic_energy (m := m) hz w
  have hq := hpos w
  rw [hquad] at hq
  have hh : C*‖w‖^3 ≤ (A/4)*‖w‖^2 := by
    have he := (lt_div_iff₀ (show 0 < 4*C by positivity)).mp hwC
    have he' : C*‖w‖ ≤ A/4 := by nlinarith only [he]
    nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg ‖w‖)]
  have hlo := (abs_le.mp herr).1
  linarith only [hlo,hq,hh]

/-- Dirichlet stability for the REAL reduced four-vortex section. The
criterion is a lower bound on the actual physical Hessian, not a model
Hessian. This covers the logical stability step of positive-definite
branches once their parameter-wide Hessian certificates are proved. -/
theorem c1_section_dirichlet_stable {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hm₀ : m ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω)
    {A : ℝ} (hA : 0 < A)
    (hpos : ∀ w : C1Phase,
      A*‖w‖^2 ≤ ∑ i : Fin 4, c1EnergyHessian m k l 0 w i*w i) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (γ : ℝ → C1Phase) (T : ℝ),
      0 ≤ T → ‖γ 0‖ < δ →
      (∀ t ∈ Icc 0 T, 0 < c1SectionRadicand m k l (γ t) ∧
        CollisionFree (c1SectionLift m k l (γ t)) ∧
        HasDerivAt γ (c1SectionField m k l (γ t)) t) →
      ‖γ T‖ < ε := by
  obtain ⟨r,hr,hcoerce⟩ := c1_section_positive_hessian_coercive hz
    (c1_section_stationary_gradient hm hm₀ hz hrot) hA hpos
  intro ε hε
  let R := min ε r / 2
  have hR : 0 < R := half_pos (lt_min hε hr)
  have hRr : R < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  have hRε : R < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)
  let E := c1SectionEnergy m k l
  have hE : ContinuousAt E 0 := (c1_section_energy_analytic_at_kite hz).continuousAt
  have hnear : ∀ᶠ w in 𝓝 (0:C1Phase), E w < E 0+(A/4)*R^2 :=
    hE.eventually (gt_mem_nhds (show E 0 < E 0+(A/4)*R^2 by
      linarith [mul_pos (div_pos hA (by norm_num : (0:ℝ)<4)) (sq_pos_of_pos hR)]))
  obtain ⟨s,hs,hbound⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨min s R,lt_min hs hR,?_⟩
  intro γ T hT hinit hγ
  have hin : ‖γ 0‖ < R := lt_of_lt_of_le hinit (min_le_right _ _)
  have hEn : E (γ 0) < E 0+(A/4)*R^2 :=
    hbound _ (by
      rw [Metric.mem_ball,dist_zero_right]
      exact lt_of_lt_of_le hinit (min_le_left _ _))
  by_contra! hbad
  have hc : ContinuousOn (fun t => ‖γ t‖) (Icc 0 T) :=
    (show ContinuousOn γ (Icc 0 T) from fun t ht =>
      (hγ t ht).2.2.continuousAt.continuousWithinAt).norm
  obtain ⟨t,ht,hcross⟩ := intermediate_value_Icc hT hc
    (show R ∈ Icc ‖γ 0‖ ‖γ T‖ from ⟨hin.le,hRε.le.trans hbad⟩)
  change ‖γ t‖ = R at hcross
  have hb := hcoerce (γ t) (by rw [hcross]; exact hRr)
  have hconst := c1_section_energy_constant_segment hm hm₀ hγ t ht
  rw [hcross,hconst] at hb
  exact (not_le_of_gt hEn) (by dsimp [E] at hEn ⊢; linarith)



/-- At the equal-strength square, the actual gauge-coordinate Jacobian
has the following off-diagonal entries. -/
theorem c1_square_section_slope (w : C1Phase) :
    ∀ i : Fin 4, c1SectionSlope 1 1 1 w i =
      ![(7*w 2-w 3)/4,(-w 2+7*w 3)/4,
        (-5*w 0-w 1)/4,(-w 0-5*w 1)/4] i := by
  intro i
  fin_cases i <;>
    norm_num [c1SectionSlope,c1VelocitySlope,c1WidthSlope,gaugeChart,kite,
      pairDerivative,Fin.sum_univ_succ,fourCirculations,kiteOmega] <;> ring

/-- The exact Hessian is positive definite at the square. Its entries
are obtained from the physical directional derivatives and the
verified Poisson relation, not from a separately posited matrix. -/
theorem c1_square_hessian_positive (w : C1Phase) :
    (3/4 : ℝ)*‖w‖^2 ≤ ∑ i : Fin 4, c1EnergyHessian 1 1 1 0 w i*w i := by
  have hz : CollisionFree (kite 1 1) := kite_collisionFree (by norm_num)
  let F := c1SectionField 1 1 1
  have hF : ContDiffAt ℝ 1 F 0 :=
    c1_section_field_smooth (by simp) (by simpa using hz) 1
  have hv : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const w
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hs (i : Fin 4) : fderiv ℝ F 0 w i = c1SectionSlope 1 1 1 w i := by
    have h := c1_section_directional_derivative (m := 1) hz w i
    have h' : HasDerivAt (fun t : ℝ => F (t • w) i)
        (c1SectionSlope 1 1 1 w i) 0 := by
      change HasDerivAt (fun t : ℝ => c1SectionField 1 1 1 (fun j => t*w j) i)
        (c1SectionSlope 1 1 1 w i) 0
      exact h
    exact (hasDerivAt_pi.mp hd i).unique h'
  let g := c1EnergyHessian 1 1 1 0 w
  have hJ : fderiv ℝ F 0 = (c1PoissonLinear 1).comp (c1EnergyHessian 1 1 1 0) :=
    c1_section_jacobian_poisson_hessian (by norm_num) (by norm_num) hz
  have h (i : Fin 4) : c1Poisson 1 g i =
      ![(7*w 2-w 3)/4,(-w 2+7*w 3)/4,(-5*w 0-w 1)/4,(-w 0-5*w 1)/4] i := by
    rw [←c1_poisson_linear_apply]
    change ((c1PoissonLinear 1).comp (c1EnergyHessian 1 1 1 0)) w i = _
    rw [←hJ,hs,c1_square_section_slope]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [c1Poisson] at h0 h1 h2 h3
  have g0 : g 0 = (7*w 0-w 1)/8 := by linarith only [h2,h3]
  have g1 : g 1 = (-w 0+7*w 1)/8 := by linarith only [h2,h3]
  have g2 : g 2 = (11*w 2-5*w 3)/8 := by linarith only [h0,h1]
  have g3 : g 3 = (-5*w 2+11*w 3)/8 := by linarith only [h0,h1]
  let S := (w 0)^2+(w 1)^2+(w 2)^2+(w 3)^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hss : (Real.sqrt S)^2 = S := Real.sq_sqrt hS
  have hn : ‖w‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2
    intro i
    have hi : (w i)^2 ≤ S := by
      fin_cases i
      · change (w 0)^2 ≤ S
        dsimp [S]; nlinarith [sq_nonneg (w 1),sq_nonneg (w 2),sq_nonneg (w 3)]
      · change (w 1)^2 ≤ S
        dsimp [S]; nlinarith [sq_nonneg (w 0),sq_nonneg (w 2),sq_nonneg (w 3)]
      · change (w 2)^2 ≤ S
        dsimp [S]; nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 3)]
      · change (w 3)^2 ≤ S
        dsimp [S]; nlinarith [sq_nonneg (w 0),sq_nonneg (w 1),sq_nonneg (w 2)]
    rw [Real.norm_eq_abs]
    by_contra! hb
    have hh := mul_pos (sub_pos.mpr hb)
      (show 0 < |w i| + Real.sqrt S by linarith [Real.sqrt_nonneg S])
    nlinarith only [hh,hi,hss,sq_abs (w i)]
  have hn2 : ‖w‖^2 ≤ S := by
    nlinarith only [hss,mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (Real.sqrt_nonneg S) (norm_nonneg w))]
  change (3/4 : ℝ)*‖w‖^2 ≤ ∑ i : Fin 4, g i*w i
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  norm_num [g0,g1,g2,g3]
  dsimp [S] at hn2
  nlinarith only [hn2,sq_nonneg (w 0-w 1),sq_nonneg (w 2-w 3)]

/-- Lyapunov stability along every admissible exact reduced solution
segment at the square: the first explicit positive-Hessian case. -/
theorem c1_square_section_stable :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (γ : ℝ → C1Phase) (T : ℝ),
      0 ≤ T → ‖γ 0‖ < δ →
      (∀ t ∈ Icc 0 T, 0 < c1SectionRadicand 1 1 1 (γ t) ∧
        CollisionFree (c1SectionLift 1 1 1 (γ t)) ∧
        HasDerivAt γ (c1SectionField 1 1 1 (γ t)) t) →
      ‖γ T‖ < ε := by
  have hrot : RotatesAt (fourCirculations 1) (kite 1 1) (0,0) (3/2) := by
    apply (kite_balance 1 1 1 0 (3/2)).mpr
    norm_num [kiteOmega]
  exact c1_section_dirichlet_stable (by norm_num) (by norm_num)
    (kite_collisionFree (by norm_num)) hrot (by norm_num) c1_square_hessian_positive



/-- Every actual collision-free solution on the reference impulse
level belongs to the admissible section, with an exact reconstruction
of the translation/rotation quotient. -/
theorem c1_section_admissible_of_physical {m k l t : ℝ}
    (hm : m+3 ≠ 0) {z : ℝ → Configuration 4}
    (hsol : SolvesAt (fourCirculations m) z t)
    (hI : centeredAngularImpulse (fourCirculations m) (z t) =
      centeredAngularImpulse (fourCirculations m) (kite k l)) :
    let p := c1ShapeDisplacement k l (z t)
    0 < c1SectionRadicand m k l p ∧
      c1SectionLift m k l p = baseFrame (z t) ∧
      CollisionFree (c1SectionLift m k l p) := by
  let p := c1ShapeDisplacement k l (z t)
  let q := halfBaseNorm (halfBaseX (z t)) (halfBaseY (z t))
  obtain ⟨hq,hchart⟩ := baseFrame_chart (z t) hsol.1
  have hw := c1_width_on_actual_impulse hm hsol.1 hI
  change q = c1FixedWidth m k l (baseFrame (z t) 2).1
    (baseFrame (z t) 3).1 (baseFrame (z t) 2).2 (baseFrame (z t) 3).2 at hw
  have hcoords : p 0 = (baseFrame (z t) 2).1 ∧
      p 1 = (baseFrame (z t) 3).1 ∧
      -k+p 2 = (baseFrame (z t) 2).2 ∧
      l+p 3 = (baseFrame (z t) 3).2 := by
    simp [p,c1ShapeDisplacement] <;> ring
  obtain ⟨hx,hX,hy,hY⟩ := hcoords
  rw [←hx,←hX,←hy,←hY] at hw
  change q = Real.sqrt (c1SectionRadicand m k l p) at hw
  have hp : 0 < c1SectionRadicand m k l p := Real.sqrt_pos.mp (by rw [←hw]; exact hq)
  have he : c1SectionLift m k l p = baseFrame (z t) := by
    unfold c1SectionLift
    dsimp only
    change gaugeChart (Real.sqrt (c1SectionRadicand m k l p))
      (p 0) (p 1) (-k+p 2) (l+p 3) = _
    rw [←hw,hx,hX,hy,hY]
    exact hchart.symm
  obtain ⟨d,θ,hd⟩ := baseFrame_eq_fixed_rigid (z t) hsol.1
  have hf := (solvesAt_rotate (solvesAt_shift hsol d) (0,0) θ).1
  change CollisionFree (fun j => rotateAbout (0,0) θ
    (shiftConfiguration d (z t) j)) at hf
  exact ⟨hp,he,by rw [he,hd]; exact hf⟩

/-- Fixed-reference-impulse stability of the physical quotient follows
from stability of the exact section. Unlike a model-only conclusion,
the quantified trajectories here solve the original point-vortex ODE. -/
theorem c1_physical_quotient_stable_of_section {m k l : ℝ}
    (hm : m+3 ≠ 0)
    (hstable : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (γ : ℝ → C1Phase) (T : ℝ),
      0 ≤ T → ‖γ 0‖ < δ →
      (∀ t ∈ Icc 0 T, 0 < c1SectionRadicand m k l (γ t) ∧
        CollisionFree (c1SectionLift m k l (γ t)) ∧
        HasDerivAt γ (c1SectionField m k l (γ t)) t) →
      ‖γ T‖ < ε) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (z : ℝ → Configuration 4) (T : ℝ),
      0 ≤ T → ‖c1ShapeDisplacement k l (z 0)‖ < δ →
      centeredAngularImpulse (fourCirculations m) (z 0) =
        centeredAngularImpulse (fourCirculations m) (kite k l) →
      (∀ t ∈ Icc 0 T, SolvesAt (fourCirculations m) z t) →
      ‖baseFrame (z T)-kite k l‖ < ε := by
  intro ε hε
  have hc : ContinuousAt (c1SectionLift m k l) (0:C1Phase) :=
    (c1_section_lift_smooth 1 (by simp)).continuousAt
  have hnear : ∀ᶠ p in 𝓝 (0:C1Phase), ‖c1SectionLift m k l p-kite k l‖ < ε := by
    have he : ContinuousAt (fun p : C1Phase => ‖c1SectionLift m k l p-kite k l‖) 0 :=
      (hc.sub continuousAt_const).norm
    exact he.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨η,hη,hlift⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨δ,hδ,hbound⟩ := hstable η hη
  refine ⟨δ,hδ,?_⟩
  intro z T hT hinit hI hsol
  let γ : ℝ → C1Phase := fun t => c1ShapeDisplacement k l (z t)
  have hadm (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 < c1SectionRadicand m k l (γ t) ∧
      c1SectionLift m k l (γ t) = baseFrame (z t) ∧
      CollisionFree (c1SectionLift m k l (γ t)) :=
    c1_section_admissible_of_physical hm (hsol t ht)
      ((centeredAngularImpulse_constantOn hsol ht ⟨le_rfl,hT⟩).trans hI)
  have hγ (t : ℝ) (ht : t ∈ Icc 0 T) :
      0 < c1SectionRadicand m k l (γ t) ∧
      CollisionFree (c1SectionLift m k l (γ t)) ∧
      HasDerivAt γ (c1SectionField m k l (γ t)) t := by
    refine ⟨(hadm t ht).1,(hadm t ht).2.2,?_⟩
    apply hasDerivAt_pi.mpr
    intro i
    exact c1_solution_satisfies_section_on hm hsol hT hI ht i
  have hfinal : ‖γ T‖ < η := hbound γ T hT hinit hγ
  have h := hlift (γ T) (by simpa [Metric.mem_ball,dist_zero_right] using hfinal)
  rw [(hadm T ⟨hT,le_rfl⟩).2.1] at h
  exact h

/-- Actual physical square trajectories on the reference impulse level
are stable modulo base-frame rigid motions. -/
theorem c1_square_physical_quotient_stable :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (z : ℝ → Configuration 4) (T : ℝ),
      0 ≤ T → ‖c1ShapeDisplacement 1 1 (z 0)‖ < δ →
      centeredAngularImpulse (fourCirculations 1) (z 0) =
        centeredAngularImpulse (fourCirculations 1) (kite 1 1) →
      (∀ t ∈ Icc 0 T, SolvesAt (fourCirculations 1) z t) →
      ‖baseFrame (z T)-kite 1 1‖ < ε :=
  c1_physical_quotient_stable_of_section (by norm_num) c1_square_section_stable



/-- The intrinsic base frame depends continuously on the configuration
near every normalized kite. The base length is exactly one at the
reference, so there is no division by zero in this local chart. -/
theorem c1_baseFrame_continuousAt_kite (k l : ℝ) :
    ContinuousAt baseFrame (kite k l) := by
  have ha : ContinuousAt halfBaseX (kite k l) := by unfold halfBaseX; fun_prop
  have hb : ContinuousAt halfBaseY (kite k l) := by unfold halfBaseY; fun_prop
  have hr : ContinuousAt (fun z => halfBaseNorm (halfBaseX z) (halfBaseY z)) (kite k l) := by
    unfold halfBaseNorm
    exact Real.continuous_sqrt.continuousAt.comp ((ha.pow 2).add (hb.pow 2))
  have hn : halfBaseNorm (halfBaseX (kite k l)) (halfBaseY (kite k l)) ≠ 0 := by
    norm_num [halfBaseNorm,halfBaseX,halfBaseY,kite]
  apply continuousAt_pi.2
  intro i
  have hx : ContinuousAt (fun z => rawMidpointX z i) (kite k l) := by unfold rawMidpointX; fun_prop
  have hy : ContinuousAt (fun z => rawMidpointY z i) (kite k l) := by unfold rawMidpointY; fun_prop
  unfold baseFrame
  exact (((ha.div hr hn).mul hx).add ((hb.div hr hn).mul hy)).prodMk
    (((ha.div hr hn).mul hy).sub ((hb.div hr hn).mul hx))

theorem c1_baseFrame_kite (k l : ℝ) : baseFrame (kite k l) = kite k l := by
  change baseFrame (gaugeChart 1 0 0 (-k) l) = gaugeChart 1 0 0 (-k) l
  exact baseFrame_gaugeChart (by norm_num)

theorem c1_shape_continuousAt_kite (k l : ℝ) :
    ContinuousAt (c1ShapeDisplacement k l) (kite k l) := by
  have h := continuousAt_pi.1 (c1_baseFrame_continuousAt_kite k l)
  apply continuousAt_pi.2
  intro i
  fin_cases i
  · simpa [c1ShapeDisplacement] using (h 2).fst
  · simpa [c1ShapeDisplacement] using (h 3).fst
  · change ContinuousAt (fun y => (baseFrame y 2).2 + k) (kite k l)
    exact (h 2).snd.add (continuousAt_const (c := k))
  · change ContinuousAt (fun y => (baseFrame y 3).2 - l) (kite k l)
    exact (h 3).snd.sub (continuousAt_const (c := l))

theorem c1_shape_kite (k l : ℝ) :
    c1ShapeDisplacement k l (kite k l) = 0 := by
  unfold c1ShapeDisplacement
  rw [c1_baseFrame_kite]
  funext i
  fin_cases i <;> simp [kite]

/-- Base-frame proximity supplies actual proximity modulo rigid motions,
with the rotation and translation in the order of NearRigidOrbit. -/
theorem c1_nearRigidOrbit_of_baseFrame {z : Configuration 4} {k l ε : ℝ}
    (hz : CollisionFree z) (h : ‖baseFrame z-kite k l‖ < ε) :
    NearRigidOrbit ε (kite k l) z := by
  obtain ⟨d,θ,hd⟩ := baseFrame_eq_fixed_rigid z hz
  refine ⟨rotateVector θ d,θ,?_⟩
  have he : shiftConfiguration (rotateVector θ d)
      (fun i => rotateAbout (0,0) θ (z i)) = baseFrame z := by
    rw [hd]
    funext i
    ext <;> simp [shiftConfiguration,rotateAbout,rotateVector] <;> ring
  rwa [he]

/-- Fixed-impulse quotient stability implies genuine orbital stability
against arbitrary initial configurations sufficiently close to the kite,
provided its reference impulse is nonzero. The scaling argument is the
exact original-vortex ODE symmetry. -/
theorem c1_orbitStable_of_quotient {m k l : ℝ}
    (hI : centeredAngularImpulse (fourCirculations m) (kite k l) ≠ 0)
    (hstable : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (z : ℝ → Configuration 4) (T : ℝ),
      0 ≤ T → ‖c1ShapeDisplacement k l (z 0)‖ < δ →
      centeredAngularImpulse (fourCirculations m) (z 0) =
        centeredAngularImpulse (fourCirculations m) (kite k l) →
      (∀ t ∈ Icc 0 T, SolvesAt (fourCirculations m) z t) →
      ‖baseFrame (z T)-kite k l‖ < ε) :
    VortexOrbitStableWithin (fourCirculations m) (kite k l) (fun _ => True) := by
  apply vortex_orbitStable_of_fixedImpulse hI
  intro ε hε
  obtain ⟨η,hη,hbound⟩ := hstable ε hε
  have hc := (c1_shape_continuousAt_kite k l).norm
  have hnear : ∀ᶠ p in 𝓝 (kite k l), ‖c1ShapeDisplacement k l p‖ < η :=
    hc.eventually (gt_mem_nhds (by simpa [c1_shape_kite] using hη))
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro z T hT hstart hfix hsol
  have hp := hδb (z 0) (by simpa [Metric.mem_ball,dist_eq_norm] using hstart)
  exact c1_nearRigidOrbit_of_baseFrame (hsol T ⟨hT,le_rfl⟩).1
    (hbound z T hT hp hfix hsol)

/-- The physical equal-strength square is orbitally Lyapunov stable
for all sufficiently close initial configurations, not only those on
the same impulse level. -/
theorem c1_square_orbit_stable :
    VortexOrbitStableWithin (fourCirculations 1) (kite 1 1) (fun _ => True) := by
  apply c1_orbitStable_of_quotient _ c1_square_physical_quotient_stable
  norm_num [centeredAngularImpulse,angularImpulse,circulationCenter,totalCirculation,
    fourCirculations,kite,Fin.sum_univ_four]


end
end KiteDynamics
