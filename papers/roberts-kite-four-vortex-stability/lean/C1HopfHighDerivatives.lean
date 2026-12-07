import C1HopfPhysicalStabilityBridge
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace KiteDynamics

open Filter Asymptotics Set
open scoped Topology BigOperators

set_option maxHeartbeats 800000

/-- Passing through a continuous linear isometry does not lose any
order in the analytic remainder estimate. -/
theorem c1_analytic_isometry_order
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F ≃ₗᵢ[ℝ] G) {f : C1Phase → F} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (hord : f =O[𝓝 0] fun x => ‖x‖^n) :
    AnalyticAt ℝ (L ∘ f) 0 ∧ ((L ∘ f) =O[𝓝 0] fun x => ‖x‖^n) := by
  constructor
  · exact (L.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hf
  · obtain ⟨C,hC,hbound⟩ := hord.exists_pos
    apply IsBigO.of_bound C
    filter_upwards [isBigOWith_iff.mp hbound] with x hx
    simpa only [Function.comp_apply,LinearIsometryEquiv.norm_map] using hx

theorem c1_continuous_order_zero {F : Type*} [NormedAddCommGroup F]
    {f : C1Phase → F} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] fun x => ‖x‖^(0:ℕ) := by
  apply IsBigO.of_bound (‖f 0‖+1)
  filter_upwards [hf.norm.eventually (gt_mem_nhds
    (show ‖f 0‖ < ‖f 0‖+1 by linarith))] with x hx
  simpa only [pow_zero,norm_one,mul_one] using hx.le

/-- For every fixed derivative order, not only the gradient and
Hessian, the analytic remainder loses at most one power per
derivative. At orders exceeding the vanishing order, analyticity
still gives a locally bounded derivative. -/
theorem c1_analytic_iterated_fderiv_order
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : C1Phase → F} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (hord : f =O[𝓝 0] fun x => ‖x‖^n)
    (k : ℕ) :
    AnalyticAt ℝ (iteratedFDeriv ℝ k f) 0 ∧
      (iteratedFDeriv ℝ k f =O[𝓝 0] fun x => ‖x‖^(n-k)) := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,Nat.sub_zero]
    exact c1_analytic_isometry_order
      (continuousMultilinearCurryFin0 ℝ C1Phase F).symm hf hord
  | succ k ih =>
    have ha : AnalyticAt ℝ (fderiv ℝ (iteratedFDeriv ℝ k f)) 0 := ih.1.fderiv
    have hb : fderiv ℝ (iteratedFDeriv ℝ k f) =O[𝓝 0]
        fun x => ‖x‖^(n-(k+1)) := by
      by_cases hk : k < n
      · have heq : n-k = (n-(k+1))+1 := by omega
        have h := ih.2
        rw [heq] at h
        exact (c1_analytic_fderiv_order ih.1 h).2
      · rw [show n-(k+1)=0 by omega]
        exact c1_continuous_order_zero ha.continuousAt
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact c1_analytic_isometry_order
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => C1Phase) F).symm ha hb

/-- Local higher derivative chain rule for constant linear coordinate
maps, with explicit operator norms. The inner function is only required
to be analytic near the actual evaluation point; no global smoothness
of the physical Hamiltonian is asserted. -/
theorem c1_linear_conjugation_iterated_norm {F : C1Phase → C1Phase}
    (P Q : C1Phase →L[ℝ] C1Phase) (y : C1Phase) (k : ℕ)
    (hF : AnalyticAt ℝ F (Q y)) :
    ‖iteratedFDeriv ℝ k (P ∘ F ∘ Q) y‖ ≤
      ‖P‖ * (‖iteratedFDeriv ℝ k F (Q y)‖ * ‖Q‖^k) := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff_ball.mp hF.eventually_analyticAt
  let U := Metric.ball (Q y) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hpre : IsOpen (Q ⁻¹' U) := hU.preimage Q.continuous
  have hy : Q y ∈ U := Metric.mem_ball_self hr
  have hy' : y ∈ Q ⁻¹' U := hy
  have hc : ContDiffOn ℝ (k : WithTop ℕ∞) F U :=
    fun z hz => (ha z hz).contDiffAt.contDiffWithinAt
  have heq := Q.iteratedFDerivWithin_comp_right hc hU.uniqueDiffOn
    hpre.uniqueDiffOn hy (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k hpre hy',
    iteratedFDerivWithin_of_isOpen k hU hy] at heq
  have hcomp : ContDiffAt ℝ (k : WithTop ℕ∞) (F ∘ Q) y :=
    (hF.comp (Q.analyticAt y)).contDiffAt
  rw [P.iteratedFDeriv_comp_left hcomp (i := k) (by simp),heq]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg P)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ k F (Q y)).norm_compContinuousLinearMap_le
      (fun _ : Fin k => Q)

/-- Uniform, arbitrary fixed-order spatial derivative bounds for the
anisotropically rescaled, co-rotating remainder. In the chain rule the
k copies of the input dilation compensate the derivative loss, while
the slow-time/output inverse costs at most rho^(-3).
For k>5 the remaining power is even smaller than rho^2. -/
theorem c1_hopf_rotated_slow_remainder_all_orders
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ θ : ℝ, ∀ y : C1Phase, ‖y‖ ≤ M →
      ‖iteratedFDeriv ℝ k (c1HopfRotatedField θ
        (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R))) y‖ ≤ C*ρ^2 := by
  let F := c1CanonicalHamiltonianField R
  have hFa : AnalyticAt ℝ F 0 := by
    rw [show F = c1CanonicalHamiltonianField R from rfl,c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hA.fderiv
  have hFo : F =O[𝓝 0] fun x => ‖x‖^(5:ℕ) :=
    (c1_canonical_remainder_field_orders hA hR).1
  have hD := (c1_analytic_iterated_fderiv_order hFa hFo k).2
  obtain ⟨A,α,hApos,hα,hb⟩ := c1_order_bounded_scale hD (show 0 ≤ 2*M by positivity)
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.mp hFa.eventually_analyticAt
  have hM1 : 0 < 2*M+1 := by linarith
  refine ⟨2*A*2^k,min 1 (min α (r/(2*M+1))),by positivity,
    lt_min (by norm_num) (lt_min hα (div_pos hr hM1)),?_⟩
  intro ρ hρ hδ θ y hy
  have hρ₁ : ρ ≤ 1 := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hd := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hd (min_le_left _ _)
  have hρr := lt_of_lt_of_le hd (min_le_right _ _)
  let U := c1HopfRotation θ
  let V := c1HopfRotation (-θ)
  let S := c1HopfAnisoScale ρ
  let W := c1HopfAnisoSlowInverse ρ
  let P := V.comp W
  let Q := S.comp U
  let z := c1HopfAnisoUnit ρ (U y)
  have hU : ‖U y‖ ≤ 2*M :=
    (U.le_opNorm y).trans (mul_le_mul (c1_hopf_rotation_opNorm θ) hy
      (norm_nonneg _) (by norm_num))
  have hz : ‖z‖ ≤ 2*M := by
    calc
      _ ≤ ‖c1HopfAnisoUnit ρ‖*‖U y‖ := (c1HopfAnisoUnit ρ).le_opNorm _
      _ ≤ 1*(2*M) := mul_le_mul (c1_hopf_aniso_unit_norm hρ hρ₁) hU
        (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hQz : Q y = ρ • z := c1_hopf_aniso_scale_factor ρ (U y)
  have hQn : ‖Q y‖ < r := by
    rw [hQz,norm_smul,Real.norm_of_nonneg hρ.le]
    have hh := (lt_div_iff₀ hM1).mp hρr
    exact (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ 2*M+1 by linarith) hρ.le).trans_lt hh
  have hFQ : AnalyticAt ℝ F (Q y) :=
    hnear _ (by simpa only [Metric.mem_ball,dist_zero_right] using hQn)
  have hP : ‖P‖ ≤ 2*(ρ^3)⁻¹ :=
    (V.opNorm_comp_le W).trans (mul_le_mul (c1_hopf_rotation_opNorm (-θ))
      (c1_hopf_aniso_slow_inverse_norm hρ hρ₁) (norm_nonneg _) (by norm_num))
  have hQ : ‖Q‖ ≤ ρ*2 :=
    (S.opNorm_comp_le U).trans (mul_le_mul (c1_hopf_aniso_scale_norm hρ hρ₁)
      (c1_hopf_rotation_opNorm θ) (norm_nonneg _) hρ.le)
  have hb' : ‖iteratedFDeriv ℝ k F (Q y)‖ ≤ A*ρ^(5-k) := by
    rw [hQz]
    exact hb ρ hρ hρα z hz
  have hpow : ρ^((5-k)+k) ≤ ρ^5 := by
    have hn : 5 ≤ (5-k)+k := by omega
    exact pow_le_pow_of_le_one hρ.le hρ₁ hn
  change ‖iteratedFDeriv ℝ k (P ∘ F ∘ Q) y‖ ≤ 2*A*2^k*ρ^2
  calc
    _ ≤ ‖P‖*(‖iteratedFDeriv ℝ k F (Q y)‖*‖Q‖^k) :=
      c1_linear_conjugation_iterated_norm P Q y k hFQ
    _ ≤ (2*(ρ^3)⁻¹)*(A*ρ^(5-k)*(ρ*2)^k) := by
      apply mul_le_mul hP _ (by positivity) (by positivity)
      exact mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg Q) hQ k)
        (by positivity) (by positivity)
    _ = (2*(ρ^3)⁻¹)*(A*2^k*ρ^((5-k)+k)) := by rw [mul_pow,pow_add]; ring
    _ ≤ (2*(ρ^3)⁻¹)*(A*2^k*ρ^5) := by gcongr
    _ = _ := by field_simp [hρ.ne']; ring


/-- All spatial derivatives of the exact co-rotating field differ from
the reference by the corresponding derivatives of the transformed
remainder. This is a local identity at every regular point. -/
theorem c1_hopf_corotating_iterated_difference {ρ : ℝ} (hρ : 0 < ρ)
    (c ω a b d τ : ℝ) {R : C1Phase → ℝ} (z : C1Phase) (k : ℕ)
    (hR : AnalyticAt ℝ R
      (c1HopfAnisoScale ρ (c1HopfRotation (ω*τ/ρ) z))) :
    iteratedFDeriv ℝ k (c1HopfCorotatingField ρ ω τ
      ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R)) z -
      iteratedFDeriv ℝ k (c1HopfSlowModel ρ a b d) z =
      iteratedFDeriv ℝ k (c1HopfRotatedField (ω*τ/ρ)
        (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R))) z := by
  let P := (c1HopfAnisoScale ρ).comp (c1HopfRotation (ω*τ/ρ))
  let F := c1HopfCorotatingField ρ ω τ
    ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R)
  let G := c1HopfSlowModel ρ a b d
  let W := c1HopfRotatedField (ω*τ/ρ)
    (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R))
  have hR' : AnalyticAt ℝ R (P z) := hR
  have hnear : ∀ᶠ u in 𝓝 z, AnalyticAt ℝ R (P u) :=
    P.continuous.continuousAt.eventually hR'.eventually_analyticAt
  have heq : F =ᶠ[𝓝 z] G+W := by
    filter_upwards [hnear] with u hu
    exact c1_hopf_corotating_decomposition hρ c ω a b d τ u hu.differentiableAt
  have hG' : ContDiff ℝ (k : WithTop ℕ∞) G := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [G,c1HopfSlowModel,c1HopfModelRadius,c1HopfModelMomentum] <;> fun_prop
  have hX : AnalyticAt ℝ (c1CanonicalHamiltonianField R) (P z) := by
    rw [c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hR'.fderiv
  have hW : AnalyticAt ℝ W z := by
    change AnalyticAt ℝ
      ((c1HopfRotation (-(ω*τ/ρ))) ∘
        (c1HopfAnisoSlowInverse ρ) ∘ (c1CanonicalHamiltonianField R) ∘ P) z
    exact ((c1HopfRotation (-(ω*τ/ρ))).analyticAt _).comp
      (((c1HopfAnisoSlowInverse ρ).analyticAt _).comp (hX.comp (P.analyticAt z)))
  change iteratedFDeriv ℝ k F z - iteratedFDeriv ℝ k G z = iteratedFDeriv ℝ k W z
  have hEq := (heq.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds
  rw [hEq,iteratedFDeriv_add_apply hG'.contDiffAt hW.contDiffAt]
  abel

/-- The exact co-rotating differential equation is a uniformly small
spatial C^k perturbation of its reference for every fixed k, without a
constant growing with the fast angle or time. -/
theorem c1_hopf_corotating_exact_all_orders (c ω a b d : ℝ)
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ τ : ℝ, ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖iteratedFDeriv ℝ k (c1HopfCorotatingField ρ ω τ
          ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R)) y -
          iteratedFDeriv ℝ k (c1HopfSlowModel ρ a b d) y‖ ≤ C*ρ^2 := by
  obtain ⟨C,α,hC,hα,hbounds⟩ :=
    c1_hopf_rotated_slow_remainder_all_orders hA hR k hM
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.mp hA.eventually_analyticAt
  have hMp : 0 < 2*M+1 := by linarith
  refine ⟨C,min 1 (min α (r/(2*M+1))),hC,
    lt_min (by norm_num) (lt_min hα (div_pos hr hMp)),?_⟩
  intro ρ hρ hδ τ y hy
  have hρ₁ := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hd := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hd (min_le_left _ _)
  have hρr := lt_of_lt_of_le hd (min_le_right _ _)
  let θ := ω*τ/ρ
  have hU : ‖c1HopfRotation θ y‖ ≤ 2*M :=
    ((c1HopfRotation θ).le_opNorm y).trans
      (mul_le_mul (c1_hopf_rotation_opNorm θ) hy (norm_nonneg _) (by norm_num))
  have hn : ‖c1HopfAnisoScale ρ (c1HopfRotation θ y)‖ < r := by
    calc
      _ ≤ ‖c1HopfAnisoScale ρ‖ * ‖c1HopfRotation θ y‖ :=
        (c1HopfAnisoScale ρ).le_opNorm _
      _ ≤ ρ*(2*M) := mul_le_mul (c1_hopf_aniso_scale_norm hρ hρ₁) hU
        (norm_nonneg _) hρ.le
      _ < r := by
        have h := (lt_div_iff₀ hMp).mp hρr
        nlinarith only [h,hρ]
  have hAa : AnalyticAt ℝ R (c1HopfAnisoScale ρ (c1HopfRotation θ y)) :=
    hnear _ (by simpa only [Metric.mem_ball,dist_zero_right] using hn)
  rw [c1_hopf_corotating_iterated_difference hρ c ω a b d τ y k hAa]
  exact hbounds ρ hρ hρα θ y hy

end KiteDynamics
