import C1HopfPhysicalTwist
import C1HopfAnalyticStandard
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace KiteDynamics

open MvPolynomial Matrix Filter Asymptotics
open scoped Topology NNReal ContDiff

set_option maxHeartbeats 800000

/-- The exact physical analytic normal form supplies the coefficients of
its radial quartic model. On the normalized strip |j/h| ≤ 1, the model's
physical-time first-return angle has strictly positive fixed-energy twist
for all sufficiently small positive energies.

This theorem is deliberately about the quartic normal-form model. The
transfer of this twist to the full Hamiltonian with its sixth-order
remainder, and the invariant-curve stability theorem, remain separate. -/
theorem c1_hopf_physical_normal_form_quartic_twist_fullDerivative :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      ∃ a b d : ℝ, 0 < a ∧
        ∃ lo mid hi : ℝ × ℝ → ℝ,
          lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
          ∃ ε > 0, ∀ e j : ℝ,
            j < 0 →
            0 < c1_hopf_radial_energy e (Real.sqrt s) d j →
            Real.sqrt (c1_hopf_radial_energy e (Real.sqrt s) d j) < ε →
            j / c1_hopf_radial_energy e (Real.sqrt s) d j ∈ Set.Icc (-1 : ℝ) 1 →
            c1_hopf_physical_turning_data lo mid hi
              (c1_hopf_physical_q a b
                (c1_hopf_physical_s a
                  (c1_hopf_radial_energy e (Real.sqrt s) d j)) j) ∧
            0 < deriv (c1_hopf_physical_return lo mid hi a b d (Real.sqrt s) e) j := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  have homega : 0 < Real.sqrt (c1ReducedTrace k l / 2) :=
    Real.sqrt_pos.2 hs
  obtain ⟨lo,mid,hi,hlo,hmid,hhi,ε,hε,htwist⟩ :=
    c1_hopf_actual_quartic_return_twist hpos homega b d 1
  refine ⟨k,l,hk,hl,hwin,hF,a,b,d,hpos,lo,mid,hi,hlo,hmid,hhi,ε,hε,?_⟩
  exact htwist

/-- An order-six energy remainder becomes uniformly order-three after the
Hamiltonian-Hopf weighted blow-up x = sqrt(h) y, on every fixed bounded
set of rescaled states. This is the value estimate needed before comparing
the exact and quartic-model return maps. -/
theorem c1_scalar_order_sqrt_scale_bound_fullDerivative {f : C1Phase → ℝ}
    (hf : C1ScalarOrder f 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖f (Real.sqrt h • y)‖ ≤ C * h^3 := by
  obtain ⟨C, hCpos, hC⟩ := hf.exists_pos
  obtain ⟨r, hr, hbound⟩ :=
    Metric.eventually_nhds_iff.mp (isBigOWith_iff.mp hC)
  let δ : ℝ := (r / (M + 1))^2
  refine ⟨C * (M + 1)^6, δ, mul_pos hCpos (pow_pos (by linarith : 0 < M + 1) 6),
    sq_pos_of_pos (div_pos hr (by linarith : 0 < M + 1)), ?_⟩
  intro h hh hhδ y hy
  have hmul : h * (M + 1)^2 < r^2 := by
    have hmul := mul_lt_mul_of_pos_right hhδ (sq_pos_of_pos (by linarith : 0 < M + 1))
    dsimp [δ] at hmul
    field_simp [ne_of_gt (by linarith : 0 < M + 1)] at hmul
    nlinarith
  have hsquare : (Real.sqrt h * (M + 1))^2 < r^2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    exact hmul
  have hscale : Real.sqrt h * (M + 1) < r := by
    have hleft : 0 ≤ Real.sqrt h * (M + 1) := by positivity
    have hright : 0 ≤ r := le_of_lt hr
    nlinarith
  have hnorm : ‖Real.sqrt h • y‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
    calc
      Real.sqrt h * ‖y‖ ≤ Real.sqrt h * (M + 1) :=
        mul_le_mul_of_nonneg_left (le_trans hy (by linarith : M ≤ M + 1)) (Real.sqrt_nonneg h)
      _ < r := hscale
  have hraw := hbound (by simpa using hnorm)
  have hraw' : ‖f (Real.sqrt h • y)‖ ≤ C * ‖Real.sqrt h • y‖^6 := by
    simpa using hraw
  have hsix : (Real.sqrt h)^6 = h^3 := by
    calc
      (Real.sqrt h)^6 = ((Real.sqrt h)^2)^3 := by ring
      _ = h^3 := by rw [Real.sq_sqrt hh.le]
  have hnorm6 : ‖Real.sqrt h • y‖^6 ≤ h^3 * (M + 1)^6 := by
    have hy' : ‖y‖ ≤ M + 1 := by linarith
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]
    calc
      (Real.sqrt h * ‖y‖)^6 ≤ (Real.sqrt h * (M + 1))^6 := by
        gcongr
      _ = (Real.sqrt h)^6 * (M + 1)^6 := by rw [mul_pow]
      _ = h^3 * (M + 1)^6 := by rw [hsix]
  calc
    ‖f (Real.sqrt h • y)‖ ≤ C * ‖Real.sqrt h • y‖^6 := hraw'
    _ ≤ C * (h^3 * (M + 1)^6) :=
      mul_le_mul_of_nonneg_left hnorm6 (le_of_lt hCpos)
    _ = (C * (M + 1)^6) * h^3 := by ring

/-- The actual Roberts C1 normal form has a uniform order-three energy
remainder after the Hamiltonian-Hopf weighted blow-up, on every bounded
set of rescaled states. The bound is uniform in y; its constants may depend
on the chosen bounded set. -/
theorem c1_hopf_physical_normal_form_scaled_remainder_fullDerivative :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm (kiteCirculation k l)
            (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) =
          c1SectionTwoForm (kiteCirculation k l) u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm (kiteCirculation k l) (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            ∀ M : ℝ, 0 ≤ M →
              ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
                ∀ h : ℝ, 0 < h → h < δ →
                  ∀ y : C1Phase, ‖y‖ ≤ M →
                    ‖c1SectionEnergy (kiteCirculation k l) k l
                        (Θ (L (Real.sqrt h • y))) -
                      (c + c1HopfNormalQuadratic (Real.sqrt s) (Real.sqrt h • y) +
                        eval (Real.sqrt h • y) (c1HopfStandardQuartic false a b d))‖
                      ≤ C * h^3 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy (kiteCirculation k l) k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt (c1ReducedTrace k l) / Real.sqrt 2) x +
        eval x (c1HopfStandardQuartic false a b d))
  have hR : C1ScalarOrder R 6 := by
    simpa [R] using hrem
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  intro M hM
  obtain ⟨C,δ,hC,hδ,hbound⟩ := c1_scalar_order_sqrt_scale_bound_fullDerivative hR hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hhδ y hy
  simpa [R] using hbound h hh hhδ y hy



/-- An order-(n+1) analytic scalar remainder has an order-(n+1)
radial derivative x ↦ Df(x)[x]. The derivative power series is unshifted
to a scalar power series, and its first n+1 diagonal coefficients vanish. -/
theorem c1_analytic_radial_fderiv_order_fullDerivative {f : C1Phase → ℝ}
    (hf : AnalyticAt ℝ f 0) {n : ℕ} (hord : C1ScalarOrder f (n+1)) :
    C1ScalarOrder (fun x => fderiv ℝ f x x) (n+1) := by
  obtain ⟨p,hp⟩ := hf
  have ht (j : ℕ) : C1ScalarOrder (fun x => f x-p.partialSum j x) j := by
    simpa only [zero_add] using hp.isBigO_sub_partialSum_pow j
  have hterm (j : ℕ) (hj : j < n+1) : ∀ x, p j (fun _ => x) = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hsum : p.partialSum (j+1) = fun x => p j (fun _ => x) := by
        funext x
        change (∑ i ∈ Finset.range (j+1), p i (fun _ => x)) = _
        apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))
        intro i hi hij
        exact ih i (by have := Finset.mem_range.mp hi; omega)
          (by have := Finset.mem_range.mp hi; omega) x
      have hre := ht (j+1)
      rw [hsum] at hre
      have hh := (hord.trans (c1_norm_power_order (j+1) (n+1) (by omega))).sub hre
      have hsmall : C1ScalarOrder (fun x => p j (fun _ => x)) (j+1) :=
        hh.congr' (Eventually.of_forall fun x => by dsimp; ring) EventuallyEq.rfl
      exact hsmall.continuousMultilinearMap_apply_eq_zero
  obtain ⟨r,hr⟩ := hp
  have hqOn : HasFPowerSeriesOnBall (fun x : C1Phase => fderiv ℝ f x x)
      (p.derivSeries.unshift 0) 0 r := by
    simpa only [zero_add, sub_zero] using (hr.fderiv.unshift (z := 0))
  have hq : HasFPowerSeriesAt (fun x : C1Phase => fderiv ℝ f x x)
      (p.derivSeries.unshift 0) 0 := ⟨r, hqOn⟩
  have hpartial : (p.derivSeries.unshift 0).partialSum (n+1) = 0 := by
    ext x
    change (∑ j ∈ Finset.range (n+1), (p.derivSeries.unshift 0) j (fun _ => x)) = 0
    apply Finset.sum_eq_zero
    intro j hj
    cases j with
    | zero =>
      simp [FormalMultilinearSeries.unshift]
    | succ j =>
      have hjn : j < n := by
        have := Finset.mem_range.mp hj
        omega
      simp only [FormalMultilinearSeries.unshift, Nat.succ_eq_add_one,
        continuousMultilinearCurryRightEquiv_symm_apply']
      change p.derivSeries j (fun _ => x) x = 0
      rw [p.derivSeries_apply_diag]
      simp [hterm (j+1) (by omega) x]
  have horder : C1ScalarOrder (fun x => fderiv ℝ f x x) (n+1) := by
    simpa [hpartial] using hq.isBigO_sub_partialSum_pow (n+1)
  exact horder


/-- Removing the low-order diagonal-zero coefficients of a convergent
power series preserves its represented function and cannot decrease its
radius. Differentiating the resulting series gives a full operator-norm
bound, including transverse directions, rather than just the radial jet. -/
theorem c1_analytic_fderiv_order_fullDerivative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : C1Phase → F}
    (hf : AnalyticAt ℝ f 0) {n : ℕ}
    (hord : f =O[𝓝 0] fun x => ‖x‖^(n+1)) :
    (fderiv ℝ f) =O[𝓝 0] fun x => ‖x‖^n := by
  classical
  obtain ⟨p,hp⟩ := hf
  have ht (j : ℕ) : (fun x => f x-p.partialSum j x) =O[𝓝 0]
      fun x => ‖x‖^j := by
    simpa only [zero_add] using hp.isBigO_sub_partialSum_pow j
  have hterm (j : ℕ) (hj : j < n+1) : ∀ x, p j (fun _ => x) = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hsum : p.partialSum (j+1) = fun x => p j (fun _ => x) := by
        funext x
        change (∑ i ∈ Finset.range (j+1), p i (fun _ => x)) = _
        apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))
        intro i hi hij
        exact ih i (by have := Finset.mem_range.mp hi; omega)
          (by have := Finset.mem_range.mp hi; omega) x
      have hre := ht (j+1)
      rw [hsum] at hre
      have hh := (hord.trans (c1_norm_power_order (j+1) (n+1) (by omega))).sub hre
      have hsmall : (fun x => p j (fun _ => x)) =O[𝓝 0] fun x => ‖x‖^(j+1) :=
        hh.congr' (Eventually.of_forall fun x => by dsimp; abel) EventuallyEq.rfl
      exact hsmall.continuousMultilinearMap_apply_eq_zero
  let q : FormalMultilinearSeries ℝ C1Phase F :=
    fun j => if j ≤ n then 0 else p j
  have hqp : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro j
    by_cases hj : j ≤ n
    · simp [q,hj]
    · simp [q,hj]
  have hdiag (j : ℕ) (x : C1Phase) : q j (fun _ => x) = p j (fun _ => x) := by
    by_cases hj : j ≤ n
    · simp [q,hj,hterm j (by omega) x]
    · simp [q,hj]
  obtain ⟨r,hr⟩ := hp
  have hq : HasFPowerSeriesOnBall f q 0 r := by
    refine ⟨hr.r_le.trans hqp,hr.r_pos,?_⟩
    intro y hy
    simpa only [hdiag] using (hr.hasSum hy)
  have hzero (j : ℕ) (hj : j < n) : q.derivSeries j = 0 := by
    apply q.derivSeries_eq_zero
    simp [q,show j+1 ≤ n by omega]
  have hpartial : q.derivSeries.partialSum n = 0 := by
    funext x
    change (∑ j ∈ Finset.range n, q.derivSeries j (fun _ => x)) = 0
    apply Finset.sum_eq_zero
    intro j hj
    simp [hzero j (Finset.mem_range.mp hj)]
  simpa [hpartial] using hq.fderiv.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n

/-- The actual C1 kite normal form has a sixth-order radial derivative
remainder: D R(x)[x] = O(‖x‖^6). -/
theorem c1_hopf_physical_normal_form_radial_derivative_order_fullDerivative :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm (kiteCirculation k l)
            (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) =
          c1SectionTwoForm (kiteCirculation k l) u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm (kiteCirculation k l) (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            C1ScalarOrder
              (fun x => fderiv ℝ
                (fun z => c1SectionEnergy (kiteCirculation k l) k l (Θ (L z)) -
                  (c + c1HopfNormalQuadratic (Real.sqrt s) z +
                    eval z (c1HopfStandardQuartic false a b d))) x x) 6 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy m k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x +
        eval x (c1HopfStandardQuartic false a b d))
  have hz : CollisionFree (kite k l) := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hLanalytic : AnalyticAt ℝ (fun x : C1Phase => L x) 0 :=
    L.toLinearMap.toContinuousLinearMap.analyticAt 0
  have hΘa' : AnalyticAt ℝ Θ (L 0) := by
    simpa only [map_zero] using hΘa
  have hΘL : AnalyticAt ℝ (fun x : C1Phase => Θ (L x)) 0 := hΘa'.comp hLanalytic
  have hzero : (Θ ∘ L) 0 = 0 := by simp [hΘ0]
  have hbase : AnalyticAt ℝ (c1SectionEnergy m k l) ((Θ ∘ L) 0) := by
    rw [hzero]
    exact c1_section_energy_analytic_at_kite hz
  have hE : AnalyticAt ℝ (fun x => c1SectionEnergy m k l (Θ (L x))) 0 :=
    hbase.comp hΘL
  let omega := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C omega * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic omega x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic omega x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic omega x +
        eval x (c1HopfStandardQuartic false a b d)) 0 :=
    (analyticAt_const.add hQ).add hP
  have hR_eq : R =
      (fun x => c1SectionEnergy m k l (Θ (L x))) -
        (fun x => c + c1HopfNormalQuadratic (Real.sqrt s) x +
          eval x (c1HopfStandardQuartic false a b d)) := by
    funext x
    rfl
  have hRanalytic : AnalyticAt ℝ R 0 := by
    rw [hR_eq]
    simpa only [omega] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,omega] using hrem
  have hD := c1_analytic_radial_fderiv_order_fullDerivative hRanalytic hR
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  simpa [R,m,s,omega] using hD

/-- The radial derivative of the scaled physical remainder is uniformly
O(h^3) on every fixed bounded set of rescaled states. -/
theorem c1_hopf_physical_normal_form_scaled_radial_derivative_fullDerivative :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm (kiteCirculation k l)
            (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) =
          c1SectionTwoForm (kiteCirculation k l) u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm (kiteCirculation k l) (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            ∀ M : ℝ, 0 ≤ M →
              ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
                ∀ h : ℝ, 0 < h → h < δ →
                  ∀ y : C1Phase, ‖y‖ ≤ M →
                    ‖fderiv ℝ
                      (fun z => c1SectionEnergy (kiteCirculation k l) k l (Θ (L z)) -
                        (c + c1HopfNormalQuadratic (Real.sqrt s) z +
                          eval z (c1HopfStandardQuartic false a b d)))
                      (Real.sqrt h • y) (Real.sqrt h • y)‖ ≤ C * h^3 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,
    c,a,b,d,hpos,hD⟩ := c1_hopf_physical_normal_form_radial_derivative_order_fullDerivative
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy (kiteCirculation k l) k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt (c1ReducedTrace k l / 2)) x +
        eval x (c1HopfStandardQuartic false a b d))
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  intro M hM
  obtain ⟨C,δ,hC,hδ,hbound⟩ := c1_scalar_order_sqrt_scale_bound_fullDerivative hD hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hhδ y hy
  simpa [R] using hbound h hh hhδ y hy

/-- Full first- and second-Fréchet-derivative estimates for the exact
physical normal-form remainder, uniform in direction. -/
theorem c1_hopf_physical_normal_form_full_derivative_order :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm (kiteCirculation k l)
            (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) =
          c1SectionTwoForm (kiteCirculation k l) u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm (kiteCirculation k l) (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            let R : C1Phase → ℝ := fun z =>
              c1SectionEnergy (kiteCirculation k l) k l (Θ (L z)) -
                (c + c1HopfNormalQuadratic (Real.sqrt s) z +
                  eval z (c1HopfStandardQuartic false a b d))
            ((fderiv ℝ R) =O[𝓝 0] fun x => ‖x‖^5) ∧
            ((fderiv ℝ (fderiv ℝ R)) =O[𝓝 0] fun x => ‖x‖^4) := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy m k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x +
        eval x (c1HopfStandardQuartic false a b d))
  have hz : CollisionFree (kite k l) := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hLanalytic : AnalyticAt ℝ (fun x : C1Phase => L x) 0 :=
    L.toLinearMap.toContinuousLinearMap.analyticAt 0
  have hΘa' : AnalyticAt ℝ Θ (L 0) := by
    simpa only [map_zero] using hΘa
  have hΘL : AnalyticAt ℝ (fun x : C1Phase => Θ (L x)) 0 := hΘa'.comp hLanalytic
  have hzero : (Θ ∘ L) 0 = 0 := by simp [hΘ0]
  have hbase : AnalyticAt ℝ (c1SectionEnergy m k l) ((Θ ∘ L) 0) := by
    rw [hzero]
    exact c1_section_energy_analytic_at_kite hz
  have hE : AnalyticAt ℝ (fun x => c1SectionEnergy m k l (Θ (L x))) 0 :=
    hbase.comp hΘL
  let omega := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C omega * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic omega x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic omega x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic omega x +
        eval x (c1HopfStandardQuartic false a b d)) 0 :=
    (analyticAt_const.add hQ).add hP
  have hR_eq : R =
      (fun x => c1SectionEnergy m k l (Θ (L x))) -
        (fun x => c + c1HopfNormalQuadratic (Real.sqrt s) x +
          eval x (c1HopfStandardQuartic false a b d)) := by
    funext x
    rfl
  have hRanalytic : AnalyticAt ℝ R 0 := by
    rw [hR_eq]
    simpa only [omega] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,omega] using hrem
  have hD : (fderiv ℝ R) =O[𝓝 0] fun x => ‖x‖^5 :=
    c1_analytic_fderiv_order_fullDerivative hRanalytic (n := 5) hR
  have hD2 : (fderiv ℝ (fderiv ℝ R)) =O[𝓝 0] fun x => ‖x‖^4 :=
    c1_analytic_fderiv_order_fullDerivative hRanalytic.fderiv (n := 4) hD
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  exact ⟨hD,hD2⟩


/-- Constant linear operator carrying the differential of a scalar energy
to its canonical Hamiltonian vector field. -/
noncomputable def c1CanonicalDifferentialToField :
    (C1Phase →L[ℝ] ℝ) →L[ℝ] C1Phase :=
  let E : Fin 4 → (C1Phase →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : C1Phase)
  ContinuousLinearMap.pi ![E 2,E 3,-E 0,-E 1]

theorem c1_canonical_differential_to_field_apply (E : C1Phase → ℝ) (x : C1Phase) :
    c1CanonicalDifferentialToField (fderiv ℝ E x) =
      c1CanonicalHamiltonianField E x := by
  funext i
  fin_cases i <;> simp [c1CanonicalDifferentialToField,c1CanonicalHamiltonianField]

/-- The remainder contributes an order-five vector field and an order-four
Jacobian. The estimates are for all phase-space directions. -/
theorem c1_analytic_hamiltonian_field_remainder_order {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) :
    C1Order (c1CanonicalHamiltonianField R) 5 ∧
    ((fderiv ℝ (c1CanonicalHamiltonianField R)) =O[𝓝 0] fun x => ‖x‖^4) := by
  let P := c1CanonicalDifferentialToField
  have hD : (fderiv ℝ R) =O[𝓝 0] fun x => ‖x‖^5 :=
    c1_analytic_fderiv_order_fullDerivative hA (n := 5) hR
  have hD2 : (fderiv ℝ (fderiv ℝ R)) =O[𝓝 0] fun x => ‖x‖^4 :=
    c1_analytic_fderiv_order_fullDerivative hA.fderiv (n := 4) hD
  have hEq : c1CanonicalHamiltonianField R = P ∘ fderiv ℝ R := by
    funext x
    exact (c1_canonical_differential_to_field_apply R x).symm
  function Object() { [native code] }
  · rw [hEq]
    have hP : (P ∘ fderiv ℝ R) =O[𝓝 0] fderiv ℝ R := by
      refine isBigO_iff.mpr ⟨‖P‖, Eventually.of_forall fun x => ?_⟩
      exact P.le_opNorm _
    exact hP.trans hD
  · rw [hEq]
    have hComp : (fderiv ℝ (P ∘ fderiv ℝ R)) =ᶠ[𝓝 0]
        fun x => P.comp (fderiv ℝ (fderiv ℝ R) x) := by
      filter_upwards [hA.fderiv.eventually_analyticAt] with x hx
      exact (P.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv
    have hP : (fun x => P.comp (fderiv ℝ (fderiv ℝ R) x)) =O[𝓝 0]
        fderiv ℝ (fderiv ℝ R) := by
      refine isBigO_iff.mpr ⟨‖P‖, Eventually.of_forall fun x => ?_⟩
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hB : (fun x => P.comp (fderiv ℝ (fderiv ℝ R) x)) =O[𝓝 0]
        fun x => ‖x‖^4 := by
      obtain ⟨c,hc⟩ := isBigO_iff.mp hD2
      refine isBigO_iff.mpr ⟨‖P‖ * c, ?_⟩
      filter_upwards [hc] with x hx
      calc
        ‖P.comp (fderiv ℝ (fderiv ℝ R) x)‖ ≤ ‖P‖ * ‖fderiv ℝ (fderiv ℝ R) x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P‖ * (c * ‖(‖x‖^4 : ℝ)‖) := mul_le_mul_of_nonneg_left hx (norm_nonneg P)
        _ = (‖P‖ * c) * ‖(‖x‖^4 : ℝ)‖ := by ring
    exact hB.congr' hComp.symm EventuallyEq.rfl


/-- A local order estimate becomes uniform on any fixed bounded set under
a family of linear scalings with operator norm at most the scale parameter. -/
theorem c1_uniform_linear_scaled_order {F : Type*} [NormedAddCommGroup F]
    {f : C1Phase → F} {n : ℕ} (hf : f =O[𝓝 0] fun x => ‖x‖^n)
    (A : ℝ → C1Phase →L[ℝ] C1Phase)
    (hA : ∀ t : ℝ, 0 < t → t < 1 → ‖A t‖ ≤ t)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖f (A t y)‖ ≤ C * t^n := by
  obtain ⟨C,hCpos,hC⟩ := hf.exists_pos
  obtain ⟨r,hr,hbound⟩ :=
    Metric.eventually_nhds_iff.mp (isBigOWith_iff.mp hC)
  let δ : ℝ := min 1 (r / (M+1))
  have hM' : 0 < M+1 := by linarith
  refine ⟨C*(M+1)^n, δ, mul_pos hCpos (pow_pos hM' n),
    lt_min zero_lt_one (div_pos hr hM'), min_le_left _ _, ?_⟩
  intro t ht htδ y hy
  have ht1 : t < 1 := htδ.trans_le (min_le_left _ _)
  have htR : t < r / (M+1) := htδ.trans_le (min_le_right _ _)
  have hrad : t * (M+1) < r := (lt_div_iff₀ hM').mp htR
  have hnorm : ‖A t y‖ ≤ t * (M+1) := by
    calc
      ‖A t y‖ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm y
      _ ≤ t * ‖y‖ := mul_le_mul_of_nonneg_right (hA t ht ht1) (norm_nonneg _)
      _ ≤ t * (M+1) :=
        mul_le_mul_of_nonneg_left (le_trans hy (by linarith)) ht.le
  have hraw := hbound (by simpa using hnorm.trans_lt hrad)
  have hraw' : ‖f (A t y)‖ ≤ C * ‖A t y‖^n := by simpa using hraw
  have hpow : ‖A t y‖^n ≤ (t*(M+1))^n := by gcongr
  calc
    ‖f (A t y)‖ ≤ C * ‖A t y‖^n := hraw'
    _ ≤ C * (t*(M+1))^n := mul_le_mul_of_nonneg_left hpow hCpos.le
    _ = (C*(M+1)^n)*t^n := by rw [mul_pow]; ring

/-- The anisotropically rescaled perturbation is uniformly of order two,
both as a vector field and as a linearized vector field. The map A scales
positions by t and momenta by t^2 (or any operator with the same norm
bound); B represents the inverse scaling, and the factor t⁻¹ rescales
time. No assumption about existence of a return map is made here. -/
theorem c1_weighted_scaled_field_bounds {X : C1Phase → C1Phase}
    (hX : C1Order X 5)
    (hDX : (fderiv ℝ X) =O[𝓝 0] fun x => ‖x‖^4)
    (A B : ℝ → C1Phase →L[ℝ] C1Phase)
    (hA : ∀ t : ℝ, 0 < t → t < 1 → ‖A t‖ ≤ t)
    (hB : ∀ t : ℝ, 0 < t → t < 1 → ‖B t‖ ≤ (t^2)⁻¹)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C D δ : ℝ, 0 < C ∧ 0 < D ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖t⁻¹ • B t (X (A t y))‖ ≤ C*t^2 ∧
        ‖t⁻¹ • (B t).comp ((fderiv ℝ X (A t y)).comp (A t))‖ ≤ D*t^2 := by
  obtain ⟨C,r,hC,hr,hr1,hCbd⟩ :=
    c1_uniform_linear_scaled_order hX A hA hM
  obtain ⟨D,s,hD,hs,hs1,hDbd⟩ :=
    c1_uniform_linear_scaled_order hDX A hA hM
  refine ⟨C,D,min r s,hC,hD,lt_min hr hs,?_⟩
  intro t ht htδ y hy
  have htr := htδ.trans_le (min_le_left r s)
  have hts := htδ.trans_le (min_le_right r s)
  have ht1 := htr.trans_le hr1
  have hV := hCbd t ht htr y hy
  have hJ := hDbd t ht hts y hy
  have hBn := hB t ht ht1
  have hAn := hA t ht ht1
  have htn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  function Object() { [native code] }
  · rw [norm_smul, Real.norm_of_nonneg htn]
    calc
      t⁻¹ * ‖B t (X (A t y))‖ ≤ t⁻¹ * (‖B t‖ * ‖X (A t y)‖) :=
        mul_le_mul_of_nonneg_left ((B t).le_opNorm _) htn
      _ ≤ t⁻¹ * ((t^2)⁻¹ * (C*t^5)) := by gcongr
      _ = C*t^2 := by field_simp [ne_of_gt ht] <;> ring
  · rw [norm_smul, Real.norm_of_nonneg htn]
    have hinner : ‖(fderiv ℝ X (A t y)).comp (A t)‖ ≤ ‖fderiv ℝ X (A t y)‖ * ‖A t‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    calc
      t⁻¹ * ‖(B t).comp ((fderiv ℝ X (A t y)).comp (A t))‖ ≤
          t⁻¹ * (‖B t‖ * ‖(fderiv ℝ X (A t y)).comp (A t)‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) htn
      _ ≤ t⁻¹ * (‖B t‖ * (‖fderiv ℝ X (A t y)‖ * ‖A t‖)) := by gcongr
      _ ≤ t⁻¹ * ((t^2)⁻¹ * ((D*t^4)*t)) := by gcongr
      _ = D*t^2 := by field_simp [ne_of_gt ht] <;> ring


/-- Diagonal weighted dilation in the canonical position-momentum chart. -/
noncomputable def c1WeightedDilation (t : ℝ) : C1Phase →L[ℝ] C1Phase :=
  ContinuousLinearMap.pi (fun i : Fin 4 =>
    (if i.val < 2 then t else t^2) • ContinuousLinearMap.proj i)

theorem c1_weighted_dilation_apply (t : ℝ) (x : C1Phase) (i : Fin 4) :
    c1WeightedDilation t x i = (if i.val < 2 then t else t^2) * x i := by
  by_cases hi : i.val < 2 <;> simp [c1WeightedDilation, hi, smul_eq_mul, Nat.lt_succ_iff] <;> split <;> simp_all <;> omega

theorem c1_weighted_dilation_inverse (t : ℝ) (ht : t ≠ 0) (x : C1Phase) :
    c1WeightedDilation t⁻¹ (c1WeightedDilation t x) = x := by
  funext i
  rw [c1_weighted_dilation_apply, c1_weighted_dilation_apply]
  split <;> simp_all <;> field_simp

theorem c1_weighted_dilation_norm (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ‖c1WeightedDilation t‖ ≤ t := by
  apply ContinuousLinearMap.opNorm_le_bound _ ht.le
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ht.le (norm_nonneg x))).2
  intro i
  rw [c1_weighted_dilation_apply, norm_mul]
  have hi : ‖x i‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
  have hc : ‖(if i.val < 2 then t else t^2)‖ ≤ t := by
    split
    · rw [Real.norm_of_nonneg ht.le]
    · rw [Real.norm_of_nonneg (sq_nonneg t)]
      nlinarith
  exact mul_le_mul hc hi (norm_nonneg _) ht.le

theorem c1_weighted_inverse_norm (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ‖c1WeightedDilation t⁻¹‖ ≤ (t^2)⁻¹ := by
  have hp : 0 < t⁻¹ := inv_pos.mpr ht
  have h1 : 1 ≤ t⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ ht).2
    simpa using ht1.le
  have he : (t⁻¹)^2 = (t^2)⁻¹ := by rw [inv_pow]
  rw [← he]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg x))).2
  intro i
  rw [c1_weighted_dilation_apply, norm_mul]
  have hi : ‖x i‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
  have hc : ‖(if i.val < 2 then t⁻¹ else (t⁻¹)^2)‖ ≤ (t⁻¹)^2 := by
    split
    · rw [Real.norm_of_nonneg hp.le]
      nlinarith
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hc hi (norm_nonneg _) (sq_nonneg _)

/-- Actual rescaled remainder field in the canonical weighted coordinates. -/
noncomputable def c1WeightedRemainderField (R : C1Phase → ℝ) (t : ℝ)
    (y : C1Phase) : C1Phase :=
  t⁻¹ • c1WeightedDilation t⁻¹ (c1CanonicalHamiltonianField R (c1WeightedDilation t y))

theorem c1_weighted_remainder_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C D δ : ℝ, 0 < C ∧ 0 < D ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖c1WeightedRemainderField R t y‖ ≤ C*t^2 ∧
        ‖t⁻¹ • (c1WeightedDilation t⁻¹).comp
          ((fderiv ℝ (c1CanonicalHamiltonianField R) (c1WeightedDilation t y)).comp
            (c1WeightedDilation t))‖ ≤ D*t^2 := by
  obtain ⟨hX,hDX⟩ := c1_analytic_hamiltonian_field_remainder_order hA hR
  exact c1_weighted_scaled_field_bounds hX hDX c1WeightedDilation
    (fun t => c1WeightedDilation t⁻¹) c1_weighted_dilation_norm
    c1_weighted_inverse_norm hM


/-- The displayed scaled Jacobian is the actual Fréchet derivative,
wherever the unscaled Hamiltonian field is differentiable. -/
theorem c1_weighted_remainder_hasFDerivAt (R : C1Phase → ℝ) (t : ℝ)
    (y : C1Phase)
    (h : DifferentiableAt ℝ (c1CanonicalHamiltonianField R)
      (c1WeightedDilation t y)) :
    HasFDerivAt (c1WeightedRemainderField R t)
      (t⁻¹ • (c1WeightedDilation t⁻¹).comp
        ((fderiv ℝ (c1CanonicalHamiltonianField R) (c1WeightedDilation t y)).comp
          (c1WeightedDilation t))) y := by
  have h₁ := h.hasFDerivAt.comp y (c1WeightedDilation t).hasFDerivAt
  have h₂ := (c1WeightedDilation t⁻¹).hasFDerivAt.comp y h₁
  simpa [c1WeightedRemainderField, Function.comp_def] using h₂.const_smul t⁻¹

/-- Uniform bounds on the actual derivative of the scaled remainder,
rather than on a candidate linearization. -/
theorem c1_weighted_remainder_actual_C1_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C D δ : ℝ, 0 < C ∧ 0 < D ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖c1WeightedRemainderField R t y‖ ≤ C*t^2 ∧
        ‖fderiv ℝ (c1WeightedRemainderField R t) y‖ ≤ D*t^2 := by
  obtain ⟨C,D,r,hC,hD,hr,hbd⟩ := c1_weighted_remainder_bounds hA hR hM
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hA.fderiv.eventually_analyticAt
  have hm : 0 < M+1 := by linarith
  refine ⟨C,D,min r (min 1 (s/(M+1))),hC,hD,
    lt_min hr (lt_min zero_lt_one (div_pos hs hm)),?_⟩
  intro t ht htδ y hy
  have htr := htδ.trans_le (min_le_left _ _)
  have ht' := htδ.trans_le (min_le_right _ _)
  have ht1 := ht'.trans_le (min_le_left _ _)
  have hts := ht'.trans_le (min_le_right _ _)
  have hn : ‖c1WeightedDilation t y‖ < s := by
    calc
      ‖c1WeightedDilation t y‖ ≤ ‖c1WeightedDilation t‖ * ‖y‖ :=
        (c1WeightedDilation t).le_opNorm y
      _ ≤ t * (M+1) := mul_le_mul (c1_weighted_dilation_norm t ht ht1)
        (hy.trans (by linarith)) (norm_nonneg _) ht.le
      _ < s := (lt_div_iff₀ hm).mp hts
  have ha : AnalyticAt ℝ (fderiv ℝ R) (c1WeightedDilation t y) :=
    hnear (by simpa using hn)
  have he : c1CanonicalHamiltonianField R =
      c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
    funext x
    exact (c1_canonical_differential_to_field_apply R x).symm
  have hd : DifferentiableAt ℝ (c1CanonicalHamiltonianField R)
      (c1WeightedDilation t y) := by
    rw [he]
    exact c1CanonicalDifferentialToField.differentiableAt.comp _
      ha.differentiableAt
  rw [(c1_weighted_remainder_hasFDerivAt R t y hd).fderiv]
  exact hbd t ht htr y hy


set_option maxSynthPendingDepth 128 in
set_option synthInstance.maxSize 4096 in
/-- The third and fourth full derivatives of the analytic energy remainder
retain orders three and two, respectively. These are operator-norm
estimates, not merely radial derivatives. -/
theorem c1_analytic_remainder_higher_derivative_order {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) :
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ R))) =O[𝓝 0] fun x => ‖x‖^3) ∧
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ R)))) =O[𝓝 0] fun x => ‖x‖^2) := by
  have h1 : (fderiv ℝ R) =O[𝓝 0] fun x => ‖x‖^5 :=
    c1_analytic_fderiv_order_fullDerivative hA (n := 5) hR
  have h2 : (fderiv ℝ (fderiv ℝ R)) =O[𝓝 0] fun x => ‖x‖^4 :=
    c1_analytic_fderiv_order_fullDerivative hA.fderiv (n := 4) h1
  have h3 : (fderiv ℝ (fderiv ℝ (fderiv ℝ R))) =O[𝓝 0] fun x => ‖x‖^3 :=
    c1_analytic_fderiv_order_fullDerivative hA.fderiv.fderiv (n := 3) h2
  exact ⟨h3, c1_analytic_fderiv_order_fullDerivative hA.fderiv.fderiv.fderiv (n := 2) h3⟩

set_option maxSynthPendingDepth 128 in
set_option synthInstance.maxSize 4096 in
/-- Fifth and sixth derivatives retain orders one and zero. -/
theorem c1_analytic_remainder_top_derivative_order {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) :
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ R))))) =O[𝓝 0]
      fun x => ‖x‖^1) ∧
    ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ R)))))) =O[𝓝 0]
      fun x => ‖x‖^0) := by
  obtain ⟨_, h4⟩ := c1_analytic_remainder_higher_derivative_order hA hR
  have h5 : (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ R))))) =O[𝓝 0]
      fun x => ‖x‖^1 :=
    c1_analytic_fderiv_order_fullDerivative hA.fderiv.fderiv.fderiv.fderiv (n := 1) h4
  exact ⟨h5, c1_analytic_fderiv_order_fullDerivative hA.fderiv.fderiv.fderiv.fderiv.fderiv (n := 0) h5⟩


/-- Uniform control of a scaled multilinear expression from a local
order estimate. The input directions each contribute one power of the
scale; the output loses at most three powers (inverse dilation and time).
This estimate does not assert a chain rule or existence of a return map. -/
theorem c1_weighted_multilinear_bound {k n : ℕ}
    {T : C1Phase → ContinuousMultilinearMap ℝ (fun _ : Fin k => C1Phase) C1Phase}
    (hT : T =O[𝓝 0] fun x => ‖x‖^n)
    (hk : n + k = 5) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
      ∀ v : Fin k → C1Phase, (∀ i, ‖v i‖ ≤ 1) →
        ‖t⁻¹ • c1WeightedDilation t⁻¹
          (T (c1WeightedDilation t y) (fun i => c1WeightedDilation t (v i)))‖
          ≤ C*t^2 := by
  obtain ⟨C,r,hC,hr,hr1,hbd⟩ :=
    c1_uniform_linear_scaled_order hT c1WeightedDilation c1_weighted_dilation_norm hM
  refine ⟨C,r,hC,hr,?_⟩
  intro t ht htr y hy v hv
  have ht1 := htr.trans_le hr1
  have ha := c1_weighted_dilation_norm t ht ht1
  have hb := c1_weighted_inverse_norm t ht ht1
  have hv' : ∀ i, ‖c1WeightedDilation t (v i)‖ ≤ t := by
    intro i
    calc
      ‖c1WeightedDilation t (v i)‖ ≤ ‖c1WeightedDilation t‖ * ‖v i‖ :=
        (c1WeightedDilation t).le_opNorm _
      _ ≤ t * 1 := mul_le_mul ha (hv i) (norm_nonneg _) ht.le
      _ = t := mul_one _
  have hp : (∏ i : Fin k, ‖c1WeightedDilation t (v i)‖) ≤ t^k := by
    calc
      _ ≤ ∏ _i : Fin k, t :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hv' i)
      _ = _ := by simp
  have hval : ‖T (c1WeightedDilation t y)
      (fun i => c1WeightedDilation t (v i))‖ ≤ C*t^5 := by
    calc
      _ ≤ ‖T (c1WeightedDilation t y)‖ *
          ∏ i : Fin k, ‖c1WeightedDilation t (v i)‖ :=
        (T (c1WeightedDilation t y)).le_opNorm _
      _ ≤ (C*t^n)*t^k := by gcongr; exact hbd t ht htr y hy
      _ = C*t^5 := by rw [mul_assoc, ← pow_add, hk]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ ≤ t⁻¹ * (‖c1WeightedDilation t⁻¹‖ *
        ‖T (c1WeightedDilation t y) (fun i => c1WeightedDilation t (v i))‖) :=
      mul_le_mul_of_nonneg_left ((c1WeightedDilation t⁻¹).le_opNorm _) (inv_nonneg.mpr ht.le)
    _ ≤ t⁻¹ * ((t^2)⁻¹ * (C*t^5)) := by gcongr
    _ = C*t^2 := by field_simp [ne_of_gt ht] <;> ring


/-- The uniform weighted C¹ estimates hold for the actual analytic physical
normal form at the C1 Hopf point, not just an arbitrary remainder. -/
theorem c1_hopf_physical_normal_form_weighted_C1 :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm (kiteCirculation k l)
            (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) =
          c1SectionTwoForm (kiteCirculation k l) u v) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm (kiteCirculation k l) (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            let R : C1Phase → ℝ := fun z =>
              c1SectionEnergy (kiteCirculation k l) k l (Θ (L z)) -
                (c + c1HopfNormalQuadratic (Real.sqrt s) z +
                  eval z (c1HopfStandardQuartic false a b d))
            AnalyticAt ℝ R 0 ∧ C1ScalarOrder R 6 ∧
              ∀ M : ℝ, 0 ≤ M →
                ∃ C D δ : ℝ, 0 < C ∧ 0 < D ∧ 0 < δ ∧
                  ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
                    ‖c1WeightedRemainderField R t y‖ ≤ C*t^2 ∧
                    ‖fderiv ℝ (c1WeightedRemainderField R t) y‖ ≤ D*t^2 := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy m k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt s) x +
        eval x (c1HopfStandardQuartic false a b d))
  have hz : CollisionFree (kite k l) := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hLanalytic : AnalyticAt ℝ (fun x : C1Phase => L x) 0 :=
    L.toLinearMap.toContinuousLinearMap.analyticAt 0
  have hΘa' : AnalyticAt ℝ Θ (L 0) := by
    simpa only [map_zero] using hΘa
  have hΘL : AnalyticAt ℝ (fun x : C1Phase => Θ (L x)) 0 := hΘa'.comp hLanalytic
  have hzero : (Θ ∘ L) 0 = 0 := by simp [hΘ0]
  have hbase : AnalyticAt ℝ (c1SectionEnergy m k l) ((Θ ∘ L) 0) := by
    rw [hzero]
    exact c1_section_energy_analytic_at_kite hz
  have hE : AnalyticAt ℝ (fun x => c1SectionEnergy m k l (Θ (L x))) 0 :=
    hbase.comp hΘL
  let omega := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C omega * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic omega x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic omega x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic omega x +
        eval x (c1HopfStandardQuartic false a b d)) 0 :=
    (analyticAt_const.add hQ).add hP
  have hR_eq : R =
      (fun x => c1SectionEnergy m k l (Θ (L x))) -
        (fun x => c + c1HopfNormalQuadratic (Real.sqrt s) x +
          eval x (c1HopfStandardQuartic false a b d)) := by
    funext x
    rfl
  have hRanalytic : AnalyticAt ℝ R 0 := by
    rw [hR_eq]
    simpa only [omega] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,omega] using hrem
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  exact ⟨hRanalytic,hR,fun M hM => c1_weighted_remainder_actual_C1_bounds hRanalytic hR hM⟩

/-- A uniform perturbation bound gives a finite-time comparison of actual
trajectories. The unperturbed field may be time dependent, so this can also
be used in a frame that removes the fast rotation. Both trajectories are
required to remain in the bounded comparison region. -/
theorem c1_weighted_remainder_flow_comparison {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      ∀ (T : ℝ) (K : ℝ≥0) (V : ℝ → C1Phase → C1Phase)
        (f g : ℝ → C1Phase),
        (∀ u ∈ Set.Ico 0 T, LipschitzOnWith K (V u) {y | ‖y‖ ≤ M}) →
        (∀ u ∈ Set.Icc 0 T, ‖f u‖ ≤ M ∧ ‖g u‖ ≤ M) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt f
          (V u (f u) + c1WeightedRemainderField R t (f u)) u) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt g (V u (g u)) u) →
        f 0 = g 0 →
        ∀ u ∈ Set.Icc 0 T,
          dist (f u) (g u) ≤ gronwallBound 0 K (C*t^2) u := by
  obtain ⟨C,D,δ,hC,hD,hδ,hbd⟩ := c1_weighted_remainder_actual_C1_bounds hA hR hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro t ht htδ T K V f g hLip hstay hf hg h0 u hu
  have hcomp := dist_le_of_approx_trajectories_ODE_of_mem
    (v := V) (s := fun _ => {y : C1Phase | ‖y‖ ≤ M})
    (K := K) (f := f) (g := g)
    (f' := fun u => V u (f u) + c1WeightedRemainderField R t (f u))
    (g' := fun u => V u (g u))
    (a := 0) (b := T) (δ := 0) (εf := C*t^2) (εg := 0)
    hLip
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by
      intro u hu
      rw [dist_eq_norm]
      simpa using (hbd t ht htδ (f u) (hstay u ⟨hu.1,hu.2.le⟩).1).1)
    (fun u hu => (hstay u ⟨hu.1,hu.2.le⟩).1)
    (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hg u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by simp)
    (fun u hu => (hstay u ⟨hu.1,hu.2.le⟩).2)
    (by simp [h0]) u hu
  simpa only [add_zero, sub_zero] using hcomp

/-- At a fixed comparison time and fixed Lipschitz constant the Grönwall
error is exactly quadratic in the small scaling parameter. -/
theorem c1_weighted_gronwall_factor (K C T t : ℝ) :
    gronwallBound 0 K (C*t^2) T =
      (if K = 0 then T else (Real.exp (K*T)-1)/K) * C*t^2 := by
  by_cases hk : K = 0
  · rw [hk, gronwallBound_K0]
    simp
    ring
  · rw [gronwallBound_of_K_ne_0 hk, if_neg hk]
    ring


/-- Comparison of the variational equations along two trajectories. The
coefficient defect, not a derivative of the trajectory error, controls
the difference of their tangent evolutions. -/
theorem c1_variational_comparison
    {T K E B : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (P Q U V : ℝ → C1Phase →L[ℝ] C1Phase)
    (hP : ∀ u ∈ Set.Icc 0 T, ‖P u‖ ≤ K)
    (hPQ : ∀ u ∈ Set.Icc 0 T, ‖P u - Q u‖ ≤ E)
    (hV : ∀ u ∈ Set.Icc 0 T, ‖V u‖ ≤ B)
    (hU' : ∀ u ∈ Set.Icc 0 T, HasDerivAt U ((P u).comp (U u)) u)
    (hV' : ∀ u ∈ Set.Icc 0 T, HasDerivAt V ((Q u).comp (V u)) u)
    (h0 : U 0 = V 0) :
    ∀ u ∈ Set.Icc 0 T, ‖U u - V u‖ ≤ gronwallBound 0 K (E*B) u := by
  have hcont : ContinuousOn (fun u => U u - V u) (Set.Icc 0 T) :=
    fun u hu => ((hU' u hu).sub (hV' u hu)).continuousAt.continuousWithinAt
  have hd : ∀ u ∈ Set.Ico 0 T, HasDerivWithinAt (fun u => U u - V u)
      ((P u).comp (U u) - (Q u).comp (V u)) (Set.Ici u) u :=
    fun u hu => ((hU' u ⟨hu.1,hu.2.le⟩).sub
      (hV' u ⟨hu.1,hu.2.le⟩)).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Ico 0 T,
      ‖(P u).comp (U u) - (Q u).comp (V u)‖ ≤ K*‖U u - V u‖ + E*B := by
    intro u hu
    have hu' : u ∈ Set.Icc 0 T := ⟨hu.1,hu.2.le⟩
    have heq : (P u).comp (U u) - (Q u).comp (V u) =
        (P u).comp (U u - V u) + (P u - Q u).comp (V u) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖(P u).comp (U u - V u)‖ + ‖(P u - Q u).comp (V u)‖ :=
        norm_add_le _ _
      _ ≤ ‖P u‖ * ‖U u - V u‖ + ‖P u - Q u‖ * ‖V u‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ K*‖U u - V u‖ + E*B :=
        add_le_add (mul_le_mul_of_nonneg_right (hP u hu') (norm_nonneg _))
          (mul_le_mul (hPQ u hu') (hV u hu') (norm_nonneg _) hE)
  intro u hu
  have hz : ‖U 0 - V 0‖ ≤ (0 : ℝ) := by simp [h0]
  simpa only [sub_zero] using
    (norm_le_gronwallBound_of_norm_deriv_right_le hcont hd hz hbd u hu)

/-- The actual weighted Hamiltonian remainder gives a quadratic-in-scale
defect between the variational coefficients along two close paths.
The base coefficient field must have a uniform spatial Lipschitz bound
on the paths under consideration. -/
theorem c1_weighted_variational_coefficient_defect {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      ∀ (A : C1Phase → C1Phase →L[ℝ] C1Phase)
        (x y : C1Phase) (L : ℝ),
        ‖x‖ ≤ M →
        ‖A x - A y‖ ≤ L * ‖x-y‖ →
        ‖(A x + fderiv ℝ (c1WeightedRemainderField R t) x) - A y‖
          ≤ L * ‖x-y‖ + D*t^2 := by
  obtain ⟨C,D,δ,hC,hD,hδ,hbd⟩ := c1_weighted_remainder_actual_C1_bounds hA hR hM
  refine ⟨D,δ,hD,hδ,?_⟩
  intro t ht htδ A x y L hx hLip
  have heq : A x + fderiv ℝ (c1WeightedRemainderField R t) x - A y =
      (A x - A y) + fderiv ℝ (c1WeightedRemainderField R t) x := by abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hLip (hbd t ht htδ x hx).2)

/-- On a common finite interval, a quadratic-in-scale trajectory error
and a uniformly Lipschitz base Jacobian imply a quadratic variational
error, provided the tangent paths solve their exact variational equations.
This is a comparison result, not an existence or differentiability
assertion for a first-return map. -/
theorem c1_weighted_variational_flow_comparison {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
      ∀ (T K L G B : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
        (hG : 0 ≤ G) (hB : 0 ≤ B)
        (A : ℝ → C1Phase → C1Phase →L[ℝ] C1Phase)
        (f g : ℝ → C1Phase) (U V : ℝ → C1Phase →L[ℝ] C1Phase),
        (∀ u ∈ Set.Icc 0 T, ‖f u‖ ≤ M) →
        (∀ u ∈ Set.Icc 0 T, ‖f u-g u‖ ≤ G*t^2) →
        (∀ u ∈ Set.Icc 0 T, ‖A u (f u)-A u (g u)‖ ≤ L*‖f u-g u‖) →
        (∀ u ∈ Set.Icc 0 T, ‖A u (f u) +
          fderiv ℝ (c1WeightedRemainderField R t) (f u)‖ ≤ K) →
        (∀ u ∈ Set.Icc 0 T, ‖V u‖ ≤ B) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt U
          ((A u (f u) + fderiv ℝ (c1WeightedRemainderField R t) (f u)).comp (U u)) u) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt V ((A u (g u)).comp (V u)) u) →
        U 0 = V 0 →
        ∀ u ∈ Set.Icc 0 T,
          ‖U u-V u‖ ≤ gronwallBound 0 K (((L*G+D)*t^2)*B) u := by
  obtain ⟨D,δ,hD,hδ,hdef⟩ := c1_weighted_variational_coefficient_defect hA hR hM
  refine ⟨D,δ,hD,hδ,?_⟩
  intro t ht htδ T K L G B hK hL hG hB A f g U V hf hclose hLip hP hV hU' hV' h0
  let P u := A u (f u) + fderiv ℝ (c1WeightedRemainderField R t) (f u)
  let Q u := A u (g u)
  have hPQ : ∀ u ∈ Set.Icc 0 T, ‖P u-Q u‖ ≤ (L*G+D)*t^2 := by
    intro u hu
    calc
      _ ≤ L*‖f u-g u‖ + D*t^2 := hdef t ht htδ (A u) (f u) (g u) L (hf u hu) (hLip u hu)
      _ ≤ L*(G*t^2) + D*t^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hclose u hu) hL) le_rfl
      _ = _ := by ring
  exact c1_variational_comparison hK (by positivity) hB P Q U V hP hPQ hV hU' hV' h0


/-- A quantitative transverse section lemma. A uniformly positive time
derivative and a small residual at the model crossing give existence,
uniqueness and an explicit time error for the nearby crossing. -/
theorem c1_transverse_section_crossing {F : ℝ → ℝ} {a b τ μ ε : ℝ}
    (hτ : τ ∈ Set.Icc a b) (hμ : 0 < μ)
    (hF : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ F u)
    (hD : ∀ u ∈ Set.Icc a b, μ ≤ deriv F u)
    (hres : |F τ| ≤ ε) (hleft : ε < μ*(τ-a))
    (hright : ε < μ*(b-τ)) :
    ∃ u ∈ Set.Icc a b, F u = 0 ∧
      |u-τ| ≤ ε/μ ∧
      ∀ v ∈ Set.Icc a b, F v = 0 → v = u := by
  have hc : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) :=
    fun x hx => (hF x (interior_subset hx)).differentiableWithinAt
  have hslope : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      μ*(y-x) ≤ F y-F x :=
    (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hdiff
      (fun x hx => hD x (interior_subset hx))
  have hab : a ≤ b := hτ.1.trans hτ.2
  have ha : a ∈ Set.Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
  have hres' := abs_le.mp hres
  have hfa : F a < 0 := by
    have h := hslope a ha τ hτ hτ.1
    linarith
  have hfb : 0 < F b := by
    have h := hslope τ hτ b hb hτ.2
    linarith
  obtain ⟨u,hu,hzero⟩ := intermediate_value_Icc hab hc
    (show (0 : ℝ) ∈ Set.Icc (F a) (F b) from ⟨hfa.le,hfb.le⟩)
  refine ⟨u,hu,hzero,?_,?_⟩
  · by_cases h : τ ≤ u
    · have hs := hslope τ hτ u hu h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      apply (le_div_iff₀ hμ).2
      rw [hzero] at hs
      linarith
    · have h' : u ≤ τ := le_of_lt (lt_of_not_ge h)
      have hs := hslope u hu τ hτ h'
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      apply (le_div_iff₀ hμ).2
      rw [hzero] at hs
      linarith
  · intro v hv hvzero
    have hm : StrictMonoOn F (Set.Icc a b) :=
      strictMonoOn_of_deriv_pos (convex_Icc a b) hc
        (fun x hx => hμ.trans_le (hD x (interior_subset hx)))
    exact hm.injOn hv hu (hvzero.trans hzero.symm)

/-- Variable crossing times preserve a quantitative trajectory comparison,
with the additional error controlled by the reference path's speed. -/
theorem c1_section_state_comparison {f g : ℝ → C1Phase}
    {a b u τ E L Q : ℝ}
    (hu : u ∈ Set.Icc a b) (hτ : τ ∈ Set.Icc a b)
    (hclose : ∀ v ∈ Set.Icc a b, ‖f v-g v‖ ≤ E)
    (hLip : ∀ v ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b,
      ‖g v-g w‖ ≤ L*|v-w|)
    (hL : 0 ≤ L) (htime : |u-τ| ≤ Q) :
    ‖f u-g τ‖ ≤ E+L*Q := by
  calc
    _ = ‖(f u-g u)+(g u-g τ)‖ := by congr 1; abel
    _ ≤ ‖f u-g u‖+‖g u-g τ‖ := norm_add_le _ _
    _ ≤ E+L*|u-τ| := add_le_add (hclose u hu) (hLip u hu τ hτ)
    _ ≤ E+L*Q := add_le_add le_rfl (mul_le_mul_of_nonneg_left htime hL)

/-- At the outer radial turning point the exact quartic-model force is
strictly inward. The factorization of the turning polynomial provides
a nonzero transverse velocity for the radial-momentum section. -/
theorem c1_hopf_outer_turning_force_negative {a b s j x y z : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hx : x < 0) (hy : 0 < y) (hyz : y < z)
    (hfac : ∀ u, c1_hopf_turning_cubic (b*j/(a*s)) (j^2/(2*a*s^3)) u =
      (u-x)*(u-y)*(u-z)) :
    c1_hopf_travel_force a b j (Real.sqrt (s*z)) < 0 := by
  have hz : 0 < z := hy.trans hyz
  let α := b*j/(a*s)
  let β := j^2/(2*a*s^3)
  have hroot : z^3 + α*z^2-z+β = 0 := by
    simpa [c1_hopf_turning_cubic,α,β] using hfac z
  have hroot' : j^2 = -(2*a*s^3)*(z^3+α*z^2-z) := by
    have he : j^2/(2*a*s^3) = -(z^3+α*z^2-z) := by
      change β = _
      linarith
    have hden : 2*a*s^3 ≠ 0 := by positivity
    calc
      j^2 = -(z^3+α*z^2-z)*(2*a*s^3) := (div_eq_iff hden).mp he
      _ = _ := by ring
  have hDL : HasDerivAt (c1_hopf_turning_cubic α β)
      (3*z^2+2*α*z-1) z := by
    have hid := hasDerivAt_id' z
    have h := (((hid.pow 3).add ((hid.pow 2).const_mul α)).sub hid).add_const β
    convert h using 1
    · funext u
      simp [c1_hopf_turning_cubic] <;> ring
    · simp <;> ring
  have hDR : HasDerivAt (fun u : ℝ => (u-x)*(u-y)*(u-z))
      ((z-x)*(z-y)) z := by
    have hid := hasDerivAt_id' z
    have h := ((hid.sub_const x).mul (hid.sub_const y)).mul (hid.sub_const z)
    convert h using 1 <;> simp <;> ring
  have hder : 3*z^2+2*α*z-1 = (z-x)*(z-y) :=
    hDL.unique (hDR.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac))
  let q := Real.sqrt (s*z)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hs hz)
  have hq2 : q^2 = s*z := Real.sq_sqrt (mul_nonneg hs.le hz.le)
  have hq4 : q^4 = (s*z)^2 := by
    rw [show q^4 = (q^2)^2 by ring,hq2]
  have hq6 : q^6 = (s*z)^3 := by
    rw [show q^6 = (q^2)^3 by ring,hq2]
  have hforce : c1_hopf_travel_force a b j q * q^3 =
      -(2*a*s^3*z)*((z-x)*(z-y)) := by
    rw [← hder]
    calc
      _ = j^2-4*a*q^6-2*b*j*q^4 := by
        unfold c1_hopf_travel_force
        field_simp [hq.ne'] <;> ring
      _ = _ := by
        rw [hq6,hq4,hroot']
        dsimp [α]
        field_simp [ha.ne',hs.ne'] <;> ring
  have hpos : 0 < (2*a*s^3*z)*((z-x)*(z-y)) :=
    mul_pos (by positivity) (mul_pos (sub_pos.mpr (hx.trans hz)) (sub_pos.mpr hyz))
  change c1_hopf_travel_force a b j q < 0
  by_contra! hn
  have hnon := mul_nonneg hn (pow_nonneg hq.le 3)
  rw [hforce] at hnon
  linarith


/-- A transverse zero of a jointly C¹ section function determines a
genuine local C¹ hitting-time function. The last identity is obtained
by differentiating the actual section equation. -/
theorem c1_local_section_time
    {F : C1Phase × ℝ → ℝ} {p : C1Phase} {τ d : ℝ}
    (hF : ContDiffAt ℝ (1 : ℕ∞ω) F (p,τ))
    (hz : F (p,τ) = 0)
    (hD : HasDerivAt (fun t : ℝ => F (p,t)) d τ)
    (hd : d ≠ 0) :
    ∃ g : C1Phase → ℝ, g p = τ ∧
      ContDiffAt ℝ (1 : ℕ∞ω) g p ∧
      (∀ᶠ x in 𝓝 p, F (x,g x) = 0) ∧
      (∀ᶠ v in 𝓝 (p,τ), F v = 0 ↔ g v.1 = v.2) ∧
      ∀ u : C1Phase,
        fderiv ℝ g p u = -(fderiv ℝ F (p,τ) (u,0))/d := by
  let L := fderiv ℝ F (p,τ) ∘L ContinuousLinearMap.inr ℝ C1Phase ℝ
  let inv : ℝ →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have h0 : HasFDerivAt F (fderiv ℝ F (p,τ)) (p,τ) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun t : ℝ => F (p,t)) L τ :=
    h0.comp τ (hasFDerivAt_prodMk_right p τ)
  have hL1 : L 1 = d := h1.hasDerivAt.unique hD
  have hLt (t : ℝ) : L t = t*d := by
    calc
      L t = L (t • (1 : ℝ)) := by simp
      _ = t*d := by rw [map_smul,hL1,smul_eq_mul]
  have hInv (t : ℝ) : inv t = d⁻¹*t := rfl
  have hi : L.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv)
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hLt,hInv]
      field_simp [hd]
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,hInv,hLt]
      field_simp [hd]
  let g := hF.implicitFunction (by simp) hi
  have hg0 : g p = τ := hF.implicitFunction_apply_self _ _
  have hgs : ContDiffAt ℝ (1 : ℕ∞ω) g p := hF.contDiffAt_implicitFunction _ _
  have he : ∀ᶠ x in 𝓝 p, F (x,g x) = 0 := by
    simpa only [g,hz] using hF.eventually_apply_implicitFunction (by simp) hi
  have heq : ∀ᶠ v in 𝓝 (p,τ), F v = 0 ↔ g v.1 = v.2 := by
    simpa only [g,hz] using hF.eventually_apply_eq_iff_implicitFunction (by simp) hi
  refine ⟨g,hg0,hgs,he,heq,?_⟩
  let D := fderiv ℝ F (p,τ)
  let G := fderiv ℝ g p
  have hpair : HasFDerivAt (fun x : C1Phase => (x,g x))
      ((ContinuousLinearMap.id ℝ C1Phase).prod G) p :=
    (hasFDerivAt_id p).prodMk (hgs.differentiableAt (by simp)).hasFDerivAt
  have houter : HasFDerivAt F D (p,g p) := by rw [hg0]; exact h0
  have hc : HasFDerivAt (fun x => F (x,g x))
      (D.comp ((ContinuousLinearMap.id ℝ C1Phase).prod G)) p :=
    houter.comp p hpair
  have hconst0 : HasFDerivAt (fun _ : C1Phase => (0 : ℝ))
      (0 : C1Phase →L[ℝ] ℝ) p := hasFDerivAt_const (0 : ℝ) p
  have hconst : HasFDerivAt (fun x => F (x,g x)) 0 p :=
    hconst0.congr_of_eventuallyEq he
  have hmap := hc.unique hconst
  intro u
  have hu : D (u,G u) = 0 := by
    simpa using congrArg (fun A : C1Phase →L[ℝ] ℝ => A u) hmap
  have hsplit : D (u,G u) = D (u,0) + (G u)*d := by
    rw [show (u,G u) = (u,0)+(0,G u) by simp,map_add]
    have ht : D (0,G u) = L (G u) := rfl
    rw [ht,hLt]
  change G u = -D (u,0)/d
  apply (eq_div_iff hd).2
  linarith [hu,hsplit]

/-- Construct the actual local section map of a given joint C¹ flow
chart. Its derivative is the fixed-time derivative plus the time
correction determined by the section equation. No approximate flow
map or merely formal differential is used. -/
theorem c1_local_poincare_map
    {Φ : C1Phase × ℝ → C1Phase} {σ : C1Phase → ℝ}
    {p : C1Phase} {τ d : ℝ}
    (hΦ : ContDiffAt ℝ (1 : ℕ∞ω) Φ (p,τ))
    (hσ : ContDiffAt ℝ (1 : ℕ∞ω) σ (Φ (p,τ)))
    (hz : σ (Φ (p,τ)) = 0)
    (hD : HasDerivAt (fun t : ℝ => σ (Φ (p,t))) d τ)
    (hd : d ≠ 0) :
    ∃ g : C1Phase → ℝ, ∃ P : C1Phase → C1Phase,
      g p = τ ∧ P p = Φ (p,τ) ∧
      ContDiffAt ℝ (1 : ℕ∞ω) g p ∧
      ContDiffAt ℝ (1 : ℕ∞ω) P p ∧
      (∀ x, P x = Φ (x,g x)) ∧
      (∀ᶠ x in 𝓝 p, σ (P x) = 0) ∧
      (∀ᶠ v in 𝓝 (p,τ), σ (Φ v) = 0 ↔ g v.1 = v.2) ∧
      ∀ u : C1Phase,
        fderiv ℝ P p u =
          fderiv ℝ Φ (p,τ) (u,0) -
          (fderiv ℝ (σ ∘ Φ) (p,τ) (u,0)/d) •
            fderiv ℝ Φ (p,τ) (0,1) := by
  have hF : ContDiffAt ℝ (1 : ℕ∞ω) (σ ∘ Φ) (p,τ) := hσ.comp (p,τ) hΦ
  obtain ⟨g,hg0,hgs,he,heq,hgD⟩ :=
    c1_local_section_time (F := σ ∘ Φ) hF hz hD hd
  let P : C1Phase → C1Phase := fun x => Φ (x,g x)
  have hpair : ContDiffAt ℝ (1 : ℕ∞ω) (fun x : C1Phase => (x,g x)) p :=
    contDiffAt_id.prodMk hgs
  have hΦ' : ContDiffAt ℝ (1 : ℕ∞ω) Φ (p,g p) := by rw [hg0]; exact hΦ
  have hP : ContDiffAt ℝ (1 : ℕ∞ω) P p := hΦ'.comp p hpair
  refine ⟨g,P,hg0,by simp [P,hg0],hgs,hP,fun _ => rfl,he,heq,?_⟩
  let G := fderiv ℝ g p
  let A := fderiv ℝ Φ (p,τ)
  have hpD : HasFDerivAt (fun x : C1Phase => (x,g x))
      ((ContinuousLinearMap.id ℝ C1Phase).prod G) p :=
    (hasFDerivAt_id p).prodMk (hgs.differentiableAt (by simp)).hasFDerivAt
  have hΦD : HasFDerivAt Φ A (p,g p) := by
    rw [hg0]
    exact (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hPD : HasFDerivAt P (A.comp ((ContinuousLinearMap.id ℝ C1Phase).prod G)) p :=
    hΦD.comp p hpD
  intro u
  have hu : fderiv ℝ P p u = A (u,G u) := by rw [hPD.fderiv]; rfl
  have heq' : A (u,G u) = A (u,0) + (G u) • A (0,1) := by
    rw [show (u,G u) = (u,0)+(G u) • ((0,1) : C1Phase × ℝ) by simp,
      map_add,map_smul]
  rw [hu,heq',show G u = -(fderiv ℝ (σ ∘ Φ) (p,τ) (u,0))/d from hgD u]
  rw [neg_div,neg_smul,sub_eq_add_neg]

/-- The time correction in a section derivative does not change the
symplectic pairing of fixed-energy tangent vectors. This is the
algebraic step behind preservation of the induced section area form. -/
theorem c1_poincare_time_correction_preserves_form
    {E : C1Phase → ℝ} {q : C1Phase}
    (A : C1Phase →L[ℝ] C1Phase) (ℓ : C1Phase →L[ℝ] ℝ)
    (hA : ∀ u v, c1CanonicalTwoForm (A u) (A v) = c1CanonicalTwoForm u v)
    {u v : C1Phase}
    (hu : fderiv ℝ E q (A u) = 0) (hv : fderiv ℝ E q (A v) = 0) :
    c1CanonicalTwoForm
      (A u + ℓ u • c1CanonicalHamiltonianField E q)
      (A v + ℓ v • c1CanonicalHamiltonianField E q) =
        c1CanonicalTwoForm u v := by
  let X := c1CanonicalHamiltonianField E q
  have hXu : c1CanonicalTwoForm X (A u) = 0 :=
    (c1_canonical_field_contract E q (A u)).trans hu
  have hXv : c1CanonicalTwoForm X (A v) = 0 :=
    (c1_canonical_field_contract E q (A v)).trans hv
  calc
    _ = c1CanonicalTwoForm (A u) (A v) +
        ℓ u * c1CanonicalTwoForm X (A v) -
        ℓ v * c1CanonicalTwoForm X (A u) := by
      change c1CanonicalTwoForm (A u + ℓ u • X) (A v + ℓ v • X) = _
      simp only [c1CanonicalTwoForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := by rw [hXu,hXv,hA]; ring

/-- Uniformly transverse section crossings turn fixed-time closeness
into actual return-state closeness, with an explicit constant. -/
theorem c1_quantitative_local_return
    {f g : ℝ → C1Phase} {σ : C1Phase → ℝ}
    {a b τ μ ε E L : ℝ}
    (hτ : τ ∈ Set.Icc a b) (hμ : 0 < μ)
    (hF : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ (σ ∘ f) u)
    (hD : ∀ u ∈ Set.Icc a b, μ ≤ deriv (σ ∘ f) u)
    (hres : |σ (f τ)| ≤ ε)
    (hleft : ε < μ*(τ-a)) (hright : ε < μ*(b-τ))
    (hclose : ∀ v ∈ Set.Icc a b, ‖f v-g v‖ ≤ E)
    (hLip : ∀ v ∈ Set.Icc a b, ∀ w ∈ Set.Icc a b,
      ‖g v-g w‖ ≤ L*|v-w|)
    (hL : 0 ≤ L) :
    ∃ u ∈ Set.Icc a b, σ (f u) = 0 ∧
      |u-τ| ≤ ε/μ ∧ ‖f u-g τ‖ ≤ E+L*(ε/μ) ∧
      ∀ v ∈ Set.Icc a b, σ (f v) = 0 → v = u := by
  obtain ⟨u,hu,hzero,htime,hunique⟩ :=
    c1_transverse_section_crossing (F := σ ∘ f) hτ hμ hF hD hres hleft hright
  exact ⟨u,hu,hzero,htime,c1_section_state_comparison hu hτ hclose hLip hL htime,hunique⟩


/-- The actual polynomial normal-form model in canonical Cartesian
coordinates. The same expression is valid at zero angular momentum,
where a polar chart becomes singular. -/
noncomputable def c1HopfCartesianModelEnergy (omega a b d : ℝ) (z : C1Phase) : ℝ :=
  let r := z 0*z 0 + z 1*z 1
  let p := z 2*z 2 + z 3*z 3
  let j := z 0*z 3 - z 1*z 2
  (1/2)*p + omega*j + a*(r*r) + b*(r*j) + d*(j*j)

theorem c1_hopf_cartesian_model_energy_eq (omega a b d : ℝ) (z : C1Phase) :
    c1HopfCartesianModelEnergy omega a b d z =
      c1HopfNormalQuadratic omega z + eval z (c1HopfStandardQuartic false a b d) := by
  rw [c1_hopf_standard_quartic_eval]
  simp [c1HopfCartesianModelEnergy,c1HopfNormalQuadratic]
  ring

/-- The explicit vector field is derived from the Fréchet derivative
of the polynomial, rather than assumed to be Hamiltonian. -/
theorem c1_hopf_cartesian_model_field (omega a b d : ℝ) (z : C1Phase) :
    c1CanonicalHamiltonianField (c1HopfCartesianModelEnergy omega a b d) z =
      let r := z 0*z 0 + z 1*z 1
      let j := z 0*z 3 - z 1*z 2
      let k := omega+b*r+2*d*j
      let l := 4*a*r+2*b*j
      ![z 2-k*z 1,z 3+k*z 0,-l*z 0-k*z 3,-l*z 1+k*z 2] := by
  let P (i : Fin 4) : C1Phase →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hc (i : Fin 4) : HasFDerivAt (fun x : C1Phase => x i) (P i) z :=
    (P i).hasFDerivAt
  have hr := ((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))
  have hp := ((hc 2).mul (hc 2)).add ((hc 3).mul (hc 3))
  have hj := ((hc 0).mul (hc 3)).sub ((hc 1).mul (hc 2))
  have hE := ((((hp.const_mul (1/2 : ℝ)).add (hj.const_mul omega)).add
    ((hr.mul hr).const_mul a)).add ((hr.mul hj).const_mul b)).add
    ((hj.mul hj).const_mul d)
  change HasFDerivAt (c1HopfCartesianModelEnergy omega a b d) _ z at hE
  unfold c1CanonicalHamiltonianField
  rw [hE.fderiv]
  funext i
  fin_cases i <;>
    simp [P,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,Pi.single_apply,smul_eq_mul] <;> ring

/-- Constant angular generator in the Cartesian chart. -/
def c1HopfCartesianRotation (z : C1Phase) : C1Phase :=
  ![-z 1,z 0,-z 3,z 2]

/-- The slow polynomial part of the weighted field extends regularly
to scale zero. The only singular term is the constant fast rotation. -/
noncomputable def c1HopfCartesianSlowField (a b d t : ℝ) (z : C1Phase) : C1Phase :=
  let r := z 0*z 0 + z 1*z 1
  let j := z 0*z 3 - z 1*z 2
  let k := b*t*r+2*d*t^2*j
  let l := 4*a*r+2*b*t*j
  ![z 2-k*z 1,z 3+k*z 0,-l*z 0-k*z 3,-l*z 1+k*z 2]

/-- Exact anisotropic blow-up and slow-time rescaling. In particular no
inverse scale occurs in the nonlinear model part. -/
theorem c1_hopf_cartesian_weighted_split (omega a b d t : ℝ) (ht : t ≠ 0) (z : C1Phase) :
    t⁻¹ • c1WeightedDilation t⁻¹
      (c1CanonicalHamiltonianField (c1HopfCartesianModelEnergy omega a b d)
        (c1WeightedDilation t z)) =
      (omega/t) • c1HopfCartesianRotation z + c1HopfCartesianSlowField a b d t z := by
  rw [c1_hopf_cartesian_model_field]
  funext i
  fin_cases i <;>
    norm_num [c1HopfCartesianRotation,c1HopfCartesianSlowField,
      c1_weighted_dilation_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [ht] <;> ring

/-- The complete Hamiltonian vector field admits the same split with the
true analytic remainder, using linearity of the actual differential. -/
theorem c1_canonical_field_add {E R : C1Phase → ℝ} {z : C1Phase}
    (hE : DifferentiableAt ℝ E z) (hR : DifferentiableAt ℝ R z) :
    c1CanonicalHamiltonianField (E+R) z =
      c1CanonicalHamiltonianField E z + c1CanonicalHamiltonianField R z := by
  rw [← c1_canonical_differential_to_field_apply,
    (hE.hasFDerivAt.add hR.hasFDerivAt).fderiv,map_add,
    c1_canonical_differential_to_field_apply,c1_canonical_differential_to_field_apply]

theorem c1_hopf_cartesian_full_weighted_split {R : C1Phase → ℝ}
    (omega a b d t : ℝ) (ht : t ≠ 0) (z : C1Phase)
    (hR : DifferentiableAt ℝ R (c1WeightedDilation t z)) :
    t⁻¹ • c1WeightedDilation t⁻¹
      (c1CanonicalHamiltonianField (c1HopfCartesianModelEnergy omega a b d + R)
        (c1WeightedDilation t z)) =
      (omega/t) • c1HopfCartesianRotation z + c1HopfCartesianSlowField a b d t z +
        c1WeightedRemainderField R t z := by
  have hE : DifferentiableAt ℝ (c1HopfCartesianModelEnergy omega a b d)
      (c1WeightedDilation t z) := by
    unfold c1HopfCartesianModelEnergy
    fun_prop
  rw [c1_canonical_field_add hE hR,map_add,smul_add,
    c1_hopf_cartesian_weighted_split omega a b d t ht z]
  rfl

/-- The slow field is jointly smooth in the scale and state, including
at scale zero. This removes the fast frequency from the regularity
problem for the polynomial part of the comparison field. -/
theorem c1_hopf_cartesian_slow_field_smooth (a b d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × C1Phase =>
      c1HopfCartesianSlowField a b d p.1 p.2) := by
  apply contDiff_pi.2
  intro i
  fin_cases i <;> simp [c1HopfCartesianSlowField] <;> fun_prop


/-- Continuous linear generator of simultaneous Cartesian rotations. -/
noncomputable def c1RotationLinear : C1Phase →L[ℝ] C1Phase :=
  ContinuousLinearMap.pi ![-ContinuousLinearMap.proj (1 : Fin 4),
    ContinuousLinearMap.proj (0 : Fin 4),
    -ContinuousLinearMap.proj (3 : Fin 4),ContinuousLinearMap.proj (2 : Fin 4)]

theorem c1_rotation_linear_apply (z : C1Phase) :
    c1RotationLinear z = c1HopfCartesianRotation z := by
  funext i
  fin_cases i <;> simp [c1RotationLinear,c1HopfCartesianRotation]

theorem c1_rotation_linear_square (z : C1Phase) :
    c1RotationLinear (c1RotationLinear z) = -z := by
  rw [c1_rotation_linear_apply,c1_rotation_linear_apply]
  funext i
  fin_cases i <;> simp [c1HopfCartesianRotation]

theorem c1_rotation_linear_norm_le (z : C1Phase) :
    ‖c1RotationLinear z‖ ≤ ‖z‖ := by
  rw [c1_rotation_linear_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
  have hz (i : Fin 4) : ‖z i‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mp le_rfl i
  intro i
  fin_cases i
  · simpa [c1HopfCartesianRotation] using hz 1
  · simpa [c1HopfCartesianRotation] using hz 0
  · simpa [c1HopfCartesianRotation] using hz 3
  · simpa [c1HopfCartesianRotation] using hz 2
  
/-- Rotation is a uniformly bounded linear operator in the ambient
sup norm. Its inverse uses the opposite angle. -/
noncomputable def c1RotationMap (θ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  Real.cos θ • ContinuousLinearMap.id ℝ C1Phase + Real.sin θ • c1RotationLinear

theorem c1_rotation_map_apply (θ : ℝ) (z : C1Phase) :
    c1RotationMap θ z = Real.cos θ • z + Real.sin θ • c1RotationLinear z := by
  simp [c1RotationMap]

theorem c1_rotation_map_zero (z : C1Phase) : c1RotationMap 0 z = z := by
  simp [c1RotationMap]

theorem c1_rotation_map_inverse (θ : ℝ) (z : C1Phase) :
    c1RotationMap (-θ) (c1RotationMap θ z) = z := by
  rw [c1_rotation_map_apply,c1_rotation_map_apply]
  simp only [Real.cos_neg,Real.sin_neg,map_add,map_smul,c1_rotation_linear_square]
  have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq θ
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
  linear_combination (z i) * hc

theorem c1_rotation_map_norm_le (θ : ℝ) (z : C1Phase) :
    ‖c1RotationMap θ z‖ ≤ 2*‖z‖ := by
  rw [c1_rotation_map_apply]
  calc
    _ ≤ ‖Real.cos θ • z‖ + ‖Real.sin θ • c1RotationLinear z‖ := norm_add_le _ _
    _ = |Real.cos θ| * ‖z‖ + |Real.sin θ| * ‖c1RotationLinear z‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ 1*‖z‖ + 1*‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
        (mul_le_mul (Real.abs_sin_le_one θ) (c1_rotation_linear_norm_le z)
          (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The time-dependent rotating chart exactly cancels an arbitrarily
large constant angular term in the differential equation. -/
theorem c1_rotating_frame_path_derivative {f : ℝ → C1Phase}
    {u ν : ℝ} {w : C1Phase}
    (hf : HasDerivAt f (ν • c1RotationLinear (f u) + w) u) :
    HasDerivAt (fun v => c1RotationMap (-ν*v) (f v))
      (c1RotationMap (-ν*u) w) u := by
  have hl : HasDerivAt (fun v : ℝ => -ν*v) (-ν) u := by
    simpa using (hasDerivAt_id u).const_mul (-ν)
  have hc : HasDerivAt (fun v : ℝ => Real.cos (-ν*v))
      (ν*Real.sin (-ν*u)) u := by
    convert (Real.hasDerivAt_cos (-ν*u)).comp u hl using 1 <;> simp [Function.comp_def] <;> ring
  have hs : HasDerivAt (fun v : ℝ => Real.sin (-ν*v))
      (-ν*Real.cos (-ν*u)) u := by
    convert (Real.hasDerivAt_sin (-ν*u)).comp u hl using 1 <;> simp [Function.comp_def] <;> ring
  have hj := c1RotationLinear.hasFDerivAt.comp_hasDerivAt u hf
  have h := (hc.smul hf).add (hs.smul hj)
  have heq :
      (Real.cos (-ν*u) • (ν • c1RotationLinear (f u) + w) +
        (ν*Real.sin (-ν*u)) • f u) +
      (Real.sin (-ν*u) • c1RotationLinear (ν • c1RotationLinear (f u) + w) +
        (-ν*Real.cos (-ν*u)) • c1RotationLinear (f u)) =
      c1RotationMap (-ν*u) w := by
    rw [c1_rotation_map_apply,map_add,map_smul,c1_rotation_linear_square]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    ring
  simp only [Function.comp_apply] at h
  rw [heq] at h
  have hfun : (fun v => c1RotationMap (-ν*v) (f v)) =
      (fun v => Real.cos (-ν*v)) • f +
        (fun v => Real.sin (-ν*v)) • (fun v => c1RotationLinear (f v)) := by
    funext v
    exact c1_rotation_map_apply (-ν*v) (f v)
  rw [hfun]
  exact h

/-- Rotation leaves the two scalar Cartesian invariants entering the
regular slow field unchanged. -/
theorem c1_rotation_map_invariants (θ : ℝ) (z : C1Phase) :
    let q := c1RotationMap θ z
    q 0*q 0 + q 1*q 1 = z 0*z 0 + z 1*z 1 ∧
    q 0*q 3 - q 1*q 2 = z 0*z 3 - z 1*z 2 := by
  dsimp only
  have hc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq θ
  function Object() { [native code] }
  · simp [c1_rotation_map_apply,c1_rotation_linear_apply,c1HopfCartesianRotation,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (z 0*z 0+z 1*z 1)*hc
  · simp [c1_rotation_map_apply,c1_rotation_linear_apply,c1HopfCartesianRotation,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (z 0*z 3-z 1*z 2)*hc

theorem c1_hopf_slow_field_rotation_equivariant (a b d t θ : ℝ) (z : C1Phase) :
    c1RotationMap θ (c1HopfCartesianSlowField a b d t z) =
      c1HopfCartesianSlowField a b d t (c1RotationMap θ z) := by
  obtain ⟨hr,hj⟩ := c1_rotation_map_invariants θ z
  unfold c1HopfCartesianSlowField
  dsimp only
  rw [hr,hj]
  funext i
  fin_cases i <;>
    simp [c1_rotation_map_apply,c1_rotation_linear_apply,c1HopfCartesianRotation,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Grönwall comparison independent of the angular frequency. The fast
linear part is removed exactly; only a uniform Lipschitz bound for the
slow field on the doubled ball enters the estimate. Both paths must
exist on the stated interval and stay in the original ball. -/
theorem c1_frequency_independent_flow_comparison
    {M E T ν : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (K : ℝ≥0)
    (F : C1Phase → C1Phase) (W : ℝ → C1Phase)
    (f g : ℝ → C1Phase)
    (hLip : LipschitzOnWith K F {z | ‖z‖ ≤ 2*M})
    (hrot : ∀ θ z, c1RotationMap θ (F z) = F (c1RotationMap θ z))
    (hstay : ∀ u ∈ Set.Icc 0 T, ‖f u‖ ≤ M ∧ ‖g u‖ ≤ M)
    (hW : ∀ u ∈ Set.Icc 0 T, ‖W u‖ ≤ E)
    (hf : ∀ u ∈ Set.Icc 0 T, HasDerivAt f
      (ν • c1RotationLinear (f u) + (F (f u)+W u)) u)
    (hg : ∀ u ∈ Set.Icc 0 T, HasDerivAt g
      (ν • c1RotationLinear (g u) + F (g u)) u)
    (h0 : f 0 = g 0) :
    ∀ u ∈ Set.Icc 0 T, ‖f u-g u‖ ≤ 2*gronwallBound 0 K (2*E) u := by
  let p : ℝ → C1Phase := fun u => c1RotationMap (-ν*u) (f u)
  let q : ℝ → C1Phase := fun u => c1RotationMap (-ν*u) (g u)
  have hp (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      HasDerivAt p (F (p u)+c1RotationMap (-ν*u) (W u)) u := by
    simpa only [p,map_add,hrot] using c1_rotating_frame_path_derivative (hf u hu)
  have hq (u : ℝ) (hu : u ∈ Set.Icc 0 T) : HasDerivAt q (F (q u)) u := by
    simpa only [q,hrot] using c1_rotating_frame_path_derivative (hg u hu)
  have hpM (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖p u‖ ≤ 2*M :=
    (c1_rotation_map_norm_le _ _).trans (mul_le_mul_of_nonneg_left (hstay u hu).1 (by norm_num))
  have hqM (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖q u‖ ≤ 2*M :=
    (c1_rotation_map_norm_le _ _).trans (mul_le_mul_of_nonneg_left (hstay u hu).2 (by norm_num))
  have hcomp := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => F) (s := fun _ => {z : C1Phase | ‖z‖ ≤ 2*M})
    (K := K) (f := p) (g := q)
    (f' := fun u => F (p u)+c1RotationMap (-ν*u) (W u))
    (g' := fun u => F (q u)) (a := 0) (b := T) (δ := 0) (εf := 2*E) (εg := 0)
    (fun _ _ => hLip)
    (fun u hu => (hp u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hp u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by
      intro u hu
      rw [dist_eq_norm]
      simpa using (c1_rotation_map_norm_le (-ν*u) (W u)).trans
        (mul_le_mul_of_nonneg_left (hW u ⟨hu.1,hu.2.le⟩) (by norm_num)))
    (fun u hu => hpM u ⟨hu.1,hu.2.le⟩)
    (fun u hu => (hq u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hq u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by simp)
    (fun u hu => hqM u ⟨hu.1,hu.2.le⟩)
    (by simp [p,q,h0])
  intro u hu
  have heq : c1RotationMap (-(-ν*u)) (p u-q u) = f u-g u := by
    simp only [p,q,map_sub,c1_rotation_map_inverse]
  rw [←heq]
  calc
    _ ≤ 2*‖p u-q u‖ := c1_rotation_map_norm_le _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [dist_eq_norm,add_zero,sub_zero] using hcomp u hu


/-- A jointly smooth finite-dimensional model admits a single spatial
Lipschitz constant on a compact parameter interval and bounded state
ball. In particular the constant does not depend on the small scale. -/
theorem c1_slow_field_uniform_lipschitz (a b d : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LipschitzOnWith K (c1HopfCartesianSlowField a b d t) {z | ‖z‖ ≤ M} := by
  let F : ℝ × C1Phase → C1Phase := fun p =>
    c1HopfCartesianSlowField a b d p.1 p.2
  let S : Set (ℝ × C1Phase) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : C1Phase) M
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞ω) F :=
    c1_hopf_cartesian_slow_field_smooth a b d
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcv : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hd : Continuous (fun p : ℝ × C1Phase => ‖fderiv ℝ F p‖₊) :=
    (hsmooth.continuous_fderiv (by simp)).nnNorm
  obtain ⟨K,hK⟩ := hc.bddAbove_image hd.continuousOn
  have hLip : LipschitzOnWith K F S :=
    hcv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p _ => hsmooth.differentiable (by simp) p)
      (fun p hp => hK ⟨p,hp,rfl⟩)
  refine ⟨K,fun t ht => ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hx' : (t,x) ∈ S := ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hx⟩
  have hy' : (t,y) ∈ S := ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩
  simpa only [F,dist_prod_same_left] using hLip.dist_le_mul (t,x) hx' (t,y) hy'

/-- The frequency-independent trajectory estimate for the full weighted
Hamiltonian and its actual polynomial truncation. The Lipschitz
constant is chosen once on the compact scale interval, not separately
for each trajectory or fast frequency. Both solutions must remain
in the indicated bounded chart on their common time interval. -/
theorem c1_hopf_full_weighted_flow_comparison
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (a b d : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ K : ℝ≥0,
      ∀ t : ℝ, 0 < t → t < δ → ∀ (omega T : ℝ)
        (f g : ℝ → C1Phase),
        (∀ u ∈ Set.Icc 0 T, ‖f u‖ ≤ M ∧ ‖g u‖ ≤ M) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt f
          (t⁻¹ • c1WeightedDilation t⁻¹
            (c1CanonicalHamiltonianField (c1HopfCartesianModelEnergy omega a b d + R)
              (c1WeightedDilation t (f u)))) u) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt g
          (t⁻¹ • c1WeightedDilation t⁻¹
            (c1CanonicalHamiltonianField (c1HopfCartesianModelEnergy omega a b d)
              (c1WeightedDilation t (g u)))) u) →
        f 0 = g 0 →
        ∀ u ∈ Set.Icc 0 T, ‖f u-g u‖ ≤ 2*gronwallBound 0 K (2*(C*t^2)) u := by
  obtain ⟨K,hK⟩ := c1_slow_field_uniform_lipschitz a b d
    (M := 2*M) (by positivity)
  obtain ⟨C,D,r,hC,hD,hr,hbd⟩ := c1_weighted_remainder_actual_C1_bounds hA hR hM
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  have hm : 0 < M+1 := by linarith
  refine ⟨C,min r (min 1 (s/(M+1))),hC,
    lt_min hr (lt_min zero_lt_one (div_pos hs hm)),K,?_⟩
  intro t ht htδ omega T f g hstay hf hg h0
  have htr := htδ.trans_le (min_le_left _ _)
  have ht' := htδ.trans_le (min_le_right _ _)
  have ht1 := ht'.trans_le (min_le_left _ _)
  have hts := ht'.trans_le (min_le_right _ _)
  have hdiff (y : C1Phase) (hy : ‖y‖ ≤ M) :
      DifferentiableAt ℝ R (c1WeightedDilation t y) := by
    have hn : ‖c1WeightedDilation t y‖ < s := by
      calc
        ‖c1WeightedDilation t y‖ ≤ ‖c1WeightedDilation t‖ * ‖y‖ :=
          (c1WeightedDilation t).le_opNorm y
        _ ≤ t*(M+1) := mul_le_mul (c1_weighted_dilation_norm t ht ht1)
          (hy.trans (by linarith)) (norm_nonneg _) ht.le
        _ < s := (lt_div_iff₀ hm).mp hts
    exact (hnear (by simpa using hn)).differentiableAt
  have hLip := hK t ⟨ht.le,ht1.le⟩
  have hf' (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      HasDerivAt f ((omega/t) • c1RotationLinear (f u) +
        (c1HopfCartesianSlowField a b d t (f u) +
          c1WeightedRemainderField R t (f u))) u := by
    have h := hf u hu
    rw [c1_hopf_cartesian_full_weighted_split omega a b d t ht.ne' (f u)
      (hdiff (f u) (hstay u hu).1)] at h
    simpa only [c1_rotation_linear_apply,add_assoc] using h
  have hg' (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      HasDerivAt g ((omega/t) • c1RotationLinear (g u) +
        c1HopfCartesianSlowField a b d t (g u)) u := by
    have h := hg u hu
    rw [c1_hopf_cartesian_weighted_split omega a b d t ht.ne' (g u)] at h
    simpa only [c1_rotation_linear_apply] using h
  exact c1_frequency_independent_flow_comparison hM (by positivity) K
    (c1HopfCartesianSlowField a b d t) (fun u => c1WeightedRemainderField R t (f u))
    f g hLip (fun theta z => c1_hopf_slow_field_rotation_equivariant a b d t theta z)
    hstay (fun u hu => (hbd t ht htr (f u) (hstay u hu).1).1)
    hf' hg' h0


/-- The rotation has uniformly bounded operator norm at all angles. -/
theorem c1_rotation_map_opNorm (theta : ℝ) : ‖c1RotationMap theta‖ ≤ 2 := by
  exact (c1RotationMap theta).opNorm_le_bound (by norm_num)
    (fun z => c1_rotation_map_norm_le theta z)

/-- Rotating the remainder requires conjugating its derivative, not
merely rotating the value of the field. The bound is uniform in angle. -/
noncomputable def c1RotatedRemainder (R : C1Phase → ℝ) (t theta : ℝ) (z : C1Phase) :
    C1Phase :=
  c1RotationMap theta (c1WeightedRemainderField R t (c1RotationMap (-theta) z))

theorem c1_rotated_remainder_actual_C1_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C D delta : ℝ, 0 < C ∧ 0 < D ∧ 0 < delta ∧
      ∀ t : ℝ, 0 < t → t < delta → ∀ theta : ℝ, ∀ z : C1Phase, ‖z‖ ≤ M →
        ‖c1RotatedRemainder R t theta z‖ ≤ C*t^2 ∧
        ‖fderiv ℝ (c1RotatedRemainder R t theta) z‖ ≤ D*t^2 := by
  obtain ⟨C,D,r,hC,hD,hr,hbd⟩ := c1_weighted_remainder_actual_C1_bounds hA hR
    (M := 2*M) (by positivity)
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hA.fderiv.eventually_analyticAt
  have hm : 0 < 2*M+1 := by linarith
  refine ⟨2*C,4*D,min r (min 1 (s/(2*M+1))),by positivity,by positivity,
    lt_min hr (lt_min zero_lt_one (div_pos hs hm)),?_⟩
  intro t ht htδ theta z hz
  have htr := htδ.trans_le (min_le_left _ _)
  have ht' := htδ.trans_le (min_le_right _ _)
  have ht1 := ht'.trans_le (min_le_left _ _)
  have hts := ht'.trans_le (min_le_right _ _)
  let y := c1RotationMap (-theta) z
  have hy : ‖y‖ ≤ 2*M :=
    (c1_rotation_map_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hnorm : ‖c1WeightedDilation t y‖ < s := by
    calc
      ‖c1WeightedDilation t y‖ ≤ ‖c1WeightedDilation t‖ * ‖y‖ :=
        (c1WeightedDilation t).le_opNorm y
      _ ≤ t*(2*M+1) := mul_le_mul (c1_weighted_dilation_norm t ht ht1)
        (hy.trans (by linarith)) (norm_nonneg _) ht.le
      _ < s := (lt_div_iff₀ hm).mp hts
  have ha : AnalyticAt ℝ (fderiv ℝ R) (c1WeightedDilation t y) :=
    hnear (by simpa using hnorm)
  have he : c1CanonicalHamiltonianField R =
      c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
    funext x
    exact (c1_canonical_differential_to_field_apply R x).symm
  have hd : DifferentiableAt ℝ (c1CanonicalHamiltonianField R)
      (c1WeightedDilation t y) := by
    rw [he]
    exact c1CanonicalDifferentialToField.differentiableAt.comp _ ha.differentiableAt
  have hyD : DifferentiableAt ℝ (c1WeightedRemainderField R t) y :=
    (c1_weighted_remainder_hasFDerivAt R t y hd).differentiableAt
  have hcomp : HasFDerivAt (c1RotatedRemainder R t theta)
      ((c1RotationMap theta).comp
        ((fderiv ℝ (c1WeightedRemainderField R t) y).comp (c1RotationMap (-theta)))) z := by
    have h₁ := hyD.hasFDerivAt.comp z (c1RotationMap (-theta)).hasFDerivAt
    exact (c1RotationMap theta).hasFDerivAt.comp z h₁
  obtain ⟨hv,hj⟩ := hbd t ht htr y hy
  function Object() { [native code] }
  · calc
      _ ≤ 2*‖c1WeightedRemainderField R t y‖ :=
        c1_rotation_map_norm_le _ _
      _ ≤ 2*(C*t^2) := mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = _ := by ring
  · rw [hcomp.fderiv]
    calc
      _ ≤ ‖c1RotationMap theta‖ *
          ‖(fderiv ℝ (c1WeightedRemainderField R t) y).comp (c1RotationMap (-theta))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2*(‖fderiv ℝ (c1WeightedRemainderField R t) y‖ * ‖c1RotationMap (-theta)‖) :=
        mul_le_mul (c1_rotation_map_opNorm _) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) (by norm_num)
      _ ≤ 2*((D*t^2)*2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hj (c1_rotation_map_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Restrict the derivative of the joint polynomial field to a
spatial tangent. This avoids elaborating a higher-order partial
derivative through an auxiliary curried field. -/
theorem c1_slow_field_jacobian_smooth (a b d : ℝ) :
    ContDiff ℝ (1 : ℕ∞ω) (fun p : ℝ × C1Phase =>
      fderiv ℝ (c1HopfCartesianSlowField a b d p.1) p.2) := by
  let F : ℝ × C1Phase → C1Phase :=
    fun p => c1HopfCartesianSlowField a b d p.1 p.2
  let I : C1Phase →L[ℝ] (ℝ × C1Phase) :=
    ContinuousLinearMap.inr ℝ ℝ C1Phase
  have hF : ContDiff ℝ (2 : ℕ∞ω) F :=
    (c1_hopf_cartesian_slow_field_smooth a b d).of_le (by simp)
  have hDF : ContDiff ℝ (1 : ℕ∞ω) (fderiv ℝ F) :=
    hF.fderiv_right (by norm_num)
  have hI : ContDiff ℝ (1 : ℕ∞ω) (fun _ : ℝ × C1Phase => I) :=
    contDiff_const
  have hcomp : ContDiff ℝ (1 : ℕ∞ω)
      (fun p : ℝ × C1Phase => (fderiv ℝ F p).comp I) :=
    hDF.clm_comp hI
  have he : (fun p : ℝ × C1Phase =>
      fderiv ℝ (c1HopfCartesianSlowField a b d p.1) p.2) =
      (fun p => (fderiv ℝ F p).comp I) := by
    funext p
    have hf : HasFDerivAt F (fderiv ℝ F p) p :=
      (hF.differentiable (by norm_num) p).hasFDerivAt
    have hp : HasFDerivAt (fun z : C1Phase => (p.1,z)) I p.2 :=
      hasFDerivAt_prodMk_right p.1 p.2
    exact (hf.comp p.2 hp).fderiv
  rw [he]
  exact hcomp

/-- Uniform bounds and a uniform Lipschitz estimate for the actual
spatial Jacobian, obtained on the same compact family of slow fields. -/
theorem c1_slow_field_jacobian_uniform (a b d : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B K : ℝ≥0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ z : C1Phase, ‖z‖ ≤ M →
        ‖fderiv ℝ (c1HopfCartesianSlowField a b d t) z‖₊ ≤ B) ∧
      LipschitzOnWith K (fderiv ℝ (c1HopfCartesianSlowField a b d t))
        {z | ‖z‖ ≤ M} := by
  let A : ℝ × C1Phase → C1Phase →L[ℝ] C1Phase := fun p =>
    fderiv ℝ (c1HopfCartesianSlowField a b d p.1) p.2
  let S : Set (ℝ × C1Phase) :=
    Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : C1Phase) M
  have hsmooth : ContDiff ℝ (1 : ℕ∞ω) A := c1_slow_field_jacobian_smooth a b d
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcv : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
  have ha : Continuous (fun p => ‖A p‖₊) := hsmooth.continuous.nnNorm
  have hd : Continuous (fun p : ℝ × C1Phase => ‖fderiv ℝ A p‖₊) :=
    (hsmooth.continuous_fderiv (by simp)).nnNorm
  obtain ⟨B,hB⟩ := hc.bddAbove_image ha.continuousOn
  obtain ⟨K,hK⟩ := hc.bddAbove_image hd.continuousOn
  have hLip : LipschitzOnWith K A S :=
    hcv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p _ => hsmooth.differentiable (by simp) p)
      (fun p hp => hK ⟨p,hp,rfl⟩)
  refine ⟨B,K,fun t ht => ⟨?_,?_⟩⟩
  · intro z hz
    have hz' : (t,z) ∈ S := ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hz⟩
    exact hB ⟨(t,z),hz',rfl⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hx' : (t,x) ∈ S := ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hx⟩
    have hy' : (t,y) ∈ S := ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩
    simpa only [A,dist_prod_same_left] using hLip.dist_le_mul (t,x) hx' (t,y) hy'


/-- Uniform a priori bound on the solution of a linear variational
equation, on the whole compact time interval. -/
theorem c1_variational_uniform_bound {T B : ℝ} (hB : 0 ≤ B)
    (A V : ℝ → C1Phase →L[ℝ] C1Phase)
    (hA : ∀ u ∈ Set.Icc 0 T, ‖A u‖ ≤ B)
    (hV : ∀ u ∈ Set.Icc 0 T, HasDerivAt V ((A u).comp (V u)) u) :
    ∀ u ∈ Set.Icc 0 T, ‖V u‖ ≤ ‖V 0‖ * Real.exp (B*T) := by
  have hc : ContinuousOn V (Set.Icc 0 T) :=
    fun u hu => (hV u hu).continuousAt.continuousWithinAt
  have hd : ∀ u ∈ Set.Ico 0 T, HasDerivWithinAt V
      ((A u).comp (V u)) (Set.Ici u) u :=
    fun u hu => (hV u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico 0 T, ‖(A u).comp (V u)‖ ≤ B*‖V u‖+0 := by
    intro u hu
    rw [add_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hA u ⟨hu.1,hu.2.le⟩) (norm_nonneg _))
  intro u hu
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖V 0‖ ≤ ‖V 0‖ from le_rfl) hb u hu
  rw [sub_zero,gronwallBound_ε0] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hB)) (norm_nonneg _))

/-- The zero-initial-error Grönwall bound is homogeneous in its
forcing constant. -/
theorem c1_gronwall_zero_initial_scale (K C q T : ℝ) :
    gronwallBound 0 K (C*q) T = q*gronwallBound 0 K C T := by
  by_cases h : K = 0
  · rw [h,gronwallBound_K0,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 h,gronwallBound_of_K_ne_0 h]
    ring

/-- Combined state and variational comparison for the regular rotating
equations. This gives a single quadratic estimate on a fixed slow-time
interval, independent of the rotation frequency. The tangent paths
are solutions of the actual spatial variational equations. -/
theorem c1_rotated_flow_and_variational_comparison
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (a b d : ℝ) {M T N : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hN : 0 ≤ N) :
    ∃ G H delta : ℝ, 0 ≤ G ∧ 0 ≤ H ∧ 0 < delta ∧
      ∀ t : ℝ, 0 < t → t < delta →
      ∀ (theta : ℝ → ℝ) (f g : ℝ → C1Phase)
        (U V : ℝ → C1Phase →L[ℝ] C1Phase),
        (∀ u ∈ Set.Icc 0 T, ‖f u‖ ≤ M ∧ ‖g u‖ ≤ M) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt f
          (c1HopfCartesianSlowField a b d t (f u) +
            c1RotatedRemainder R t (theta u) (f u)) u) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt g
          (c1HopfCartesianSlowField a b d t (g u)) u) →
        f 0 = g 0 →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt U
          ((fderiv ℝ (c1HopfCartesianSlowField a b d t) (f u) +
            fderiv ℝ (c1RotatedRemainder R t (theta u)) (f u)).comp (U u)) u) →
        (∀ u ∈ Set.Icc 0 T, HasDerivAt V
          ((fderiv ℝ (c1HopfCartesianSlowField a b d t) (g u)).comp (V u)) u) →
        U 0 = V 0 → ‖V 0‖ ≤ N →
        ∀ u ∈ Set.Icc 0 T, ‖f u-g u‖ ≤ G*t^2 ∧ ‖U u-V u‖ ≤ H*t^2 := by
  obtain ⟨C,D,r,hC,hD,hr,hRbd⟩ := c1_rotated_remainder_actual_C1_bounds hA hR hM
  obtain ⟨K,hK⟩ := c1_slow_field_uniform_lipschitz a b d hM
  obtain ⟨B,L,hJ⟩ := c1_slow_field_jacobian_uniform a b d hM
  let G := gronwallBound 0 K C T
  let N' := N * Real.exp ((B : ℝ)*T)
  let H := gronwallBound 0 ((B : ℝ)+D) (((L : ℝ)*G+D)*N') T
  have hG : 0 ≤ G := by
    change 0 ≤ gronwallBound 0 (K : ℝ) C T
    have h := gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := C)
      (by norm_num) hC.le K.coe_nonneg hT
    simpa only [gronwallBound_x0] using h
  have hN' : 0 ≤ N' := by dsimp [N']; positivity
  have hE : 0 ≤ (L : ℝ)*G+D := by positivity
  have hH : 0 ≤ H := by
    change 0 ≤ gronwallBound 0 ((B : ℝ)+D) (((L : ℝ)*G+D)*N') T
    have h := gronwallBound_mono (δ := 0) (K := (B : ℝ)+D)
      (ε := ((L : ℝ)*G+D)*N') (by norm_num) (mul_nonneg hE hN')
      (by positivity) hT
    simpa only [gronwallBound_x0] using h
  refine ⟨G,H,min r 1,hG,hH,lt_min hr zero_lt_one,?_⟩
  intro t ht htδ theta f g U V hstay hf hg h0 hU hV hUV hV0
  have htr := htδ.trans_le (min_le_left _ _)
  have ht1 := htδ.trans_le (min_le_right _ _)
  let F := c1HopfCartesianSlowField a b d t
  let W u := c1RotatedRemainder R t (theta u)
  have hLip := hK t ⟨ht.le,ht1.le⟩
  have hJb := hJ t ⟨ht.le,ht1.le⟩
  have hcomp := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => F) (s := fun _ => {z : C1Phase | ‖z‖ ≤ M})
    (K := K) (f := f) (g := g)
    (f' := fun u => F (f u)+W u (f u)) (g' := fun u => F (g u))
    (a := 0) (b := T) (δ := 0) (εf := C*t^2) (εg := 0)
    (fun _ _ => hLip)
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by
      intro u hu
      rw [dist_eq_norm]
      simpa [F,W] using (hRbd t ht htr (theta u) (f u) (hstay u ⟨hu.1,hu.2.le⟩).1).1)
    (fun u hu => (hstay u ⟨hu.1,hu.2.le⟩).1)
    (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hg u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (by simp)
    (fun u hu => (hstay u ⟨hu.1,hu.2.le⟩).2)
    (by simp [h0])
  have hstate (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖f u-g u‖ ≤ G*t^2 := by
    have h := hcomp u hu
    rw [dist_eq_norm,add_zero,sub_zero] at h
    calc
      _ ≤ gronwallBound 0 (K : ℝ) (C*t^2) u := h
      _ ≤ gronwallBound 0 (K : ℝ) (C*t^2) T :=
        gronwallBound_mono (by norm_num) (by positivity) K.coe_nonneg hu.2
      _ = _ := by rw [c1_gronwall_zero_initial_scale]; exact mul_comm _ _
  let P u := fderiv ℝ F (f u) + fderiv ℝ (W u) (f u)
  let Q u := fderiv ℝ F (g u)
  have hQ (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖Q u‖ ≤ (B : ℝ) :=
    hJb.1 (g u) (hstay u hu).2
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
  have hP (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖P u‖ ≤ (B : ℝ)+D := by
    have h1 : ‖fderiv ℝ F (f u)‖ ≤ (B : ℝ) := hJb.1 (f u) (hstay u hu).1
    have h2 := (hRbd t ht htr (theta u) (f u) (hstay u hu).1).2
    exact (norm_add_le _ _).trans (add_le_add h1
      (h2.trans (by nlinarith [mul_le_mul_of_nonneg_left ht2 hD.le])))
  have hPQ (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      ‖P u-Q u‖ ≤ ((L : ℝ)*G+D)*t^2 := by
    have hJlip := hJb.2.dist_le_mul (f u) (hstay u hu).1 (g u) (hstay u hu).2
    rw [dist_eq_norm,dist_eq_norm] at hJlip
    have heq : P u-Q u =
        (fderiv ℝ F (f u)-fderiv ℝ F (g u))+fderiv ℝ (W u) (f u) := by
      dsimp [P,Q]
      abel
    rw [heq]
    calc
      _ ≤ ‖fderiv ℝ F (f u)-fderiv ℝ F (g u)‖ + ‖fderiv ℝ (W u) (f u)‖ :=
        norm_add_le _ _
      _ ≤ (L : ℝ)*‖f u-g u‖ + D*t^2 :=
        add_le_add hJlip (hRbd t ht htr (theta u) (f u) (hstay u hu).1).2
      _ ≤ (L : ℝ)*(G*t^2)+D*t^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hstate u hu) L.coe_nonneg) le_rfl
      _ = _ := by ring
  have hVbd (u : ℝ) (hu : u ∈ Set.Icc 0 T) : ‖V u‖ ≤ N' :=
    (c1_variational_uniform_bound B.coe_nonneg Q V hQ hV u hu).trans
      (mul_le_mul_of_nonneg_right hV0 (Real.exp_pos _).le)
  have hvar := c1_variational_comparison (by positivity : 0 ≤ (B : ℝ)+D)
    (by positivity : 0 ≤ ((L : ℝ)*G+D)*t^2) hN'
    P Q U V hP hPQ hVbd hU hV hUV
  intro u hu
  refine ⟨hstate u hu,?_⟩
  calc
    _ ≤ gronwallBound 0 ((B : ℝ)+D) ((((L : ℝ)*G+D)*t^2)*N') u := hvar u hu
    _ ≤ gronwallBound 0 ((B : ℝ)+D) ((((L : ℝ)*G+D)*t^2)*N') T :=
      gronwallBound_mono (by norm_num) (by positivity) (by positivity) hu.2
    _ = H*t^2 := by
      rw [show (((L : ℝ)*G+D)*t^2)*N' = (((L : ℝ)*G+D)*N')*t^2 by ring,
        c1_gronwall_zero_initial_scale]
      exact mul_comm _ _

/-- The canonical differential-to-field map pairs with every tangent
vector as the original covector. -/
theorem c1_covector_field_contract (L : C1Phase →L[ℝ] ℝ) (v : C1Phase) :
    c1CanonicalTwoForm (c1CanonicalDifferentialToField L) v = L v := by
  have hv : (∑ i : Fin 4, v i • Pi.single i (1 : ℝ)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  conv_rhs => rw [←hv,map_sum]
  simp [c1CanonicalTwoForm,c1CanonicalDifferentialToField,
    Fin.sum_univ_four,map_smul,smul_eq_mul] <;> ring

theorem c1_canonical_twoform_skew (u v : C1Phase) :
    c1CanonicalTwoForm u v = -c1CanonicalTwoForm v u := by
  unfold c1CanonicalTwoForm
  ring

/-- The derivative of the actual Hamiltonian field is infinitesimally
symplectic whenever the energy has a symmetric second derivative. -/
theorem c1_hamiltonian_jacobian_contract {E : C1Phase → ℝ} {x : C1Phase}
    (hE : DifferentiableAt ℝ (fderiv ℝ E) x) (u v : C1Phase) :
    c1CanonicalTwoForm (fderiv ℝ (c1CanonicalHamiltonianField E) x u) v =
      fderiv ℝ (fderiv ℝ E) x u v := by
  have he : c1CanonicalHamiltonianField E =
      c1CanonicalDifferentialToField ∘ fderiv ℝ E := by
    funext y
    exact (c1_canonical_differential_to_field_apply E y).symm
  rw [he,(c1CanonicalDifferentialToField.hasFDerivAt.comp x hE.hasFDerivAt).fderiv]
  exact c1_covector_field_contract _ _

theorem c1_hamiltonian_jacobian_infinitesimal_symplectic {E : C1Phase → ℝ} {x : C1Phase}
    (hE : DifferentiableAt ℝ (fderiv ℝ E) x)
    (hs : IsSymmSndFDerivAt ℝ E x) (u v : C1Phase) :
    c1CanonicalTwoForm (fderiv ℝ (c1CanonicalHamiltonianField E) x u) v +
      c1CanonicalTwoForm u (fderiv ℝ (c1CanonicalHamiltonianField E) x v) = 0 := by
  rw [c1_hamiltonian_jacobian_contract hE,
    c1_canonical_twoform_skew u (fderiv ℝ (c1CanonicalHamiltonianField E) x v),
    c1_hamiltonian_jacobian_contract hE,hs u v,add_neg_cancel]

/-- Differentiation of the symplectic pairing along two tangent paths. -/
theorem c1_twoform_path_derivative {f g : ℝ → C1Phase} {s : ℝ} {u v : C1Phase}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) :
    HasDerivAt (fun q => c1CanonicalTwoForm (f q) (g q))
      (c1CanonicalTwoForm u (g s)+c1CanonicalTwoForm (f s) v) s := by
  have df (i : Fin 4) : HasDerivAt (fun q => f q i) (u i) s :=
    (hasFDerivAt_apply i (f s)).comp_hasDerivAt s hf
  have dg (i : Fin 4) : HasDerivAt (fun q => g q i) (v i) s :=
    (hasFDerivAt_apply i (g s)).comp_hasDerivAt s hg
  have h := ((((df 0).mul (dg 2)).add ((df 1).mul (dg 3))).sub
    ((df 2).mul (dg 0))).sub ((df 3).mul (dg 1))
  convert h using 1 <;> (try funext t) <;> simp [c1CanonicalTwoForm,Function.comp_def] <;> ring

/-- Genuine preservation of the canonical two-form along the
variational equation of the actual Hamiltonian field. No symplecticity
of a numerical or truncated flow is assumed. -/
theorem c1_actual_hamiltonian_variational_symplectic {E : C1Phase → ℝ}
    {q : ℝ → C1Phase} {T : ℝ}
    (U : ℝ → C1Phase →L[ℝ] C1Phase)
    (hE : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ (fderiv ℝ E) (q s) ∧
      IsSymmSndFDerivAt ℝ E (q s))
    (hU : ∀ s ∈ Set.Icc 0 T, HasDerivAt U
      ((fderiv ℝ (c1CanonicalHamiltonianField E) (q s)).comp (U s)) s)
    (h0 : U 0 = ContinuousLinearMap.id ℝ C1Phase) :
    ∀ s ∈ Set.Icc 0 T, ∀ u v : C1Phase,
      c1CanonicalTwoForm (U s u) (U s v) = c1CanonicalTwoForm u v := by
  intro s hs u v
  let A t := fderiv ℝ (c1CanonicalHamiltonianField E) (q t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun t => c1CanonicalTwoForm (U t u) (U t v)) 0 t := by
    have hu : HasDerivAt (fun t => U t u) (A t (U t u)) t := by
      simpa [A] using (hU t ht).clm_apply (hasDerivAt_const t u)
    have hv : HasDerivAt (fun t => U t v) (A t (U t v)) t := by
      simpa [A] using (hU t ht).clm_apply (hasDerivAt_const t v)
    have heq := c1_hamiltonian_jacobian_infinitesimal_symplectic
      (hE t ht).1 (hE t ht).2 (U t u) (U t v)
    have h := c1_twoform_path_derivative hu hv
    change HasDerivAt _ (c1CanonicalTwoForm (A t (U t u)) (U t v) +
      c1CanonicalTwoForm (U t u) (A t (U t v))) t at h
    rw [show c1CanonicalTwoForm (A t (U t u)) (U t v) +
        c1CanonicalTwoForm (U t u) (A t (U t v)) = 0 from heq] at h
    exact h
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) s hs
  simpa [h0] using hc


/-- The energy differential paired with a solution of the exact
variational equation is conserved along the Hamiltonian trajectory.
In particular a fixed-energy tangent vector stays tangent. -/
theorem c1_actual_hamiltonian_variational_energy {E : C1Phase → ℝ}
    {q : ℝ → C1Phase} {T : ℝ}
    (U : ℝ → C1Phase →L[ℝ] C1Phase)
    (hE : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ (fderiv ℝ E) (q s) ∧
      IsSymmSndFDerivAt ℝ E (q s))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (c1CanonicalHamiltonianField E (q s)) s)
    (hU : ∀ s ∈ Set.Icc 0 T, HasDerivAt U
      ((fderiv ℝ (c1CanonicalHamiltonianField E) (q s)).comp (U s)) s) :
    ∀ s ∈ Set.Icc 0 T, ∀ u : C1Phase,
      fderiv ℝ E (q s) (U s u) = fderiv ℝ E (q 0) (U 0 u) := by
  intro s hs u
  let X t := c1CanonicalHamiltonianField E (q t)
  let A t := fderiv ℝ (c1CanonicalHamiltonianField E) (q t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt (fun t => fderiv ℝ E (q t) (U t u)) 0 t := by
    have hgrad : HasDerivAt (fun t => fderiv ℝ E (q t))
        (fderiv ℝ (fderiv ℝ E) (q t) (X t)) t :=
      (hE t ht).1.hasFDerivAt.comp_hasDerivAt t (hq t ht)
    have hu : HasDerivAt (fun t => U t u) (A t (U t u)) t := by
      simpa [A] using (hU t ht).clm_apply (hasDerivAt_const t u)
    have heq : fderiv ℝ (fderiv ℝ E) (q t) (X t) (U t u) +
        fderiv ℝ E (q t) (A t (U t u)) = 0 := by
      rw [(hE t ht).2 (X t) (U t u),← c1_hamiltonian_jacobian_contract (hE t ht).1,
        ← c1_canonical_field_contract E (q t) (A t (U t u))]
      change c1CanonicalTwoForm (A t (U t u)) (X t) +
        c1CanonicalTwoForm (X t) (A t (U t u)) = 0
      rw [c1_canonical_twoform_skew (X t) (A t (U t u)),add_neg_cancel]
    have h := hgrad.clm_apply hu
    rw [heq] at h
    exact h
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt) s hs

/-- A joint differentiable flow chart whose fixed-time derivative
solves the true Hamiltonian variational equation induces a local
symplectic Poincaré map on the fixed-energy tangent space.

The hypotheses concern existence of the genuine flow chart and its
variational equation. The section derivative and its symplecticity
are conclusions, not additional assumptions. -/
theorem c1_actual_hamiltonian_local_poincare_symplectic
    {E : C1Phase → ℝ} {Φ : C1Phase × ℝ → C1Phase} {σ : C1Phase → ℝ}
    {p : C1Phase} {T d : ℝ} (hT : 0 ≤ T)
    (hΦ : ContDiffAt ℝ (1 : ℕ∞ω) Φ (p,T))
    (hσ : ContDiffAt ℝ (1 : ℕ∞ω) σ (Φ (p,T)))
    (hz : σ (Φ (p,T)) = 0)
    (hD : HasDerivAt (fun t : ℝ => σ (Φ (p,t))) d T) (hd : d ≠ 0)
    (q : ℝ → C1Phase) (U : ℝ → C1Phase →L[ℝ] C1Phase)
    (hq0 : q 0 = p) (hqT : q T = Φ (p,T))
    (hU0 : U 0 = ContinuousLinearMap.id ℝ C1Phase)
    (hUT : ∀ u : C1Phase, U T u = fderiv ℝ Φ (p,T) (u,0))
    (hXt : fderiv ℝ Φ (p,T) (0,1) = c1CanonicalHamiltonianField E (q T))
    (hE : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ (fderiv ℝ E) (q s) ∧
      IsSymmSndFDerivAt ℝ E (q s))
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (c1CanonicalHamiltonianField E (q s)) s)
    (hU : ∀ s ∈ Set.Icc 0 T, HasDerivAt U
      ((fderiv ℝ (c1CanonicalHamiltonianField E) (q s)).comp (U s)) s) :
    ∃ g : C1Phase → ℝ, ∃ P : C1Phase → C1Phase,
      g p = T ∧ P p = q T ∧
      ContDiffAt ℝ (1 : ℕ∞ω) g p ∧ ContDiffAt ℝ (1 : ℕ∞ω) P p ∧
      (∀ x, P x = Φ (x,g x)) ∧
      (∀ᶠ x in 𝓝 p, σ (P x) = 0) ∧
      ∀ u v : C1Phase, fderiv ℝ E p u = 0 → fderiv ℝ E p v = 0 →
        c1CanonicalTwoForm (fderiv ℝ P p u) (fderiv ℝ P p v) =
          c1CanonicalTwoForm u v := by
  obtain ⟨g,P,hg,hP,hgs,hPs,hgraph,hsection,hunique,hder⟩ :=
    c1_local_poincare_map hΦ hσ hz hD hd
  refine ⟨g,P,hg,hP.trans hqT.symm,hgs,hPs,hgraph,hsection,?_⟩
  let l : C1Phase →L[ℝ] ℝ :=
    (-d⁻¹) • (fderiv ℝ (σ ∘ Φ) (p,T)).comp (ContinuousLinearMap.inl ℝ C1Phase ℝ)
  have hTmem : T ∈ Set.Icc 0 T := ⟨hT,le_rfl⟩
  have hsym := c1_actual_hamiltonian_variational_symplectic U hE hU hU0 T hTmem
  have hener := c1_actual_hamiltonian_variational_energy U hE hq hU T hTmem
  have hDP (u : C1Phase) : fderiv ℝ P p u =
      U T u + l u • c1CanonicalHamiltonianField E (q T) := by
    rw [hder u,←hUT u,hXt]
    have hl : l u = -(fderiv ℝ (σ ∘ Φ) (p,T) (u,0)/d) := by
      simp [l,div_eq_mul_inv,smul_eq_mul]
      ring
    rw [hl,neg_smul,sub_eq_add_neg]
  intro u v hu hv
  have hu' : fderiv ℝ E (q T) (U T u) = 0 := by
    rw [hener u,hq0,hU0]
    simpa using hu
  have hv' : fderiv ℝ E (q T) (U T v) = 0 := by
    rw [hener v,hq0,hU0]
    simpa using hv
  rw [hDP u,hDP v]
  exact c1_poincare_time_correction_preserves_form (U T) l hsym hu' hv'

/-- Quantitative division estimate with signed denominators bounded
away from zero. This handles the transverse-velocity denominator
in a genuine Poincaré derivative. -/
theorem c1_transverse_quotient_comparison
    {a b c d mu A E F : ℝ}
    (hmu : 0 < mu) (hc : mu ≤ |c|) (hd : mu ≤ |d|)
    (hb : |b| ≤ A) (hab : |a-b| ≤ E) (hcd : |c-d| ≤ F) :
    |a/c-b/d| ≤ E/mu + A*F/mu^2 := by
  have hc0 : c ≠ 0 := abs_pos.mp (hmu.trans_le hc)
  have hd0 : d ≠ 0 := abs_pos.mp (hmu.trans_le hd)
  have hden : mu^2 ≤ |c| * |d| := by
    rw [pow_two]
    exact mul_le_mul hc hd hmu.le (abs_nonneg c)
  have heq : a/c-b/d = (a-b)/c + b*(d-c)/(c*d) := by
    field_simp [hc0,hd0] <;> ring
  rw [heq]
  calc
    _ ≤ |(a-b)/c| + |b*(d-c)/(c*d)| := abs_add_le _ _
    _ = |a-b|/|c| + (|b| * |c-d|)/(|c| * |d|) := by
      rw [abs_div,abs_div,abs_mul,abs_mul,abs_sub_comm d c]
    _ ≤ E/mu + A*F/mu^2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (abs_nonneg _) hmu hc).trans
          (div_le_div_of_nonneg_right hab hmu.le)
      · exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (sq_pos_of_pos hmu) hden).trans
          (div_le_div_of_nonneg_right (mul_le_mul hb hcd (abs_nonneg _) (le_trans (abs_nonneg _) hb))
            (sq_nonneg mu))

/-- An explicit error budget for the derivative correction of a return
map at two transverse crossing points. The input A,B are fixed-time
tangent maps applied to a direction; X,Y are crossing velocities. -/
theorem c1_return_direction_comparison
    {A B X Y : C1Phase} {a b c d mu EA EX K N E F : ℝ}
    (hmu : 0 < mu) (hc : mu ≤ |c|) (hd : mu ≤ |d|)
    (hA : ‖A-B‖ ≤ EA) (hX : ‖X-Y‖ ≤ EX)
    (hY : ‖Y‖ ≤ K) (ha : |a| ≤ N) (hb : |b| ≤ N)
    (hab : |a-b| ≤ E) (hcd : |c-d| ≤ F) :
    ‖(A-(a/c) • X)-(B-(b/d) • Y)‖ ≤
      EA + (N/mu)*EX + (E/mu+N*F/mu^2)*K := by
  have hN : 0 ≤ N := (abs_nonneg a).trans ha
  have hK : 0 ≤ K := (norm_nonneg Y).trans hY
  have hEX : 0 ≤ EX := (norm_nonneg _).trans hX
  have hQ := c1_transverse_quotient_comparison hmu hc hd hb hab hcd
  have hQn : 0 ≤ E/mu+N*F/mu^2 := (abs_nonneg _).trans hQ
  have hac : |a/c| ≤ N/mu := by
    rw [abs_div]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hmu hc).trans
      (div_le_div_of_nonneg_right ha hmu.le)
  have heq : (A-(a/c) • X)-(B-(b/d) • Y) =
      (A-B)-((a/c) • (X-Y)+(a/c-b/d) • Y) := by
    simp only [smul_sub,sub_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖A-B‖+‖(a/c) • (X-Y)+(a/c-b/d) • Y‖ := norm_sub_le _ _
    _ ≤ ‖A-B‖+(‖(a/c) • (X-Y)‖+‖(a/c-b/d) • Y‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ = ‖A-B‖+(|a/c| * ‖X-Y‖+|a/c-b/d| * ‖Y‖) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ EA+((N/mu)*EX+(E/mu+N*F/mu^2)*K) :=
      add_le_add hA (add_le_add
        (mul_le_mul hac hX (norm_nonneg _) (div_nonneg hN hmu.le))
        (mul_le_mul hQ hY (norm_nonneg _) hQn))
    _ = _ := by ring


/-- Analytic vanishing order descends through actual iterated Fréchet
derivatives in the continuous multilinear operator norm. This is the
arbitrary-order version of the nested first-derivative estimates. -/
theorem c1_analytic_iterated_derivative_order {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : C1Phase → F} (hf : AnalyticAt ℝ f 0) (k n : ℕ)
    (hord : f =O[𝓝 0] fun x => ‖x‖^(n+k)) :
    (iteratedFDeriv ℝ k f) =O[𝓝 0] fun x => ‖x‖^n := by
  induction k generalizing F n with
  | zero =>
    obtain ⟨C,hC⟩ := isBigO_iff.mp hord
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [hC] with x hx
    simpa only [norm_iteratedFDeriv_zero,Nat.add_zero] using hx
  | succ k ih =>
    have hd : (fderiv ℝ f) =O[𝓝 0] fun x => ‖x‖^(n+k) :=
      c1_analytic_fderiv_order_fullDerivative hf (n := n+k) hord
    have hi := ih hf.fderiv n hd
    obtain ⟨C,hC⟩ := isBigO_iff.mp hi
    refine isBigO_iff.mpr ⟨C,?_⟩
    filter_upwards [hC] with x hx
    rwa [norm_iteratedFDeriv_fderiv] at hx

/-- All actual spatial derivatives up to order five of the canonical
Hamiltonian remainder have their correct vanishing orders. -/
theorem c1_remainder_field_iterated_order {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) (hk : k ≤ 5) :
    (iteratedFDeriv ℝ k (c1CanonicalHamiltonianField R)) =O[𝓝 0]
      fun x => ‖x‖^(5-k) := by
  have he : c1CanonicalHamiltonianField R =
      c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
    funext x
    exact (c1_canonical_differential_to_field_apply R x).symm
  have ha : AnalyticAt ℝ (c1CanonicalHamiltonianField R) 0 := by
    rw [he]
    exact (c1CanonicalDifferentialToField.analyticAt _).comp hA.fderiv
  have hX := (c1_analytic_hamiltonian_field_remainder_order hA hR).1
  have hX' : (c1CanonicalHamiltonianField R) =O[𝓝 0] fun x => ‖x‖^((5-k)+k) := by
    rwa [Nat.sub_add_cancel hk]
  exact c1_analytic_iterated_derivative_order ha k (5-k) hX'

/-- A local chain rule for arbitrary fixed continuous linear changes
of coordinates. The open neighborhood formulation avoids assuming
global differentiability of the actual vortex energy. -/
theorem c1_local_iterated_linear_chain {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {X : C1Phase → F} {S : Set C1Phase} (hS : IsOpen S)
    (k : ℕ) (hX : ContDiffOn ℝ (k : ℕ∞ω) X S)
    (A : C1Phase →L[ℝ] C1Phase) (B : F →L[ℝ] C1Phase)
    (y : C1Phase) (hy : A y ∈ S) :
    iteratedFDeriv ℝ k (B ∘ X ∘ A) y =
      B.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ k X (A y)).compContinuousLinearMap (fun _ => A)) := by
  have hpre : IsOpen (A ⁻¹' S) := hS.preimage A.continuous
  have hy' : y ∈ A ⁻¹' S := hy
  have hXA : ContDiffWithinAt ℝ (k : ℕ∞ω) (X ∘ A) (A ⁻¹' S) y :=
    (hX (A y) hy).comp y A.contDiff.contDiffWithinAt (fun _ hx => hx)
  have hA : ContDiffAt ℝ (k : ℕ∞ω) (X ∘ A) y :=
    hXA.contDiffAt (hpre.mem_nhds hy')
  have hright := A.iteratedFDerivWithin_comp_right hX hS.uniqueDiffOn
    hpre.uniqueDiffOn hy (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hpre hy',
    iteratedFDerivWithin_of_isOpen k hS hy] at hright
  rw [show B ∘ X ∘ A = B ∘ (X ∘ A) by rfl,
    B.iteratedFDeriv_comp_left hA (i := k) le_rfl,hright]

/-- The full weighted remainder has genuine O(scale²) bounds on every
spatial Fréchet derivative through order five. The derivative is that
of the actual rescaled Hamiltonian vector field. -/
theorem c1_weighted_remainder_iterated_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) (hk : k ≤ 5) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C delta : ℝ, 0 < C ∧ 0 < delta ∧
      ∀ t : ℝ, 0 < t → t < delta → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖iteratedFDeriv ℝ k (c1WeightedRemainderField R t) y‖ ≤ C*t^2 := by
  let X := c1CanonicalHamiltonianField R
  have hX : AnalyticAt ℝ X 0 := by
    have he : X = c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
      funext x
      exact (c1_canonical_differential_to_field_apply R x).symm
    rw [he]
    exact (c1CanonicalDifferentialToField.analyticAt _).comp hA.fderiv
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hX.eventually_analyticAt
  obtain ⟨C,r,hC,hr,hr1,hbd⟩ := c1_uniform_linear_scaled_order
    (c1_remainder_field_iterated_order hA hR k hk)
    c1WeightedDilation c1_weighted_dilation_norm hM
  let S := Metric.ball (0 : C1Phase) s
  have hXs : ContDiffOn ℝ (k : ℕ∞ω) X S :=
    fun x hx => (hnear hx).contDiffAt.contDiffWithinAt
  have hm : 0 < M+1 := by linarith
  refine ⟨C,min r (s/(M+1)),hC,lt_min hr (div_pos hs hm),?_⟩
  intro t ht htδ y hy
  have htr := htδ.trans_le (min_le_left _ _)
  have ht1 := htr.trans_le hr1
  have hts := htδ.trans_le (min_le_right _ _)
  let A := c1WeightedDilation t
  let B : C1Phase →L[ℝ] C1Phase := t⁻¹ • c1WeightedDilation t⁻¹
  have ha : ‖A‖ ≤ t := c1_weighted_dilation_norm t ht ht1
  have hb : ‖B‖ ≤ t⁻¹*(t^2)⁻¹ := by
    dsimp [B]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact mul_le_mul_of_nonneg_left (c1_weighted_inverse_norm t ht ht1)
      (inv_nonneg.mpr ht.le)
  have hyS : A y ∈ S := by
    change dist (A y) 0 < s
    rw [dist_zero_right]
    calc
      _ ≤ ‖A‖*‖y‖ := A.le_opNorm _
      _ ≤ t*(M+1) := mul_le_mul ha (hy.trans (by linarith)) (norm_nonneg _) ht.le
      _ < s := (lt_div_iff₀ hm).mp hts
  have hchain := c1_local_iterated_linear_chain Metric.isOpen_ball k hXs A B y hyS
  have hfun : c1WeightedRemainderField R t = B ∘ X ∘ A := rfl
  rw [hfun,hchain]
  have hprod : (∏ _ : Fin k, ‖A‖) ≤ t^k := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) ha k
  calc
    _ ≤ ‖B‖ * ‖(iteratedFDeriv ℝ k X (A y)).compContinuousLinearMap (fun _ => A)‖ :=
      B.norm_compContinuousMultilinearMap_le _
    _ ≤ (t⁻¹*(t^2)⁻¹) * (‖iteratedFDeriv ℝ k X (A y)‖ * ∏ _ : Fin k, ‖A‖) :=
      mul_le_mul hb (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (norm_nonneg _) (by positivity)
    _ ≤ (t⁻¹*(t^2)⁻¹) * ((C*t^(5-k))*t^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (hbd t ht htr y hy) hprod (by positivity) (by positivity)
    _ = C*t^2 := by
      rw [mul_assoc (C : ℝ),←pow_add,Nat.sub_add_cancel hk]
      field_simp [ht.ne'] <;> ring

/-- Analyticity controls the higher derivatives even above the vanishing
order. In that regime no vanishing is required of the unscaled jet. -/
theorem c1_remainder_field_iterated_order_all {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) (k : ℕ) :
    (iteratedFDeriv ℝ k (c1CanonicalHamiltonianField R)) =O[𝓝 0]
      fun x => ‖x‖^(5-k) := by
  by_cases hk : k ≤ 5
  · exact c1_remainder_field_iterated_order hA hR k hk
  · have he : c1CanonicalHamiltonianField R =
        c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
      funext x
      exact (c1_canonical_differential_to_field_apply R x).symm
    have ha : AnalyticAt ℝ (c1CanonicalHamiltonianField R) 0 := by
      rw [he]
      exact (c1CanonicalDifferentialToField.analyticAt _).comp hA.fderiv
    have hc : ContDiffAt ℝ (k : ℕ∞ω) (c1CanonicalHamiltonianField R) 0 :=
      ha.contDiffAt
    have hb : (iteratedFDeriv ℝ k (c1CanonicalHamiltonianField R)) =O[𝓝 0]
        (fun _ => (1 : ℝ)) :=
      (hc.continuousAt_iteratedFDeriv (k := k) le_rfl).isBigO
    simpa only [show 5-k = 0 by omega,pow_zero] using hb

/-- All fixed spatial derivative orders of the actual scaled remainder
are O(scale²), including orders above five: each additional
differentiation of the dilation gains a power of the scale. -/
theorem c1_weighted_remainder_iterated_bounds_all {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C delta : ℝ, 0 < C ∧ 0 < delta ∧
      ∀ t : ℝ, 0 < t → t < delta → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖iteratedFDeriv ℝ k (c1WeightedRemainderField R t) y‖ ≤ C*t^2 := by
  let X := c1CanonicalHamiltonianField R
  have hX : AnalyticAt ℝ X 0 := by
    have he : X = c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
      funext x
      exact (c1_canonical_differential_to_field_apply R x).symm
    rw [he]
    exact (c1CanonicalDifferentialToField.analyticAt _).comp hA.fderiv
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hX.eventually_analyticAt
  obtain ⟨C,r,hC,hr,hr1,hbd⟩ := c1_uniform_linear_scaled_order
    (c1_remainder_field_iterated_order_all hA hR k)
    c1WeightedDilation c1_weighted_dilation_norm hM
  let S := Metric.ball (0 : C1Phase) s
  have hXs : ContDiffOn ℝ (k : ℕ∞ω) X S :=
    fun x hx => (hnear hx).contDiffAt.contDiffWithinAt
  have hm : 0 < M+1 := by linarith
  refine ⟨C,min r (s/(M+1)),hC,lt_min hr (div_pos hs hm),?_⟩
  intro t ht htδ y hy
  have htr := htδ.trans_le (min_le_left _ _)
  have ht1 := htr.trans_le hr1
  have hts := htδ.trans_le (min_le_right _ _)
  let A := c1WeightedDilation t
  let B : C1Phase →L[ℝ] C1Phase := t⁻¹ • c1WeightedDilation t⁻¹
  have ha : ‖A‖ ≤ t := c1_weighted_dilation_norm t ht ht1
  have hb : ‖B‖ ≤ t⁻¹*(t^2)⁻¹ := by
    dsimp [B]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact mul_le_mul_of_nonneg_left (c1_weighted_inverse_norm t ht ht1)
      (inv_nonneg.mpr ht.le)
  have hyS : A y ∈ S := by
    change dist (A y) 0 < s
    rw [dist_zero_right]
    calc
      _ ≤ ‖A‖*‖y‖ := A.le_opNorm _
      _ ≤ t*(M+1) := mul_le_mul ha (hy.trans (by linarith)) (norm_nonneg _) ht.le
      _ < s := (lt_div_iff₀ hm).mp hts
  have hchain := c1_local_iterated_linear_chain Metric.isOpen_ball k hXs A B y hyS
  have hfun : c1WeightedRemainderField R t = B ∘ X ∘ A := rfl
  rw [hfun,hchain]
  have hprod : (∏ _ : Fin k, ‖A‖) ≤ t^k := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) ha k
  calc
    _ ≤ ‖B‖ * ‖(iteratedFDeriv ℝ k X (A y)).compContinuousLinearMap (fun _ => A)‖ :=
      B.norm_compContinuousMultilinearMap_le _
    _ ≤ (t⁻¹*(t^2)⁻¹) * (‖iteratedFDeriv ℝ k X (A y)‖ * ∏ _ : Fin k, ‖A‖) :=
      mul_le_mul hb (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (norm_nonneg _) (by positivity)
    _ ≤ (t⁻¹*(t^2)⁻¹) * ((C*t^(5-k))*t^k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (hbd t ht htr y hy) hprod (by positivity) (by positivity)
    _ = (t⁻¹*(t^2)⁻¹) * (C*t^((5-k)+k)) := by
      rw [mul_assoc (C : ℝ),←pow_add]
    _ ≤ (t⁻¹*(t^2)⁻¹) * (C*t^5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_right_anti₀ ht.le ht1.le (show 5 ≤ (5-k)+k by omega)) hC.le
    _ = C*t^2 := by field_simp [ht.ne'] <;> ring


/-- The actual weighted field is analytic throughout a uniformly
bounded spatial chart for all sufficiently small positive scales. -/
theorem c1_weighted_remainder_analytic_near {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t : ℝ, 0 < t → t < delta →
      ∀ z : C1Phase, ‖z‖ ≤ M →
      AnalyticAt ℝ (c1WeightedRemainderField R t) z := by
  let X := c1CanonicalHamiltonianField R
  have he : X = c1CanonicalDifferentialToField ∘ fderiv ℝ R := by
    funext x
    exact (c1_canonical_differential_to_field_apply R x).symm
  have hX : AnalyticAt ℝ X 0 := by
    rw [he]
    exact (c1CanonicalDifferentialToField.analyticAt _).comp hA.fderiv
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hX.eventually_analyticAt
  have hM' : 0 < M+1 := by linarith
  refine ⟨min 1 (s/(M+1)),lt_min zero_lt_one (div_pos hs hM'),?_⟩
  intro t ht htδ z hz
  have ht1 := htδ.trans_le (min_le_left _ _)
  have hts := htδ.trans_le (min_le_right _ _)
  let A := c1WeightedDilation t
  let B : C1Phase →L[ℝ] C1Phase := t⁻¹ • c1WeightedDilation t⁻¹
  have hAz : ‖A z‖ < s := by
    calc
      _ ≤ ‖A‖*‖z‖ := A.le_opNorm _
      _ ≤ t*(M+1) := mul_le_mul (c1_weighted_dilation_norm t ht ht1)
        (hz.trans (by linarith)) (norm_nonneg _) ht.le
      _ < s := (lt_div_iff₀ hM').mp hts
  have ha : AnalyticAt ℝ X (A z) := hnear (by simpa using hAz)
  change AnalyticAt ℝ (B ∘ X ∘ A) z
  exact (B.analyticAt _).comp (ha.comp (A.analyticAt z))

/-- Uniform rotated higher-order bounds: conjugating by a rotation
introduces at most a fixed factor 2^(k+1), independent of angle. -/
theorem c1_rotated_remainder_iterated_bounds_all {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C delta : ℝ, 0 < C ∧ 0 < delta ∧
      ∀ t : ℝ, 0 < t → t < delta → ∀ theta : ℝ, ∀ z : C1Phase, ‖z‖ ≤ M →
        ‖iteratedFDeriv ℝ k (c1RotatedRemainder R t theta) z‖ ≤ C*t^2 := by
  obtain ⟨C,r,hC,hr,hbd⟩ := c1_weighted_remainder_iterated_bounds_all hA hR k
    (M := 2*M) (by positivity)
  obtain ⟨s,hs,ha⟩ := c1_weighted_remainder_analytic_near hA
    (M := 2*M+1) (by positivity)
  refine ⟨2*C*2^k,min r s,by positivity,lt_min hr hs,?_⟩
  intro t ht htδ theta z hz
  let A := c1RotationMap (-theta)
  let B := c1RotationMap theta
  let X := c1WeightedRemainderField R t
  let S := Metric.ball (0 : C1Phase) (2*M+1)
  have hAz : ‖A z‖ ≤ 2*M :=
    (c1_rotation_map_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))
  have hyS : A z ∈ S := by
    change dist (A z) 0 < 2*M+1
    rw [dist_zero_right]
    linarith
  have hXs : ContDiffOn ℝ (k : ℕ∞ω) X S := by
    intro x hx
    have hx' : ‖x‖ ≤ 2*M+1 := by
      exact le_of_lt (by simpa [S,Metric.mem_ball,dist_zero_right] using hx)
    exact (ha t ht (htδ.trans_le (min_le_right _ _)) x hx').contDiffAt.contDiffWithinAt
  have hchain := c1_local_iterated_linear_chain Metric.isOpen_ball k hXs A B z hyS
  have hfun : c1RotatedRemainder R t theta = B ∘ X ∘ A := rfl
  rw [hfun,hchain]
  have hprod : (∏ _ : Fin k, ‖A‖) ≤ (2:ℝ)^k := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) (c1_rotation_map_opNorm _) k
  calc
    _ ≤ ‖B‖ * ‖(iteratedFDeriv ℝ k X (A z)).compContinuousLinearMap (fun _ => A)‖ :=
      B.norm_compContinuousMultilinearMap_le _
    _ ≤ 2 * (‖iteratedFDeriv ℝ k X (A z)‖ * ∏ _ : Fin k, ‖A‖) :=
      mul_le_mul (c1_rotation_map_opNorm _) (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
        (norm_nonneg _) (by norm_num)
    _ ≤ 2*((C*t^2)*2^k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (hbd t ht (htδ.trans_le (min_le_left _ _)) (A z) hAz)
        hprod (by positivity) (by positivity)
    _ = _ := by ring




/-- The original multilinear operator-norm branch's additional estimate. -/
theorem c1_weighted_multilinear_opNorm_bound {k n : ℕ}
    {T : C1Phase → ContinuousMultilinearMap ℝ (fun _ : Fin k => C1Phase) C1Phase}
    (hT : T =O[𝓝 0] fun x => ‖x‖^n)
    (hk : n + k = 5) {M : ℝ} (hM : 0 ≤ M)
    (S : ℝ → C1Phase → ContinuousMultilinearMap ℝ (fun _ : Fin k => C1Phase) C1Phase)
    (hS : ∀ t y v, S t y v = t⁻¹ • c1WeightedDilation t⁻¹
      (T (c1WeightedDilation t y) (fun i => c1WeightedDilation t (v i)))) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖S t y‖ ≤ C*t^2 := by
  obtain ⟨C, δ, hC, hδ, hbd⟩ := c1_weighted_multilinear_bound hT hk hM
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro t ht htδ y hy
  apply ContinuousMultilinearMap.opNorm_le_bound_of_unit_norm
  · positivity
  · intro v hv
    rw [hS]
    exact hbd t ht htδ y hy v hv

end KiteDynamics
