import FlowLinearApprox
import C1HopfPhysicalTwist
import C1HopfAnalyticStandard
import C1HopfEnergyBarrier
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace KiteDynamics

open MvPolynomial Matrix Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 800000

/-- The exact physical analytic normal form supplies the coefficients of
its radial quartic model. On the normalized strip |j/h| ≤ 1, the model's
physical-time first-return angle has strictly positive fixed-energy twist
for all sufficiently small positive energies.

This theorem is deliberately about the quartic normal-form model. The
transfer of this twist to the full Hamiltonian with its sixth-order
remainder, and the invariant-curve stability theorem, remain separate. -/
theorem c1_hopf_physical_normal_form_quartic_twist :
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
  have hω : 0 < Real.sqrt (c1ReducedTrace k l / 2) :=
    Real.sqrt_pos.2 hs
  obtain ⟨lo,mid,hi,hlo,hmid,hhi,ε,hε,htwist⟩ :=
    c1_hopf_actual_quartic_return_twist hpos hω b d 1
  refine ⟨k,l,hk,hl,hwin,hF,a,b,d,hpos,lo,mid,hi,hlo,hmid,hhi,ε,hε,?_⟩
  exact htwist

/-- An order-six energy remainder becomes uniformly order-three after the
Hamiltonian-Hopf weighted blow-up x = sqrt(h) y, on every fixed bounded
set of rescaled states. This is the value estimate needed before comparing
the exact and quartic-model return maps. -/
theorem c1_scalar_order_sqrt_scale_bound {f : C1Phase → ℝ}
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
theorem c1_hopf_physical_normal_form_scaled_remainder :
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
  obtain ⟨C,δ,hC,hδ,hbound⟩ := c1_scalar_order_sqrt_scale_bound hR hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hhδ y hy
  simpa [R] using hbound h hh hhδ y hy



/-- An order-(n+1) analytic scalar remainder has an order-(n+1)
radial derivative x ↦ Df(x)[x]. The derivative power series is unshifted
to a scalar power series, and its first n+1 diagonal coefficients vanish. -/
theorem c1_analytic_radial_fderiv_order {f : C1Phase → ℝ}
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

/-- The actual C1 kite normal form has a sixth-order radial derivative
remainder: D R(x)[x] = O(‖x‖^6). -/
theorem c1_hopf_physical_normal_form_radial_derivative_order :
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
  let ω := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C ω * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic ω x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic ω x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic ω x +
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
    simpa only [ω] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,ω] using hrem
  have hD := c1_analytic_radial_fderiv_order hRanalytic hR
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  simpa [R,m,s,ω] using hD

/-- The radial derivative of the scaled physical remainder is uniformly
O(h^3) on every fixed bounded set of rescaled states. -/
theorem c1_hopf_physical_normal_form_scaled_radial_derivative :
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
    c,a,b,d,hpos,hD⟩ := c1_hopf_physical_normal_form_radial_derivative_order
  let R : C1Phase → ℝ := fun x =>
    c1SectionEnergy (kiteCirculation k l) k l (Θ (L x)) -
      (c + c1HopfNormalQuadratic (Real.sqrt (c1ReducedTrace k l / 2)) x +
        eval x (c1HopfStandardQuartic false a b d))
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  intro M hM
  obtain ⟨C,δ,hC,hδ,hbound⟩ := c1_scalar_order_sqrt_scale_bound hD hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro h hh hhδ y hy
  simpa [R] using hbound h hh hhδ y hy


/-- An analytic remainder of order n+1 has a full Fréchet derivative of
order n, in operator norm. Replace the given power series by one with
literally zero low-degree coefficients: only the diagonal values of the
original coefficients need vanish. This avoids an unjustified assumption
that the given multilinear coefficients are symmetric. -/
theorem c1_analytic_fderiv_order {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : C1Phase → F}
    (hf : AnalyticAt ℝ f 0) {n : ℕ}
    (hord : f =O[𝓝 0] fun x => ‖x‖ ^ (n+1)) :
    AnalyticAt ℝ (fderiv ℝ f) 0 ∧
      (fderiv ℝ f =O[𝓝 0] fun x => ‖x‖ ^ n) := by
  obtain ⟨p,hp⟩ := hf
  have ht (j : ℕ) : (fun x => f x-p.partialSum j x) =O[𝓝 0]
      (fun x => ‖x‖ ^ j) := by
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
      have hsmall : (fun x => p j (fun _ => x)) =O[𝓝 0]
          (fun x => ‖x‖ ^ (j+1)) :=
        hh.congr' (Eventually.of_forall fun x => by dsimp; abel) EventuallyEq.rfl
      exact hsmall.continuousMultilinearMap_apply_eq_zero
  let q : FormalMultilinearSeries ℝ C1Phase F :=
    fun j => if j < n+1 then 0 else p j
  have hrad : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro j
    by_cases hj : j < n+1
    · change ‖(if j < n+1 then 0 else p j)‖ ≤ ‖p j‖
      rw [if_pos hj, norm_zero]
      exact norm_nonneg _
    · change ‖(if j < n+1 then 0 else p j)‖ ≤ ‖p j‖
      rw [if_neg hj]
  obtain ⟨r,hr⟩ := hp
  have hq : HasFPowerSeriesOnBall f q 0 r := by
    refine ⟨hr.r_le.trans hrad, hr.r_pos, ?_⟩
    intro y hy
    have heq : (fun j : ℕ => q j (fun _ => y)) =
        (fun j : ℕ => p j (fun _ => y)) := by
      funext j
      change (if j < n+1 then 0 else p j) (fun _ => y) = p j (fun _ => y)
      by_cases hj : j < n+1
      · rw [if_pos hj, hterm j hj y] <;> rfl
      · rw [if_neg hj]
    rw [heq]
    exact hr.hasSum hy
  have hd : HasFPowerSeriesAt (fderiv ℝ f) q.derivSeries 0 :=
    ⟨r,hq.fderiv⟩
  have hpartial : q.derivSeries.partialSum n = 0 := by
    funext x
    change (∑ j ∈ Finset.range n, q.derivSeries j (fun _ => x)) = 0
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j+1 < n+1 := by
      have := Finset.mem_range.mp hj
      omega
    have hz : q (j+1) = 0 := by
      change (if j+1 < n+1 then 0 else p (j+1)) = 0
      rw [if_pos hj']
    rw [q.derivSeries_eq_zero hz] <;> rfl
  exact ⟨⟨q.derivSeries,hd⟩, by
    simpa [hpartial] using hd.isBigO_sub_partialSum_pow n⟩

/-- The gradient and Hessian of an analytic order-six remainder satisfy
order five and order four in their respective operator norms. -/
theorem c1_analytic_order_six_full_derivatives {f : C1Phase → ℝ}
    (hf : AnalyticAt ℝ f 0) (hR : C1ScalarOrder f 6) :
    (fderiv ℝ f =O[𝓝 0] fun x => ‖x‖ ^ (5 : ℕ)) ∧
    (fderiv ℝ (fderiv ℝ f) =O[𝓝 0] fun x => ‖x‖ ^ (4 : ℕ)) := by
  obtain ⟨hA,hD⟩ := c1_analytic_fderiv_order (n := 5) hf hR
  exact ⟨hD,(c1_analytic_fderiv_order (n := 4) hA hD).2⟩

/-- Uniform operator-norm estimate on every bounded set of blow-up
coordinates. The exponent is generic and the scaling need not be a
square root. -/
theorem c1_order_bounded_scale {F : Type*} [NormedAddCommGroup F]
    {f : C1Phase → F} {n : ℕ}
    (hf : f =O[𝓝 0] fun x => ‖x‖ ^ n) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖f (t • y)‖ ≤ C * t^n := by
  obtain ⟨C,hCpos,hC⟩ := hf.exists_pos
  obtain ⟨r,hr,hbound⟩ :=
    Metric.eventually_nhds_iff.mp (isBigOWith_iff.mp hC)
  have hM1 : 0 < M+1 := by linarith
  refine ⟨C*(M+1)^n,r/(M+1),mul_pos hCpos (pow_pos hM1 _),
    div_pos hr hM1,?_⟩
  intro t ht htr y hy
  have htr' : t*(M+1) < r := (lt_div_iff₀ hM1).mp htr
  have hnorm : ‖t • y‖ < r := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ M+1 by linarith) ht.le).trans_lt htr'
  have hraw : ‖f (t • y)‖ ≤ C * ‖t • y‖^n := by
    simpa using hbound (by simpa using hnorm)
  have hp : ‖t • y‖^n ≤ t^n * (M+1)^n := by
    rw [norm_smul,Real.norm_of_nonneg ht.le,← mul_pow]
    gcongr <;> linarith
  calc
    ‖f (t • y)‖ ≤ C * ‖t • y‖^n := hraw
    _ ≤ C * (t^n*(M+1)^n) := mul_le_mul_of_nonneg_left hp hCpos.le
    _ = C*(M+1)^n*t^n := by ring


/-- The exact physical C1 Hamiltonian remainder has full first and second derivative control, not just radial control. -/
theorem c1_hopf_physical_normal_form_full_derivative_orders :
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
            (fderiv ℝ R =O[𝓝 0] fun x => ‖x‖ ^ (5 : ℕ)) ∧
              (fderiv ℝ (fderiv ℝ R) =O[𝓝 0] fun x => ‖x‖ ^ (4 : ℕ)) := by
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
  let ω := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C ω * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic ω x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic ω x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic ω x +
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
    simpa only [ω] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,ω] using hrem
  have hD := c1_analytic_order_six_full_derivatives hRanalytic hR
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  simpa [R,m,s,ω] using hD


/-- The constant canonical Poisson operator, acting directly on the
Fréchet derivative of the Hamiltonian. -/
noncomputable def c1CanonicalPoissonCLM : (C1Phase →L[ℝ] ℝ) →L[ℝ] C1Phase :=
  let E : Fin 4 → (C1Phase →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ) : C1Phase)
  ContinuousLinearMap.pi ![E 2,E 3,-E 0,-E 1]

theorem c1_canonical_field_as_clm (H : C1Phase → ℝ) :
    c1CanonicalHamiltonianField H = c1CanonicalPoissonCLM ∘ fderiv ℝ H := by
  funext x i
  fin_cases i <;> simp [c1CanonicalPoissonCLM,c1CanonicalHamiltonianField,Function.comp_def]

/-- The true canonical vector field produced by an analytic sixth-order
energy remainder is fifth order; its full Jacobian is fourth order. -/
theorem c1_canonical_remainder_field_orders {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) :
    (c1CanonicalHamiltonianField R =O[𝓝 0] fun x => ‖x‖ ^ (5 : ℕ)) ∧
      (fderiv ℝ (c1CanonicalHamiltonianField R) =O[𝓝 0]
        fun x => ‖x‖ ^ (4 : ℕ)) := by
  obtain ⟨hD,hDD⟩ := c1_analytic_order_six_full_derivatives hA hR
  let P := c1CanonicalPoissonCLM
  have hfield : c1CanonicalHamiltonianField R = P ∘ fderiv ℝ R :=
    c1_canonical_field_as_clm R
  obtain ⟨A,hApos,hA'⟩ := hD.exists_pos
  obtain ⟨B,hBpos,hB'⟩ := hDD.exists_pos
  constructor
  · apply IsBigO.of_bound (‖P‖ * A)
    filter_upwards [isBigOWith_iff.mp hA'] with x hx
    rw [hfield]
    change ‖P (fderiv ℝ R x)‖ ≤ ‖P‖ * A * ‖‖x‖ ^ (5 : ℕ)‖
    calc
      ‖P (fderiv ℝ R x)‖ ≤ ‖P‖ * ‖fderiv ℝ R x‖ := P.le_opNorm _
      _ ≤ ‖P‖ * (A * ‖‖x‖ ^ (5 : ℕ)‖) :=
        mul_le_mul_of_nonneg_left hx P.opNorm_nonneg
      _ = ‖P‖ * A * ‖‖x‖ ^ (5 : ℕ)‖ := by ring
  · apply IsBigO.of_bound (‖P‖ * B)
    filter_upwards [isBigOWith_iff.mp hB', hA.fderiv.eventually_analyticAt] with x hx ha
    rw [hfield, P.fderiv_comp_left ha.differentiableAt]
    calc
      ‖P ∘L fderiv ℝ (fderiv ℝ R) x‖ ≤ ‖P‖ * ‖fderiv ℝ (fderiv ℝ R) x‖ :=
        P.opNorm_comp_le _
      _ ≤ ‖P‖ * (B * ‖‖x‖ ^ (4 : ℕ)‖) :=
        mul_le_mul_of_nonneg_left hx P.opNorm_nonneg
      _ = ‖P‖ * B * ‖‖x‖ ^ (4 : ℕ)‖ := by ring

/-- The difference between the exact and truncated Hamiltonian vector
fields, and between their Jacobians, is controlled on the actual
neighborhood. No invariance of the truncated angular momentum under the
exact flow is assumed. -/
theorem c1_canonical_field_perturbation_orders {E N : C1Phase → ℝ}
    (hE : AnalyticAt ℝ E 0) (hN : AnalyticAt ℝ N 0)
    (hR : C1ScalarOrder (fun x => E x - N x) 6) :
    ((fun x => c1CanonicalHamiltonianField E x - c1CanonicalHamiltonianField N x)
      =O[𝓝 0] fun x => ‖x‖ ^ (5 : ℕ)) ∧
    ((fun x => fderiv ℝ (c1CanonicalHamiltonianField E) x -
      fderiv ℝ (c1CanonicalHamiltonianField N) x)
      =O[𝓝 0] fun x => ‖x‖ ^ (4 : ℕ)) := by
  let R : C1Phase → ℝ := fun x => E x - N x
  have hRa : AnalyticAt ℝ R 0 := hE.sub hN
  obtain ⟨hX,hDX⟩ := c1_canonical_remainder_field_orders hRa hR
  have hEq : c1CanonicalHamiltonianField R =ᶠ[𝓝 0]
      fun x => c1CanonicalHamiltonianField E x - c1CanonicalHamiltonianField N x := by
    filter_upwards [hE.eventually_analyticAt,hN.eventually_analyticAt] with x he hn
    rw [c1_canonical_field_as_clm R,c1_canonical_field_as_clm E,c1_canonical_field_as_clm N]
    change c1CanonicalPoissonCLM (fderiv ℝ (fun x => E x - N x) x) =
      c1CanonicalPoissonCLM (fderiv ℝ E x) - c1CanonicalPoissonCLM (fderiv ℝ N x)
    change c1CanonicalPoissonCLM (fderiv ℝ (E - N) x) = _
    rw [fderiv_sub he.differentiableAt hn.differentiableAt,map_sub]
  have hEa : AnalyticAt ℝ (c1CanonicalHamiltonianField E) 0 := by
    rw [c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hE.fderiv
  have hNa : AnalyticAt ℝ (c1CanonicalHamiltonianField N) 0 := by
    rw [c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hN.fderiv
  have hDEq : fderiv ℝ (c1CanonicalHamiltonianField R) =ᶠ[𝓝 0]
      fun x => fderiv ℝ (c1CanonicalHamiltonianField E) x -
        fderiv ℝ (c1CanonicalHamiltonianField N) x := by
    filter_upwards [hEq.fderiv (𝕜 := ℝ),hEa.eventually_analyticAt,
      hNa.eventually_analyticAt] with x hx he hn
    rw [hx]
    change fderiv ℝ (c1CanonicalHamiltonianField E - c1CanonicalHamiltonianField N) x = _
    exact fderiv_sub he.differentiableAt hn.differentiableAt
  exact ⟨hX.congr' hEq EventuallyEq.rfl,hDX.congr' hDEq EventuallyEq.rfl⟩

/-- Uniform field and Jacobian error bounds on shrinking bounded
neighborhoods, with the same positive constants and scale range. -/
theorem c1_canonical_field_perturbation_scaled {E N : C1Phase → ℝ}
    (hE : AnalyticAt ℝ E 0) (hN : AnalyticAt ℝ N 0)
    (hR : C1ScalarOrder (fun x => E x - N x) 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖c1CanonicalHamiltonianField E (t • y) -
          c1CanonicalHamiltonianField N (t • y)‖ ≤ C*t^5 ∧
        ‖fderiv ℝ (c1CanonicalHamiltonianField E) (t • y) -
          fderiv ℝ (c1CanonicalHamiltonianField N) (t • y)‖ ≤ C*t^4 := by
  obtain ⟨hX,hDX⟩ := c1_canonical_field_perturbation_orders hE hN hR
  obtain ⟨A,α,hA,hα,h1⟩ := c1_order_bounded_scale hX hM
  obtain ⟨B,β,hB,hβ,h2⟩ := c1_order_bounded_scale hDX hM
  refine ⟨max A B,min α β,lt_of_lt_of_le hA (le_max_left _ _),
    lt_min hα hβ,?_⟩
  intro t ht hδ y hy
  exact ⟨(h1 t ht (lt_of_lt_of_le hδ (min_le_left _ _)) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (h2 t ht (lt_of_lt_of_le hδ (min_le_right _ _)) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩


/-- Uniform C1 field perturbation bounds for the exact physical Hopf Hamiltonian and its quartic model. -/
theorem c1_hopf_physical_normal_form_field_perturbation :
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
            let E : C1Phase → ℝ := fun z =>
              c1SectionEnergy (kiteCirculation k l) k l (Θ (L z))
            let N : C1Phase → ℝ := fun z =>
              c + c1HopfNormalQuadratic (Real.sqrt s) z +
                eval z (c1HopfStandardQuartic false a b d)
            ∀ M : ℝ, 0 ≤ M → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
              ∀ t : ℝ, 0 < t → t < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
                ‖c1CanonicalHamiltonianField E (t • y) -
                  c1CanonicalHamiltonianField N (t • y)‖ ≤ C*t^5 ∧
                ‖fderiv ℝ (c1CanonicalHamiltonianField E) (t • y) -
                  fderiv ℝ (c1CanonicalHamiltonianField N) (t • y)‖ ≤ C*t^4 := by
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
  let ω := Real.sqrt s
  let Q2 : C1Poly :=
    C (1/2) * (X 2)^2 + C (1/2) * (X 3)^2 +
      C ω * (X 0 * X 3 - X 1 * X 2)
  have hQ2eq : (fun x : C1Phase => c1HopfNormalQuadratic ω x) =
      fun x => eval x Q2 := by
    funext x
    simp [Q2, c1HopfNormalQuadratic]
    ring
  have hQ : AnalyticAt ℝ (fun x => c1HopfNormalQuadratic ω x) 0 := by
    rw [hQ2eq]
    exact c1_eval_analytic Q2 0
  have hP : AnalyticAt ℝ
      (fun x => eval x (c1HopfStandardQuartic false a b d)) 0 :=
    c1_eval_analytic _ 0
  have hN : AnalyticAt ℝ
      (fun x => c + c1HopfNormalQuadratic ω x +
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
    simpa only [ω] using hE.sub hN
  have hR : C1ScalarOrder R 6 := by
    simpa [R,m,s,ω] using hrem
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,L,hLsym,hLd,c,a,b,d,hpos,?_⟩
  dsimp only
  intro M hM
  exact c1_canonical_field_perturbation_scaled hE hN hR hM


/-- A bounded region in scaled normal-form coordinates. This definition
also accommodates anisotropically scaled subsets of the region. -/
def c1ScaledDomain (s M : ℝ) : Set C1Phase :=
  {x | ∃ y : C1Phase, ‖y‖ ≤ M ∧ x = s • y}

/-- A direct finite-time comparison between the exact analytic
Hamiltonian and its quartic model. The field error is fifth order
uniformly on the scaled domain. The time dependence of the Grönwall
factor is kept explicit; this is not a long-return-time estimate. -/
theorem c1_canonical_scaled_flow_compare {E N : C1Phase → ℝ}
    (hE : AnalyticAt ℝ E 0) (hN : AnalyticAt ℝ N 0)
    (hR : C1ScalarOrder (fun x => E x - N x) 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ s : ℝ, 0 < s → s < δ →
        ∀ (K : NNReal) (T : ℝ) (f g : ℝ → C1Phase),
          LipschitzOnWith K (c1CanonicalHamiltonianField N) (c1ScaledDomain s M) →
          (∀ τ ∈ Set.Icc 0 T, f τ ∈ c1ScaledDomain s M ∧
            HasDerivAt f (c1CanonicalHamiltonianField E (f τ)) τ) →
          (∀ τ ∈ Set.Icc 0 T, g τ ∈ c1ScaledDomain s M ∧
            HasDerivAt g (c1CanonicalHamiltonianField N (g τ)) τ) →
          f 0 = g 0 →
          ∀ τ ∈ Set.Icc 0 T,
            dist (f τ) (g τ) ≤ gronwallBound 0 K (C*s^5) τ := by
  obtain ⟨C,δ,hC,hδ,hbounds⟩ := c1_canonical_field_perturbation_scaled hE hN hR hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro s hs hsδ K T f g hLip hf hg h0
  apply flow_compare_local hLip hf hg
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact (hbounds s hs hsδ y hy).1
  · rw [h0,dist_self]

/-- The exact canonical Jacobian at one state is close to the reference
Jacobian at another state in the same scaled domain. This is the input
to the variational comparison, after the state trajectories have been
compared. -/
theorem c1_canonical_scaled_jacobian_compare {E N : C1Phase → ℝ}
    (hE : AnalyticAt ℝ E 0) (hN : AnalyticAt ℝ N 0)
    (hR : C1ScalarOrder (fun x => E x - N x) 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ s : ℝ, 0 < s → s < δ → ∀ L : NNReal,
        LipschitzOnWith L (fderiv ℝ (c1CanonicalHamiltonianField N)) (c1ScaledDomain s M) →
        ∀ x ∈ c1ScaledDomain s M, ∀ y ∈ c1ScaledDomain s M,
          ‖fderiv ℝ (c1CanonicalHamiltonianField E) x -
            fderiv ℝ (c1CanonicalHamiltonianField N) y‖ ≤ C*s^4 + L * dist x y := by
  obtain ⟨C,δ,hC,hδ,hbounds⟩ := c1_canonical_field_perturbation_scaled hE hN hR hM
  refine ⟨C,δ,hC,hδ,?_⟩
  intro s hs hsδ L hLip x hx y hy
  apply flow_jacobian_mismatch (U := c1ScaledDomain s M) ?_ hLip hx hy
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact (hbounds s hs hsδ w hw).2



/-- Diagonal operators on the four physical phase coordinates. -/
noncomputable def c1HopfDiagonal (w : Fin 4 → ℝ) : C1Phase →L[ℝ] C1Phase :=
  ContinuousLinearMap.pi (fun i => w i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)

theorem c1_hopf_diagonal_apply (w : Fin 4 → ℝ) (x : C1Phase) (i : Fin 4) :
    c1HopfDiagonal w x i = w i * x i := by
  simp [c1HopfDiagonal, smul_eq_mul]

theorem c1_hopf_diagonal_norm_le (w : Fin 4 → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, |w i| ≤ B) :
    ‖c1HopfDiagonal w‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg x))).2
  intro i
  rw [c1_hopf_diagonal_apply, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) hB)

/-- q = ρ Q, p = ρ² P, the natural nilpotent-Hopf blow-up. -/
noncomputable def c1HopfAnisoScale (ρ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  c1HopfDiagonal ![ρ,ρ,ρ^2,ρ^2]

noncomputable def c1HopfAnisoUnit (ρ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  c1HopfDiagonal ![1,1,ρ,ρ]

/-- Inverse coordinate blow-up followed by the slow time factor 1/ρ. -/
noncomputable def c1HopfAnisoSlowInverse (ρ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  c1HopfDiagonal ![(ρ^2)⁻¹,(ρ^2)⁻¹,(ρ^3)⁻¹,(ρ^3)⁻¹]

theorem c1_hopf_aniso_scale_factor (ρ : ℝ) (y : C1Phase) :
    c1HopfAnisoScale ρ y = ρ • c1HopfAnisoUnit ρ y := by
  funext i
  simp only [c1HopfAnisoScale,c1HopfAnisoUnit,Pi.smul_apply,smul_eq_mul,c1_hopf_diagonal_apply]
  fin_cases i <;> simp <;> ring

theorem c1_hopf_aniso_unit_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ‖c1HopfAnisoUnit ρ‖ ≤ 1 := by
  apply c1_hopf_diagonal_norm_le _ (by norm_num)
  intro i
  fin_cases i <;> simp [abs_of_nonneg hρ.le,hρ₁]

theorem c1_hopf_aniso_scale_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ‖c1HopfAnisoScale ρ‖ ≤ ρ := by
  apply c1_hopf_diagonal_norm_le _ hρ.le
  intro i
  have hsq : ρ^2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)]
  fin_cases i <;> simp [abs_of_nonneg hρ.le,abs_of_nonneg (sq_nonneg ρ),hsq]

theorem c1_hopf_aniso_slow_inverse_norm {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ‖c1HopfAnisoSlowInverse ρ‖ ≤ (ρ^3)⁻¹ := by
  have h2 : 0 < ρ^2 := pow_pos hρ _
  have h3 : 0 < ρ^3 := pow_pos hρ _
  have h32 : ρ^3 ≤ ρ^2 := by
    have h := mul_le_mul_of_nonneg_left hρ₁ (sq_nonneg ρ)
    nlinarith only [h]
  have hinv : (ρ^2)⁻¹ ≤ (ρ^3)⁻¹ := inv_le_inv₀ h2 h3 |>.2 h32
  apply c1_hopf_diagonal_norm_le _ (inv_nonneg.mpr h3.le)
  intro i
  fin_cases i <;> simp [abs_of_nonneg (inv_nonneg.mpr h2.le),
    abs_of_nonneg (inv_nonneg.mpr h3.le),hinv]

/-- The actual autonomous field in the anisotropic coordinates and slow
time, prior to removing its fast simultaneous rotation. -/
noncomputable def c1HopfSlowPullback (ρ : ℝ) (F : C1Phase → C1Phase) :
    C1Phase → C1Phase :=
  fun y => c1HopfAnisoSlowInverse ρ (F (c1HopfAnisoScale ρ y))

theorem c1_hopf_slow_pullback_fderiv {ρ : ℝ} {F : C1Phase → C1Phase} {y : C1Phase}
    (hF : DifferentiableAt ℝ F (c1HopfAnisoScale ρ y)) :
    fderiv ℝ (c1HopfSlowPullback ρ F) y =
      (c1HopfAnisoSlowInverse ρ).comp
        ((fderiv ℝ F (c1HopfAnisoScale ρ y)).comp (c1HopfAnisoScale ρ)) := by
  exact ((c1HopfAnisoSlowInverse ρ).comp_hasFDerivAt
    (hF.hasFDerivAt.comp y (c1HopfAnisoScale ρ).hasFDerivAt)).fderiv

/-- The sixth-order energy remainder produces a uniformly O(ρ²) slow
vector field error and O(ρ²) slow Jacobian error, on every bounded set
of the nilpotent-Hopf blow-up coordinates. This accounts for BOTH
the anisotropy and the slow time; the isotropic estimate alone does not. -/
theorem c1_hopf_slow_remainder_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R) y‖ ≤ C*ρ^2 ∧
        ‖fderiv ℝ (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R)) y‖ ≤ C*ρ^2 := by
  let F := c1CanonicalHamiltonianField R
  obtain ⟨hF,hDF⟩ := c1_canonical_remainder_field_orders hA hR
  obtain ⟨A,α,hApos,hα,h1⟩ := c1_order_bounded_scale hF hM
  obtain ⟨B,β,hBpos,hβ,h2⟩ := c1_order_bounded_scale hDF hM
  have hFa : AnalyticAt ℝ F 0 := by
    rw [show F = c1CanonicalHamiltonianField R from rfl,c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hA.fderiv
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.mp hFa.eventually_analyticAt
  have hMp : 0 < M+1 := by linarith
  refine ⟨max A B,min 1 (min α (min β (r/(M+1)))),
    lt_of_lt_of_le hApos (le_max_left _ _),
    lt_min (by norm_num) (lt_min hα (lt_min hβ (div_pos hr hMp))),?_⟩
  intro ρ hρ hδ y hy
  have hρ₁ : ρ ≤ 1 := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hδ' := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hδ' (min_le_left _ _)
  have hδ'' := lt_of_lt_of_le hδ' (min_le_right _ _)
  have hρβ := lt_of_lt_of_le hδ'' (min_le_left _ _)
  have hρr := lt_of_lt_of_le hδ'' (min_le_right _ _)
  let S := c1HopfAnisoScale ρ
  let P := c1HopfAnisoSlowInverse ρ
  let z := c1HopfAnisoUnit ρ y
  have hz : ‖z‖ ≤ M := by
    calc
      ‖z‖ ≤ ‖c1HopfAnisoUnit ρ‖ * ‖y‖ := (c1HopfAnisoUnit ρ).le_opNorm _
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (c1_hopf_aniso_unit_norm hρ hρ₁) (norm_nonneg _)
      _ ≤ M := by simpa using hy
  have hSz : S y = ρ • z := c1_hopf_aniso_scale_factor ρ y
  have hSn : ‖S y‖ < r := by
    rw [hSz,norm_smul,Real.norm_of_nonneg hρ.le]
    have hh := (lt_div_iff₀ hMp).mp hρr
    exact (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ M+1 by linarith) hρ.le).trans_lt hh
  have hFd : DifferentiableAt ℝ F (S y) :=
    (hnear _ (by simpa only [Metric.mem_ball,dist_zero_right] using hSn)).differentiableAt
  have hXS : ‖F (S y)‖ ≤ A*ρ^5 := by rw [hSz]; exact h1 ρ hρ hρα z hz
  have hDXS : ‖fderiv ℝ F (S y)‖ ≤ B*ρ^4 := by rw [hSz]; exact h2 ρ hρ hρβ z hz
  have hP : ‖P‖ ≤ (ρ^3)⁻¹ := c1_hopf_aniso_slow_inverse_norm hρ hρ₁
  have hS : ‖S‖ ≤ ρ := c1_hopf_aniso_scale_norm hρ hρ₁
  constructor
  · change ‖P (F (S y))‖ ≤ max A B * ρ^2
    calc
      _ ≤ ‖P‖ * ‖F (S y)‖ := P.le_opNorm _
      _ ≤ (ρ^3)⁻¹ * (A*ρ^5) := mul_le_mul hP hXS (norm_nonneg _) (by positivity)
      _ = A*ρ^2 := by field_simp [hρ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [c1_hopf_slow_pullback_fderiv hFd]
    change ‖P.comp ((fderiv ℝ F (S y)).comp S)‖ ≤ max A B * ρ^2
    calc
      _ ≤ ‖P‖ * ‖(fderiv ℝ F (S y)).comp S‖ := P.opNorm_comp_le _
      _ ≤ (ρ^3)⁻¹ * (B*ρ^4 * ρ) := by
        apply mul_le_mul hP _ (norm_nonneg _) (by positivity)
        exact ((fderiv ℝ F (S y)).opNorm_comp_le S).trans
          (mul_le_mul hDXS hS (norm_nonneg _) (by positivity))
      _ = B*ρ^2 := by field_simp [hρ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)



/-- Simultaneous rotation of the two canonical coordinate pairs. -/
noncomputable def c1HopfRotation (θ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  let P := fun i : Fin 4 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  ContinuousLinearMap.pi ![Real.cos θ • P 0 - Real.sin θ • P 1,
    Real.sin θ • P 0 + Real.cos θ • P 1,
    Real.cos θ • P 2 - Real.sin θ • P 3,
    Real.sin θ • P 2 + Real.cos θ • P 3]

theorem c1_hopf_rotation_apply (θ : ℝ) (y : C1Phase) :
    c1HopfRotation θ y =
      ![Real.cos θ*y 0-Real.sin θ*y 1,Real.sin θ*y 0+Real.cos θ*y 1,
        Real.cos θ*y 2-Real.sin θ*y 3,Real.sin θ*y 2+Real.cos θ*y 3] := by
  funext i
  fin_cases i <;> simp [c1HopfRotation,smul_eq_mul]

theorem c1_hopf_rotation_inverse (θ : ℝ) (y : C1Phase) :
    c1HopfRotation (-θ) (c1HopfRotation θ y) = y := by
  rw [c1_hopf_rotation_apply,c1_hopf_rotation_apply]
  have h := Real.sin_sq_add_cos_sq θ
  funext i
  fin_cases i <;> simp [Real.cos_neg,Real.sin_neg] <;> nlinarith only [h,
    congrArg (fun t : ℝ => t*y 0) h, congrArg (fun t : ℝ => t*y 1) h,
    congrArg (fun t : ℝ => t*y 2) h, congrArg (fun t : ℝ => t*y 3) h]

private theorem hopf_rotation_row_bound (c s x y M : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |c*x + s*y| ≤ 2*M := by
  calc
    _ ≤ |c*x| + |s*y| := abs_add_le _ _
    _ = |c| * |x| + |s| * |y| := by rw [abs_mul,abs_mul]
    _ ≤ 1*|x| + 1*|y| :=
      add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    _ ≤ 2*M := by linarith

theorem c1_hopf_rotation_opNorm (θ : ℝ) : ‖c1HopfRotation θ‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  rw [c1_hopf_rotation_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have h (j : Fin 4) : |y j| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  fin_cases i
  · simp only [Matrix.cons_val_zero,Real.norm_eq_abs,sub_eq_add_neg,← neg_mul]
    exact hopf_rotation_row_bound _ _ _ _ _ hc (by simpa using hs) (h 0) (h 1)
  · simp only [Matrix.cons_val_one,Real.norm_eq_abs]
    exact hopf_rotation_row_bound _ _ _ _ _ hs hc (h 0) (h 1)
  · change |Real.cos θ*y 2-Real.sin θ*y 3| ≤ 2*‖y‖
    rw [sub_eq_add_neg,← neg_mul]
    exact hopf_rotation_row_bound _ _ _ _ _ hc (by simpa using hs) (h 2) (h 3)
  · change |Real.sin θ*y 2+Real.cos θ*y 3| ≤ 2*‖y‖
    exact hopf_rotation_row_bound _ _ _ _ _ hs hc (h 2) (h 3)

/-- Rotation acts on a vector field by conjugation. Its angle is fixed
when differentiating in the spatial variable; it may depend arbitrarily
on the slow time. -/
noncomputable def c1HopfRotatedField (θ : ℝ) (F : C1Phase → C1Phase) :
    C1Phase → C1Phase :=
  fun y => c1HopfRotation (-θ) (F (c1HopfRotation θ y))

theorem c1_hopf_rotated_field_fderiv {θ : ℝ} {F : C1Phase → C1Phase} {y : C1Phase}
    (hF : DifferentiableAt ℝ F (c1HopfRotation θ y)) :
    fderiv ℝ (c1HopfRotatedField θ F) y =
      (c1HopfRotation (-θ)).comp
        ((fderiv ℝ F (c1HopfRotation θ y)).comp (c1HopfRotation θ)) := by
  exact ((c1HopfRotation (-θ)).comp_hasFDerivAt
    (hF.hasFDerivAt.comp y (c1HopfRotation θ).hasFDerivAt)).fderiv

/-- The anisotropic remainder remains O(ρ²) in the rotating frame,
uniformly in the rotation angle, even when θ = ω τ/ρ is unbounded.
The differentiated conjugation includes both rotation operators. -/
theorem c1_hopf_rotated_slow_remainder_bounds {R : C1Phase → ℝ}
    (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ θ : ℝ, ∀ y : C1Phase, ‖y‖ ≤ M →
        ‖c1HopfRotatedField θ
            (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R)) y‖ ≤ C*ρ^2 ∧
        ‖fderiv ℝ (c1HopfRotatedField θ
            (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R))) y‖ ≤ C*ρ^2 := by
  let F := c1CanonicalHamiltonianField R
  have hFa : AnalyticAt ℝ F 0 := by
    rw [show F = c1CanonicalHamiltonianField R from rfl,c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hA.fderiv
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.mp hFa.eventually_analyticAt
  obtain ⟨A,α,hAp,hα,hb⟩ := c1_hopf_slow_remainder_bounds hA hR
    (show 0 ≤ 2*M by positivity)
  have hMp : 0 < 2*M+1 := by linarith
  refine ⟨4*A,min 1 (min α (r/(2*M+1))),by positivity,
    lt_min (by norm_num) (lt_min hα (div_pos hr hMp)),?_⟩
  intro ρ hρ hδ θ y hy
  have hρ₁ := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hd := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hd (min_le_left _ _)
  have hρr := lt_of_lt_of_le hd (min_le_right _ _)
  let U := c1HopfRotation θ
  let V := c1HopfRotation (-θ)
  let W := c1HopfSlowPullback ρ F
  have hU : ‖U y‖ ≤ 2*M := by
    calc
      _ ≤ ‖U‖*‖y‖ := U.le_opNorm _
      _ ≤ 2*M := mul_le_mul (c1_hopf_rotation_opNorm θ) hy (norm_nonneg _) (by norm_num)
  have hnorm : ‖c1HopfAnisoScale ρ (U y)‖ < r := by
    calc
      _ ≤ ‖c1HopfAnisoScale ρ‖ * ‖U y‖ := (c1HopfAnisoScale ρ).le_opNorm _
      _ ≤ ρ*(2*M) := mul_le_mul (c1_hopf_aniso_scale_norm hρ hρ₁) hU
        (norm_nonneg _) hρ.le
      _ < r := by
        have h := (lt_div_iff₀ hMp).mp hρr
        nlinarith only [h,hρ]
  have hFa' : DifferentiableAt ℝ F (c1HopfAnisoScale ρ (U y)) :=
    (hnear _ (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm)).differentiableAt
  have hW : DifferentiableAt ℝ W (U y) :=
    ((c1HopfAnisoSlowInverse ρ).comp_hasFDerivAt
      (hFa'.hasFDerivAt.comp (U y) (c1HopfAnisoScale ρ).hasFDerivAt)).differentiableAt
  obtain ⟨h1,h2⟩ := hb ρ hρ hρα (U y) hU
  constructor
  · change ‖V (W (U y))‖ ≤ 4*A*ρ^2
    calc
      _ ≤ ‖V‖*‖W (U y)‖ := V.le_opNorm _
      _ ≤ 2*(A*ρ^2) := mul_le_mul (c1_hopf_rotation_opNorm (-θ)) h1 (norm_nonneg _) (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hAp.le (sq_nonneg ρ)]
  · rw [c1_hopf_rotated_field_fderiv hW]
    change ‖V.comp ((fderiv ℝ W (U y)).comp U)‖ ≤ 4*A*ρ^2
    calc
      _ ≤ ‖V‖*‖(fderiv ℝ W (U y)).comp U‖ := V.opNorm_comp_le _
      _ ≤ 2*(A*ρ^2*2) := by
        apply mul_le_mul (c1_hopf_rotation_opNorm (-θ)) _ (norm_nonneg _) (by norm_num)
        exact ((fderiv ℝ W (U y)).opNorm_comp_le U).trans
          (mul_le_mul h2 (c1_hopf_rotation_opNorm θ) (norm_nonneg _) (by positivity))
      _ = _ := by ring



/-- Scalar invariants in canonical (q,p) coordinates. -/
def c1HopfModelRadius (z : C1Phase) : ℝ := z 0^2+z 1^2
def c1HopfModelMomentum (z : C1Phase) : ℝ := z 0*z 3-z 1*z 2

/-- Simultaneous infinitesimal rotation of q and p. -/
def c1HopfRotationGenerator (z : C1Phase) : C1Phase :=
  ![-z 1,z 0,-z 3,z 2]

noncomputable def c1HopfModelPoly (c ω a b d : ℝ) : C1Poly :=
  C c + C (1/2)*c1HopfRadialY + C ω*c1HopfAngularJ +
    c1HopfStandardQuartic false a b d

theorem c1_hopf_model_poly_eval (c ω a b d : ℝ) (z : C1Phase) :
    eval z (c1HopfModelPoly c ω a b d) =
      c + c1HopfNormalQuadratic ω z + eval z (c1HopfStandardQuartic false a b d) := by
  simp [c1HopfModelPoly,c1HopfRadialY,c1HopfAngularJ,c1HopfNormalQuadratic]
  ring

/-- The canonical model field is calculated from the polynomial partial
derivatives, not posited as an independent model of the real ODE. -/
theorem c1_hopf_model_field (c ω a b d : ℝ) (z : C1Phase) :
    c1CanonicalHamiltonianField (fun x => eval x (c1HopfModelPoly c ω a b d)) z =
      let r := c1HopfModelRadius z
      let j := c1HopfModelMomentum z
      let ν := ω+b*r+2*d*j
      let μ := 4*a*r+2*b*j
      ![z 2-ν*z 1,z 3+ν*z 0,-μ*z 0-ν*z 3,-μ*z 1+ν*z 2] := by
  -- Rewrite the derivative while its argument is still a polynomial evaluation.
  -- Expanding the polynomial first prevents the certified derivative lemma matching.
  simp only [c1CanonicalHamiltonianField, c1_eval_pderiv]
  funext i
  fin_cases i <;>
    simp [c1HopfModelPoly,
      c1HopfStandardQuartic,c1HopfRadialX,c1HopfRadialY,c1HopfAngularJ,
      c1HopfModelRadius,c1HopfModelMomentum,pderiv_mul,pderiv_pow,
      pderiv_X,Pi.single_apply] <;> ring

/-- The bounded part of the scaled normal form. Its coefficients have
no negative powers of ρ. -/
def c1HopfSlowModel (ρ a b d : ℝ) (z : C1Phase) : C1Phase :=
  let r := c1HopfModelRadius z
  let j := c1HopfModelMomentum z
  let ν := b*ρ*r+2*d*ρ^2*j
  let μ := 4*a*r+2*b*ρ*j
  ![z 2-ν*z 1,z 3+ν*z 0,-μ*z 0-ν*z 3,-μ*z 1+ν*z 2]

/-- Exact splitting of the anisotropic slow-time model into the
unbounded simultaneous rotation and a bounded polynomial field. -/
theorem c1_hopf_slow_model_split {ρ : ℝ} (hρ : 0 < ρ)
    (c ω a b d : ℝ) (z : C1Phase) :
    c1HopfSlowPullback ρ
      (c1CanonicalHamiltonianField (fun x => eval x (c1HopfModelPoly c ω a b d))) z =
      (ω/ρ) • c1HopfRotationGenerator z + c1HopfSlowModel ρ a b d z := by
  unfold c1HopfSlowPullback
  rw [c1_hopf_model_field]
  have hz (i : Fin 4) : c1HopfAnisoScale ρ z i =
      ![ρ,ρ,ρ^2,ρ^2] i * z i := c1_hopf_diagonal_apply _ _ _
  funext i
  fin_cases i <;>
    simp [c1HopfAnisoSlowInverse,c1_hopf_diagonal_apply,c1HopfSlowModel,
      c1HopfRotationGenerator,c1HopfModelRadius,c1HopfModelMomentum,hz,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hρ.ne'] <;> ring

theorem c1_hopf_rotation_invariants (θ : ℝ) (z : C1Phase) :
    c1HopfModelRadius (c1HopfRotation θ z) = c1HopfModelRadius z ∧
    c1HopfModelMomentum (c1HopfRotation θ z) = c1HopfModelMomentum z := by
  rw [c1_hopf_rotation_apply]
  have h : Real.sin θ^2+Real.cos θ^2 = 1 := Real.sin_sq_add_cos_sq θ
  constructor
  · simp [c1HopfModelRadius]
    linear_combination (z 0^2+z 1^2)*h
  · simp [c1HopfModelMomentum]
    linear_combination (z 0*z 3-z 1*z 2)*h

theorem c1_hopf_rotation_generator_equivariant (θ : ℝ) (z : C1Phase) :
    c1HopfRotationGenerator (c1HopfRotation θ z) =
      c1HopfRotation θ (c1HopfRotationGenerator z) := by
  rw [c1_hopf_rotation_apply,c1_hopf_rotation_apply]
  funext i
  fin_cases i <;> simp [c1HopfRotationGenerator] <;> ring

theorem c1_hopf_slow_model_equivariant (θ ρ a b d : ℝ) (z : C1Phase) :
    c1HopfSlowModel ρ a b d (c1HopfRotation θ z) =
      c1HopfRotation θ (c1HopfSlowModel ρ a b d z) := by
  obtain ⟨hr,hj⟩ := c1_hopf_rotation_invariants θ z
  unfold c1HopfSlowModel
  dsimp only
  rw [hr,hj,c1_hopf_rotation_apply,c1_hopf_rotation_apply]
  funext i
  fin_cases i <;> simp <;> ring

/-- Removing the common fast rotation leaves exactly the bounded
polynomial normal-form field in any co-rotating frame. -/
theorem c1_hopf_slow_model_corotating {ρ : ℝ} (hρ : 0 < ρ)
    (θ c ω a b d : ℝ) (z : C1Phase) :
    c1HopfRotatedField θ (c1HopfSlowPullback ρ
      (c1CanonicalHamiltonianField (fun x => eval x (c1HopfModelPoly c ω a b d)))) z -
      (ω/ρ) • c1HopfRotationGenerator z = c1HopfSlowModel ρ a b d z := by
  unfold c1HopfRotatedField
  rw [c1_hopf_slow_model_split hρ,map_add,map_smul,
    c1_hopf_rotation_generator_equivariant,c1_hopf_slow_model_equivariant,
    c1_hopf_rotation_inverse,c1_hopf_rotation_inverse]
  abel



/-- Uniform Lipschitz constant for a smooth family on a compact
parameter interval and a bounded set of four-dimensional states.
The parameter is held fixed in each Lipschitz inequality. -/
theorem c1_uniform_family_lipschitz {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : ℝ × C1Phase → Y}
    (hF : ContDiff ℝ 1 F) (M : ℝ) :
    ∃ K : NNReal, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      LipschitzOnWith K (fun y : C1Phase => F (ρ,y)) (Metric.closedBall 0 M) := by
  let U := Metric.closedBall (0 : ℝ × C1Phase) (max 1 M)
  have hU : IsCompact U := isCompact_closedBall _ _
  have hcont : Continuous (fun p : ℝ × C1Phase => ‖fderiv ℝ F p‖) :=
    (hF.continuous_fderiv one_ne_zero).norm
  obtain ⟨K,hK⟩ := hU.bddAbove_image hcont.continuousOn
  let L : NNReal := ⟨max K 0,le_max_right _ _⟩
  have hL : LipschitzOnWith L F U := by
    have hconv : Convex ℝ U := convex_closedBall _ _
    refine hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fun p => fderiv ℝ F p) ?_ ?_
    · intro p _
      exact (hF.differentiable_one p).hasFDerivAt.hasFDerivWithinAt
    · intro p hp
      change ‖fderiv ℝ F p‖ ≤ max K 0
      exact (hK (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)
  refine ⟨L,?_⟩
  intro ρ hρ hρ₁
  have hin (y : C1Phase) (hy : y ∈ Metric.closedBall 0 M) : (ρ,y) ∈ U := by
    change (ρ,y) ∈ Metric.closedBall (0 : ℝ × C1Phase) (max 1 M)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_mk,max_le_iff]
    exact ⟨(by rw [Real.norm_of_nonneg hρ]; exact hρ₁.trans (le_max_left _ _)),
      (by have hh : ‖y‖ ≤ M := by simpa only [Metric.mem_closedBall,dist_zero_right] using hy
          exact hh.trans (le_max_right _ _))⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hh := hL.dist_le_mul (ρ,x) (hin x hx) (ρ,y) (hin y hy)
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist x y)] using hh

theorem c1_hopf_slow_model_smooth (a b d : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × C1Phase => c1HopfSlowModel p.1 a b d p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [c1HopfSlowModel,c1HopfModelRadius,c1HopfModelMomentum] <;> fun_prop

/-- The spatial reference field is polynomial and smooth at every order,
with the blow-up parameter held fixed. -/
theorem c1_hopf_slow_model_spatial_smooth (ρ a b d : ℝ) :
    ContDiff ℝ ⊤ (c1HopfSlowModel ρ a b d) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [c1HopfSlowModel,c1HopfModelRadius,c1HopfModelMomentum] <;> fun_prop

/-- The bounded co-rotating reference field AND its spatial Jacobian
have Lipschitz constants independent of the blow-up scale. In particular,
the Grönwall constants do not include the divergent ω/ρ term. -/
theorem c1_hopf_slow_model_uniform_lipschitz (a b d M : ℝ) :
    ∃ K L : NNReal, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      LipschitzOnWith K (c1HopfSlowModel ρ a b d) (Metric.closedBall 0 M) ∧
      LipschitzOnWith L (fderiv ℝ (c1HopfSlowModel ρ a b d)) (Metric.closedBall 0 M) := by
  let F : ℝ × C1Phase → C1Phase := fun p => c1HopfSlowModel p.1 a b d p.2
  have hF : ContDiff ℝ 2 F := c1_hopf_slow_model_smooth a b d
  have hG : ContDiff ℝ (1+1) (Function.uncurry
      (fun p : ℝ × C1Phase => c1HopfSlowModel p.1 a b d)) := by
    change ContDiff ℝ (1+1) (fun p : (ℝ × C1Phase) × C1Phase => F (p.1.1,p.2))
    exact hF.comp (by fun_prop)
  have hJ : ContDiff ℝ 1 (fun p : ℝ × C1Phase =>
      fderiv ℝ (c1HopfSlowModel p.1 a b d) p.2) :=
    hG.fderiv_succ (by fun_prop)
  obtain ⟨K,hK⟩ := c1_uniform_family_lipschitz (hF.of_le (by norm_num)) M
  obtain ⟨L,hL⟩ := c1_uniform_family_lipschitz hJ M
  exact ⟨K,L,fun ρ hρ hρ₁ => ⟨hK ρ hρ hρ₁,hL ρ hρ hρ₁⟩⟩



/-- The exact time-dependent co-rotating vector field, defined directly
from the untruncated Hamiltonian, with the fast generator removed. -/
noncomputable def c1HopfCorotatingField (ρ ω τ : ℝ) (E : C1Phase → ℝ) :
    C1Phase → C1Phase :=
  fun z => c1HopfRotatedField (ω*τ/ρ)
    (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField E)) z -
      (ω/ρ) • c1HopfRotationGenerator z

/-- Pointwise additivity of the exact canonical Hamiltonian field. -/
theorem c1_canonical_field_add_at {E N : C1Phase → ℝ} {x : C1Phase}
    (hE : DifferentiableAt ℝ E x) (hN : DifferentiableAt ℝ N x) :
    c1CanonicalHamiltonianField (E + N) x =
      c1CanonicalHamiltonianField E x + c1CanonicalHamiltonianField N x := by
  rw [c1_canonical_field_as_clm (E+N),c1_canonical_field_as_clm E,
    c1_canonical_field_as_clm N]
  change c1CanonicalPoissonCLM (fderiv ℝ (E+N) x) = _
  rw [fderiv_add hE hN,map_add]
  rfl

theorem c1_hopf_corotating_decomposition {ρ : ℝ} (hρ : 0 < ρ)
    (c ω a b d τ : ℝ) {R : C1Phase → ℝ} (z : C1Phase)
    (hR : DifferentiableAt ℝ R
      (c1HopfAnisoScale ρ (c1HopfRotation (ω*τ/ρ) z))) :
    c1HopfCorotatingField ρ ω τ
      ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) z =
      c1HopfSlowModel ρ a b d z +
        c1HopfRotatedField (ω*τ/ρ)
          (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R)) z := by
  let N : C1Phase → ℝ := fun x => eval x (c1HopfModelPoly c ω a b d)
  let θ := ω*τ/ρ
  have hN : DifferentiableAt ℝ N (c1HopfAnisoScale ρ (c1HopfRotation θ z)) :=
    (c1_eval_analytic _ _).differentiableAt
  have hm := c1_hopf_slow_model_corotating hρ θ c ω a b d z
  change c1HopfRotatedField θ (c1HopfSlowPullback ρ
    (c1CanonicalHamiltonianField (N+R))) z -
      (ω/ρ) • c1HopfRotationGenerator z =
        c1HopfSlowModel ρ a b d z +
          c1HopfRotatedField θ (c1HopfSlowPullback ρ (c1CanonicalHamiltonianField R)) z
  unfold c1HopfRotatedField c1HopfSlowPullback at hm ⊢
  rw [c1_canonical_field_add_at hN hR,map_add,map_add]
  rw [←hm]
  abel

set_option maxHeartbeats 2400000 in
/-- A pointwise sum in a neighborhood gives the corresponding Fréchet
derivative sum. This makes the C¹ error estimate a statement about
the exact co-rotating Hamiltonian field itself. -/
theorem c1_hopf_corotating_field_jacobian {ρ : ℝ} (hρ : 0 < ρ)
    (c ω a b d τ : ℝ) {R : C1Phase → ℝ} (z : C1Phase)
    (hR : AnalyticAt ℝ R
      (c1HopfAnisoScale ρ (c1HopfRotation (ω*τ/ρ) z))) :
    fderiv ℝ (c1HopfCorotatingField ρ ω τ
      ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R)) z -
      fderiv ℝ (c1HopfSlowModel ρ a b d) z =
      fderiv ℝ (c1HopfRotatedField (ω*τ/ρ)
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
  have hG : DifferentiableAt ℝ G z := by
    have hs : ContDiff ℝ 1 G := by
      exact (c1_hopf_slow_model_spatial_smooth ρ a b d).of_le (by simp)
    exact (ContDiff.differentiable hs one_ne_zero) z
  have hX : AnalyticAt ℝ (c1CanonicalHamiltonianField R) (P z) := by
    rw [c1_canonical_field_as_clm]
    exact (c1CanonicalPoissonCLM.analyticAt _).comp hR'.fderiv
  have hW : DifferentiableAt ℝ W z := by
    unfold W c1HopfRotatedField c1HopfSlowPullback
    exact ((c1HopfRotation (-(ω*τ/ρ))).comp_hasFDerivAt
      ((c1HopfAnisoSlowInverse ρ).comp_hasFDerivAt
        (hX.differentiableAt.hasFDerivAt.comp z P.hasFDerivAt))).differentiableAt
  change fderiv ℝ F z - fderiv ℝ G z = fderiv ℝ W z
  rw [heq.fderiv_eq (𝕜 := ℝ),fderiv_add hG hW]
  abel

/-- Uniform perturbation estimates for the exact time-dependent
co-rotating Hamiltonian vector field, not just for a truncated model
or for an auxiliary independent remainder equation. -/
theorem c1_hopf_corotating_exact_bounds (c ω a b d : ℝ)
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ τ : ℝ, ∀ y : C1Phase, ‖y‖ ≤ M →
        let E := (fun x => eval x (c1HopfModelPoly c ω a b d)) + R
        ‖c1HopfCorotatingField ρ ω τ E y - c1HopfSlowModel ρ a b d y‖ ≤ C*ρ^2 ∧
        ‖fderiv ℝ (c1HopfCorotatingField ρ ω τ E) y -
          fderiv ℝ (c1HopfSlowModel ρ a b d) y‖ ≤ C*ρ^2 := by
  obtain ⟨C,α,hC,hα,hbounds⟩ := c1_hopf_rotated_slow_remainder_bounds hA hR hM
  obtain ⟨r,hr,hnear⟩ := Metric.eventually_nhds_iff_ball.mp hA.eventually_analyticAt
  have hMp : 0 < 2*M+1 := by linarith
  refine ⟨C,min 1 (min α (r/(2*M+1))),hC,
    lt_min (by norm_num) (lt_min hα (div_pos hr hMp)),?_⟩
  intro ρ hρ hδ τ y hy
  dsimp only
  have hρ₁ := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hd := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hd (min_le_left _ _)
  have hρr := lt_of_lt_of_le hd (min_le_right _ _)
  let θ := ω*τ/ρ
  have hU : ‖c1HopfRotation θ y‖ ≤ 2*M :=
    ((c1HopfRotation θ).le_opNorm y).trans
      (mul_le_mul (c1_hopf_rotation_opNorm θ) hy (norm_nonneg _) (by norm_num))
  have hnorm : ‖c1HopfAnisoScale ρ (c1HopfRotation θ y)‖ < r := by
    calc
      _ ≤ ‖c1HopfAnisoScale ρ‖ * ‖c1HopfRotation θ y‖ :=
        (c1HopfAnisoScale ρ).le_opNorm _
      _ ≤ ρ*(2*M) := mul_le_mul (c1_hopf_aniso_scale_norm hρ hρ₁) hU
        (norm_nonneg _) hρ.le
      _ < r := by
        have h := (lt_div_iff₀ hMp).mp hρr
        nlinarith only [h,hρ]
  have hAa : AnalyticAt ℝ R (c1HopfAnisoScale ρ (c1HopfRotation θ y)) :=
    hnear _ (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm)
  obtain ⟨h1,h2⟩ := hbounds ρ hρ hρα θ y hy
  constructor
  · rw [c1_hopf_corotating_decomposition hρ c ω a b d τ y hAa.differentiableAt]
    simpa only [add_sub_cancel_left] using h1
  · rw [c1_hopf_corotating_field_jacobian hρ c ω a b d τ y hAa]
    exact h2



/-- On any fixed bounded slow-time interval, two existing solutions
with equal initial data stay O(ρ²) apart as long as both remain in the
scaled bounded domain. The constants are independent of the physical
fast frequency ω/ρ. -/
theorem c1_hopf_corotating_flow_compare (c ω a b d : ℝ)
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ f g : ℝ → C1Phase,
        (∀ τ ∈ Set.Icc 0 T, ‖f τ‖ ≤ M ∧ HasDerivAt f
          (c1HopfCorotatingField ρ ω τ
            ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) (f τ)) τ) →
        (∀ τ ∈ Set.Icc 0 T, ‖g τ‖ ≤ M ∧ HasDerivAt g
          (c1HopfSlowModel ρ a b d (g τ)) τ) →
        f 0 = g 0 →
        ∀ τ ∈ Set.Icc 0 T, dist (f τ) (g τ) ≤ C*ρ^2 := by
  obtain ⟨A,α,hAp,hα,hbounds⟩ := c1_hopf_corotating_exact_bounds c ω a b d hA hR hM
  obtain ⟨K,L,hLip⟩ := c1_hopf_slow_model_uniform_lipschitz a b d M
  obtain ⟨D,hD,hgr⟩ := gronwall_equal_initial_uniform (K := K) hT
  refine ⟨(D+1)*A,min 1 α,by positivity,lt_min (by norm_num) hα,?_⟩
  intro ρ hρ hδα f g hf hg hinit τ ht
  have hρ₁ : ρ ≤ 1 := (lt_of_lt_of_le hδα (min_le_left _ _)).le
  have hρα := lt_of_lt_of_le hδα (min_le_right _ _)
  let U := Metric.closedBall (0 : C1Phase) M
  let E := (fun x => eval x (c1HopfModelPoly c ω a b d)) + R
  have hf' (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      f t ∈ U ∧ HasDerivAt f (c1HopfCorotatingField ρ ω t E (f t)) t :=
    ⟨by simpa only [U,Metric.mem_closedBall,dist_zero_right] using (hf t ht).1,
      (hf t ht).2⟩
  have hg' (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      g t ∈ U ∧ HasDerivAt g (c1HopfSlowModel ρ a b d (g t)) t :=
    ⟨by simpa only [U,Metric.mem_closedBall,dist_zero_right] using (hg t ht).1,
      (hg t ht).2⟩
  have hpert (t : ℝ) (_ : t ∈ Set.Icc 0 T) (x : C1Phase) (hx : x ∈ U) :
      ‖c1HopfCorotatingField ρ ω t E x - c1HopfSlowModel ρ a b d x‖ ≤ A*ρ^2 :=
    (hbounds ρ hρ hρα t x (by simpa only [U,Metric.mem_closedBall,dist_zero_right] using hx)).1
  have hcomp := flow_compare_time_dependent (K := K) (δ := 0) (ε := A*ρ^2)
    (hLip ρ hρ.le hρ₁).1 hf' hg' hpert (by rw [hinit,dist_self]) τ ht
  calc
    _ ≤ gronwallBound 0 K (A*ρ^2) τ := hcomp
    _ ≤ D*(A*ρ^2) := hgr _ (by positivity) τ ht
    _ ≤ (D+1)*A*ρ^2 := by nlinarith [mul_nonneg hAp.le (sq_nonneg ρ)]



/-- Inverse of the anisotropic coordinate scaling, without the slow
time factor. -/
noncomputable def c1HopfAnisoInverse (ρ : ℝ) : C1Phase →L[ℝ] C1Phase :=
  c1HopfDiagonal ![ρ⁻¹,ρ⁻¹,(ρ^2)⁻¹,(ρ^2)⁻¹]

theorem c1_hopf_aniso_inverse_left {ρ : ℝ} (hρ : 0 < ρ) (z : C1Phase) :
    c1HopfAnisoInverse ρ (c1HopfAnisoScale ρ z) = z := by
  funext i
  fin_cases i <;> simp [c1HopfAnisoInverse,c1HopfAnisoScale,c1_hopf_diagonal_apply] <;>
    field_simp [hρ.ne']

theorem c1_hopf_aniso_inverse_right {ρ : ℝ} (hρ : 0 < ρ) (z : C1Phase) :
    c1HopfAnisoScale ρ (c1HopfAnisoInverse ρ z) = z := by
  funext i
  fin_cases i <;> simp [c1HopfAnisoInverse,c1HopfAnisoScale,c1_hopf_diagonal_apply] <;>
    field_simp [hρ.ne']

theorem c1_hopf_slow_inverse_time {ρ : ℝ} (hρ : 0 < ρ) (z : C1Phase) :
    c1HopfAnisoInverse ρ (ρ⁻¹ • z) = c1HopfAnisoSlowInverse ρ z := by
  funext i
  fin_cases i <;> simp [c1HopfAnisoInverse,c1HopfAnisoSlowInverse,
    c1_hopf_diagonal_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [hρ.ne'] <;> ring

/-- The actual chain rule for a rotating trajectory. The rotation
generator term is produced by the time derivative of the angle. -/
theorem c1_hopf_rotation_path_deriv {θ : ℝ → ℝ} {z : ℝ → C1Phase}
    {t θ' : ℝ} {z' : C1Phase} (hθ : HasDerivAt θ θ' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => c1HopfRotation (θ s) (z s))
      (θ' • c1HopfRotationGenerator (c1HopfRotation (θ t) (z t)) +
        c1HopfRotation (θ t) z') t := by
  have hcoord (i : Fin 4) : HasDerivAt (fun s => z s i) (z' i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hz
  have hc := hθ.cos
  have hs := hθ.sin
  rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_pi']
  intro i
  rw [ContinuousLinearMap.comp_toSpanSingleton]
  rw [←hasDerivAt_iff_hasFDerivAt]
  fin_cases i
  · convert (hc.mul (hcoord 0)).sub (hs.mul (hcoord 1)) using 1
    · funext s; simp [c1_hopf_rotation_apply]
    · simp [c1HopfRotationGenerator,c1_hopf_rotation_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
  · convert (hs.mul (hcoord 0)).add (hc.mul (hcoord 1)) using 1
    · funext s; simp [c1_hopf_rotation_apply]
    · simp [c1HopfRotationGenerator,c1_hopf_rotation_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
  · convert (hc.mul (hcoord 2)).sub (hs.mul (hcoord 3)) using 1
    · funext s; simp [c1_hopf_rotation_apply]
    · simp [c1HopfRotationGenerator,c1_hopf_rotation_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring
  · convert (hs.mul (hcoord 2)).add (hc.mul (hcoord 3)) using 1
    · funext s; simp [c1_hopf_rotation_apply]
    · simp [c1HopfRotationGenerator,c1_hopf_rotation_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      ring

/-- The co-rotating scaled trajectory is defined from the actual
canonical trajectory by a genuine change of coordinates and time. -/
noncomputable def c1HopfSlowTrajectory (ρ ω : ℝ) (γ : ℝ → C1Phase) :
    ℝ → C1Phase :=
  fun τ => c1HopfRotation (-(ω*τ/ρ)) (c1HopfAnisoInverse ρ (γ (τ/ρ)))

theorem c1_hopf_slow_trajectory_reconstruct {ρ : ℝ} (hρ : 0 < ρ)
    (ω : ℝ) (γ : ℝ → C1Phase) (τ : ℝ) :
    c1HopfAnisoScale ρ
      (c1HopfRotation (ω*τ/ρ) (c1HopfSlowTrajectory ρ ω γ τ)) = γ (τ/ρ) := by
  unfold c1HopfSlowTrajectory
  have h := c1_hopf_rotation_inverse (-(ω*τ/ρ)) (c1HopfAnisoInverse ρ (γ (τ/ρ)))
  rw [neg_neg] at h
  rw [h,c1_hopf_aniso_inverse_right hρ]

/-- Every actual canonical Hamiltonian trajectory satisfies the
time-dependent co-rotating equation in slow time. This is the dynamical
connection needed to apply the uniform O(ρ²) comparison to the real
Hamiltonian, rather than to an independent approximate system. -/
theorem c1_hopf_slow_trajectory_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ)
    (ω : ℝ) {E : C1Phase → ℝ} {γ : ℝ → C1Phase} {τ : ℝ}
    (hγ : HasDerivAt γ (c1CanonicalHamiltonianField E (γ (τ/ρ))) (τ/ρ)) :
    HasDerivAt (c1HopfSlowTrajectory ρ ω γ)
      (c1HopfCorotatingField ρ ω τ E (c1HopfSlowTrajectory ρ ω γ τ)) τ := by
  let z : ℝ → C1Phase := fun s => c1HopfAnisoInverse ρ (γ (s/ρ))
  let θ : ℝ → ℝ := fun s => -(ω*s/ρ)
  have htime : HasDerivAt (fun s : ℝ => s/ρ) ρ⁻¹ τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' τ).mul_const ρ⁻¹
  have hslow : HasDerivAt (fun s => γ (s/ρ))
      (ρ⁻¹ • c1CanonicalHamiltonianField E (γ (τ/ρ))) τ :=
    hγ.scomp τ htime
  have hz : HasDerivAt z
      (c1HopfAnisoSlowInverse ρ (c1CanonicalHamiltonianField E (γ (τ/ρ)))) τ := by
    rw [←c1_hopf_slow_inverse_time hρ]
    exact (c1HopfAnisoInverse ρ).hasFDerivAt.comp_hasDerivAt τ hslow
  have hθ : HasDerivAt θ (-(ω/ρ)) τ := by
    have hθ' : HasDerivAt (fun s : ℝ => (-(ω/ρ))*s) (-(ω/ρ)) τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (-(ω/ρ))
    convert hθ' using 1
    funext s
    dsimp [θ]
    ring
  have h := c1_hopf_rotation_path_deriv hθ hz
  change HasDerivAt (c1HopfSlowTrajectory ρ ω γ) _ τ at h
  apply h.congr_deriv
  unfold c1HopfCorotatingField c1HopfRotatedField c1HopfSlowPullback
  rw [c1_hopf_slow_trajectory_reconstruct hρ]
  change (-(ω/ρ)) • c1HopfRotationGenerator (c1HopfSlowTrajectory ρ ω γ τ) + _ = _
  rw [neg_smul]
  abel



/-- Spatial differential of the angular momentum in canonical
coordinates, evaluated on a velocity. -/
def c1HopfMomentumDifferential (z v : C1Phase) : ℝ :=
  v 0*z 3+z 0*v 3-(v 1*z 2+z 1*v 2)

theorem c1_hopf_momentum_path_deriv {z : ℝ → C1Phase} {v : C1Phase} {t : ℝ}
    (h : HasDerivAt z v t) :
    HasDerivAt (fun s => c1HopfModelMomentum (z s))
      (c1HopfMomentumDifferential (z t) v) t := by
  have hc (i : Fin 4) : HasDerivAt (fun s => z s i) (v i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  exact ((hc 0).mul (hc 3)).sub ((hc 1).mul (hc 2))

theorem c1_hopf_momentum_differential_add (z u v : C1Phase) :
    c1HopfMomentumDifferential z (u+v) =
      c1HopfMomentumDifferential z u+c1HopfMomentumDifferential z v := by
  simp [c1HopfMomentumDifferential,Pi.add_apply]
  ring

theorem c1_hopf_slow_model_preserves_momentum (ρ a b d : ℝ) (z : C1Phase) :
    c1HopfMomentumDifferential z (c1HopfSlowModel ρ a b d z) = 0 := by
  simp [c1HopfMomentumDifferential,c1HopfSlowModel,c1HopfModelRadius,c1HopfModelMomentum]
  ring

/-- The angular momentum derivative depends linearly on the perturbing
velocity, and vanishes for the polynomial slow model. -/
theorem c1_hopf_momentum_differential_bound (z v : C1Phase) :
    |c1HopfMomentumDifferential z v| ≤ 4*‖z‖*‖v‖ := by
  have hz (i : Fin 4) : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
  have hv (i : Fin 4) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  have h (i j : Fin 4) : |z i*v j| ≤ ‖z‖*‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (hz i) (hv j) (abs_nonneg _) (norm_nonneg _)
  unfold c1HopfMomentumDifferential
  calc
    _ ≤ |v 0*z 3+z 0*v 3| + |v 1*z 2+z 1*v 2| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (v 0*z 3+z 0*v 3) (-(v 1*z 2+z 1*v 2))
    _ ≤ (|v 0*z 3| + |z 0*v 3|)+(|v 1*z 2| + |z 1*v 2|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (‖z‖*‖v‖+‖z‖*‖v‖)+(‖z‖*‖v‖+‖z‖*‖v‖) :=
      add_le_add (add_le_add (by simpa only [mul_comm (v 0)] using h 3 0) (h 0 3))
        (add_le_add (by simpa only [mul_comm (v 1)] using h 2 1) (h 1 2))
    _ = _ := by ring

/-- Uniform angular-momentum drift along true co-rotating trajectories.
The bound uses no false conservation assertion for the full remainder. -/
theorem c1_hopf_corotating_momentum_drift (c ω a b d : ℝ)
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ f : ℝ → C1Phase,
        (∀ τ ∈ Set.Icc 0 T, ‖f τ‖ ≤ M ∧ HasDerivAt f
          (c1HopfCorotatingField ρ ω τ
            ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) (f τ)) τ) →
        ∀ τ ∈ Set.Icc 0 T,
          |c1HopfModelMomentum (f τ)-c1HopfModelMomentum (f 0)| ≤ C*ρ^2*τ := by
  obtain ⟨A,α,hAp,hα,hbounds⟩ := c1_hopf_corotating_exact_bounds c ω a b d hA hR hM
  refine ⟨4*(M+1)*A,α,by positivity,hα,?_⟩
  intro ρ hρ hρα f hf τ ht
  let E := (fun x => eval x (c1HopfModelPoly c ω a b d)) + R
  let J := fun t => c1HopfModelMomentum (f t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt J (c1HopfMomentumDifferential (f t)
        (c1HopfCorotatingField ρ ω t E (f t))) t :=
    c1_hopf_momentum_path_deriv (hf t ht).2
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖deriv J t‖ ≤ 4*(M+1)*A*ρ^2 := by
    rw [(hd t ht).deriv,Real.norm_eq_abs]
    let G := c1HopfSlowModel ρ a b d (f t)
    let v := c1HopfCorotatingField ρ ω t E (f t)-G
    have heq : c1HopfCorotatingField ρ ω t E (f t) = G+v := by
      dsimp [v]; abel
    have hv : ‖v‖ ≤ A*ρ^2 := (hbounds ρ hρ hρα t (f t) (hf t ht).1).1
    rw [heq,c1_hopf_momentum_differential_add,
      show c1HopfMomentumDifferential (f t) G = 0 from
        c1_hopf_slow_model_preserves_momentum ρ a b d (f t),zero_add]
    calc
      _ ≤ 4*‖f t‖*‖v‖ := c1_hopf_momentum_differential_bound _ _
      _ ≤ (4*(M+1))*(A*ρ^2) :=
        mul_le_mul (by linarith [(hf t ht).1]) hv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) hb ⟨le_rfl,hT⟩ ht
  simpa only [J,Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using h

theorem c1_hopf_aniso_momentum_scale (ρ : ℝ) (z : C1Phase) :
    c1HopfModelMomentum (c1HopfAnisoScale ρ z) =
      ρ^3*c1HopfModelMomentum z := by
  simp [c1HopfModelMomentum,c1HopfAnisoScale,c1_hopf_diagonal_apply]
  ring

/-- In physical coordinates, j = ρ³ J. Therefore the normalized action
j/ρ⁴ of the thin energy annulus changes by only O(ρ) over bounded slow
time. The exact angular momentum is not asserted to be conserved. -/
theorem c1_hopf_physical_thin_action_drift (c ω a b d : ℝ)
    {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0) (hR : C1ScalarOrder R 6)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ γ : ℝ → C1Phase,
        (∀ τ ∈ Set.Icc 0 T,
          ‖c1HopfSlowTrajectory ρ ω γ τ‖ ≤ M ∧
          HasDerivAt γ (c1CanonicalHamiltonianField
            ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) (γ (τ/ρ))) (τ/ρ)) →
        ∀ τ ∈ Set.Icc 0 T,
          |c1HopfModelMomentum (γ (τ/ρ))/ρ^4-c1HopfModelMomentum (γ 0)/ρ^4|
            ≤ C*ρ*τ := by
  obtain ⟨C,δ,hC,hδ,hb⟩ := c1_hopf_corotating_momentum_drift c ω a b d hA hR hM hT
  refine ⟨C,δ,hC,hδ,?_⟩
  intro ρ hρ hρδ γ hγ τ ht
  let f := c1HopfSlowTrajectory ρ ω γ
  have hf (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖f t‖ ≤ M ∧ HasDerivAt f (c1HopfCorotatingField ρ ω t
        ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) (f t)) t :=
    ⟨(hγ t ht).1,c1_hopf_slow_trajectory_hasDerivAt hρ ω (hγ t ht).2⟩
  have h := hb ρ hρ hρδ f hf τ ht
  have hscale (t : ℝ) : c1HopfModelMomentum (γ (t/ρ)) =
      ρ^3*c1HopfModelMomentum (f t) := by
    rw [←c1_hopf_slow_trajectory_reconstruct hρ ω γ t,c1_hopf_aniso_momentum_scale,
      (c1_hopf_rotation_invariants (ω*t/ρ) (f t)).2]
  have hzero : c1HopfModelMomentum (γ 0) = ρ^3*c1HopfModelMomentum (f 0) := by
    simpa only [zero_div] using hscale 0
  rw [hscale τ,hzero]
  have heq : ρ^3*c1HopfModelMomentum (f τ)/ρ^4-
      ρ^3*c1HopfModelMomentum (f 0)/ρ^4 =
        (c1HopfModelMomentum (f τ)-c1HopfModelMomentum (f 0))/ρ := by
    field_simp [hρ.ne'] <;> ring
  rw [heq,abs_div,abs_of_pos hρ]
  apply (div_le_iff₀ hρ).2
  calc
    _ ≤ C*ρ^2*τ := h
    _ = _ := by ring



/-- Slow reference energy in the rotating frame. It is a genuine
Hamiltonian of the bounded reference field, not an approximate
conserved quantity of the full time-dependent system. -/
noncomputable def c1HopfSlowEnergy (ρ a b d : ℝ) : C1Phase → ℝ :=
  fun z => eval z (c1HopfModelPoly 0 0 a (b*ρ) (d*ρ^2))

def c1HopfModelKinetic (z : C1Phase) : ℝ := z 2^2+z 3^2

theorem c1_hopf_slow_energy_eval (ρ a b d : ℝ) (z : C1Phase) :
    c1HopfSlowEnergy ρ a b d z =
      c1HopfModelKinetic z/2+a*(c1HopfModelRadius z)^2+
        (b*ρ)*c1HopfModelRadius z*c1HopfModelMomentum z+
        (d*ρ^2)*(c1HopfModelMomentum z)^2 := by
  simp [c1HopfSlowEnergy,c1HopfModelPoly,c1HopfStandardQuartic,c1HopfRadialX,
    c1HopfRadialY,c1HopfAngularJ,c1HopfModelRadius,c1HopfModelMomentum,
    c1HopfModelKinetic]
  ring

theorem c1_hopf_slow_model_hamiltonian (ρ a b d : ℝ) (z : C1Phase) :
    c1CanonicalHamiltonianField (c1HopfSlowEnergy ρ a b d) z =
      c1HopfSlowModel ρ a b d z := by
  unfold c1HopfSlowEnergy
  rw [c1_hopf_model_field]
  funext i
  fin_cases i <;> simp [c1HopfSlowModel,c1HopfModelRadius,c1HopfModelMomentum] <;> try ring <;> simp

theorem c1_hopf_momentum_cauchy (z : C1Phase) :
    (c1HopfModelMomentum z)^2 ≤ c1HopfModelRadius z*c1HopfModelKinetic z := by
  unfold c1HopfModelMomentum c1HopfModelRadius c1HopfModelKinetic
  nlinarith [sq_nonneg (z 0*z 2+z 1*z 3)]

/-- The slow reference energy is uniformly coercive on a prescribed
bounded domain, for all sufficiently small positive scales. -/
theorem c1_hopf_slow_energy_coercive {a : ℝ} (ha : 0 < a) (b d : ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ z : C1Phase, ‖z‖ ≤ M →
        (a/2)*(c1HopfModelRadius z)^2+c1HopfModelKinetic z/4 ≤
          c1HopfSlowEnergy ρ a b d z := by
  let K := b^2/(2*a)+|d|
  have hK : 0 ≤ K := by unfold K; positivity
  let δ := 1/(8*K*M^2+1)
  have hden : 0 < 8*K*M^2+1 := by positivity
  refine ⟨δ,div_pos zero_lt_one hden,?_⟩
  intro ρ hρ hρδ z hz
  have hρ' := (lt_div_iff₀ hden).mp hρδ
  have hprod : 0 ≤ ρ*(8*K*M^2) := by positivity
  have hρ1 : ρ ≤ 1 := by linarith only [hρ',hprod]
  have hsq : ρ^2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
  have hnorm (i : Fin 4) : |z i| ≤ M :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i : |z i| ≤ ‖z‖).trans hz
  have hs (i : Fin 4) : z i^2 ≤ M^2 := by
    have h := hnorm i
    nlinarith [(abs_le.mp h).1,(abs_le.mp h).2, sq_nonneg (M-z i),sq_nonneg (M+z i)]
  have hr : c1HopfModelRadius z ≤ 2*M^2 := by
    unfold c1HopfModelRadius
    linarith [hs 0,hs 1]
  have hr0 : 0 ≤ c1HopfModelRadius z := by unfold c1HopfModelRadius; positivity
  have hp0 : 0 ≤ c1HopfModelKinetic z := by unfold c1HopfModelKinetic; positivity
  have hsmall : ((b*ρ)^2/(2*a)+|d*ρ^2|)*c1HopfModelRadius z ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    have heq : (b*ρ)^2/(2*a)+|d| * ρ^2 = ρ^2*K := by
      unfold K
      ring
    rw [heq]
    calc
      _ ≤ (ρ^2*K)*(2*M^2) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ (ρ*K)*(2*M^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hK) (by positivity)
      _ ≤ 1/4 := by nlinarith only [hρ',hρ]
  rw [c1_hopf_slow_energy_eval]
  exact c1_hopf_truncated_reduced_coercive ha hp0 (c1_hopf_momentum_cauchy z) hsmall

theorem c1_hopf_slow_energy_constant (ρ a b d : ℝ) {g : ℝ → C1Phase} {T : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (c1HopfSlowModel ρ a b d (g t)) t) :
    ∀ t ∈ Set.Icc 0 T,
      c1HopfSlowEnergy ρ a b d (g t) = c1HopfSlowEnergy ρ a b d (g 0) := by
  apply c1_canonical_energy_constant_segment
  intro t ht
  refine ⟨(c1_eval_analytic _ _).differentiableAt,?_⟩
  rw [c1_hopf_slow_model_hamiltonian]
  exact hg t ht

/-- A small reference energy and initially interior point keep every
existing reference trajectory strictly inside the prescribed ball.
The proof uses the first energy barrier crossing, not assumed global
boundedness of the slow reference model. -/
theorem c1_hopf_slow_reference_confined {a : ℝ} (ha : 0 < a) (b d : ℝ)
    {M : ℝ} (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∀ (g : ℝ → C1Phase) (T : ℝ), 0 ≤ T →
        ‖g 0‖ < M →
        c1HopfSlowEnergy ρ a b d (g 0) < min ((a/2)*M^4) (M^2/4) →
        (∀ t ∈ Set.Icc 0 T, HasDerivAt g (c1HopfSlowModel ρ a b d (g t)) t) →
        ∀ t ∈ Set.Icc 0 T, ‖g t‖ < M := by
  obtain ⟨δ,hδ,hcoerce⟩ := c1_hopf_slow_energy_coercive ha b d hM.le
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ hρδ g T hT h0 he hg t ht
  by_contra! hbad
  have hc : ContinuousOn (fun s => ‖g s‖) (Set.Icc 0 t) :=
    (show ContinuousOn g (Set.Icc 0 t) from fun s hs =>
      (hg s ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt).norm
  obtain ⟨u,hu,huM⟩ := intermediate_value_Icc ht.1 hc
    (show M ∈ Set.Icc ‖g 0‖ ‖g t‖ from ⟨h0.le,hbad⟩)
  have huT : u ∈ Set.Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
  have hbound := hcoerce ρ hρ hρδ (g u) huM.le
  rw [c1_hopf_slow_energy_constant ρ a b d hg u huT] at hbound
  have hr0 : 0 ≤ c1HopfModelRadius (g u) := by unfold c1HopfModelRadius; positivity
  have hp0 : 0 ≤ c1HopfModelKinetic (g u) := by unfold c1HopfModelKinetic; positivity
  have hr4 : (a/2)*(c1HopfModelRadius (g u))^2 < (a/2)*M^4 := by
    have h := lt_of_lt_of_le he (min_le_left _ _)
    linarith only [h,hbound,hp0]
  have hp2 : c1HopfModelKinetic (g u) < M^2 := by
    have h := lt_of_lt_of_le he (min_le_right _ _)
    nlinarith only [h,hbound,mul_nonneg (show 0 ≤ a/2 by positivity) (sq_nonneg (c1HopfModelRadius (g u)))]
  have hr2 : c1HopfModelRadius (g u) < M^2 := by
    by_contra! hge
    have hs : M^4 ≤ (c1HopfModelRadius (g u))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge)
        (add_nonneg hr0 (sq_nonneg M))]
    exact (not_le_of_gt hr4) (mul_le_mul_of_nonneg_left hs (by positivity))
  have hn : ‖g u‖ < M := by
    apply (pi_norm_lt_iff hM).2
    intro i
    rw [Real.norm_eq_abs]
    have hsq : (g u i)^2 < M^2 := by
      fin_cases i
      · unfold c1HopfModelRadius at hr2
        change (g u 0)^2 < M^2
        linarith only [hr2,sq_nonneg (g u 1)]
      · unfold c1HopfModelRadius at hr2
        change (g u 1)^2 < M^2
        linarith only [hr2,sq_nonneg (g u 0)]
      · unfold c1HopfModelKinetic at hp2
        change (g u 2)^2 < M^2
        linarith only [hp2,sq_nonneg (g u 3)]
      · unfold c1HopfModelKinetic at hp2
        change (g u 3)^2 < M^2
        linarith only [hp2,sq_nonneg (g u 2)]
    by_contra! hge
    have ha := sq_abs (g u i)
    nlinarith [mul_nonneg (sub_nonneg.mpr hge) (add_nonneg (abs_nonneg (g u i)) hM.le)]
  exact (ne_of_lt hn) huM



/-- Bootstrap comparison in the co-rotating frame. Unlike the earlier
conditional local comparison, boundedness of either path throughout the
interval is not an assumption: the reference bound follows from its
Hamiltonian, and the true path bound follows by first-exit comparison.
Existence of the two trajectories on the given interval is still
explicit. -/
theorem c1_hopf_corotating_confined_compare (c ω : ℝ) {a : ℝ} (ha : 0 < a)
    (b d : ℝ) {R : C1Phase → ℝ} (hA : AnalyticAt ℝ R 0)
    (hR : C1ScalarOrder R 6) {B M T : ℝ} (hB : 0 < B)
    (hBM : B < M) (hT : 0 ≤ T) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ f g : ℝ → C1Phase,
        f 0 = g 0 → ‖g 0‖ < B →
        c1HopfSlowEnergy ρ a b d (g 0) < min ((a/2)*B^4) (B^2/4) →
        (∀ t ∈ Set.Icc 0 T, HasDerivAt f
          (c1HopfCorotatingField ρ ω t
            ((fun x => eval x (c1HopfModelPoly c ω a b d)) + R) (f t)) t) →
        (∀ t ∈ Set.Icc 0 T, HasDerivAt g (c1HopfSlowModel ρ a b d (g t)) t) →
        ∀ t ∈ Set.Icc 0 T, ‖f t‖ < M ∧ dist (f t) (g t) ≤ C*ρ^2 := by
  have hM : 0 ≤ M := (hB.trans hBM).le
  obtain ⟨A,α,hAp,hα,hbounds⟩ := c1_hopf_corotating_exact_bounds c ω a b d hA hR hM
  obtain ⟨β,hβ,href⟩ := c1_hopf_slow_reference_confined ha b d hB
  obtain ⟨K,L,hLip⟩ := c1_hopf_slow_model_uniform_lipschitz a b d M
  obtain ⟨D,hD,hgr⟩ := gronwall_equal_initial_uniform (K := K) hT
  let C := (D+1)*A
  have hC : 0 < C := by dsimp [C]; positivity
  let η := (M-B)/(C+1)
  have hη : 0 < η := div_pos (sub_pos.mpr hBM) (by positivity)
  refine ⟨C,min 1 (min α (min β η)),hC,
    lt_min (by norm_num) (lt_min hα (lt_min hβ hη)),?_⟩
  intro ρ hρ hδ f g hinit hg0 henergy hf hg t ht
  have hρ₁ := (lt_of_lt_of_le hδ (min_le_left _ _)).le
  have hd := lt_of_lt_of_le hδ (min_le_right _ _)
  have hρα := lt_of_lt_of_le hd (min_le_left _ _)
  have hd' := lt_of_lt_of_le hd (min_le_right _ _)
  have hρβ := lt_of_lt_of_le hd' (min_le_left _ _)
  have hρη := lt_of_lt_of_le hd' (min_le_right _ _)
  have hsq : ρ^2 ≤ ρ := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)]
  have hsmall : C*ρ^2 < M-B := by
    have hh : ρ*(C+1) < M-B :=
      (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hρη
    exact (mul_le_mul_of_nonneg_left hsq hC.le).trans_lt (by nlinarith only [hh,hρ])
  let E := (fun x => eval x (c1HopfModelPoly c ω a b d)) + R
  have hgB (s : ℝ) (hs : s ∈ Set.Icc 0 T) : ‖g s‖ ≤ B :=
    (href ρ hρ hρβ g T hT hg0 henergy hg s hs).le
  have hpert (s : ℝ) (_ : s ∈ Set.Icc 0 T) (x : C1Phase)
      (hx : x ∈ Metric.closedBall 0 M) :
      ‖c1HopfCorotatingField ρ ω s E x-c1HopfSlowModel ρ a b d x‖ ≤ A*ρ^2 :=
    (hbounds ρ hρ hρα s x (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx)).1
  have hgr' (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      gronwallBound 0 K (A*ρ^2) s ≤ C*ρ^2 :=
    (hgr _ (by positivity) s hs).trans (by dsimp [C]; nlinarith [mul_nonneg hAp.le (sq_nonneg ρ)])
  have hcomp := flow_compare_confined hT hBM (hLip ρ hρ.le hρ₁).1 hf
    (fun s hs => ⟨hgB s hs,hg s hs⟩) hpert hinit
    (fun s hs => (hgr' s hs).trans_lt hsmall) t ht
  exact ⟨hcomp.1,hcomp.2.trans (hgr' t ht)⟩

/-- The physical C1 Hopf chart admits the actual analytic sixth-order
remainder of the explicit model polynomial. The theorem retains the
local symplectic field transport to the exact vortex section. -/
theorem c1_hopf_physical_corotating_normal_form :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let s := c1ReducedTrace k l / 2
      0 < s ∧
      ∃ Θ : C1Phase → C1Phase, Θ 0 = 0 ∧ AnalyticAt ℝ Θ 0 ∧
        fderiv ℝ Θ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Θ z u) (fderiv ℝ Θ z v) = c1SectionTwoForm m u v) ∧
        (∃ f : OpenPartialHomeomorph C1Phase C1Phase,
          (f : C1Phase → C1Phase) = Θ ∧ 0 ∈ f.source ∧ f 0 = 0 ∧ AnalyticAt ℝ f.symm 0) ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm m (L u) (L v) = c1CanonicalTwoForm u v) ∧
          (∀ x : C1Phase, c1PhysicalMatrix k l *ᵥ L x =
            L (c1HopfNormalizedMatrix (Real.sqrt s) *ᵥ x)) ∧
          (let T := Θ ∘ L
           ∀ᶠ x in 𝓝 (0 : C1Phase),
             fderiv ℝ T x (c1CanonicalHamiltonianField (c1SectionEnergy m k l ∘ T) x) =
               c1SectionField m k l (T x)) ∧
          ∃ c a b d : ℝ, 0 < a ∧
            ∃ R : C1Phase → ℝ, AnalyticAt ℝ R 0 ∧ C1ScalarOrder R 6 ∧
              c1SectionEnergy m k l ∘ (Θ ∘ L) =
                (fun x => eval x (c1HopfModelPoly c (Real.sqrt s) a b d)) + R := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,hLsym,hLd,hFlow,
    c,a,b,d,hpos,hrem⟩ := c1_hopf_physical_analytic_standard_normal_form false
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let E := c1SectionEnergy m k l ∘ (Θ ∘ L)
  let N : C1Phase → ℝ := fun x => eval x (c1HopfModelPoly c (Real.sqrt s) a b d)
  let R := E-N
  have hz : CollisionFree (kite k l) := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hLanalytic : AnalyticAt ℝ (fun x : C1Phase => L x) 0 :=
    L.toLinearMap.toContinuousLinearMap.analyticAt 0
  have hΘa' : AnalyticAt ℝ Θ (L 0) := by simpa only [map_zero] using hΘa
  have hΘL : AnalyticAt ℝ (fun x : C1Phase => Θ (L x)) 0 := hΘa'.comp hLanalytic
  have hzero : (Θ ∘ L) 0 = 0 := by simp [hΘ0]
  have hbase : AnalyticAt ℝ (c1SectionEnergy m k l) ((Θ ∘ L) 0) := by
    rw [hzero]
    exact c1_section_energy_analytic_at_kite hz
  have hEa : AnalyticAt ℝ E 0 := hbase.comp hΘL
  have hNa : AnalyticAt ℝ N 0 := c1_eval_analytic _ _
  have hRa : AnalyticAt ℝ R 0 := hEa.sub hNa
  have hR : C1ScalarOrder R 6 := by
    change C1ScalarOrder (fun x => E x - N x) 6
    simpa [E,N,m,s,c1_hopf_model_poly_eval,Function.comp_def] using hrem
  refine ⟨k,l,hk,hl,hwin,hF,hs,Θ,hΘ0,hΘa,hΘd,hΘs,hchart,L,?_,hLd,hFlow,c,a,b,d,hpos,R,hRa,hR,?_⟩
  · exact hLsym
  · change E = N+(E-N)
    abel


end KiteDynamics
