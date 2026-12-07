module

public import C1MultivariateJet
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

namespace KiteDynamics

open Finset Filter Asymptotics MvPolynomial
open scoped Topology Polynomial

noncomputable section

private theorem eval_iterated (P : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun t => P.eval t) = fun t => ((Polynomial.derivative^[n]) P).eval t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext t
    exact ((Polynomial.derivative^[n]) P).deriv

private theorem line_series_poly_eval (p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ)
    (w : Fin 4 → ℝ) (t : ℝ) :
    p.partialSum 5 (t • w) =
      (∑ j ∈ range 5, Polynomial.C (p j fun _ => w) * Polynomial.X ^ j : ℝ[X]).eval t := by
  unfold FormalMultilinearSeries.partialSum
  change _ = Polynomial.evalRingHom t _
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [(p j).map_smul_univ (fun _ => t) (fun _ => w)]
  simp only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul,map_mul,map_pow,
    Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X]
  exact mul_comm _ _

private theorem c1_series_diagonal {m k l : ℝ} (hz : CollisionFree (kite k l))
    {p : FormalMultilinearSeries ℝ (Fin 4 → ℝ) ℝ}
    (hp : HasFPowerSeriesAt (c1SectionEnergy m k l) p 0)
    (w : Fin 4 → ℝ) {n : ℕ} (hn : n < 5) :
    p n (fun _ => w) = eval w (c1EnergyHomogeneous m k l n) := by
  let f : ℝ → ℝ := fun t => c1SectionEnergy m k l (t • w)
  let P : ℝ[X] := ∑ j ∈ range 5, Polynomial.C (p j fun _ => w) * Polynomial.X ^ j
  let S : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
  have hS (t : ℝ) : S t = t • w := rfl
  have hL : Tendsto S (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using S.continuous.tendsto (0:ℝ)
  have h0 := (hp.isBigO_sub_partialSum_pow 5).comp_tendsto hL
  have hb : (fun t : ℝ => ‖S t‖ ^ 5) =O[𝓝 0] fun t => t^5 := by
    refine isBigO_iff.mpr ⟨‖w‖ ^ 5, Eventually.of_forall fun t => ?_⟩
    rw [hS,norm_smul,mul_pow,norm_mul,norm_pow,norm_norm,norm_pow,norm_norm,norm_pow]
    exact le_of_eq (mul_comm _ _)
  have hErr : (fun t => f t - P.eval t) =O[𝓝 0] fun t => t^5 := by
    simpa only [Function.comp_def,hS,zero_add,line_series_poly_eval,f,P] using h0.trans hb
  have hf0 : AnalyticAt ℝ (c1SectionEnergy m k l) (S 0) := by
    simpa only [map_zero] using hp.analyticAt
  have hf : AnalyticAt ℝ f 0 := hf0.comp (S.analyticAt 0)
  have hP : AnalyticAt ℝ (fun t => P.eval t) 0 :=
    AnalyticOnNhd.eval_polynomial P 0 (Set.mem_univ _)
  have hdiff := analytic_iteratedDeriv_zero_of_quarticError (hf.fun_sub hP) hErr hn
  rw [iteratedDeriv_fun_sub hf.contDiffAt hP.contDiffAt,eval_iterated] at hdiff
  change iteratedDeriv n f 0 - ((Polynomial.derivative^[n]) P).eval 0 = 0 at hdiff
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative] at hdiff
  have hc : P.coeff n = p n fun _ => w := by
    simp [P,hn]
  simp only [zero_add] at hdiff
  rw [hc,c1_energy_homogeneous_taylor hz w (show n ≤ 4 by omega)] at hdiff
  simp only [Nat.descFactorial_self,nsmul_eq_mul] at hdiff
  exact (mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) (sub_eq_zero.mp hdiff)).symm

/-- The verified multivariate Taylor jet has a single fifth-order remainder
bound in a neighborhood of the true equilibrium, uniform in the approach
direction (including curved displacements used for normal-form pullbacks). -/
theorem c1_energy_uniform_quartic {m k l : ℝ} (hz : CollisionFree (kite k l)) :
    (fun w : Fin 4 → ℝ => c1SectionEnergy m k l w -
      ∑ j ∈ range 5, eval w (c1EnergyHomogeneous m k l j)) =O[𝓝 0] fun w => ‖w‖^5 := by
  obtain ⟨p,hp⟩ := c1_section_energy_analytic_at_kite (m := m) hz
  have he (w : Fin 4 → ℝ) : p.partialSum 5 w =
      ∑ j ∈ range 5, eval w (c1EnergyHomogeneous m k l j) := by
    exact sum_congr rfl fun _ hj => c1_series_diagonal hz hp w (mem_range.mp hj)
  simpa only [zero_add,he] using hp.isBigO_sub_partialSum_pow 5


/-- The true section energy has its constant, linear and quadratic
Taylor polynomials with a single uniform cubic remainder. -/
theorem c1_energy_uniform_quadratic {m k l : ℝ} (hz : CollisionFree (kite k l)) :
    (fun w : Fin 4 → ℝ => c1SectionEnergy m k l w -
      ∑ j ∈ range 3, eval w (c1EnergyHomogeneous m k l j)) =O[𝓝 0] fun w => ‖w‖^3 := by
  obtain ⟨p,hp⟩ := c1_section_energy_analytic_at_kite (m := m) hz
  have he (w : Fin 4 → ℝ) : p.partialSum 3 w =
      ∑ j ∈ range 3, eval w (c1EnergyHomogeneous m k l j) := by
    exact sum_congr rfl fun j hj => c1_series_diagonal hz hp w (by
      have := mem_range.mp hj
      omega)
  simpa only [zero_add,he] using hp.isBigO_sub_partialSum_pow 3

theorem c1_energy_jet_zero_one {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) :
    eval w (c1EnergyHomogeneous m k l 0) = c1SectionEnergy m k l 0 ∧
    eval w (c1EnergyHomogeneous m k l 1) =
      fderiv ℝ (c1SectionEnergy m k l) 0 w := by
  have hc := c1_energy_homogeneous_taylor (m := m) hz w (n := 0) (by decide)
  have h₁ := c1_energy_homogeneous_taylor (m := m) hz w (n := 1) (by decide)
  let S : ℝ →L[ℝ] (Fin 4 → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight w
  have hS (t : ℝ) : S t = t • w := rfl
  have hw : HasDerivAt (fun t : ℝ => S t) w 0 := by
    have ho : S 1 = w := by rw [hS,one_smul]
    rw [←ho]
    exact (S.hasFDerivAt (x := 0)).hasDerivAt
  have hD := ((c1_section_energy_analytic_at_kite (m := m) hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw
    (show (0 : Fin 4 → ℝ) = S 0 by simp)).deriv
  change deriv (fun t : ℝ => c1SectionEnergy m k l (t • w)) 0 = _ at hD
  refine ⟨?_,?_⟩
  · simpa using hc.symm
  · rw [iteratedDeriv_one,hD] at h₁
    simpa using h₁.symm

/-- A stationary section energy has a quadratic Taylor jet without a
linear term. The estimate is in the actual phase-space norm. -/
theorem c1_energy_stationary_quadratic {m k l : ℝ} (hz : CollisionFree (kite k l))
    (hstat : fderiv ℝ (c1SectionEnergy m k l) 0 = 0) :
    (fun w : Fin 4 → ℝ => c1SectionEnergy m k l w -
      (c1SectionEnergy m k l 0 + eval w (c1EnergyHomogeneous m k l 2)))
      =O[𝓝 0] fun w => ‖w‖^3 := by
  have he (w : Fin 4 → ℝ) :
      (∑ j ∈ range 3, eval w (c1EnergyHomogeneous m k l j)) =
      c1SectionEnergy m k l 0 + eval w (c1EnergyHomogeneous m k l 2) := by
    obtain ⟨h0,h1⟩ := c1_energy_jet_zero_one (m := m) hz w
    rw [hstat,ContinuousLinearMap.zero_apply] at h1
    simp [Finset.sum_range_succ,h0,h1]
  simpa only [he] using c1_energy_uniform_quadratic (m := m) hz


end
end KiteDynamics
