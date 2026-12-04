module

public import C1SectionGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace KiteDynamics

open Finset Filter
open scoped Topology

noncomputable section

private theorem sqrt_analytic_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hlog : AnalyticAt ℝ (fun y => Real.log y * (1/2 : ℝ)) x :=
    (analyticAt_log hx).mul analyticAt_const
  apply (analyticAt_rexp.comp hlog).congr
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hy, Function.comp_apply]

/-- The polynomial inside the horizontal half-width square root. -/
theorem c1_section_radicand_analytic (m k l : ℝ) (p : Fin 4 → ℝ) :
    AnalyticAt ℝ (c1SectionRadicand m k l) p := by
  have h (i : Fin 4) : AnalyticAt ℝ (fun z : Fin 4 → ℝ => z i) p :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt p
  have C (a : ℝ) : AnalyticAt ℝ (fun _ : Fin 4 → ℝ => a) p := analyticAt_const
  have hy := (C (-k)).add (h 2)
  have hY := (C l).add (h 3)
  have hS' := (((C ((m+2)/(m+3))).mul (((h 0).pow 2).add (hy.pow 2))).add
    ((C (2*(-m/(m+3)))).mul (((h 0).mul (h 1)).add (hy.mul hY)))).add
      ((C (3*m/(m+3))).mul (((h 1).pow 2).add (hY.pow 2)))
  exact (C 1).sub ((hS'.sub (C _)).div_const (c := 2))

/-- Analyticity of the reduced lift on the strictly positive sheet, not
merely differentiability of its coordinate equations. -/
theorem c1_section_lift_analytic {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) : AnalyticAt ℝ (c1SectionLift m k l) p := by
  have hq : AnalyticAt ℝ (fun z => Real.sqrt (c1SectionRadicand m k l z)) p :=
    (sqrt_analytic_pos hp).comp (c1_section_radicand_analytic m k l p)
  have h (i : Fin 4) : AnalyticAt ℝ (fun z : Fin 4 → ℝ => z i) p :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt p
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · change AnalyticAt ℝ (fun z => (-Real.sqrt (c1SectionRadicand m k l z), (0 : ℝ))) p
    exact hq.neg.prod analyticAt_const
  · change AnalyticAt ℝ (fun z => (Real.sqrt (c1SectionRadicand m k l z), (0 : ℝ))) p
    exact hq.prod analyticAt_const
  · change AnalyticAt ℝ (fun z : Fin 4 → ℝ => (z 0, -k+z 2)) p
    exact (h 0).prod (analyticAt_const.add (h 2))
  · change AnalyticAt ℝ (fun z : Fin 4 → ℝ => (z 1, l+z 3)) p
    exact (h 1).prod (analyticAt_const.add (h 3))

/-- Actual restricted logarithmic energy in the coordinates of the
Hamiltonian reduction; no coefficient computation is assumed. -/
def c1SectionEnergy (m k l : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  hamiltonian (fourCirculations m) (c1SectionLift m k l p)

theorem c1_section_energy_analytic {m k l : ℝ} {p : Fin 4 → ℝ}
    (hp : 0 < c1SectionRadicand m k l p) (hz : CollisionFree (c1SectionLift m k l p)) :
    AnalyticAt ℝ (c1SectionEnergy m k l) p := by
  let L := c1SectionLift m k l
  have hL := c1_section_lift_analytic hp
  have hpair (i j : Fin 4) : AnalyticAt ℝ (fun z => Real.log (distanceSq (L z) i j)) p := by
    by_cases h : i = j
    · subst j
      have e : (fun z => Real.log (distanceSq (L z) i i)) = fun _ => (0:ℝ) := by
        funext z
        simp [distanceSq]
      rw [e]
      exact analyticAt_const
    have hD : AnalyticAt ℝ (fun z => distanceSq (L z) i j) p := by
      have hx (r : Fin 4) : AnalyticAt ℝ (fun z => (L z r).1) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp (analyticAt_pi_iff.mp hL r)
      have hy (r : Fin 4) : AnalyticAt ℝ (fun z => (L z r).2) p :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp (analyticAt_pi_iff.mp hL r)
      exact (((hx i).sub (hx j)).pow 2).add (((hy i).sub (hy j)).pow 2)
    refine (analyticAt_log ?_).comp hD
    unfold distanceSq
    have he : L p i ≠ L p j := fun e => h (hz e)
    obtain hX | hY :
        (L p i).1 ≠ (L p j).1 ∨ (L p i).2 ≠ (L p j).2 := by
      by_cases ex : (L p i).1 = (L p j).1
      · exact Or.inr (fun ey => he (Prod.ext ex ey))
      · exact Or.inl ex
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hX)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hY))
  unfold c1SectionEnergy hamiltonian
  have hsum : AnalyticAt ℝ
      (fun z => ∑ i, ∑ j, fourCirculations m i * fourCirculations m j *
        Real.log (distanceSq (L z) i j)) p := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact analyticAt_const.mul (hpair i j)
  exact analyticAt_const.mul hsum

theorem c1_section_energy_analytic_at_kite {m k l : ℝ} (hz : CollisionFree (kite k l)) :
    AnalyticAt ℝ (c1SectionEnergy m k l) 0 := by
  apply c1_section_energy_analytic (by simp)
  simpa using hz

end
end KiteDynamics
