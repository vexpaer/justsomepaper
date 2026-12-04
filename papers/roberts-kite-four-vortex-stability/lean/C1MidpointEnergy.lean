module

public import C1MidpointJet
public import C1UniformEnergyJet
public import C1QuarticNormalForm

@[expose] public section

namespace KiteDynamics

open Finset Filter Asymptotics MvPolynomial
open scoped BigOperators Topology

noncomputable section

abbrev C1ScalarOrder (f : C1Phase → ℝ) (n : ℕ) : Prop :=
  f =O[𝓝 0] fun x => ‖x‖^n

theorem c1_eval_euler {P : C1Poly} {d : ℕ} (h : P.IsHomogeneous (d+1)) (z : C1Phase) :
    eval z P = ((d+1:ℕ) : ℝ)⁻¹ * ∑ i, z i * eval z (pderiv i P) := by
  have e := congrArg (eval z) h.sum_X_mul_pderiv
  simp only [map_sum,map_mul,eval_X,nsmul_eq_mul,map_natCast] at e
  rw [e, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- An exact homogeneous polynomial retains its asymptotic degree on
arbitrary curves or perturbations bounded to first order. -/
theorem c1_eval_homogeneous_order_of_order {P : C1Poly} {d p : ℕ} (h : P.IsHomogeneous d)
    {f : C1Phase → C1Phase} (hf : C1Order f p) :
    C1ScalarOrder (fun x => eval (f x) P) (d*p) := by
  induction d generalizing P with
  | zero =>
    simp_rw [c1_degree_zero_eval h,zero_mul]
    exact isBigO_const_const _ (one_ne_zero : (1:ℝ) ≠ 0) _
  | succ d ih =>
    simp_rw [c1_eval_euler h]
    apply IsBigO.const_mul_left
    apply IsBigO.fun_sum
    intro i _
    have hp : (pderiv i P).IsHomogeneous d := h.pderiv
    exact ((c1_coord_order hf i).mul (ih hp)).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x => by
        change ‖x‖ ^ p * ‖x‖ ^ (d*p) = ‖x‖ ^ ((d+1)*p)
        rw [← pow_add, Nat.add_mul, one_mul, Nat.add_comm p (d*p)])

theorem c1_eval_homogeneous_order {P : C1Poly} {d : ℕ} (h : P.IsHomogeneous d)
    {f : C1Phase → C1Phase} (hf : C1Order f 1) :
    C1ScalarOrder (fun x => eval (f x) P) d := by
  simpa only [mul_one] using c1_eval_homogeneous_order_of_order h hf

theorem c1_eval_diff_euler {P : C1Poly} {d : ℕ} (h : P.IsHomogeneous (d+1))
    (u v : C1Phase) :
    eval u P - eval v P = ((d+1:ℕ) : ℝ)⁻¹ *
      (∑ i, (u i-v i) * eval v (pderiv i P) +
        ∑ i, u i * (eval u (pderiv i P) - eval v (pderiv i P))) := by
  rw [c1_eval_euler h u,c1_eval_euler h v,← mul_sub,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Replacing a first-order argument by one that differs to order q changes
a positive-degree homogeneous polynomial only at order d+q−1. -/
theorem c1_eval_homogeneous_difference_of_order {P : C1Poly} {d p q : ℕ}
    (h : P.IsHomogeneous (d+1)) {f g : C1Phase → C1Phase}
    (hf : C1Order f p) (hg : C1Order g p)
    (hfg : C1Order (fun x => f x-g x) q) :
    C1ScalarOrder (fun x => eval (f x) P-eval (g x) P) (d*p+q) := by
  induction d generalizing P with
  | zero =>
    simp_rw [c1_eval_diff_euler h]
    apply IsBigO.const_mul_left
    refine (IsBigO.fun_sum fun i _ => ?_).add ?_
    · have hp : (pderiv i P).IsHomogeneous 0 := h.pderiv
      simp_rw [c1_degree_zero_eval hp, zero_mul,Nat.zero_add]
      simpa only [Pi.sub_apply,mul_comm _ ((pderiv i P).coeff 0)] using
        (c1_coord_order hfg i).const_mul_left ((pderiv i P).coeff 0)
    · simp_rw [fun i => c1_degree_zero_eval (h.pderiv (i := i)),sub_self,mul_zero,sum_const_zero]
      exact isBigO_zero _ _
  | succ d ih =>
    simp_rw [c1_eval_diff_euler h]
    apply IsBigO.const_mul_left
    refine (IsBigO.fun_sum fun i _ => ?_).add (IsBigO.fun_sum fun i _ => ?_)
    · have hp : (pderiv i P).IsHomogeneous (d+1) := h.pderiv
      have h₂ := c1_eval_homogeneous_order_of_order hp hg
      simpa only [Pi.sub_apply,← pow_add,Nat.add_comm q ((d+1)*p)] using (c1_coord_order hfg i).mul h₂
    · have hp : (pderiv i P).IsHomogeneous (d+1) := h.pderiv
      have h₂ := ih hp
      exact ((c1_coord_order hf i).mul h₂).congr' EventuallyEq.rfl
        (Eventually.of_forall fun x => by
          change ‖x‖ ^ p * ‖x‖ ^ (d*p+q) = ‖x‖ ^ ((d+1)*p+q)
          rw [← pow_add, Nat.add_mul, one_mul]; congr 1; omega)

theorem c1_eval_homogeneous_difference {P : C1Poly} {d q : ℕ}
    (h : P.IsHomogeneous (d+1)) {f g : C1Phase → C1Phase}
    (hf : C1Order f 1) (hg : C1Order g 1)
    (hfg : C1Order (fun x => f x-g x) q) :
    C1ScalarOrder (fun x => eval (f x) P-eval (g x) P) (d+q) := by
  simpa only [mul_one] using c1_eval_homogeneous_difference_of_order h hf hg hfg

/-- Actual rotating equilibrium, hence no linear term in any direction. -/
theorem c1_energy_linear_component_zero {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) (hm : kiteCirculation k l + 3 ≠ 0) :
    c1EnergyHomogeneous (kiteCirculation k l) k l 1 = 0 := by
  obtain ⟨hsep,hp,hω⟩ := c1_rotation_nonzero hk hl
  have hz := kite_collisionFree hsep.ne'
  have hr := rotatingKiteCurveRotatesAt hF hsep.ne' hp.ne' hω.ne'
  apply MvPolynomial.funext
  intro w
  rw [← c1_energy_jet_coeff_eval _ _ _ w (n := 1) (by decide),
    c1_energy_jet4_linear_zero hm hz hr w,map_zero]

/-- A fourth-order error in the coordinates changes a critical analytic
energy only to fifth order. This connects an explicit coordinate jet to
the real nonlinear energy, including curved directions. -/
theorem c1_energy_jet_replacement {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) (hm : kiteCirculation k l + 3 ≠ 0)
    {Φ Ψ : C1Phase → C1Phase} (hΦ₀ : Φ 0 = 0) (hΦ : ContinuousAt Φ 0)
    (hPo : C1Order Φ 1) (hSo : C1Order Ψ 1) (he : C1Order (fun x => Φ x-Ψ x) 4) :
    let m := kiteCirculation k l
    C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
      ∑ j ∈ range 5, eval (Ψ x) (c1EnergyHomogeneous m k l j)) 5 := by
  dsimp only
  let m := kiteCirculation k l
  let H := c1EnergyHomogeneous m k l
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have ht : Tendsto Φ (𝓝 0) (𝓝 0) := by simpa only [hΦ₀] using hΦ.tendsto
  have ho := (c1_energy_uniform_quartic (m := m) hz).comp_tendsto ht
  have hn : (fun x => ‖Φ x‖ ^ 5) =O[𝓝 0] fun x => ‖x‖ ^ 5 := by
    simpa only [pow_one,Pi.pow_apply] using (isBigO_norm_left.mpr hPo).pow 5
  have hA := ho.trans hn
  have hB : C1ScalarOrder (fun x => (∑ j ∈ range 5, eval (Φ x) (H j)) -
      ∑ j ∈ range 5, eval (Ψ x) (H j)) 5 := by
    simp_rw [← sum_sub_distrib]
    apply IsBigO.fun_sum
    intro j hj
    have hh := c1_energy_component_homogeneous m k l j
    have hj' : j < 5 := mem_range.mp hj
    interval_cases j
    · refine (isBigO_zero _ _).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
      exact (sub_eq_zero.mpr ((c1_degree_zero_eval hh (Φ x)).trans
        (c1_degree_zero_eval hh (Ψ x)).symm)).symm
    · refine (isBigO_zero _ _).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
      change (0:ℝ) = eval (Φ x) (H 1) - eval (Ψ x) (H 1)
      rw [show H 1 = 0 from c1_energy_linear_component_zero hk hl hF hm,map_zero,map_zero,sub_zero]
    · exact c1_eval_homogeneous_difference (d := 1) hh hPo hSo he
    · exact (c1_eval_homogeneous_difference (d := 2) hh hPo hSo he).trans
        (c1_norm_power_order 5 6 (by decide))
    · exact (c1_eval_homogeneous_difference (d := 3) hh hPo hSo he).trans
        (c1_norm_power_order 5 7 (by decide))
  have hb := hA.add hB
  exact hb.congr' (Eventually.of_forall fun x => by
    change (_ - _) + (_ - _) = _
    ring) EventuallyEq.rfl

/-- Explicit cubic coordinate polynomial for the actual midpoint change, in
the original four physical coordinates. -/
def c1MidpointCubic (m : ℝ) (χ : C1Poly) (x : C1Phase) : C1Phase :=
  let X := c1PolynomialField m χ
  x + X x + (1/2:ℝ) • fderiv ℝ X x (X x)

/-- On the bounded physical C1 branch there is an exact analytic symplectic
map. The real energy pulled back by it agrees through order four with
the verified energy polynomials evaluated at the explicit cubic jet. -/
theorem c1_midpoint_energy_on_window {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) (hm : kiteCirculation k l + 3 ≠ 0)
    (hm₀ : kiteCirculation k l ≠ 0) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧ c1ReflectionSubst χ = -χ ∧
      c1Bracket m χ (H 2) = H 3 ∧
      ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
        fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ x in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = c1SectionTwoForm m u v) ∧
        C1Order (fun x => Φ x - c1MidpointCubic m χ x) 4 ∧
        C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
          ∑ j ∈ range 5, eval (c1MidpointCubic m χ x) (H j)) 5 := by
  dsimp only
  let m := kiteCirculation k l
  obtain ⟨χ,hχ,hr,h⟩ := c1_cubic_generator_on_window hk hl hF
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  rw [c1_homological_eq_bracket hz hm hm₀] at h
  obtain ⟨Φ,h0,hA,hD,hmid,hS⟩ := c1_midpoint_analytic_symplectic hm hm₀ hχ
  let Ψ := c1MidpointCubic m χ
  have he : C1Order (fun x => Φ x-Ψ x) 4 :=
    c1_midpoint_uniform_third_order hχ h0 hA.differentiableAt hmid
  have hId : C1Order id 1 :=
    isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩
  have hf : C1Order Φ 1 := by
    have aux := hA.differentiableAt.isBigO_sub
    simp only [h0,sub_zero] at aux
    exact aux.trans hId
  have hg : C1Order Ψ 1 := by
    have hsub := hf.sub (he.trans (c1_norm_power_order 1 4 (by decide)))
    exact hsub.congr' (Eventually.of_forall fun x => sub_sub_cancel _ _) EventuallyEq.rfl
  exact ⟨χ,hχ,hr,h,Φ,h0,hA,hD,hS,he,
    c1_energy_jet_replacement hk hl hF hm h0 hA.continuousAt hf hg he⟩


end
end KiteDynamics
