module

public import C1MidpointEnergy

@[expose] public section

namespace KiteDynamics

open Finset Filter Asymptotics MvPolynomial
open scoped BigOperators Topology

noncomputable section

/-- The directional derivative of a polynomial is its gradient pairing. -/
theorem c1_eval_fderiv_apply (P : C1Poly) (x v : C1Phase) :
    fderiv ℝ (fun z => eval z P) x v = ∑ i, eval x (pderiv i P) * v i := by
  rw [(c1_eval_hasFDerivAt P x).fderiv]
  simp [c1DotLinear,c1Coord,smul_eq_mul]

/-- Euler's relation differentiated in a real phase-space direction. -/
theorem c1_eval_fderiv_euler {P : C1Poly} {d : ℕ} (h : P.IsHomogeneous (d+1))
    (x v : C1Phase) :
    fderiv ℝ (fun z => eval z P) x v =
      ((d+1:ℕ) : ℝ)⁻¹ * ∑ i, (eval x (pderiv i P) * v i +
        x i * fderiv ℝ (fun z => eval z (pderiv i P)) x v) := by
  have h₁ (i : Fin 4) :=
    (c1Coord i).hasFDerivAt.mul (c1_eval_hasFDerivAt (pderiv i P) x)
  have h₂ := (HasFDerivAt.sum (u := univ) fun i _ => h₁ i).const_mul
    (((d+1:ℕ) : ℝ)⁻¹)
  have he : (fun z : C1Phase => ((d+1:ℕ) : ℝ)⁻¹ *
      (∑ i, ⇑(c1Coord i) * fun z => eval z (pderiv i P)) z) = fun z => eval z P := by
    funext z
    simpa only [Finset.sum_apply,Pi.mul_apply,c1Coord,ContinuousLinearMap.proj_apply] using (c1_eval_euler h z).symm
  rw [he] at h₂
  rw [h₂.fderiv]
  simp only [_root_.smul_apply,smul_eq_mul,_root_.sum_apply,
    _root_.add_apply,(c1_eval_hasFDerivAt _ x).fderiv,c1Coord,
    ContinuousLinearMap.proj_apply,add_comm]

/-- First-order Taylor remainder for exact polynomial evaluation. -/
def c1EvalRemainder (P : C1Poly) (x v : C1Phase) : ℝ :=
  eval (x+v) P - eval x P - fderiv ℝ (fun z => eval z P) x v

theorem c1_eval_remainder_euler {P : C1Poly} {d : ℕ} (h : P.IsHomogeneous (d+1))
    (x v : C1Phase) :
    c1EvalRemainder P x v =
      ((d+1:ℕ) : ℝ)⁻¹ * ∑ i, (x i * c1EvalRemainder (pderiv i P) x v +
        v i * (eval (x+v) (pderiv i P) - eval x (pderiv i P))) := by
  unfold c1EvalRemainder
  rw [c1_eval_diff_euler h,c1_eval_fderiv_euler h,← mul_sub, ← sum_add_distrib,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem c1_linear_eval_remainder_zero {P : C1Poly} (h : P.IsHomogeneous 1)
    (x v : C1Phase) : c1EvalRemainder P x v = 0 := by
  rw [c1_eval_remainder_euler (d := 0) h]
  simp_rw [c1EvalRemainder, fun i => c1_degree_zero_eval (h.pderiv (i := i))]
  simp

theorem c1_quadratic_eval_remainder {P : C1Poly} (h : P.IsHomogeneous 2)
    (x v : C1Phase) : c1EvalRemainder P x v = eval v P := by
  rw [c1_eval_remainder_euler (d := 1) h, c1_eval_euler (d := 1) h v]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hp : (pderiv i P).IsHomogeneous 1 := h.pderiv
  have he := c1_linear_eval_remainder_zero hp x v
  simp only [c1EvalRemainder,c1_eval_fderiv_apply,fun j =>
    c1_degree_zero_eval (hp.pderiv (i := j)),sub_eq_zero] at he
  rw [c1_linear_eval_remainder_zero hp,mul_zero,zero_add,he,c1_eval_euler (d := 0) hp]
  simp only [Nat.zero_add,Nat.cast_one,inv_one,one_mul,
    fun j => c1_degree_zero_eval (hp.pderiv (i := j)), mul_comm]

/-- Evaluation of the directional derivative tracks the orders of both
its base point and its direction. -/
theorem c1_eval_fderiv_order {P : C1Poly} {d p q : ℕ} (h : P.IsHomogeneous (d+1))
    {f g : C1Phase → C1Phase} (hf : C1Order f p) (hg : C1Order g q) :
    C1ScalarOrder (fun x => fderiv ℝ (fun z => eval z P) (f x) (g x)) (d*p+q) := by
  simp_rw [c1_eval_fderiv_apply]
  apply IsBigO.fun_sum
  intro i _
  simpa only [pow_add] using (c1_eval_homogeneous_order_of_order (show (pderiv i P).IsHomogeneous d by simpa using h.pderiv) hf).mul
    (c1_coord_order hg i)

private theorem id_order : C1Order id 1 :=
  isBigO_iff.mpr ⟨1, Eventually.of_forall fun x => by simp⟩

/-- For a quadratic perturbation of the identity, the remainder after the
linear variation of a cubic energy is uniformly fifth order. -/
theorem c1_cubic_eval_remainder_order {P : C1Poly} (h : P.IsHomogeneous 3)
    {g : C1Phase → C1Phase} (hg : C1Order g 2) :
    C1ScalarOrder (fun x => c1EvalRemainder P x (g x)) 5 := by
  have hh : C1Order (fun x => x+g x) 1 :=
    id_order.add (hg.trans (c1_norm_power_order 1 2 (by decide)))
  simp_rw [c1_eval_remainder_euler (d := 2) h]
  apply IsBigO.const_mul_left
  apply IsBigO.fun_sum
  intro i _
  have hp : (pderiv i P).IsHomogeneous 2 := h.pderiv
  simp_rw [c1_quadratic_eval_remainder hp]
  apply IsBigO.add
  · have he := (c1_coord_order id_order i).mul (c1_eval_homogeneous_order_of_order hp hg)
    exact he.congr' EventuallyEq.rfl (Eventually.of_forall fun x => by
      change ‖x‖ ^ 1 * ‖x‖ ^ (2*2) = ‖x‖ ^ 5
      rw [← pow_add])
  · have hsub : C1Order (fun x => x+g x-id x) 2 := by simpa only [id_eq,add_sub_cancel_left] using hg
    have he := (c1_coord_order hg i).mul (c1_eval_homogeneous_difference hp hh id_order hsub)
    exact he.congr' EventuallyEq.rfl (Eventually.of_forall fun x => by
      change ‖x‖ ^ 2 * ‖x‖ ^ (1+2) = ‖x‖ ^ 5
      rw [← pow_add])

/-- A homogeneous linear polynomial has a constant derivative. -/
theorem c1_linear_eval_fderiv {P : C1Poly} (h : P.IsHomogeneous 1) (x v : C1Phase) :
    fderiv ℝ (fun z => eval z P) x v = eval v P := by
  rw [c1_eval_fderiv_apply, c1_eval_euler (d := 0) h v]
  simp only [fun j => c1_degree_zero_eval (h.pderiv (i := j)),
    Nat.zero_add,Nat.cast_one,inv_one,one_mul,mul_comm]

/-- In the second Lie derivative of a quadratic energy, one term is twice
the energy on the field and the other is its derivative on the acceleration. -/
theorem c1_quadratic_double_bracket_eval {P χ : C1Poly} (h : P.IsHomogeneous 2)
    (m : ℝ) (x : C1Phase) :
    let X := c1PolynomialField m χ
    eval x (c1Bracket m (c1Bracket m P χ) χ) =
      2 * eval (X x) P + fderiv ℝ (fun z => eval z P) x (fderiv ℝ X x (X x)) := by
  dsimp only
  let X := c1PolynomialField m χ
  have hX := (c1_polynomial_field_analytic m χ x).differentiableAt.hasFDerivAt
  have h₁ (i : Fin 4) :=
    ((c1Coord i).hasFDerivAt.comp x hX).mul (c1_eval_hasFDerivAt (pderiv i P) x)
  have h₂ := HasFDerivAt.sum (u := univ) fun i _ => h₁ i
  have he : (∑ i : Fin 4, (⇑(c1Coord i) ∘ X) * fun z => eval z (pderiv i P)) =
      fun z => eval z (c1Bracket m P χ) := by
    funext z
    rw [c1_bracket_eval, c1_eval_fderiv_apply]
    simp only [Finset.sum_apply,Pi.mul_apply,Function.comp_apply,c1Coord,
      ContinuousLinearMap.proj_apply,X,c1PolynomialField,mul_comm]
  rw [he] at h₂
  rw [c1_bracket_eval, h₂.fderiv]
  simp only [_root_.sum_apply,_root_.add_apply,
    _root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,c1Coord,
    ContinuousLinearMap.proj_apply,← (c1_eval_hasFDerivAt _ x).fderiv,
    fun i => c1_linear_eval_fderiv (h.pderiv (i := i)), sum_add_distrib]
  rw [c1_eval_fderiv_apply, c1_eval_euler (d := 1) h (X x)]
  norm_num [X,c1PolynomialField,mul_comm]; ring

set_option maxHeartbeats 800000 in
/-- The midpoint coordinate jet implements the formal Lie correction on real
energy, with a uniform fifth-order remainder. -/
theorem c1_midpoint_cubic_pullback {H₂ H₃ H₄ χ : C1Poly} (m : ℝ)
    (h₂ : H₂.IsHomogeneous 2) (h₃ : H₃.IsHomogeneous 3) (h₄ : H₄.IsHomogeneous 4)
    (hχ : χ.IsHomogeneous 3) (hs : c1Bracket m χ H₂ = H₃) :
    let ψ := c1MidpointCubic m χ
    C1ScalarOrder (fun x => eval (ψ x) H₂ + eval (ψ x) H₃ + eval (ψ x) H₄ -
      (eval x H₂ + eval x (H₄ + C (1/2) * c1Bracket m H₃ χ))) 5 := by
  dsimp only
  let X := c1PolynomialField m χ
  let B (x : C1Phase) := (1/2 : ℝ) • fderiv ℝ X x (X x)
  let δ (x : C1Phase) := X x + B x
  let ψ := c1MidpointCubic m χ
  have hψ (x) : ψ x = x + δ x := by simp only [ψ,c1MidpointCubic,δ,B,X,add_assoc]
  have hx : C1Order X 2 := c1_cubic_field_order hχ id_order
  have hb : C1Order B 3 := by
    exact ((c1_cubic_derivative_order (m := m) hχ id_order hx).const_smul_left
      (1/2 : ℝ)).congr' (Eventually.of_forall fun x => by rfl)
        (Eventually.of_forall fun x => by rfl)
  have hd : C1Order δ 2 := hx.add (hb.trans (c1_norm_power_order 2 3 (by decide)))
  have hy : C1Order ψ 1 := by
    exact (id_order.add (hd.trans (c1_norm_power_order 1 2 (by decide)))).congr'
      (Eventually.of_forall fun x => (hψ x).symm) EventuallyEq.rfl
  have hsub : C1Order (fun x => δ x-X x) 3 := by simpa [δ] using hb
  have he₂ : C1ScalarOrder (fun x => eval (δ x) H₂-eval (X x) H₂) 5 :=
    c1_eval_homogeneous_difference_of_order h₂ hd hx hsub
  have he₃a := c1_cubic_eval_remainder_order h₃ hd
  have he₃b : C1ScalarOrder (fun x => fderiv ℝ (fun z => eval z H₃) x (B x)) 5 :=
    c1_eval_fderiv_order (d := 2) h₃ id_order hb
  have hsub' : C1Order (fun x => ψ x-id x) 2 := by
    simp only [hψ,id_eq,add_sub_cancel_left]; exact hd
  have he₄ : C1ScalarOrder (fun x => eval (ψ x) H₄ - eval x H₄) 5 :=
    c1_eval_homogeneous_difference (d := 3) h₄ hy id_order hsub'
  have hc : c1Bracket m H₂ χ = -H₃ := by rw [c1_bracket_antisym m H₂ χ,hs]
  have hbb : c1Bracket m (c1Bracket m H₂ χ) χ = -c1Bracket m H₃ χ := by
    rw [hc,c1_bracket_neg_left]
  refine (((he₂.add he₃a).add he₃b).add he₄).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change _ = eval (ψ x) H₂ + eval (ψ x) H₃ + eval (ψ x) H₄ - _
  have q := c1_quadratic_eval_remainder h₂ x (δ x)
  unfold c1EvalRemainder at q
  have b₂ := c1_bracket_eval m H₂ χ x
  have b₃ := c1_bracket_eval m H₃ χ x
  have dbl := c1_quadratic_double_bracket_eval (χ := χ) h₂ m x
  change eval x (c1Bracket m H₂ χ) = fderiv ℝ (fun z => eval z H₂) x (X x) at b₂
  change eval x (c1Bracket m H₃ χ) = fderiv ℝ (fun z => eval z H₃) x (X x) at b₃
  rw [hc,map_neg] at b₂
  rw [hbb,map_neg] at dbl
  simp only [c1EvalRemainder,hψ, map_add,map_mul,eval_C]
  simp only [δ, map_add] at q ⊢
  simp only [B,map_smul,smul_eq_mul] at q
  change -eval x (c1Bracket m H₃ χ) = 2 * eval (X x) H₂ +
    fderiv ℝ (fun z => eval z H₂) x (fderiv ℝ X x (X x)) at dbl
  simp only [map_smul,smul_eq_mul,B]
  linarith only [q,b₂,b₃,dbl]

/-- The exact analytic symplectic coordinate change removes the entire cubic
energy and realizes the formal quartic as the true energy's quartic term. -/
theorem c1_midpoint_quartic_on_window {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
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
        C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
          (eval x (H 0) + eval x (H 2) +
            eval x (H 4 + C (1/2) * c1Bracket m (H 3) χ))) 5 := by
  dsimp only
  let m := kiteCirculation k l
  let H := c1EnergyHomogeneous m k l
  obtain ⟨χ,hχ,hr,hb,Φ,h0,ha,hd,hs,_,he⟩ := c1_midpoint_energy_on_window hk hl hF hm hm₀
  let ψ := c1MidpointCubic m χ
  have hc := c1_midpoint_cubic_pullback m (c1_energy_component_homogeneous m k l 2)
    (c1_energy_component_homogeneous m k l 3) (c1_energy_component_homogeneous m k l 4) hχ hb
  refine ⟨χ,hχ,hr,hb,Φ,h0,ha,hd,hs,(he.add hc).congr' (Eventually.of_forall fun x => ?_)
    EventuallyEq.rfl⟩
  change (c1SectionEnergy m k l (Φ x) - ∑ j ∈ range 5, eval (ψ x) (H j)) + _ = _
  simp only [sum_range_succ,sum_range_zero,zero_add, show H 1 = 0 from
    c1_energy_linear_component_zero hk hl hF hm,map_zero,add_zero]
  change (_ - (eval (ψ x) (H 0) + _ + _ + _)) +
    (eval (ψ x) (H 2) + eval (ψ x) (H 3) + eval (ψ x) (H 4) - _) = _
  rw [show eval (ψ x) (H 0) = eval x (H 0) by
    rw [c1_degree_zero_eval (c1_energy_component_homogeneous m k l 0) (ψ x),
      c1_degree_zero_eval (c1_energy_component_homogeneous m k l 0) x]]
  ring

end
end KiteDynamics
