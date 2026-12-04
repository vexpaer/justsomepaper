module

public import C1Poisson
public import C1Homological
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace KiteDynamics

open Finset MvPolynomial
open scoped BigOperators Topology

noncomputable section

abbrev C1Phase := Fin 4 → ℝ

def c1Coord (i : Fin 4) : C1Phase →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

def c1DotLinear (g : C1Phase) : C1Phase →L[ℝ] ℝ :=
  ∑ i : Fin 4, g i • c1Coord i

private theorem dotLinear_apply (g w : C1Phase) : c1DotLinear g w = ∑ i, g i*w i := by
  simp [c1DotLinear,c1Coord,smul_eq_mul]

private theorem basis_apply (i j : Fin 4) :
    (Pi.single i (1:ℝ) : C1Phase) j = if i = j then 1 else 0 := by
  simp [Pi.single_apply,eq_comm]

/-- Fréchet derivative of evaluation of a multivariate polynomial over the reals. -/
theorem c1_eval_hasFDerivAt (P : C1Poly) (w : C1Phase) :
    HasFDerivAt (fun z => eval z P)
      (c1DotLinear (fun i => eval w (pderiv i P))) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [c1DotLinear] using (hasFDerivAt_const a w)
  | add P Q hP hQ =>
    convert hP.add hQ using 1
    · funext z; simp
    · ext v
      simp [dotLinear_apply,add_mul,sum_add_distrib]
  | mul_X P j hP =>
    convert hP.mul (c1Coord j).hasFDerivAt using 1
    · funext z; simp [c1Coord,Pi.mul_apply]
    · ext v
      simp only [_root_.add_apply, _root_.smul_apply,
        smul_eq_mul, dotLinear_apply, pderiv_mul, map_add, map_mul, eval_X,
        add_mul, sum_add_distrib]
      simp_rw [mul_right_comm _ (w j) (_ : ℝ), ← sum_mul]
      have h (i : Fin 4) : eval w (pderiv i (X j)) = if i = j then 1 else 0 := by
        by_cases e : i = j
        · subst i
          simp
        · simp [e,pderiv_X_of_ne (Ne.symm e)]
      simp only [h, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq',
        mem_univ, ite_true, c1Coord, ContinuousLinearMap.proj_apply]
      ring

theorem c1_eval_pderiv (P : C1Poly) (w : C1Phase) (i : Fin 4) :
    fderiv ℝ (fun z => eval z P) w (Pi.single i 1) = eval w (pderiv i P) := by
  rw [(c1_eval_hasFDerivAt P w).fderiv, dotLinear_apply]
  simp [basis_apply, mul_ite]

private theorem hessian_coord {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : C1Phase) (i : Fin 4) :
    c1EnergyHessian m k l 0 w i =
      fderiv ℝ (fderiv ℝ (c1SectionEnergy m k l)) 0 w (Pi.single i 1) := by
  have h := (c1_section_energy_analytic_at_kite (m := m) hz).fderiv.differentiableAt.hasFDerivAt
  have hg := (c1_gradient_analytic (m := m) (k := k) (l := l) (p := 0) (by simp) (by simpa using hz)).differentiableAt.hasFDerivAt
  have a := (c1Coord i).hasFDerivAt.comp 0 hg
  have b := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1:ℝ))).hasFDerivAt.comp 0 h
  change HasFDerivAt (fun z => c1EnergyGradient m k l z i) _ 0 at a
  change HasFDerivAt (fun z => c1EnergyGradient m k l z i) _ 0 at b
  exact DFunLike.congr_fun (a.unique b) w

def c1HessianForm (m k l : ℝ) (u v : C1Phase) : ℝ :=
  c1DotLinear v (c1EnergyHessian m k l 0 u)

theorem c1_energy_hessian_symm {m k l : ℝ} (hz : CollisionFree (kite k l))
    (u v : C1Phase) : c1HessianForm m k l u v = c1HessianForm m k l v u := by
  let H := c1EnergyHessian m k l 0
  let D := fderiv ℝ (fderiv ℝ (c1SectionEnergy m k l)) 0
  have aux (x y : C1Phase) : c1HessianForm m k l x y = D x y := by
    change c1DotLinear y (H x) = _
    rw [dotLinear_apply]
    have hy : y = ∑ i : Fin 4, y i • Pi.single i (1:ℝ) := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis_apply]
    conv_rhs => rw [hy]
    simp only [map_sum,map_smul,smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [H,D,hessian_coord hz]
  rw [aux,aux]
  exact ((c1_section_energy_analytic_at_kite hz).contDiffAt
    (n := ⊤)).isSymmSndFDerivAt (by simp) u v

/-- The polynomial quadratic energy has the actual restricted-energy Hessian
as its gradient, not only the correct diagonal evaluations. -/
theorem c1_quadratic_pderiv {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : C1Phase) (i : Fin 4) :
    eval w (pderiv i (c1EnergyHomogeneous m k l 2)) = c1EnergyHessian m k l 0 w i := by
  let H := c1EnergyHessian m k l 0
  let Q := c1EnergyHomogeneous m k l 2
  have hF : HasFDerivAt (fun z : C1Phase => ∑ j, H z j * z j)
      (∑ j : Fin 4, ((H w j) • c1Coord j + (w j) • (c1Coord j).comp H)) w := by
    have hj (j : Fin 4) : HasFDerivAt (fun z : C1Phase => H z j * z j)
        (H w j • c1Coord j + w j • (c1Coord j).comp H) w :=
      ((c1Coord j).hasFDerivAt.comp w H.hasFDerivAt).mul (c1Coord j).hasFDerivAt
    have hh := HasFDerivAt.sum (u := univ) (fun j _ => hj j)
    have heq : (∑ j : Fin 4, (fun z : C1Phase => H z j * z j)) =
        (fun z : C1Phase => ∑ j : Fin 4, H z j * z j) := by
      funext z
      exact Finset.sum_apply z _ _
    rw [heq] at hh
    exact hh
  have e : (fun z : C1Phase => ∑ j, H z j * z j) = fun z => 2 * eval z Q :=
    funext (c1_hessian_quadratic_energy hz)
  rw [e] at hF
  have he := (c1_eval_hasFDerivAt Q w).const_mul (2:ℝ)
  have eq := DFunLike.congr_fun (hF.unique he) (Pi.single i 1 : C1Phase)
  have sym : (∑ j : Fin 4, w j * H (Pi.single i 1) j) = H w i := by
    have s := c1_energy_hessian_symm (m := m) hz (Pi.single i 1) w
    simpa [c1HessianForm,dotLinear_apply,H,basis_apply,mul_ite,mul_comm] using s
  simp only [_root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    c1Coord, ContinuousLinearMap.proj_apply, sum_add_distrib, dotLinear_apply] at eq
  rw [sym] at eq
  simp [basis_apply,mul_ite] at eq
  change eval w (pderiv i Q) = H w i
  linarith

/-- The reduced polynomial Poisson bracket with convention
`{P,Q} = DP · X_Q`, where `Ω(X_Q,·) = dQ`. -/
def c1Bracket (m : ℝ) (P Q : C1Poly) : C1Poly :=
  let g := fun i => pderiv i Q
  let V : Fin 4 → C1Poly :=
    ![C (3/2)*g 2+C (1/2)*g 3, C (1/2)*g 2+C (m⁻¹+1/2)*g 3,
      -(C (3/2)*g 0+C (1/2)*g 1), -(C (1/2)*g 0+C (m⁻¹+1/2)*g 1)]
  ∑ i, pderiv i P * V i

/-- Real evaluation of the bracket is the actual differential on the
Hamiltonian vector formed by the polynomial's gradient. -/
theorem c1_bracket_eval (m : ℝ) (P Q : C1Poly) (w : C1Phase) :
    eval w (c1Bracket m P Q) =
      fderiv ℝ (fun z => eval z P) w (c1Poisson m (fun i => eval w (pderiv i Q))) := by
  rw [(c1_eval_hasFDerivAt P w).fderiv, dotLinear_apply]
  simp only [c1Bracket,map_sum,map_mul]
  refine sum_congr rfl fun i _ => ?_
  fin_cases i <;> simp [c1Poisson]

/-- The polynomial Hamiltonian field in the actual reduced coordinates. -/
def c1PolynomialField (m : ℝ) (Q : C1Poly) (w : C1Phase) : C1Phase :=
  c1Poisson m (fun i => eval w (pderiv i Q))

theorem c1_polynomial_field_contract {m : ℝ} (hm : m+3 ≠ 0) (hm₀ : m ≠ 0)
    (Q : C1Poly) (w v : C1Phase) :
    c1SectionTwoForm m (c1PolynomialField m Q w) v =
      fderiv ℝ (fun z => eval z Q) w v := by
  rw [c1PolynomialField,c1_poisson_contract hm hm₀,
    (c1_eval_hasFDerivAt Q w).fderiv,dotLinear_apply]

/-- Along an actual integral curve of a polynomial Hamiltonian field,
the instantaneous derivative is the verified bracket. -/
theorem c1_eval_deriv_along_field {m : ℝ} {Q : C1Poly}
    {γ : ℝ → C1Phase} {t : ℝ}
    (hγ : HasDerivAt γ (c1PolynomialField m Q (γ t)) t) (P : C1Poly) :
    HasDerivAt (fun s => eval (γ s) P) (eval (γ t) (c1Bracket m P Q)) t := by
  rw [c1_bracket_eval,(c1_eval_hasFDerivAt P (γ t)).fderiv]
  exact (c1_eval_hasFDerivAt P (γ t)).comp_hasDerivAt t hγ

set_option maxHeartbeats 800000 in
/-- The second time derivative on any local real integral curve is the
double bracket, with the same convention as the first derivative. -/
theorem c1_eval_second_deriv_along_field {m : ℝ} {Q : C1Poly}
    {γ : ℝ → C1Phase} {t : ℝ}
    (hγ : ∀ᶠ s in nhds t, HasDerivAt γ (c1PolynomialField m Q (γ s)) s) (P : C1Poly) :
    HasDerivAt (deriv fun s => eval (γ s) P)
      (eval (γ t) (c1Bracket m (c1Bracket m P Q) Q)) t := by
  have he : (deriv fun s => eval (γ s) P) =ᶠ[nhds t]
      fun s => eval (γ s) (c1Bracket m P Q) :=
    hγ.mono (fun s hs => (c1_eval_deriv_along_field (m := m) (Q := Q) (γ := γ)
      (t := s) hs P).deriv)
  have ht : HasDerivAt γ (c1PolynomialField m Q (γ t)) t := hγ.self_of_nhds
  exact (c1_eval_deriv_along_field (m := m) (Q := Q) (γ := γ) (t := t) ht
    (c1Bracket m P Q)).congr_of_eventuallyEq he

/-- A homogeneous cubic generator has a precisely quadratic real field. -/
theorem c1_cubic_field_scale (m : ℝ) {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    (s : ℝ) (w : C1Phase) :
    c1PolynomialField m Q (s • w) = s^2 • c1PolynomialField m Q w := by
  have hg : (fun i => eval (s • w) (pderiv i Q)) =
      s^2 • (fun i => eval w (pderiv i Q)) := by
    funext i
    exact (hQ.pderiv (i := i)).eval_smul s w
  unfold c1PolynomialField
  rw [hg,← c1_poisson_linear_apply,← c1_poisson_linear_apply,map_smul]

/-- A real integral curve of a cubic generator rescales from starting point
`w` to starting point `s • w` by `γₛ(t) = s • γ(s*t)`. -/
theorem c1_cubic_field_rescale_deriv {m : ℝ} {Q : C1Poly} (hQ : Q.IsHomogeneous 3)
    {γ : ℝ → C1Phase} (s t : ℝ)
    (hγ : HasDerivAt γ (c1PolynomialField m Q (γ (s*t))) (s*t)) :
    HasDerivAt (fun u => s • γ (s*u))
      (c1PolynomialField m Q (s • γ (s*t))) t := by
  have hL : HasDerivAt (fun u : ℝ => s*u) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc := (hγ.scomp t hL).const_smul s
  rw [c1_cubic_field_scale m hQ,pow_two,← smul_smul]
  exact hc

theorem c1_bracket_antisym (m : ℝ) (P Q : C1Poly) :
    c1Bracket m P Q = -c1Bracket m Q P := by
  simp only [c1Bracket,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero]
  norm_num [Fin.succ]
  ring

theorem c1_bracket_homogeneous {m : ℝ} {P Q : C1Poly} {d e : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous e) :
    (c1Bracket m P Q).IsHomogeneous ((d-1)+(e-1)) := by
  unfold c1Bracket
  refine IsHomogeneous.sum _ _ _ fun i _ => (hP.pderiv (i := i)).mul ?_
  have hb (a : ℝ) (j : Fin 4) : (C a * pderiv j Q).IsHomogeneous (e-1) := by
    simpa using (isHomogeneous_C (σ := Fin 4) a).mul (hQ.pderiv (i := j))
  fin_cases i
  · exact (hb _ _).add (hb _ _)
  · exact (hb _ _).add (hb _ _)
  · exact ((hb _ _).add (hb _ _)).neg
  · exact ((hb _ _).add (hb _ _)).neg

/-- On the physical C1 section the polynomial homological operator is
exactly the Hamiltonian bracket with the genuine quadratic energy. -/
theorem c1_homological_eq_bracket {k l : ℝ} (hz : CollisionFree (kite k l))
    (hm : kiteCirculation k l + 3 ≠ 0) (hm₀ : kiteCirculation k l ≠ 0) (P : C1Poly) :
    c1Homological (c1PhysicalMatrix k l) P =
      c1Bracket (kiteCirculation k l) P (c1EnergyHomogeneous (kiteCirculation k l) k l 2) := by
  apply MvPolynomial.funext
  intro w
  rw [c1_homological_eval hz,c1_bracket_eval,(c1_eval_hasFDerivAt P w).fderiv,
    dotLinear_apply,c1_section_jacobian_poisson_hessian hm hm₀ hz]
  simp only [ContinuousLinearMap.comp_apply,c1_poisson_linear_apply,c1_quadratic_pderiv hz]

end
end KiteDynamics
