module

public import C1MultivariateJet
public import C1SectionGeometry
public import C1PhysicalSpectrum
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

namespace KiteDynamics

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

/-- Reflection sign on a coordinate in the order x, X, y, Y. -/
def c1ReflectionSign (i : Fin 4) : ℝ := if i.val < 2 then -1 else 1

theorem c1_reflection_sign_mul_self (i : Fin 4) :
    c1ReflectionSign i * c1ReflectionSign i = 1 := by
  unfold c1ReflectionSign
  split <;> norm_num

theorem c1_reflection_eval_coord (w : Fin 4 → ℝ) (i : Fin 4) :
    c1HorizontalReflection w i = c1ReflectionSign i * w i := by
  fin_cases i <;> norm_num [c1HorizontalReflection,c1ReflectionSign]

private theorem reflection_C (a : ℝ) : c1ReflectionSubst (C a) = C a := by
  simp [c1ReflectionSubst]

theorem c1_reflection_subst_X (i : Fin 4) :
    c1ReflectionSubst (X i) = C (c1ReflectionSign i) * X i := by
  fin_cases i <;> norm_num [c1ReflectionSubst,c1ReflectionSign]

/-- Differentiation with respect to a reflected coordinate picks up its sign. -/
theorem c1_reflection_pderiv (P : C1Poly) (i : Fin 4) :
    pderiv i (c1ReflectionSubst P) =
      C (c1ReflectionSign i) * c1ReflectionSubst (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [reflection_C]
  | add P Q hP hQ => simp [hP,hQ,mul_add]
  | mul_X P j hP =>
    rw [map_mul,pderiv_mul,hP,c1_reflection_subst_X,pderiv_C_mul,pderiv_mul,map_add,
      map_mul,map_mul,c1_reflection_subst_X]
    by_cases h : j = i
    · subst j
      rw [pderiv_X_self,map_one,mul_one,mul_one]
      ring
    · simp only [pderiv_X_of_ne h,map_zero,mul_zero,add_zero]
      ring

/-- The linearized field coordinate, written as a homogeneous linear polynomial. -/
def c1LinearRow (A : Fin 4 → Fin 4 → ℝ) (i : Fin 4) : C1Poly :=
  ∑ j, C (A i j) * X j

theorem c1_linear_row_eval (A : Fin 4 → Fin 4 → ℝ) (i : Fin 4) (w : Fin 4 → ℝ) :
    eval w (c1LinearRow A i) = ∑ j, A i j * w j := by
  simp [c1LinearRow]

/-- The cubic homological operator `D P(z) · A z` of the linearized dynamics. -/
def c1Homological (A : Fin 4 → Fin 4 → ℝ) (P : C1Poly) : C1Poly :=
  ∑ i, pderiv i P * c1LinearRow A i

theorem c1_homological_homogeneous (A : Fin 4 → Fin 4 → ℝ) {P : C1Poly}
    {n : ℕ} (hn : 0 < n) (hP : P.IsHomogeneous n) :
    (c1Homological A P).IsHomogeneous n := by
  unfold c1Homological
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hr : (c1LinearRow A i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  simpa only [Nat.sub_add_cancel hn] using (hP.pderiv (i := i)).mul hr

/-- One column of the homological matrix: take `e_i` copies and replace one
factor of `X_i` by `A_ij X_j`. The zero-coefficient case handles `e_i=0`. -/
theorem c1_homological_monomial (A : Fin 4 → Fin 4 → ℝ) (e : Fin 4 →₀ ℕ) (a : ℝ) :
    c1Homological A (monomial e a) =
      ∑ i : Fin 4, ∑ j : Fin 4, monomial (e - Finsupp.single i 1 + Finsupp.single j 1)
        (a * (e i : ℝ) * A i j) := by
  simp only [c1Homological,c1LinearRow,pderiv_monomial,mul_sum,X,
    C_apply,monomial_mul_monomial,zero_add,mul_one]

/-- On the actual Jacobian both reflection-diagonal blocks vanish. -/
theorem c1_physical_matrix_reflection {k l : ℝ} (hz : CollisionFree (kite k l))
    (i j : Fin 4) :
    c1PhysicalMatrix k l i j * c1ReflectionSign j =
      -(c1ReflectionSign i * c1PhysicalMatrix k l i j) := by
  let A := c1PhysicalMatrix k l
  have hSlope (i j : Fin 4) :
      A i j = c1SectionSlope (kiteCirculation k l) k l (c1Basis j) i :=
    (c1_physical_matrix_eq k l hz i j).trans (c1_section_slope_eq_eval k l i j).symm
  have H (i j : Fin 2) :
      A (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) = 0 ∧
      A (Fin.natAdd 2 i) (Fin.natAdd 2 j) = 0 := by
    simpa only [hSlope] using c1_section_slope_diagonal_blocks (kiteCirculation k l) k l i j
  have h00 : A 0 0 = 0 := (H 0 0).1
  have h01 : A 0 1 = 0 := (H 0 1).1
  have h10 : A 1 0 = 0 := (H 1 0).1
  have h11 : A 1 1 = 0 := (H 1 1).1
  have h22 : A 2 2 = 0 := (H 0 0).2
  have h23 : A 2 3 = 0 := (H 0 1).2
  have h32 : A 3 2 = 0 := (H 1 0).2
  have h33 : A 3 3 = 0 := (H 1 1).2
  change A i j * c1ReflectionSign j = -(c1ReflectionSign i * A i j)
  fin_cases i <;> fin_cases j <;>
    norm_num [c1ReflectionSign,h00,h01,h10,h11,h22,h23,h32,h33]

/-- The polynomial rows of the actual linearization change reflection sign. -/
theorem c1_linear_row_reflection (A : Fin 4 → Fin 4 → ℝ)
    (hA : ∀ i j, A i j * c1ReflectionSign j = -(c1ReflectionSign i * A i j))
    (i : Fin 4) :
    c1ReflectionSubst (c1LinearRow A i) = -(C (c1ReflectionSign i) * c1LinearRow A i) := by
  simp only [c1LinearRow,map_sum,map_mul,reflection_C,c1_reflection_subst_X,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,← map_mul,hA,map_neg,map_mul,neg_mul,mul_assoc]

/-- The homological operator on the real C1 linearization reverses parity. -/
theorem c1_homological_reflection {k l : ℝ} (hz : CollisionFree (kite k l)) (P : C1Poly) :
    c1ReflectionSubst (c1Homological (c1PhysicalMatrix k l) P) =
      -c1Homological (c1PhysicalMatrix k l) (c1ReflectionSubst P) := by
  simp only [c1Homological,map_sum,map_mul,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [c1_linear_row_reflection _ (c1_physical_matrix_reflection hz),c1_reflection_pderiv]
  ring

/-- An odd homogeneous cubic generator gives an even cubic under the
homological operator of the real vortex dynamics. -/
theorem c1_homological_of_odd_cubic {k l : ℝ} (hz : CollisionFree (kite k l))
    {P : C1Poly} (hdeg : P.IsHomogeneous 3) (hodd : c1ReflectionSubst P = -P) :
    let Q := c1Homological (c1PhysicalMatrix k l) P
    Q.IsHomogeneous 3 ∧ c1ReflectionSubst Q = Q := by
  dsimp only
  refine ⟨c1_homological_homogeneous _ (by decide) hdeg, ?_⟩
  rw [c1_homological_reflection hz,hodd]
  simp [c1Homological,sum_neg_distrib]

/-- Match the polynomial's linear row to the actual Fréchet derivative, not
just the four directional derivatives. -/
theorem c1_homological_eval {k l : ℝ} (hz : CollisionFree (kite k l))
    (P : C1Poly) (w : Fin 4 → ℝ) :
    eval w (c1Homological (c1PhysicalMatrix k l) P) =
      ∑ i, eval w (pderiv i P) * fderiv ℝ (c1SectionField (kiteCirculation k l) k l) 0 w i := by
  have hw : w = ∑ j : Fin 4, w j • c1Basis j := by
    funext i
    simp [c1Basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [c1Homological,map_sum,map_mul,c1_linear_row_eval]
  refine sum_congr rfl fun i _ => congrArg (fun z => eval w (pderiv i P) * z) ?_
  conv_rhs => rw [hw]
  simp [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c1_section_fderiv_matrix hz,mul_comm]

theorem c1_homological_add (A : Fin 4 → Fin 4 → ℝ) (P Q : C1Poly) :
    c1Homological A (P + Q) = c1Homological A P + c1Homological A Q := by
  simp only [c1Homological,map_add,add_mul,sum_add_distrib]

theorem c1_homological_C_mul (A : Fin 4 → Fin 4 → ℝ) (a : ℝ) (P : C1Poly) :
    c1Homological A (C a * P) = C a * c1Homological A P := by
  simp only [c1Homological,pderiv_C_mul,mul_sum,mul_assoc]

theorem c1_homological_sub (A : Fin 4 → Fin 4 → ℝ) (P Q : C1Poly) :
    c1Homological A (P - Q) = c1Homological A P - c1Homological A Q := by
  simp only [c1Homological,map_sub,sub_mul,sum_sub_distrib]

theorem c1_reflection_involutive (P : C1Poly) :
    c1ReflectionSubst (c1ReflectionSubst P) = P := by
  ext e
  rw [c1_reflection_subst_coeff,c1_reflection_subst_coeff,← mul_assoc,← mul_pow]
  norm_num

/-- Project to the odd horizontal monomials. -/
def c1OddPart (P : C1Poly) : C1Poly :=
  C (1/2) * (P - c1ReflectionSubst P)

theorem c1_odd_part_reflection (P : C1Poly) :
    c1ReflectionSubst (c1OddPart P) = -c1OddPart P := by
  rw [c1OddPart,map_mul,reflection_C,map_sub,c1_reflection_involutive]
  ring

theorem c1_reflection_homogeneous {P : C1Poly} {n : ℕ} (h : P.IsHomogeneous n) :
    (c1ReflectionSubst P).IsHomogeneous n := by
  intro e he
  rw [c1_reflection_subst_coeff] at he
  exact h (right_ne_zero_of_mul he)

/-- Any cubic solution for the physical energy can be replaced by an odd
cubic solution, so the odd-to-even reduction loses no possible solution. -/
theorem c1_cubic_solve_odd_of_any {k l : ℝ} (hz : CollisionFree (kite k l))
    {P : C1Poly} (hP : P.IsHomogeneous 3)
    (hSolve : c1Homological (c1PhysicalMatrix k l) P =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3) :
    (c1OddPart P).IsHomogeneous 3 ∧ c1ReflectionSubst (c1OddPart P) = -c1OddPart P ∧
      c1Homological (c1PhysicalMatrix k l) (c1OddPart P) =
        c1EnergyHomogeneous (kiteCirculation k l) k l 3 := by
  let H := c1EnergyHomogeneous (kiteCirculation k l) k l 3
  have hr : c1ReflectionSubst H = H := MvPolynomial.funext fun w => by
    rw [c1_reflection_subst_eval]
    exact c1_energy_homogeneous_reflection hz w (by decide)
  have hs := c1_homological_reflection hz P
  rw [hSolve] at hs
  change c1ReflectionSubst H = _ at hs
  rw [hr] at hs
  refine ⟨(hP.sub (c1_reflection_homogeneous hP)).C_mul _, c1_odd_part_reflection P, ?_⟩
  change c1Homological _ (c1OddPart P) = H
  rw [c1OddPart,c1_homological_C_mul,c1_homological_sub,hSolve,← neg_eq_iff_eq_neg.mpr hs]
  rw [show c1EnergyHomogeneous (kiteCirculation k l) k l 3 = H from rfl]
  rw [sub_neg_eq_add, ← two_mul]
  rw [← mul_assoc, ← map_ofNat C (2 : ℕ), ← map_mul]
  norm_num

end
end KiteDynamics
