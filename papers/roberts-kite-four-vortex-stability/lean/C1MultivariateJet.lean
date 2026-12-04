module

public import C1QuarticJet
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace KiteDynamics

open Finset
open MvPolynomial

noncomputable section

abbrev C1Poly := MvPolynomial (Fin 4) ℝ

def c1RadDeltaMV (m k l : ℝ) : C1Poly :=
  let x := X 0
  let u := X 1
  let y := C (-k)+X 2
  let v := C l+X 3
  let a := (m+2)/(m+3)
  let b := -m/(m+3)
  let c := 3*m/(m+3)
  C (-1/2) * (C a*(x^2+y^2) + C (2*b)*(x*u+y*v) + C c*(u^2+v^2) -
    C (gaugeImpulseShape a b c 0 0 (-k) l))

def c1WidthMV (m k l : ℝ) : C1Poly :=
  let A := c1RadDeltaMV m k l
  C 1 + C (1/2)*A - C (1/8)*A^2 + C (1/16)*A^3 - C (5/128)*A^4

def c1PositionMV (m k l : ℝ) : Fin 4 → C1Poly × C1Poly :=
  let Q := c1WidthMV m k l
  ![(-Q,0),(Q,0),(X 0,C (-k)+X 2),
    (X 1,C l+X 3)]

def c1DistanceMV (m k l : ℝ) (i j : Fin 4) : C1Poly :=
  let A := c1PositionMV m k l i
  let B := c1PositionMV m k l j
  (A.1-B.1)^2+(A.2-B.2)^2

def c1LogDistanceMV (m k l : ℝ) (i j : Fin 4) : C1Poly :=
  if i = j then 0 else
    let d := distanceSq (kite k l) i j
    let B := C d⁻¹ * (c1DistanceMV m k l i j-C d)
    C (Real.log d) + B - C (1/2)* B^2 + C (1/3)* B^3 - C (1/4)* B^4

def c1RawEnergyMV (m k l : ℝ) : C1Poly :=
  C (-(1/4)) * ∑ i, ∑ j, C (fourCirculations m i * fourCirculations m j) *
    c1LogDistanceMV m k l i j

/-- Substitute the physical direction `xᵢ = wᵢ t` into the multivariate
energy polynomial. -/
def c1LineSubst (w : Fin 4 → ℝ) : C1Poly →+* Polynomial ℝ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) * Polynomial.X)

private theorem c1_lineSubs_C (w : Fin 4 → ℝ) (a : ℝ) :
    c1LineSubst w (C a) = Polynomial.C a := eval₂Hom_C _ _ _

private theorem c1_lineSubs_X (w : Fin 4 → ℝ) (i : Fin 4) :
    c1LineSubst w (X i) = Polynomial.C (w i)*Polynomial.X := eval₂Hom_X' _ _ _

private theorem c1_lineSubs_rad (m k l : ℝ) (w : Fin 4 → ℝ) :
    c1LineSubst w (c1RadDeltaMV m k l) = c1RadDeltaPoly m k l w := by
  simp only [c1RadDeltaMV,c1RadDeltaPoly,c1LineSubst,map_add,map_mul,map_sub,map_pow,
    eval₂Hom_X',eval₂Hom_C]

private theorem c1_lineSubs_width (m k l : ℝ) (w : Fin 4 → ℝ) :
    c1LineSubst w (c1WidthMV m k l) = c1WidthPoly m k l w := by
  simp only [c1WidthMV,c1WidthPoly,map_add,map_mul,map_sub,map_pow,c1_lineSubs_rad,c1_lineSubs_C]

private theorem c1_lineSubs_pos (m k l : ℝ) (w : Fin 4 → ℝ) (i : Fin 4) :
    (c1LineSubst w (c1PositionMV m k l i).1, c1LineSubst w (c1PositionMV m k l i).2) =
      c1PositionPoly m k l w i := by
  fin_cases i <;> simp [c1PositionMV,c1PositionPoly,c1_lineSubs_width,c1_lineSubs_X,c1_lineSubs_C]

private theorem c1_lineSubs_dist (m k l : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) :
    c1LineSubst w (c1DistanceMV m k l i j) = c1DistancePoly m k l w i j := by
  have hx (r : Fin 4) : c1LineSubst w (c1PositionMV m k l r).1 =
      (c1PositionPoly m k l w r).1 := congrArg Prod.fst (c1_lineSubs_pos m k l w r)
  have hy (r : Fin 4) : c1LineSubst w (c1PositionMV m k l r).2 =
      (c1PositionPoly m k l w r).2 := congrArg Prod.snd (c1_lineSubs_pos m k l w r)
  simp only [c1DistanceMV,c1DistancePoly,map_add,map_pow,map_sub,hx,hy]

private theorem c1_lineSubs_log (m k l : ℝ) (w : Fin 4 → ℝ) (i j : Fin 4) :
    c1LineSubst w (c1LogDistanceMV m k l i j) = c1LogDistancePoly m k l w i j := by
  by_cases h : i = j
  · simp [c1LogDistanceMV,c1LogDistancePoly,h]
  simp only [c1LogDistanceMV,c1LogDistancePoly,ite_eq_right h,map_add,map_mul,map_sub,
    map_pow,c1_lineSubs_dist,c1_lineSubs_C]

theorem c1_line_subst_energy (m k l : ℝ) (w : Fin 4 → ℝ) :
    c1LineSubst w (c1RawEnergyMV m k l) = c1RawEnergyPoly m k l w := by
  simp only [c1RawEnergyMV,c1RawEnergyPoly,map_mul,map_sum,c1_lineSubs_log,c1_lineSubs_C]

/-- Each multivariate monomial specializes to one term of exactly its total
degree in the directional polynomial. -/
theorem c1_line_subst_monomial (w : Fin 4 → ℝ) (e : Fin 4 →₀ ℕ) (c : ℝ) :
    c1LineSubst w (monomial e c) =
      Polynomial.C (eval w (monomial e c)) * Polynomial.X ^ e.degree := by
  rw [c1LineSubst,eval₂Hom_monomial,eval_monomial,Finsupp.degree_apply]
  simp only [Finsupp.prod,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_mul,map_prod,map_pow]
  ring

theorem c1_line_subst_coeff (w : Fin 4 → ℝ) (P : C1Poly) (n : ℕ) :
    (c1LineSubst w P).coeff n = eval w (homogeneousComponent n P) := by
  have hp : (c1LineSubst w P).coeff n =
      ∑ e ∈ P.support, if n = e.degree then eval w (monomial e (P.coeff e)) else 0 := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum,Polynomial.finsetSum_coeff,c1_line_subst_monomial,Polynomial.coeff_C_mul_X_pow]
  rw [hp,homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  simp only [eq_comm (a := n)]

/-- The homogeneous energy component of total degree `n`. In particular
the second, third and fourth components are the inputs of the normal form. -/
def c1EnergyHomogeneous (m k l : ℝ) (n : ℕ) : C1Poly :=
  homogeneousComponent n (c1RawEnergyMV m k l)

theorem c1_energy_component_homogeneous (m k l : ℝ) (n : ℕ) :
    (c1EnergyHomogeneous m k l n).IsHomogeneous n :=
  homogeneousComponent_isHomogeneous _ _

theorem c1_energy_jet_coeff_eval (m k l : ℝ) (w : Fin 4 → ℝ) {n : ℕ} (hn : n ≤ 4) :
    (c1EnergyJet4 m k l w).coeff n = eval w (c1EnergyHomogeneous m k l n) := by
  rw [c1EnergyJet4,Polynomial.modByMonic_eq_sub_mul_div,Polynomial.coeff_sub,
    mul_comm (Polynomial.X^5),Polynomial.coeff_mul_X_pow',ite_eq_right (show ¬5 ≤ n by omega),
    sub_zero,← c1_line_subst_energy,c1_line_subst_coeff]
  rfl

/-- A single multivariate polynomial at each degree gives the directional
Taylor coefficient of the physical C1 Hamiltonian in every direction. -/
theorem c1_energy_homogeneous_taylor {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) {n : ℕ} (hn : n ≤ 4) :
    iteratedDeriv n (fun t : ℝ => c1SectionEnergy m k l (t • w)) 0 =
      (n.factorial : ℝ) * eval w (c1EnergyHomogeneous m k l n) := by
  rw [c1_energy_jet4_coeff hz w hn,c1_energy_jet_coeff_eval m k l w hn]


/-- Reflection across the vertical axis on the four shape coordinates. -/
def c1HorizontalReflection (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p 0,-p 1,p 2,p 3]

private def c1SwapBase : Fin 4 ≃ Fin 4 := Equiv.swap 0 1

private theorem c1_radicand_reflection (m k l : ℝ) (p : Fin 4 → ℝ) :
    c1SectionRadicand m k l (c1HorizontalReflection p) =
      c1SectionRadicand m k l p := by
  simp [c1SectionRadicand,gaugeImpulseShape,c1HorizontalReflection]

private theorem c1_lift_reflection (m k l : ℝ) (p : Fin 4 → ℝ) (i : Fin 4) :
    c1SectionLift m k l (c1HorizontalReflection p) i =
      (-(c1SectionLift m k l p (c1SwapBase i)).1,
        (c1SectionLift m k l p (c1SwapBase i)).2) := by
  let Q := fun p' => Real.sqrt (c1SectionRadicand m k l p')
  have hq : Q (c1HorizontalReflection p) = Q p :=
    congrArg Real.sqrt (c1_radicand_reflection m k l p)
  change gaugeChart (Q (c1HorizontalReflection p)) _ _ _ _ i =
    (-(gaugeChart (Q p) (p 0) (p 1) (-k+p 2) (l+p 3) (c1SwapBase i)).1,
      (gaugeChart (Q p) (p 0) (p 1) (-k+p 2) (l+p 3) (c1SwapBase i)).2)
  rw [hq]
  fin_cases i <;> simp [c1HorizontalReflection,gaugeChart,c1SwapBase,Equiv.swap_apply_def]

private theorem c1_circulation_swap_base (m : ℝ) (i : Fin 4) :
    fourCirculations m (c1SwapBase i) = fourCirculations m i := by
  fin_cases i <;> simp [fourCirculations,c1SwapBase,Equiv.swap_apply_def]

/-- The actual reduced energy is invariant under simultaneous reversal of
the horizontal shape coordinates, not just its truncated formula. -/
theorem c1_energy_reflection (m k l : ℝ) (p : Fin 4 → ℝ) :
    c1SectionEnergy m k l (c1HorizontalReflection p) = c1SectionEnergy m k l p := by
  have hD (i j : Fin 4) :
      distanceSq (c1SectionLift m k l (c1HorizontalReflection p)) i j =
        distanceSq (c1SectionLift m k l p) (c1SwapBase i) (c1SwapBase j) := by
    unfold distanceSq
    rw [c1_lift_reflection,c1_lift_reflection]
    ring
  unfold c1SectionEnergy hamiltonian
  simp_rw [hD]
  let f (i j : Fin 4) := fourCirculations m i * fourCirculations m j *
    Real.log (distanceSq (c1SectionLift m k l p) i j)
  have h (i j : Fin 4) : fourCirculations m i * fourCirculations m j *
      Real.log (distanceSq (c1SectionLift m k l p) (c1SwapBase i) (c1SwapBase j)) =
      f (c1SwapBase i) (c1SwapBase j) := by
    simp only [f,c1_circulation_swap_base]
  simp_rw [h,Equiv.sum_comp c1SwapBase]
  change -(1/4 : ℝ) * (∑ i, (fun x => ∑ j, f x j) (c1SwapBase i)) =
    -(1/4 : ℝ) * ∑ i, (fun x => ∑ j, f x j) i
  exact congrArg (fun a : ℝ => -(1/4)*a) (Equiv.sum_comp c1SwapBase (fun x => ∑ j, f x j))

theorem c1_energy_homogeneous_reflection {m k l : ℝ} (hz : CollisionFree (kite k l))
    (w : Fin 4 → ℝ) {n : ℕ} (hn : n ≤ 4) :
    eval (c1HorizontalReflection w) (c1EnergyHomogeneous m k l n) =
      eval w (c1EnergyHomogeneous m k l n) := by
  have he : (fun t : ℝ => c1SectionEnergy m k l (t • c1HorizontalReflection w)) =
      (fun t : ℝ => c1SectionEnergy m k l (t • w)) := by
    funext t
    have hs : t • c1HorizontalReflection w = c1HorizontalReflection (t • w) := by
      funext i
      fin_cases i <;> simp [c1HorizontalReflection,smul_eq_mul]
    rw [hs,c1_energy_reflection]
  have h₁ := c1_energy_homogeneous_taylor (m := m) hz (c1HorizontalReflection w) hn
  have h₂ := c1_energy_homogeneous_taylor (m := m) hz w hn
  rw [he,h₂] at h₁
  exact (mul_left_cancel₀ (by positivity : (n.factorial:ℝ) ≠ 0) h₁).symm


private def c1ReflectionSubst : C1Poly →+* C1Poly :=
  eval₂Hom C ![-X 0,-X 1,X 2,X 3]

private theorem c1_reflection_subst_eval (w : Fin 4 → ℝ) (P : C1Poly) :
    eval w (c1ReflectionSubst P) = eval (c1HorizontalReflection w) P := by
  unfold c1ReflectionSubst
  rw [map_eval₂Hom]
  have hC : (eval w).comp C = RingHom.id ℝ := by ext r; simp
  have hv : (fun i : Fin 4 => eval w (![-X 0,-X 1,X 2,X 3] i)) =
      c1HorizontalReflection w := by
    funext i
    fin_cases i <;> simp [c1HorizontalReflection]
  rw [hC,hv]
  rfl

private theorem c1_reflection_subst_monomial (e : Fin 4 →₀ ℕ) (a : ℝ) :
    c1ReflectionSubst (monomial e a) = monomial e ((-1:ℝ)^(e 0+e 1)*a) := by
  rw [c1ReflectionSubst,eval₂Hom_monomial,monomial_eq,Finsupp.prod_fintype,Finsupp.prod_fintype]
  · have h₁ : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
    have h₂ : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
    have h₃ : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
    let V : Fin 4 → C1Poly := ![-X 0,-X 1,X 2,X 3]
    have hV₀ : V 0 = -X 0 := rfl
    have hV₁ : V 1 = -X 1 := rfl
    have hV₂ : V 2 = X 2 := rfl
    have hV₃ : V 3 = X 3 := rfl
    change C a * (∏ i, V i ^ e i) = _
    simp only [Fin.prod_univ_succ,h₁,h₂,h₃,hV₀,hV₁,hV₂,hV₃,map_mul,map_pow,map_neg,
      map_one,pow_add]
    rw [show -X (0:Fin 4) = (-1 : C1Poly)*X 0 by simp,
      show -X (1:Fin 4) = (-1 : C1Poly)*X 1 by simp]
    simp only [mul_pow]
    ring
  · intro i
    exact pow_zero _
  · intro i
    exact pow_zero _

private theorem c1_reflection_subst_coeff (P : C1Poly) (e : Fin 4 →₀ ℕ) :
    (c1ReflectionSubst P).coeff e = (-1:ℝ)^(e 0+e 1)*P.coeff e := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,coeff_sum,c1_reflection_subst_monomial,coeff_monomial,Finset.sum_ite_eq']
  split_ifs with he
  · rfl
  · rw [notMem_support_iff.mp he,mul_zero]

/-- The actual homogeneous energy has no monomial with odd total exponent
in the two horizontal coordinates. In degree three this proves the parity
restriction used in the smaller cubic homological equation. -/
theorem c1_energy_odd_horizontal_coeff_zero {m k l : ℝ} (hz : CollisionFree (kite k l))
    {n : ℕ} (hn : n ≤ 4) (e : Fin 4 →₀ ℕ) (he : Odd (e 0+e 1)) :
    (c1EnergyHomogeneous m k l n).coeff e = 0 := by
  let P := c1EnergyHomogeneous m k l n
  have h : c1ReflectionSubst P = P := MvPolynomial.funext fun w => by
    rw [c1_reflection_subst_eval]
    exact c1_energy_homogeneous_reflection hz w hn
  have hh := congrArg (fun Q : C1Poly => Q.coeff e) h
  rw [c1_reflection_subst_coeff,he.neg_one_pow,neg_one_mul] at hh
  linarith

end
end KiteDynamics
