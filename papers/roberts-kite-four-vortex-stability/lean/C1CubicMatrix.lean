module

public import C1Homological

@[expose] public section

namespace KiteDynamics

open MvPolynomial Finset
open scoped BigOperators

/-- All exponent vectors of degree three with the specified horizontal parity.
The finite search is over four exponents in 0,1,2,3. -/
def c1CubicIndices (p : Bool) : Finset (Fin 4 → Fin 4) :=
  univ.filter fun e => (∑ i, (e i).val) = 3 ∧ ((e 0).val+(e 1).val) % 2 = p.toNat

set_option maxHeartbeats 1000000 in
theorem c1_cubic_card :
    (c1CubicIndices false).card = 10 ∧ (c1CubicIndices true).card = 10 := by
  decide

noncomputable section

def c1CubicExponent (a : Fin 4 → Fin 4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

private theorem exp_apply (a : Fin 4 → Fin 4) (i : Fin 4) :
    c1CubicExponent a i = (a i).val := by
  exact congrFun ((Finsupp.equivFunOnFinite : (Fin 4 →₀ ℕ) ≃ (Fin 4 → ℕ)).apply_symm_apply
    (fun j => (a j).val)) i

private theorem cubic_degree {p : Bool} {a : Fin 4 → Fin 4} (ha : a ∈ c1CubicIndices p) :
    (c1CubicExponent a).degree = 3 := by
  have hn := (mem_filter.mp ha).2.1
  rw [Finsupp.degree_apply]
  change Finsupp.sum (c1CubicExponent a) (fun _ (n : ℕ) => n) = 3
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa only [exp_apply] using hn

private theorem cubic_odd {a : Fin 4 → Fin 4} (ha : a ∈ c1CubicIndices true) :
    Odd (c1CubicExponent a 0+c1CubicExponent a 1) := by
  rw [Nat.odd_iff,exp_apply,exp_apply]
  exact (mem_filter.mp ha).2.2

private theorem even_coeff_zero {P : C1Poly} (hP : c1ReflectionSubst P = P)
    (e : Fin 4 →₀ ℕ) (h : Odd (e 0+e 1)) : P.coeff e = 0 := by
  have hc := congrArg (fun Q : C1Poly => Q.coeff e) hP
  rw [c1_reflection_subst_coeff,h.neg_one_pow,neg_one_mul] at hc
  linarith

private theorem exponent_in_cubics {P : C1Poly} (hP : P.IsHomogeneous 3)
    {e : Fin 4 →₀ ℕ} (he : e ∈ P.support) {p : Bool} (hp : (e 0+e 1) % 2 = p.toNat) :
    ∃ a ∈ c1CubicIndices p, c1CubicExponent a = e := by
  have hn := hP.degree_eq_sum_deg_support he
  change 3 = Finsupp.sum e (fun _ (n : ℕ) => n) at hn
  rw [Finsupp.sum_fintype _ _ (by simp)] at hn
  have hb (i : Fin 4) : e i < 4 := by
    have h := single_le_sum (f := fun j => e j) (fun j _ => Nat.zero_le (e j)) (mem_univ i)
    omega
  let a (i : Fin 4) : Fin 4 := ⟨e i, hb i⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _, hn.symm,hp⟩,?_⟩
  ext i
  exact exp_apply a i

/-- Even cubic polynomial equality reduces to the ten indexed coefficients. -/
theorem c1_even_cubic_ext {P Q : C1Poly} (hP : P.IsHomogeneous 3) (hQ : Q.IsHomogeneous 3)
    (rP : c1ReflectionSubst P = P) (rQ : c1ReflectionSubst Q = Q)
    (h : ∀ a ∈ c1CubicIndices false, P.coeff (c1CubicExponent a) = Q.coeff (c1CubicExponent a)) :
    P = Q := by
  ext e
  by_cases hOdd : Odd (e 0+e 1)
  · rw [even_coeff_zero rP e hOdd,even_coeff_zero rQ e hOdd]
  have hp : (e 0+e 1) % 2 = false.toNat := Nat.not_odd_iff.mp hOdd
  by_cases he : e ∈ P.support
  · obtain ⟨a,ha,rfl⟩ := exponent_in_cubics hP he hp
    exact h a ha
  by_cases he' : e ∈ Q.support
  · obtain ⟨a,ha,rfl⟩ := exponent_in_cubics hQ he' hp
    exact h a ha
  rw [notMem_support_iff.mp he,notMem_support_iff.mp he']

/-- Candidate generator built from the ten odd cubic coefficients. -/
def c1CubicGenerator (x : (Fin 4 → Fin 4) → ℝ) : C1Poly :=
  ∑ b ∈ c1CubicIndices true, monomial (c1CubicExponent b) (x b)

theorem c1_cubic_generator_homogeneous (x : (Fin 4 → Fin 4) → ℝ) :
    (c1CubicGenerator x).IsHomogeneous 3 :=
  IsHomogeneous.sum _ _ _ fun _ hb => isHomogeneous_monomial _ (cubic_degree hb)

theorem c1_cubic_generator_odd (x : (Fin 4 → Fin 4) → ℝ) :
    c1ReflectionSubst (c1CubicGenerator x) = -c1CubicGenerator x := by
  rw [c1CubicGenerator,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun b hb => ?_
  ext e
  rw [c1_reflection_subst_coeff,coeff_neg]
  by_cases h : c1CubicExponent b = e
  · subst e
    rw [(cubic_odd hb).neg_one_pow,neg_one_mul]
  · simp [coeff_monomial,h]

/-- The exact coefficient of one odd-to-even column, not a numerical fit. -/
def c1CubicMatrixEntry (k l : ℝ) (a b : Fin 4 → Fin 4) : ℝ :=
  (c1Homological (c1PhysicalMatrix k l) (monomial (c1CubicExponent b) 1)).coeff
    (c1CubicExponent a)

private theorem hom_sum (A : Fin 4 → Fin 4 → ℝ) {ι : Type*}
    (s : Finset ι) (f : ι → C1Poly) :
    c1Homological A (∑ b ∈ s, f b) = ∑ b ∈ s, c1Homological A (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c1Homological]
  | insert b s hb ih => simp [sum_insert,hb,c1_homological_add,ih]

theorem c1_cubic_matrix_eval (k l : ℝ) (x : (Fin 4 → Fin 4) → ℝ) (a : Fin 4 → Fin 4) :
    (c1Homological (c1PhysicalMatrix k l) (c1CubicGenerator x)).coeff (c1CubicExponent a) =
      ∑ b ∈ c1CubicIndices true, x b * c1CubicMatrixEntry k l a b := by
  rw [c1CubicGenerator,hom_sum,coeff_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [show monomial (c1CubicExponent b) (x b) = C (x b) * monomial (c1CubicExponent b) 1 by
      simp [C_mul_monomial], c1_homological_C_mul,coeff_C_mul]
  rfl

/-- A solution of the ten real coefficient equations solves the full cubic
homological equation for the exact physical Hamiltonian. -/
theorem c1_cubic_matrix_iff {k l : ℝ} (hz : CollisionFree (kite k l))
    (x : (Fin 4 → Fin 4) → ℝ) :
    c1Homological (c1PhysicalMatrix k l) (c1CubicGenerator x) =
        c1EnergyHomogeneous (kiteCirculation k l) k l 3 ↔
      ∀ a ∈ c1CubicIndices false,
        (∑ b ∈ c1CubicIndices true, x b * c1CubicMatrixEntry k l a b) =
          (c1EnergyHomogeneous (kiteCirculation k l) k l 3).coeff (c1CubicExponent a) := by
  constructor
  · intro h a _
    rw [← c1_cubic_matrix_eval,h]
  · intro h
    have hG := c1_homological_of_odd_cubic hz
      (c1_cubic_generator_homogeneous x) (c1_cubic_generator_odd x)
    refine c1_even_cubic_ext hG.1 (c1_energy_component_homogeneous _ _ _ _)
      hG.2 (MvPolynomial.funext fun w => ?_) fun a ha => ?_
    · rw [c1_reflection_subst_eval]
      exact c1_energy_homogeneous_reflection hz w (by decide)
    · rw [c1_cubic_matrix_eval]
      exact h a ha

theorem c1_cubic_exponent_injective : Function.Injective c1CubicExponent := by
  intro a b eq
  funext i
  apply Fin.ext
  rw [← exp_apply, ← exp_apply, eq]

theorem c1_cubic_generator_coeff (x : (Fin 4 → Fin 4) → ℝ) {a : Fin 4 → Fin 4}
    (ha : a ∈ c1CubicIndices true) :
    (c1CubicGenerator x).coeff (c1CubicExponent a) = x a := by
  rw [c1CubicGenerator,coeff_sum,sum_eq_single_of_mem a ha]
  · simp
  · intro b _ hne
    simp [coeff_monomial,c1_cubic_exponent_injective.ne hne]

/-- The odd monomial expansion represents every odd homogeneous cubic. -/
theorem c1_odd_cubic_reconstruct {P : C1Poly} (hP : P.IsHomogeneous 3)
    (hp : c1ReflectionSubst P = -P) :
    c1CubicGenerator (fun b => P.coeff (c1CubicExponent b)) = P := by
  ext e
  by_cases h : e ∈ P.support
  · have ho : Odd (e 0+e 1) := by
      by_contra hno
      have he := Nat.not_odd_iff_even.mp hno
      have hc := congrArg (fun Q : C1Poly => Q.coeff e) hp
      rw [c1_reflection_subst_coeff,he.neg_one_pow,one_mul,coeff_neg] at hc
      exact mem_support_iff.mp h (by linarith)
    obtain ⟨a,ha,rfl⟩ := exponent_in_cubics hP h (p := true) (Nat.odd_iff.mp ho)
    exact c1_cubic_generator_coeff _ ha
  have hz := notMem_support_iff.mp h
  rw [hz,c1CubicGenerator,coeff_sum]
  apply Finset.sum_eq_zero
  intro b _
  rw [coeff_monomial]
  split
  · rename_i hb
    simpa only [hb] using hz
  · rfl

/-- No solvability hypothesis is hidden in the reduction: a physical cubic
solution exists if and only if the ten-by-ten coefficient system has a solution. -/
theorem c1_cubic_solvable_iff {k l : ℝ} (hz : CollisionFree (kite k l)) :
    (∃ P : C1Poly, P.IsHomogeneous 3 ∧ c1Homological (c1PhysicalMatrix k l) P =
      c1EnergyHomogeneous (kiteCirculation k l) k l 3) ↔
    (∃ x : (Fin 4 → Fin 4) → ℝ, ∀ a ∈ c1CubicIndices false,
      (∑ b ∈ c1CubicIndices true, x b * c1CubicMatrixEntry k l a b) =
        (c1EnergyHomogeneous (kiteCirculation k l) k l 3).coeff (c1CubicExponent a)) := by
  constructor
  · rintro ⟨P,hP,h⟩
    obtain ⟨ho,hr,hs⟩ := c1_cubic_solve_odd_of_any hz hP h
    let x := fun b => (c1OddPart P).coeff (c1CubicExponent b)
    refine ⟨x,(c1_cubic_matrix_iff hz x).mp ?_⟩
    change c1Homological _ (c1CubicGenerator (fun b => (c1OddPart P).coeff (c1CubicExponent b))) = _
    rw [c1_odd_cubic_reconstruct ho hr,hs]
  · rintro ⟨x,h⟩
    exact ⟨c1CubicGenerator x,c1_cubic_generator_homogeneous x,(c1_cubic_matrix_iff hz x).mpr h⟩

end
end KiteDynamics
