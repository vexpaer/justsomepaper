module

public import C1HopfQuarticDerivation
public import C1HopfAngularOperator

@[expose] public section

namespace KiteDynamics
open MvPolynomial

noncomputable section

abbrev C1RealQuartic := ↥(homogeneousSubmodule (Fin 4) ℝ 4)

def c1HopfQuarticRotation : Module.End ℝ C1RealQuartic :=
  (c1HopfRotationD ℝ : Module.End ℝ (MvPolynomial (Fin 4) ℝ)).restrict (fun _ h =>
    c1_hopf_linear_derivation_homogeneous ℝ _ (by
      intro i
      fin_cases i <;> simp [isHomogeneous_X,IsHomogeneous.neg]) (by decide) h)

def c1HopfQuarticKinetic : Module.End ℝ C1RealQuartic :=
  (c1HopfKineticD ℝ : Module.End ℝ (MvPolynomial (Fin 4) ℝ)).restrict (fun _ h =>
    c1_hopf_linear_derivation_homogeneous ℝ _ (by
      intro i
      fin_cases i <;> simp [isHomogeneous_X,isHomogeneous_zero]) (by decide) h)

private theorem hopf_restrict_pow
    (D : Module.End ℝ (MvPolynomial (Fin 4) ℝ))
    (h : ∀ p ∈ homogeneousSubmodule (Fin 4) ℝ 4, D p ∈ homogeneousSubmodule (Fin 4) ℝ 4)
    (n : ℕ) (p : C1RealQuartic) :
    (((D.restrict h)^n) p : MvPolynomial (Fin 4) ℝ) = (D^n) (p : MvPolynomial (Fin 4) ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change D (((D.restrict h)^n) p : MvPolynomial (Fin 4) ℝ) = _
    rw [ih]
    rfl

/-- Within the invariant quartic subspace the kinetic and unit-frequency
angular Lie derivatives commute. -/
theorem c1_hopf_quartic_operators_commute :
    Commute c1HopfQuarticRotation c1HopfQuarticKinetic := by
  show c1HopfQuarticRotation*c1HopfQuarticKinetic =
    c1HopfQuarticKinetic*c1HopfQuarticRotation
  apply LinearMap.ext
  intro Q
  apply Subtype.ext
  exact DFunLike.congr_fun (c1_hopf_rotation_kinetic_commute ℝ).eq (Q : MvPolynomial (Fin 4) ℝ)

theorem c1_hopf_quartic_kinetic_pow_zero : c1HopfQuarticKinetic ^ 5 = 0 := by
  apply LinearMap.ext
  intro Q
  apply Subtype.ext
  simp only [c1HopfQuarticKinetic,LinearMap.zero_apply,Submodule.coe_zero]
  exact c1_hopf_quartic_kinetic_nilpotent Q.property

private theorem angular_expand {R : Type*} [Ring R] (D : R) :
    D*(D^2+4)*(D^2+16) = D^5+20*D^3+64*D := by noncomm_ring

theorem c1_hopf_quartic_rotation_annihilator :
    let D := c1HopfQuarticRotation
    D*(D^2+4)*(D^2+16) = 0 := by
  dsimp only
  rw [angular_expand c1HopfQuarticRotation]
  apply LinearMap.ext
  intro Q
  apply Subtype.ext
  have h := c1_hopf_real_quartic_angular_annihilator Q.property
  dsimp only at h
  rw [angular_expand (c1HopfRotationD ℝ : Module.End ℝ (MvPolynomial (Fin 4) ℝ))] at h
  simp only [LinearMap.add_apply,mul_apply_eq_comp,OfNat.ofNat,natCast_apply_eq_smul,
    LinearMap.zero_apply] at *
  simp only [Submodule.coe_add,Submodule.coe_zero,Submodule.coe_smul_of_tower]
  change ((c1HopfQuarticRotation^5) Q : MvPolynomial (Fin 4) ℝ) +
      20 • ((c1HopfQuarticRotation^3) Q : MvPolynomial (Fin 4) ℝ) +
      64 • (c1HopfRotationD ℝ (Q : MvPolynomial (Fin 4) ℝ)) = 0
  simp only [c1HopfQuarticRotation]
  exact h

/-- Explicit finite generator for the nonresonant portion of a real homogeneous
quartic with normalized kinetic sign +1 and nonzero angular frequency.
The remaining component is annihilated by the angular derivation. -/
theorem c1_hopf_quartic_resonant_decomposition (ω : ℝ) (hω : ω ≠ 0) (Q : C1RealQuartic) :
    let J := c1HopfQuarticRotation
    let N := c1HopfQuarticKinetic
    let P := c1HopfRotationMean J
    ∃ G : C1RealQuartic, (ω • J + N : Module.End ℝ C1RealQuartic) G = Q-P Q ∧ J (P Q) = 0 := by
  dsimp only
  let J := c1HopfQuarticRotation
  let N := c1HopfQuarticKinetic
  let K : Module.End ℝ C1RealQuartic := ω⁻¹ • N
  let P := c1HopfRotationMean J
  let B := c1HopfRotationInv J
  have hJP : J*P = 0 := by
    change J * ((1/64:ℚ) • ((J^2+4)*(J^2+16))) = 0
    rw [mul_smul_comm,←mul_assoc,show J*(J^2+4)*(J^2+16) = 0 from c1_hopf_quartic_rotation_annihilator,smul_zero]
  have hPJ : P*J = J*P := by
    simp only [P,c1HopfRotationMean,smul_mul_assoc,mul_smul_comm]
    congr 1
    noncomm_ring
  have hPB : P*B = 0 := by
    change P * ((-1/64:ℚ) • (J*(J^2+20))) = 0
    rw [mul_smul_comm,←mul_assoc,hPJ,hJP,zero_mul,smul_zero]
  have hJK : Commute J K := by
    change J*(ω⁻¹ • N) = (ω⁻¹ • N)*J
    rw [mul_smul_comm,smul_mul_assoc,c1_hopf_quartic_operators_commute.eq]
  have h20 : Commute (20 : Module.End ℝ C1RealQuartic) K := by
    change (20 : Module.End ℝ C1RealQuartic)*K = K*20
    noncomm_ring
  have hcore := hJK.mul_left ((hJK.pow_left 2).add_left h20)
  have hBK : Commute B K := by
    change ((-1/64:ℚ) • (J*(J^2+20)))*K = K*((-1/64:ℚ) • (J*(J^2+20)))
    calc
      _ = (-1/64:ℚ) • ((J*(J^2+20))*K) := smul_mul_assoc _ _ _
      _ = (-1/64:ℚ) • (K*(J*(J^2+20))) := congrArg (fun F : Module.End ℝ C1RealQuartic => (-1/64:ℚ) • F) hcore.eq
      _ = _ := (mul_smul_comm (-1/64:ℚ) K (J*(J^2+20))).symm
  have hK : K^5 = 0 := by
    change (ω⁻¹ • N)^5 = 0
    rw [smul_pow,show N^5 = 0 from c1_hopf_quartic_kinetic_pow_zero,smul_zero]
  let V := B*(1-B*K+(B*K)^2-(B*K)^3+(B*K)^4)
  have hV : (J+K)*V = 1-P :=
    c1_hopf_remove_nonresonant J K B P (c1_hopf_rotation_inverse_offmean J) hBK hK hPB
  change ∃ G : C1RealQuartic, (ω • J + N : Module.End ℝ C1RealQuartic) G = Q-P Q ∧ J (P Q) = 0
  refine ⟨(ω⁻¹ • V) Q,?_,?_⟩
  · have hW : (ω • J + N) * (ω⁻¹ • V) = 1-P := by
      rw [mul_smul_comm,←smul_mul_assoc,smul_add,smul_smul,inv_mul_cancel₀ hω,one_smul]
      exact hV
    exact DFunLike.congr_fun hW Q
  · exact DFunLike.congr_fun hJP Q

end

end KiteDynamics
