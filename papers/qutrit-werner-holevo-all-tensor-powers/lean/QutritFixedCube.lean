import QutritAdjoint
import QutritLie
import QutritInvariant

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def adjCoord (i : Fin 8) : H3 →ₗ[ℂ] ℂ where
  toFun A := Matrix.trace (orthoHerm i*A)
  map_add' A B := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' r A := by simp [Matrix.mul_smul,Matrix.trace_smul]

theorem adjCoord_apply (i : Fin 8) (A : H3) :
    adjCoord i A=Matrix.trace (orthoHerm i*A) := rfl

theorem adjCoord_basis (i j : Fin 8) :
    adjCoord i (orthoHerm j)=if i=j then 1 else 0 :=
  orthoHerm_trace_pair i j

theorem adjCoord_conj (U : U3) (A : H3) (i : Fin 8) :
    adjCoord i (u3Conj U A)=∑ j : Fin 8, (adjRep U i j:ℂ)*adjCoord j A := by
  have h := u3Conj_trace_pair U (u3Conj U⁻¹ (orthoHerm i)) A
  rw [← u3Conj_comp,mul_inv_cancel,u3Conj_one] at h
  simp only [adjCoord_apply]
  rw [h,adjEntry_expand U⁻¹ i,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul,Matrix.trace_smul]
  have hh := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M j i) (adjRep_inv U)
  change adjEntry U⁻¹ j i=adjRep U i j at hh
  rw [hh]
  rfl

noncomputable def adjCubic (v : AdjTriple → ℝ) : LieCubic :=
  ∑ p : AdjTriple, (v p:ℂ) •
    LinearMap.smulRight (adjCoord p.1)
      (LinearMap.smulRight (adjCoord p.2.1) (adjCoord p.2.2))

theorem adjCubic_apply (v : AdjTriple → ℝ) (A B C : H3) :
    adjCubic v A B C=∑ p : AdjTriple,
      (v p:ℂ)*adjCoord p.1 A*adjCoord p.2.1 B*adjCoord p.2.2 C := by
  simp only [adjCubic,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem adjCubic_basis (v : AdjTriple → ℝ) (i j k : Fin 8) :
    adjCubic v (orthoHerm i) (orthoHerm j) (orthoHerm k)= (v (i,j,k):ℂ) := by
  rw [adjCubic_apply]
  simp only [Fintype.sum_prod_type,adjCoord_basis]
  simp [mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem adjRep3_entry (U : U3) (p q : AdjTriple) :
    adjRep3 U p q=adjRep U p.1 q.1*
      (adjRep U p.2.1 q.2.1*adjRep U p.2.2 q.2.2) := rfl

private theorem sum_reverse_three (f : Fin 8 → Fin 8 → Fin 8 → ℂ) :
    (∑ i,∑ j,∑ k,f i j k) = ∑ k,∑ j,∑ i,f i j k := by
  calc
    _ = ∑ j,∑ i,∑ k,f i j k := Finset.sum_comm
    _ = ∑ j,∑ k,∑ i,f i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The fixed tensor really defines a conjugation-invariant complex
trilinear form on the full matrix algebra. -/
theorem adjCubic_invariant (v : AdjTriple → ℝ) (hv : RepFixed adjRep3 v) :
    UnitConjInvariant (adjCubic v) := by
  intro U A B C
  change adjCubic v (u3Conj U A) (u3Conj U B) (u3Conj U C)=adjCubic v A B C
  simp only [adjCubic_apply,adjCoord_conj]
  have hfix (q : AdjTriple) : (∑ p : AdjTriple, adjRep3 U p q*v p)=v q := by
    have h := congrFun (hv U⁻¹) q
    rw [adjRep3_inv] at h
    exact h
  have hfixC (q : AdjTriple) :
      (∑ p : AdjTriple, (adjRep3 U p q:ℂ)*(v p:ℂ))=(v q:ℂ) := by
    exact_mod_cast hfix q
  calc
    _ = ∑ p : AdjTriple,∑ q : AdjTriple,
      (adjRep3 U p q:ℂ)*(v p:ℂ)*
      adjCoord q.1 A*adjCoord q.2.1 B*adjCoord q.2.2 C := by
        apply Finset.sum_congr rfl
        intro p _
        let f := fun i j k : Fin 8 =>
          (v p:ℂ)*((adjRep U p.1 i:ℂ)*adjCoord i A)*
            ((adjRep U p.2.1 j:ℂ)*adjCoord j B)*
            ((adjRep U p.2.2 k:ℂ)*adjCoord k C)
        calc
          _ = ∑ k,∑ j,∑ i,f i j k := by
            simp only [f,Finset.mul_sum,Finset.sum_mul]
          _ = ∑ i,∑ j,∑ k,f i j k := (sum_reverse_three f).symm
          _ = _ := by
            simp only [Fintype.sum_prod_type,adjRep3_entry,Complex.ofReal_mul,f]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            ring
    _ = ∑ q : AdjTriple,∑ p : AdjTriple,
      (adjRep3 U p q:ℂ)*(v p:ℂ)*
      adjCoord q.1 A*adjCoord q.2.1 B*adjCoord q.2.2 C := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul,hfixC]

noncomputable def traceCycle (p : AdjTriple) : ℂ :=
  Matrix.trace (orthoHerm p.1*orthoHerm p.2.1*orthoHerm p.2.2)

noncomputable def traceCycleRe (p : AdjTriple) : ℝ := (traceCycle p).re
noncomputable def traceCycleIm (p : AdjTriple) : ℝ := (traceCycle p).im

theorem traceCycle_reverse (i j k : Fin 8) :
    Matrix.trace (orthoHerm i*orthoHerm k*orthoHerm j)=star (traceCycle (i,j,k)) := by
  unfold traceCycle
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    orthoHerm_hermitian,orthoHerm_hermitian,orthoHerm_hermitian]
  calc
    _ = (orthoHerm i * (orthoHerm k * orthoHerm j)).trace := by rw [Matrix.mul_assoc]
    _ = ((orthoHerm k * orthoHerm j) * orthoHerm i).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc]

/-- Actual invariant tensors in the cube of the real adjoint action lie
in the real span of the two trace cycles. The infinitesimal condition is
proved from unitary invariance, rather than added to the statement. -/
theorem adjRep3_fixed_span (v : AdjTriple → ℝ) (hv : RepFixed adjRep3 v) :
    ∃ a b : ℝ, ∀ p : AdjTriple, v p=a*traceCycleRe p+b*traceCycleIm p := by
  let T := adjCubic v
  let c := T (slBasisC 0) (slBasisC 2) (slBasisC 5)
  let d := T (slBasisC 0) (slBasisC 5) (slBasisC 2)
  have hinv := unitConj_infinitesimal T (adjCubic_invariant v hv)
  refine ⟨c.re+d.re,d.im-c.im,?_⟩
  rintro ⟨i,j,k⟩
  have h := sl_matrix_invariant_traceless T hinv (orthoHerm i) (orthoHerm j) (orthoHerm k)
    (orthoHerm_traceless i) (orthoHerm_traceless j) (orthoHerm_traceless k)
  change T (orthoHerm i) (orthoHerm j) (orthoHerm k) =
    traceCycle (i,j,k)*c+Matrix.trace (orthoHerm i*orthoHerm k*orthoHerm j)*d at h
  rw [traceCycle_reverse] at h
  have he := congrArg Complex.re h
  change (adjCubic v (orthoHerm i) (orthoHerm j) (orthoHerm k)).re = _ at he
  rw [adjCubic_basis] at he
  simp only [Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.star_def,
    Complex.conj_re,Complex.conj_im] at he
  dsimp [traceCycleRe,traceCycleIm]
  linear_combination he

/-- The two trace cycles themselves are invariant under the actual
orthogonal tensor-cube representation. -/
theorem traceCycle_transform (U : U3) (p : AdjTriple) :
    (∑ q : AdjTriple, (adjRep3 U q p:ℂ)*traceCycle q)=traceCycle p := by
  rcases p with ⟨i,j,k⟩
  have h := u3Conj_trace_triple U (orthoHerm i) (orthoHerm j) (orthoHerm k)
  rw [adjEntry_expand U i,adjEntry_expand U j,adjEntry_expand U k] at h
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at h
  simp only [Fintype.sum_prod_type,adjRep3_entry,traceCycle,Complex.ofReal_mul,adjRep_apply]
  simp only [Finset.mul_sum] at h
  rw [← h]
  let f := fun a b c : Fin 8 =>
    (adjEntry U a i:ℂ)*((adjEntry U b j:ℂ)*(adjEntry U c k:ℂ))*
      Matrix.trace (orthoHerm a*orthoHerm b*orthoHerm c)
  change (∑ a,∑ b,∑ c,f a b c) = _
  rw [sum_reverse_three f]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  dsimp [f]
  ring

theorem traceCycleRe_fixed : RepFixed adjRep3 traceCycleRe := by
  intro U
  funext p
  have h := congrArg Complex.re (traceCycle_transform U⁻¹ p)
  simp only [adjRep3_inv,Matrix.transpose_apply,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  exact h

theorem traceCycleIm_fixed : RepFixed adjRep3 traceCycleIm := by
  intro U
  funext p
  have h := congrArg Complex.im (traceCycle_transform U⁻¹ p)
  simp only [adjRep3_inv,Matrix.transpose_apply,Complex.im_sum,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
  exact h

end QutritWernerHolevo
