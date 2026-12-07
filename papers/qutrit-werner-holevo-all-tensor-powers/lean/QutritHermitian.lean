import QutritCore

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

abbrev H3 := Matrix (Fin 3) (Fin 3) ℂ

def hermBasis (i : Fin 8) : H3 :=
  fun a b => (br i.val a.val b.val:ℂ)+Complex.I*(bi i.val a.val b.val:ℂ)

theorem hermBasis_hermitian (i : Fin 8) : (hermBasis i)ᴴ=hermBasis i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [hermBasis,Matrix.conjTranspose_apply,br,bi,Complex.star_def]

theorem hermBasis_traceless (i : Fin 8) : Matrix.trace (hermBasis i)=0 := by
  fin_cases i <;> norm_num [Matrix.trace,Matrix.diag,Fin.sum_univ_three,hermBasis,br,bi]

theorem hermBasis_trace_pair (i j : Fin 8) :
    Matrix.trace (hermBasis i*hermBasis j)=if i=j then (g i.val:ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [hermBasis,br,bi,g,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,
      Complex.I_mul_I]

theorem hermWeight_pos (i : Fin 8) : 0 < (g i.val:ℝ) := by
  unfold g
  split <;> norm_num

/-- Exact completeness of the rational Hermitian basis even on the
complexified traceless space. -/
theorem hermBasis_reconstruct (A : H3) (hA : Matrix.trace A=0) :
    A=∑ i : Fin 8, (Matrix.trace (hermBasis i*A)/(g i.val:ℂ)) • hermBasis i := by
  have h22 : A 2 2= -A 0 0-A 1 1 := by
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at hA
    linear_combination hA
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,hermBasis,br,bi,g,h22] <;>
    norm_num <;> try rw [h22]
  all_goals first
    | ring
    | linear_combination ((A 0 1-A 1 0)/2)*Complex.I_mul_I
    | linear_combination ((A 1 0-A 0 1)/2)*Complex.I_mul_I
    | linear_combination ((A 0 2-A 2 0)/2)*Complex.I_mul_I
    | linear_combination ((A 2 0-A 0 2)/2)*Complex.I_mul_I
    | linear_combination ((A 1 2-A 2 1)/2)*Complex.I_mul_I
    | linear_combination ((A 2 1-A 1 2)/2)*Complex.I_mul_I

/-- Trace of the product of two Hermitian matrices is real. -/
theorem herm_trace_real (A B : H3) (hA : Aᴴ=A) (hB : Bᴴ=B) :
    star (Matrix.trace (A*B))=Matrix.trace (A*B) := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hA,hB,Matrix.trace_mul_comm]

noncomputable def orthoHerm (i : Fin 8) : H3 :=
  ((Real.sqrt (g i.val:ℝ))⁻¹:ℝ) • hermBasis i

theorem orthoHerm_hermitian (i : Fin 8) : (orthoHerm i)ᴴ=orthoHerm i := by
  unfold orthoHerm
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.conjTranspose_smul]
  have h : star (↑((Real.sqrt (g i.val:ℝ))⁻¹):ℂ) = (↑((Real.sqrt (g i.val:ℝ))⁻¹):ℂ) := by simp
  change star (↑((Real.sqrt (g i.val:ℝ))⁻¹):ℂ) • (hermBasis i)ᴴ =
    (↑((Real.sqrt (g i.val:ℝ))⁻¹):ℂ) • hermBasis i
  rw [h,hermBasis_hermitian]

theorem orthoHerm_traceless (i : Fin 8) : Matrix.trace (orthoHerm i)=0 := by
  unfold orthoHerm
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.trace_smul,hermBasis_traceless,smul_zero]

theorem orthoHerm_trace_pair (i j : Fin 8) :
    Matrix.trace (orthoHerm i*orthoHerm j)=if i=j then 1 else 0 := by
  unfold orthoHerm
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,hermBasis_trace_pair]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    let r : ℝ := Real.sqrt (g i.val:ℝ)
    have hr : r^2=(g i.val:ℝ) := Real.sq_sqrt (hermWeight_pos i).le
    have hr0 : r≠0 := ne_of_gt (Real.sqrt_pos.2 (hermWeight_pos i))
    have he : (r⁻¹:ℝ)*(r⁻¹:ℝ)*(g i.val:ℝ)=1 := by
      rw [← hr]
      field_simp
    have he' : (r⁻¹:ℝ)*(r⁻¹*(g i.val:ℝ))=1 := by linarith only [he]
    simp only [ite_true]
    change (↑(r⁻¹):ℂ)*(↑(r⁻¹)*(g i.val:ℂ))=1
    exact_mod_cast he'
  · simp [h]

/-- The orthonormal basis also reconstructs arbitrary complex traceless
matrices, with no Hermiticity assumption. -/
theorem orthoHerm_reconstruct (A : H3) (hA : Matrix.trace A=0) :
    A=∑ i : Fin 8, Matrix.trace (orthoHerm i*A) • orthoHerm i := by
  calc
    A=∑ i : Fin 8, (Matrix.trace (hermBasis i*A)/(g i.val:ℂ)) • hermBasis i :=
      hermBasis_reconstruct A hA
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold orthoHerm
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.smul_mul,Matrix.trace_smul,
        smul_eq_mul,smul_smul]
      congr 1
      let r : ℝ := Real.sqrt (g i.val:ℝ)
      have hr : r^2=(g i.val:ℝ) := Real.sq_sqrt (hermWeight_pos i).le
      have hr0 : r≠0 := ne_of_gt (Real.sqrt_pos.2 (hermWeight_pos i))
      have he : (g i.val:ℂ)=(r:ℂ)^2 := by exact_mod_cast hr.symm
      rw [he]
      change Matrix.trace (hermBasis i*A)/(r:ℂ)^2 = (↑(r⁻¹):ℂ)*Matrix.trace (hermBasis i*A)*(↑(r⁻¹):ℂ)
      have hrc : (r:ℂ)≠0 := by exact_mod_cast hr0
      push_cast
      field_simp <;> ring

end QutritWernerHolevo
