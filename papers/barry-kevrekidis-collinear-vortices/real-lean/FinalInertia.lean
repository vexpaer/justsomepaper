import PhysicalSpectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BarryKevrekidis.Spectral
open BigOperators Matrix Polynomial
noncomputable section
set_option maxHeartbeats 6000000

/-- The two constraints defining the complement of the translation and
scaling directions, as an actual linear map. -/
def twoModeCoordinates {n : Type*} [Fintype n] (u w : n → ℝ) :
    (n → ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (u ⬝ᵥ v,w ⬝ᵥ v)
  map_add' v z := by simp [dotProduct_add]
  map_smul' a v := by simp [dotProduct_smul,smul_eq_mul]

theorem matrix_radical_of_null_mode {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : Kᵀ=K) (w : n → ℝ) (hw : K *ᵥ w=0) :
    w ∈ K.toQuadraticForm'.radical := by
  rw [QuadraticMap.mem_radical_iff']
  constructor
  · rw [matrix_form_apply,hw,dotProduct_zero]
  · intro v
    rw [matrix_form_apply,matrix_form_apply,Matrix.mulVec_add,hw,zero_add,add_dotProduct,
      symmetric_bilinear_swap K hK w v,hw,dotProduct_zero,zero_add]

/-- Exactly one negative and one null mode, with a strict positive gap
on their common orthogonal complement, force the entire inertia. -/
theorem exact_inertia_of_two_modes {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (hN : 2 ≤ N) (hK : Kᵀ=K) (u w : Fin N → ℝ)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (huK : K *ᵥ u= -u) (hwK : K *ᵥ w=0)
    (hgap : ∀ v : Fin N → ℝ, v ≠ 0 → u ⬝ᵥ v=0 → w ⬝ᵥ v=0 →
      0 < v ⬝ᵥ (K *ᵥ v)) :
    sigPos K.toQuadraticForm'=N-2 ∧ sigNeg K.toQuadraticForm'=1 ∧
      Module.finrank ℝ K.toQuadraticForm'.radical=1 := by
  let Q := K.toQuadraticForm'
  let f := twoModeCoordinates u w
  have hdim : Module.finrank ℝ (Fin N → ℝ)=N := by simp
  have hcodim : Module.finrank ℝ (ℝ × ℝ)=2 := by simp [Module.finrank_prod]
  have hker := f.finrank_range_add_finrank_ker
  have hrange := (LinearMap.range f).finrank_le
  rw [hdim] at hker
  rw [hcodim] at hrange
  have hV : (Q.restrict f.ker).PosDef := by
    intro v hv
    have hne : (v : Fin N → ℝ) ≠ 0 := by
      intro h
      exact hv (Subtype.ext h)
    have hz : f (v : Fin N → ℝ)=0 := v.property
    have h1 : u ⬝ᵥ (v : Fin N → ℝ)=0 := congrArg Prod.fst hz
    have h2 : w ⬝ᵥ (v : Fin N → ℝ)=0 := congrArg Prod.snd hz
    change 0 < Q (v : Fin N → ℝ)
    rw [show Q (v : Fin N → ℝ) = (v : Fin N → ℝ) ⬝ᵥ (K *ᵥ (v : Fin N → ℝ)) from matrix_form_apply K _]
    exact hgap v hne h1 h2
  have hp := le_sigPos_of_posDef Q hV
  have hP : N-2 ≤ sigPos Q := by omega
  have hQu : Q u < 0 := by
    change K.toQuadraticForm' u < 0
    rw [matrix_form_apply,huK,dotProduct_neg]
    exact neg_neg_of_pos (real_dot_self_pos u hu)
  let V : Submodule ℝ (Fin N → ℝ) := ℝ ∙ u
  have hneg : ((-Q).restrict V).PosDef := by
    intro v hv
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp v.property
    have hane : a ≠ 0 := by
      intro h
      apply hv
      apply Subtype.ext
      rw [← ha,h,zero_smul]
      rfl
    change 0 < -(Q (v : Fin N → ℝ))
    rw [← ha,Q.map_smul,smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_self_pos.mpr hane) hQu)
  have hN1 := le_sigNeg_of_negDef Q hneg
  have hVdim : Module.finrank ℝ V=1 := finrank_span_singleton hu
  rw [hVdim] at hN1
  have hrad : w ∈ Q.radical := matrix_radical_of_null_mode K hK w hwK
  have hsub : (ℝ ∙ w : Submodule ℝ (Fin N → ℝ)) ≤ Q.radical :=
    Submodule.span_le.mpr (by simpa using hrad)
  have hR := Submodule.finrank_mono hsub
  rw [finrank_span_singleton hw] at hR
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hdim] at ht
  change sigPos Q=N-2 ∧ sigNeg Q=1 ∧ Module.finrank ℝ Q.radical=1
  omega

theorem real_sign_partition_card {N : ℕ} (a : Fin N → ℝ) :
    {i | 0 < a i}.ncard + {i | a i < 0}.ncard + {i | a i = 0}.ncard=N := by
  classical
  let P : Set (Fin N) := {i | 0 < a i}
  let M : Set (Fin N) := {i | a i < 0}
  let Z : Set (Fin N) := {i | a i = 0}
  have hMZ : Disjoint M Z := Set.disjoint_left.mpr (by
    intro i hi hj
    change a i<0 at hi
    change a i=0 at hj
    linarith)
  have hPMZ : Disjoint P (M ∪ Z) := Set.disjoint_left.mpr (by
    intro i hi hj
    change 0<a i at hi
    rcases hj with hj | hj
    · change a i<0 at hj
      linarith
    · change a i=0 at hj
      linarith)
  have hU : P ∪ (M ∪ Z)=Set.univ := by
    ext i
    change (0<a i ∨ a i<0 ∨ a i=0) ↔ True
    constructor
    · intro _
      trivial
    · intro _
      rcases lt_trichotomy (a i) 0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  change P.ncard+M.ncard+Z.ncard=N
  rw [add_assoc,← Set.ncard_union_eq hMZ,← Set.ncard_union_eq hPMZ,hU]
  simp

/-- Final characteristic-polynomial conclusion, conditional ONLY on the
remaining physical all-dimensional Hessian gap. It counts squared roots
with algebraic multiplicity, including the unique zero squared root. -/
theorem actual_spectral_count_of_gap {N : ℕ} (x : Fin N → ℝ)
    (hN : 3 ≤ N) (hx : RealModel.Equilibrium x)
    (hgap : ∀ v : Fin N → ℝ, v ≠ 0 → (fun _ => (1:ℝ)) ⬝ᵥ v=0 →
      x ⬝ᵥ v=0 → 0 < v ⬝ᵥ ((physicalHessian x-1) *ᵥ v)) :
    ∃ a : Fin N → ℝ,
      (physicalBlockJacobian x).charpoly=∏ i, (X^2-Polynomial.C (a i)) ∧
      {i | 0 < a i}.ncard=N-2 ∧ {i | a i < 0}.ncard=1 ∧ {i | a i=0}.ncard=1 := by
  let H := physicalHessian x
  let u : Fin N → ℝ := fun _ => 1
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrFun h (⟨0,by omega⟩ : Fin N)
    norm_num [u] at h0
  have hw : x ≠ 0 := by
    intro h
    have hlt := hx.1 (show (⟨0,by omega⟩ : Fin N) < ⟨1,by omega⟩ from by change 0 < 1; norm_num)
    rw [h] at hlt
    exact (lt_irrefl (0:ℝ)) hlt
  have hK : (H-1)ᵀ=H-1 := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,physicalHessian_symmetric]
  have huK : (H-1) *ᵥ u= -u := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,physicalHessian_constant,zero_sub]
  have hwK : (H-1) *ᵥ x=0 := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,physicalHessian_equilibrium_mode x hx,sub_self]
  have hi := exact_inertia_of_two_modes (H-1) (by omega) hK u x hu hw huK hwK hgap
  obtain ⟨S,hS,hpoly,hpos,hneg⟩ := physicalBlockJacobian_factor_inertia x hx.1
  have hp : {i | 0 < hS.eigenvalues i}.ncard=N-2 := hpos.trans hi.1
  have hn : {i | hS.eigenvalues i < 0}.ncard=1 := hneg.trans hi.2.1
  have hz := real_sign_partition_card hS.eigenvalues
  rw [hp,hn] at hz
  exact ⟨hS.eigenvalues,hpoly,hp,hn,by omega⟩

end
end BarryKevrekidis.Spectral
