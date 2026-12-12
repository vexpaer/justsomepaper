import QutritCore
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

open scoped BigOperators Matrix InnerProductSpace
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

abbrev R8Matrix := Matrix (Fin 8) (Fin 8) ℝ

theorem real_dot_eq_zero (x : Fin 8 → ℝ) (h : x ⬝ᵥ x=0) : x=0 := by
  funext i
  have h' : (∑ j : Fin 8,(x j)^2)=0 := by
    simpa only [dotProduct,pow_two] using h
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h'
    i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hp

theorem real_mulVec_pair (H : R8Matrix) (x y : Fin 8 → ℝ) :
    (H *ᵥ x) ⬝ᵥ (H *ᵥ y)=x ⬝ᵥ ((Hᵀ*H) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]

theorem real_basis_dot (B : OrthonormalBasis (Fin 8) ℝ (EuclideanSpace ℝ (Fin 8)))
    (i j : Fin 8) :
    WithLp.ofLp (B i) ⬝ᵥ WithLp.ofLp (B j)=if i=j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp B.orthonormal) i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa only [star_trivial,dotProduct_comm] using h

/-- Real singular value decomposition on the actual 8-dimensional
coefficient space, including zero singular values. The left singular
vectors for the nonzero eigenvalues are extended to a full basis. -/
theorem real_svd_eight (H : R8Matrix) :
    ∃ L R : R8Matrix, ∃ s : Fin 8 → ℝ,
      (∀ i,0≤ s i) ∧ Lᵀ*L=1 ∧ L*Lᵀ=1 ∧ Rᵀ*R=1 ∧ R*Rᵀ=1 ∧
      H=L*Matrix.diagonal s*Rᵀ := by
  let B := Hᵀ*H
  have hp : B.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self H
    simpa [B,Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let hB := hp.isHermitian
  let V := hB.eigenvectorBasis
  let v : Fin 8 → Fin 8 → ℝ := fun i => WithLp.ofLp (V i)
  let evals := hB.eigenvalues
  let s : Fin 8 → ℝ := fun i => Real.sqrt (evals i)
  have hl (i : Fin 8) : 0≤ evals i := hp.eigenvalues_nonneg i
  have hs (i : Fin 8) : s i^2=evals i := Real.sq_sqrt (hl i)
  have he (i : Fin 8) : B *ᵥ v i=evals i • v i := by
    exact hB.mulVec_eigenvectorBasis i
  have hdot (i j : Fin 8) : (H *ᵥ v i) ⬝ᵥ (H *ᵥ v j)=
      if i=j then evals j else 0 := by
    rw [real_mulVec_pair]
    change v i ⬝ᵥ (B *ᵥ v j)=_
    rw [he, dotProduct_smul,real_basis_dot V]
    by_cases hij : i=j <;> simp [hij,smul_eq_mul]
  let u : Fin 8 → EuclideanSpace ℝ (Fin 8) :=
    fun i => WithLp.toLp 2 ((s i)⁻¹ • (H *ᵥ v i))
  let I : Set (Fin 8) := {i | 0<evals i}
  have hu : Orthonormal ℝ (I.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : s i.val≠0 := ne_of_gt (Real.sqrt_pos.2 i.property)
    have hj : s j.val≠0 := ne_of_gt (Real.sqrt_pos.2 j.property)
    change ⟪u i.val,u j.val⟫_ℝ=_
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hdot]
    by_cases h : i=j
    · subst j
      have h1 : (if i.val = i.val then evals i.val else 0) = s i.val ^ 2 := by
        simp [hs i.val]
      have h2 : (if i = i then (1 : ℝ) else 0) = 1 := by simp
      rw [h1, h2]
      field_simp
    · have h' : j.val≠i.val := fun hh => h (Subtype.ext hh.symm)
      simp [h,h']
  obtain ⟨U,hU⟩ := hu.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8))=Fintype.card (Fin 8))
  let L : R8Matrix := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.toMatrix U
  let R : R8Matrix := (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.toMatrix V
  have hL1 : Lᵀ*L=1 := by
    simpa [L,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin 8) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self U
  have hL2 : L*Lᵀ=1 := by
    simpa [L,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin 8) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose U
  have hR1 : Rᵀ*R=1 := by
    simpa [R,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin 8) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self V
  have hR2 : R*Rᵀ=1 := by
    simpa [R,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin 8) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose V
  have hcol (i : Fin 8) : H *ᵥ v i=s i • WithLp.ofLp (U i) := by
    by_cases h : 0<evals i
    · rw [hU i h]
      change H *ᵥ v i=s i • ((s i)⁻¹ • (H *ᵥ v i))
      rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 h)),one_smul]
    · have hz : evals i=0 := le_antisymm (le_of_not_gt h) (hl i)
      have heq := hdot i i
      simp [hz] at heq
      have hzero := real_dot_eq_zero _ heq
      have hsi : s i=0 := by simp [s,hz]
      rw [hzero,hsi,zero_smul]
  have hHR : H*R=L*Matrix.diagonal s := by
    ext a i
    have h := congrFun (hcol i) a
    change (∑ j : Fin 8,H a j*v i j)=s i*WithLp.ofLp (U i) a at h
    change (∑ j : Fin 8,H a j*R j i)=(L*Matrix.diagonal s) a i
    rw [Matrix.mul_diagonal]
    simpa [R,L,Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,v,mul_comm] using h
  refine ⟨L,R,s,fun i => Real.sqrt_nonneg _,hL1,hL2,hR1,hR2,?_⟩
  calc
    H=H*(R*Rᵀ) := by rw [hR2,Matrix.mul_one]
    _=(H*R)*Rᵀ := by rw [Matrix.mul_assoc]
    _=_ := by rw [hHR]

end QutritWernerHolevo
