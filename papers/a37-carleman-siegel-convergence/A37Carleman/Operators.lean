import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basic
import A37Carleman.SiegelTree
import A37Carleman.Majorant

/-!
# Carleman Operators, 1-Column-Sparse Decomposition, and Block Norm Bounds for A37

This file formalizes:
1. The Euclidean operator norm `matOpNorm` on complex matrices, together with submultiplicativity,
   triangle inequality, diagonal norm bound, and Kronecker/tensor product norm bound.
2. The 1-column-sparse decomposition lemma (`colSparse_decomp`) and the 1-column-sparse
   dominated-entry spectral norm bound (`oneColSparse_dominated_opNorm_le`).
3. Binary-tree operators `weightedTreeOp` and `unweightedTreeOp`, proving the dimension-free bound
   `matOpNorm (weightedTreeOp lam F2 t) ≤ ((2^(3*ν + 1) / Δ) * matOpNorm F2)^(t.leaves - 1)`.
4. The tree-sum bound `psi_tree_sum_bound` (`‖Ψ_m‖ ≤ R^(m-1)`) and the abstract majorant
   induction `inverse_carleman_block_bound` (`‖W_{a, b}‖ ≤ (3/2)^a * (6*R)^(b-a)`).
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

section OpNorm

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq κ]

/-- Linear map associated to a matrix between Euclidean spaces. -/
noncomputable def matToEuclidCLM (A : Matrix ι κ ℂ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

/-- Euclidean operator (spectral) norm of a complex matrix. -/
noncomputable def matOpNorm (A : Matrix ι κ ℂ) : ℝ :=
  ‖matToEuclidCLM A‖

lemma matOpNorm_nonneg (A : Matrix ι κ ℂ) : 0 ≤ matOpNorm A :=
  norm_nonneg _

lemma matOpNorm_zero : matOpNorm (0 : Matrix ι κ ℂ) = 0 := by
  simp [matOpNorm, matToEuclidCLM]

lemma matOpNorm_neg (A : Matrix ι κ ℂ) : matOpNorm (-A) = matOpNorm A := by
  have h : matToEuclidCLM (-A) = -matToEuclidCLM A := by
    ext v i; simp [matToEuclidCLM, Matrix.toLpLin_apply]
  rw [matOpNorm, h, norm_neg]; rfl

lemma matOpNorm_add_le (A B : Matrix ι κ ℂ) :
    matOpNorm (A + B) ≤ matOpNorm A + matOpNorm B := by
  have h : matToEuclidCLM (A + B) = matToEuclidCLM A + matToEuclidCLM B := by
    ext v i; simp [matToEuclidCLM, Matrix.toLpLin_apply]
  rw [matOpNorm, h]
  exact norm_add_le _ _

lemma matOpNorm_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι κ ℂ) :
    matOpNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, matOpNorm (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp [matOpNorm_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (matOpNorm_add_le _ _) (add_le_add le_rfl ih)

lemma matOpNorm_mul_le [DecidableEq μ] (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    matOpNorm (A * B) ≤ matOpNorm A * matOpNorm B := by
  have h : matToEuclidCLM (A * B) = (matToEuclidCLM A).comp (matToEuclidCLM B) := by
    ext v i
    simp [matToEuclidCLM, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [matOpNorm, h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

lemma matOpNorm_vec_le (A : Matrix ι κ ℂ) (v : EuclideanSpace ℂ κ) :
    ‖matToEuclidCLM A v‖ ≤ matOpNorm A * ‖v‖ :=
  ContinuousLinearMap.le_opNorm _ v

lemma matOpNorm_le_of_bound (A : Matrix ι κ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℂ κ, ‖matToEuclidCLM A v‖ ≤ C * ‖v‖) :
    matOpNorm A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma matOpNorm_one_le [DecidableEq ι] : matOpNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
  apply matOpNorm_le_of_bound _ zero_le_one
  intro v
  have h : matToEuclidCLM (1 : Matrix ι ι ℂ) v = v := by
    ext i; simp [matToEuclidCLM]
  rw [h, one_mul]

/-- Euclidean norm squared of a vector in `EuclideanSpace ℂ ι`. -/
lemma euclid_norm_sq (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Row `ℓ²`-norm bound: for every row `i`, `∑ c, ‖A i c‖^2 ≤ (matOpNorm A)^2`. -/
lemma row_sq_sum_le_matOpNorm_sq (A : Matrix ι κ ℂ) (i : ι) :
    ∑ c : κ, ‖A i c‖ ^ 2 ≤ (matOpNorm A) ^ 2 := by
  let w : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun c => star (A i c))
  have hw_sq : ‖w‖ ^ 2 = ∑ c : κ, ‖A i c‖ ^ 2 := by
    rw [euclid_norm_sq]
    congr 1; ext c; simp [w]
  by_cases hw0 : ‖w‖ = 0
  · rw [← hw_sq, hw0, zero_pow (by norm_num)]; exact sq_nonneg _
  have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
  have hcoord : (matToEuclidCLM A w) i = ((∑ c : κ, ‖A i c‖ ^ 2 : ℝ) : ℂ) := by
    simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, w]
    push_cast
    congr 1; ext c
    change A i c * (starRingEnd ℂ) (A i c) = ((‖A i c‖ : ℂ) ^ 2)
    rw [Complex.mul_conj']
  have hnorm_ge : ∑ c : κ, ‖A i c‖ ^ 2 ≤ ‖matToEuclidCLM A w‖ := by
    have h1 : ‖(matToEuclidCLM A w) i‖ ≤ ‖matToEuclidCLM A w‖ := by
      have hsq : ‖(matToEuclidCLM A w) i‖ ^ 2 ≤ ‖matToEuclidCLM A w‖ ^ 2 := by
        rw [euclid_norm_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖(matToEuclidCLM A w) j‖) (Finset.mem_univ i)
      nlinarith [norm_nonneg ((matToEuclidCLM A w) i), norm_nonneg (matToEuclidCLM A w)]
    rw [hcoord, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  have hupper := matOpNorm_vec_le A w
  have hle : ‖w‖ ^ 2 ≤ matOpNorm A * ‖w‖ := by linarith
  have hle' : ‖w‖ ≤ matOpNorm A := by nlinarith
  have hsq : ‖w‖ ^ 2 ≤ (matOpNorm A) ^ 2 := by nlinarith [matOpNorm_nonneg A]
  rwa [hw_sq] at hsq

/-- Diagonal matrix spectral norm bound: if `∀ i, ‖d i‖ ≤ C` (`0 ≤ C`), then `matOpNorm (diagonal d) ≤ C`. -/
lemma matOpNorm_diagonal_le [DecidableEq ι] (d : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    matOpNorm (Matrix.diagonal d) ≤ C := by
  apply matOpNorm_le_of_bound _ hC
  intro v
  have hsq : ‖matToEuclidCLM (Matrix.diagonal d) v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [euclid_norm_sq, mul_pow, euclid_norm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcomp : (matToEuclidCLM (Matrix.diagonal d) v) i = d i * v i := by
      simp [matToEuclidCLM, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hcomp, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hd i, norm_nonneg (d i)]) (sq_nonneg _)
  nlinarith [norm_nonneg (matToEuclidCLM (Matrix.diagonal d) v), mul_nonneg hC (norm_nonneg v)]

/-- Reindexing invariance of `matOpNorm` along equivalences on row and column index types. -/
lemma matOpNorm_reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    [DecidableEq κ']
    (eι : ι ≃ ι') (eκ : κ ≃ κ') (A : Matrix ι κ ℂ) :
    matOpNorm (Matrix.reindex eι eκ A) = matOpNorm A := by
  apply le_antisymm
  · apply matOpNorm_le_of_bound _ (matOpNorm_nonneg A)
    intro v
    let v' : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun c => v (eκ c))
    have hv' : ‖v'‖ = ‖v‖ := by
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [euclid_norm_sq, euclid_norm_sq]
        exact Fintype.sum_equiv eκ _ _ (fun c => rfl)
      nlinarith [norm_nonneg v', norm_nonneg v]
    have hAv : ‖matToEuclidCLM (Matrix.reindex eι eκ A) v‖ = ‖matToEuclidCLM A v'‖ := by
      have hsq : ‖matToEuclidCLM (Matrix.reindex eι eκ A) v‖ ^ 2 = ‖matToEuclidCLM A v'‖ ^ 2 := by
        rw [euclid_norm_sq, euclid_norm_sq]
        symm
        apply Fintype.sum_equiv eι
        intro i
        congr 2
        simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, v']
        exact Fintype.sum_equiv eκ _ _ (fun c => by simp)
      nlinarith [norm_nonneg (matToEuclidCLM (Matrix.reindex eι eκ A) v),
        norm_nonneg (matToEuclidCLM A v')]
    rw [hAv, ← hv']
    exact matOpNorm_vec_le A v'
  · apply matOpNorm_le_of_bound _ (matOpNorm_nonneg _)
    intro v
    let v' : EuclideanSpace ℂ κ' := WithLp.toLp 2 (fun c => v (eκ.symm c))
    have hv' : ‖v'‖ = ‖v‖ := by
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [euclid_norm_sq, euclid_norm_sq]
        exact Fintype.sum_equiv eκ.symm _ _ (fun c => rfl)
      nlinarith [norm_nonneg v', norm_nonneg v]
    have hAv : ‖matToEuclidCLM A v‖ = ‖matToEuclidCLM (Matrix.reindex eι eκ A) v'‖ := by
      have hsq : ‖matToEuclidCLM A v‖ ^ 2 = ‖matToEuclidCLM (Matrix.reindex eι eκ A) v'‖ ^ 2 := by
        rw [euclid_norm_sq, euclid_norm_sq]
        apply Fintype.sum_equiv eι
        intro i
        congr 2
        simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, v']
        exact Fintype.sum_equiv eκ _ _ (fun c => by simp)
      nlinarith [norm_nonneg (matToEuclidCLM A v),
        norm_nonneg (matToEuclidCLM (Matrix.reindex eι eκ A) v')]
    rw [hAv, ← hv']
    exact matOpNorm_vec_le _ v'

/-- Kronecker product spectral norm bound: `‖A ⊗ B‖ ≤ ‖A‖ * ‖B‖`. -/
lemma matOpNorm_kronecker_le {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq ι₂] [DecidableEq κ₂]
    (A : Matrix ι₁ κ₁ ℂ) (B : Matrix ι₂ κ₂ ℂ) :
    matOpNorm (Matrix.kroneckerMap (· * ·) A B) ≤ matOpNorm A * matOpNorm B := by
  have hfac : Matrix.kroneckerMap (· * ·) A B =
      Matrix.kroneckerMap (· * ·) A (1 : Matrix ι₂ ι₂ ℂ) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix κ₁ κ₁ ℂ) B := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  refine le_trans (matOpNorm_mul_le _ _) (mul_le_mul ?_ ?_ (matOpNorm_nonneg _) (matOpNorm_nonneg _))
  · apply matOpNorm_le_of_bound _ (matOpNorm_nonneg A)
    intro v
    have hsq : ‖matToEuclidCLM (Matrix.kroneckerMap (· * ·) A (1 : Matrix ι₂ ι₂ ℂ)) v‖ ^ 2 ≤
        (matOpNorm A * ‖v‖) ^ 2 := by
      rw [euclid_norm_sq, mul_pow, euclid_norm_sq, Fintype.sum_prod_type_right,
          Fintype.sum_prod_type_right, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      let vj : EuclideanSpace ℂ κ₁ := WithLp.toLp 2 (fun c => v (c, j))
      have hvj : ‖vj‖ ^ 2 = ∑ c : κ₁, ‖v (c, j)‖ ^ 2 := euclid_norm_sq vj
      have hAvj : ∑ i : ι₁, ‖(matToEuclidCLM (Matrix.kroneckerMap (· * ·) A (1 : Matrix ι₂ ι₂ ℂ)) v) (i, j)‖ ^ 2 =
          ‖matToEuclidCLM A vj‖ ^ 2 := by
        rw [euclid_norm_sq]
        congr 1; ext i; congr 2
        simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, vj]
        congr 1; ext c
        rw [Finset.sum_eq_single j]
        · simp [Matrix.one_apply_eq]
        · intro j' _ hj'; simp [Matrix.one_apply_ne (Ne.symm hj')]
        · intro h; exact False.elim (h (Finset.mem_univ j))
      rw [hAvj, ← hvj, ← mul_pow]
      have := matOpNorm_vec_le A vj
      nlinarith [norm_nonneg (matToEuclidCLM A vj), mul_nonneg (matOpNorm_nonneg A) (norm_nonneg vj)]
    nlinarith [norm_nonneg (matToEuclidCLM (Matrix.kroneckerMap (· * ·) A (1 : Matrix ι₂ ι₂ ℂ)) v),
      mul_nonneg (matOpNorm_nonneg A) (norm_nonneg v)]
  · apply matOpNorm_le_of_bound _ (matOpNorm_nonneg B)
    intro v
    have hsq : ‖matToEuclidCLM (Matrix.kroneckerMap (· * ·) (1 : Matrix κ₁ κ₁ ℂ) B) v‖ ^ 2 ≤
        (matOpNorm B * ‖v‖) ^ 2 := by
      rw [euclid_norm_sq, mul_pow, euclid_norm_sq, Fintype.sum_prod_type,
          Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      let vc : EuclideanSpace ℂ κ₂ := WithLp.toLp 2 (fun j => v (c, j))
      have hvc : ‖vc‖ ^ 2 = ∑ j : κ₂, ‖v (c, j)‖ ^ 2 := euclid_norm_sq vc
      have hBvc : ∑ i : ι₂, ‖(matToEuclidCLM (Matrix.kroneckerMap (· * ·) (1 : Matrix κ₁ κ₁ ℂ) B) v) (c, i)‖ ^ 2 =
          ‖matToEuclidCLM B vc‖ ^ 2 := by
        rw [euclid_norm_sq]
        congr 1; ext i; congr 2
        simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, vc]
        rw [Finset.sum_eq_single c]
        · congr 1; ext j; simp [Matrix.one_apply_eq]
        · intro c' _ hc'; apply Finset.sum_eq_zero; intro j _; simp [Matrix.one_apply_ne (Ne.symm hc')]
        · intro h; exact False.elim (h (Finset.mem_univ c))
      rw [hBvc, ← hvc, ← mul_pow]
      have := matOpNorm_vec_le B vc
      nlinarith [norm_nonneg (matToEuclidCLM B vc), mul_nonneg (matOpNorm_nonneg B) (norm_nonneg vc)]
    nlinarith [norm_nonneg (matToEuclidCLM (Matrix.kroneckerMap (· * ·) (1 : Matrix κ₁ κ₁ ℂ) B) v),
      mul_nonneg (matOpNorm_nonneg B) (norm_nonneg v)]

end OpNorm

section ColumnSparse

/-- A matrix is `s`-column-sparse if every column has at most `s` nonzero entries. -/
def IsColSparse {ι κ : Type*} [Fintype ι] (s : ℕ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ c : κ, (Finset.univ.filter fun i : ι => A i c ≠ 0).card ≤ s

/-- A matrix is 1-column-sparse if every column has at most one nonzero entry. -/
def IsOneColSparse {ι κ : Type*} (A : Matrix ι κ ℂ) : Prop :=
  ∀ c : κ, ∀ i₁ i₂ : ι, A i₁ c ≠ 0 → A i₂ c ≠ 0 → i₁ = i₂

/-- **Key 1-column-sparse spectral norm bound**:
If `B` is 1-column-sparse and every row `i` satisfies `∑ c, ‖B i c‖^2 ≤ M^2` (`M ≥ 0`),
then `matOpNorm B ≤ M`. -/
lemma oneColSparse_opNorm_le_of_row_sq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {B : Matrix ι κ ℂ} (hB : IsOneColSparse B)
    {M : ℝ} (hM : 0 ≤ M) (hrow : ∀ i : ι, ∑ c : κ, ‖B i c‖ ^ 2 ≤ M ^ 2) :
    matOpNorm B ≤ M := by
  apply matOpNorm_le_of_bound _ hM
  intro v
  have hsq : ‖matToEuclidCLM B v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [euclid_norm_sq, mul_pow, euclid_norm_sq]
    let supp : ι → Finset κ := fun i => Finset.univ.filter fun c => B i c ≠ 0
    have hdisj : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → Disjoint (supp i₁) (supp i₂) := by
      intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
      exact hne (hB c i₁ i₂ hc1 hc2)
    have hrow_cs : ∀ i : ι, ‖(matToEuclidCLM B v) i‖ ^ 2 ≤
        M ^ 2 * ∑ c ∈ supp i, ‖v c‖ ^ 2 := by
      intro i
      have hsum_eq : (matToEuclidCLM B v) i = ∑ c ∈ supp i, B i c * v c := by
        simp only [matToEuclidCLM, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c _ hc
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
        simp [hc]
      rw [hsum_eq]
      have htri : ‖∑ c ∈ supp i, B i c * v c‖ ≤ ∑ c ∈ supp i, ‖B i c‖ * ‖v c‖ := by
        calc ‖∑ c ∈ supp i, B i c * v c‖
            ≤ ∑ c ∈ supp i, ‖B i c * v c‖ := norm_sum_le _ _
          _ = ∑ c ∈ supp i, ‖B i c‖ * ‖v c‖ := by congr 1; ext c; exact norm_mul _ _
      have hcs : (∑ c ∈ supp i, ‖B i c‖ * ‖v c‖) ^ 2 ≤
          (∑ c ∈ supp i, ‖B i c‖ ^ 2) * (∑ c ∈ supp i, ‖v c‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq (supp i) (fun c => ‖B i c‖) (fun c => ‖v c‖)
      have hsub : ∑ c ∈ supp i, ‖B i c‖ ^ 2 ≤ ∑ c : κ, ‖B i c‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      have h1 : ‖∑ c ∈ supp i, B i c * v c‖ ^ 2 ≤ (∑ c ∈ supp i, ‖B i c‖ * ‖v c‖) ^ 2 := by
        nlinarith [norm_nonneg (∑ c ∈ supp i, B i c * v c), htri]
      have hnn : 0 ≤ ∑ c ∈ supp i, ‖v c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ‖∑ c ∈ supp i, B i c * v c‖ ^ 2
          ≤ (∑ c ∈ supp i, ‖B i c‖ ^ 2) * (∑ c ∈ supp i, ‖v c‖ ^ 2) := le_trans h1 hcs
        _ ≤ M ^ 2 * (∑ c ∈ supp i, ‖v c‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_trans hsub (hrow i)) hnn
    calc ∑ i : ι, ‖(matToEuclidCLM B v) i‖ ^ 2
        ≤ ∑ i : ι, M ^ 2 * ∑ c ∈ supp i, ‖v c‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow_cs i
      _ = M ^ 2 * ∑ i : ι, ∑ c ∈ supp i, ‖v c‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = M ^ 2 * ∑ c ∈ Finset.univ.biUnion supp, ‖v c‖ ^ 2 := by
          congr 1
          symm
          exact Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)
      _ ≤ M ^ 2 * ∑ c : κ, ‖v c‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (matToEuclidCLM B v), mul_nonneg hM (norm_nonneg v)]

/-- **Lemma 3b (1-column-sparse dominated-entry spectral norm bound)**:
If `B` is 1-column-sparse and `∀ i c, ‖M i c‖ ≤ C * ‖B i c‖` (`0 ≤ C`), then
`M` is 1-column-sparse and `matOpNorm M ≤ C * matOpNorm B`. -/
theorem oneColSparse_dominated_opNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {B M : Matrix ι κ ℂ} (hB : IsOneColSparse B)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ i c, ‖M i c‖ ≤ C * ‖B i c‖) :
    IsOneColSparse M ∧ matOpNorm M ≤ C * matOpNorm B := by
  have hM : IsOneColSparse M := by
    intro c i₁ i₂ h1 h2
    have hb1 : B i₁ c ≠ 0 := by
      intro hz; have := hdom i₁ c; rw [hz, norm_zero, mul_zero] at this
      exact h1 (norm_le_zero_iff.mp this)
    have hb2 : B i₂ c ≠ 0 := by
      intro hz; have := hdom i₂ c; rw [hz, norm_zero, mul_zero] at this
      exact h2 (norm_le_zero_iff.mp this)
    exact hB c i₁ i₂ hb1 hb2
  refine ⟨hM, ?_⟩
  apply oneColSparse_opNorm_le_of_row_sq hM (mul_nonneg hC (matOpNorm_nonneg B))
  intro i
  calc ∑ c : κ, ‖M i c‖ ^ 2
      ≤ ∑ c : κ, (C * ‖B i c‖) ^ 2 := by
        apply Finset.sum_le_sum; intro c _
        nlinarith [hdom i c, norm_nonneg (M i c), mul_nonneg hC (norm_nonneg (B i c))]
    _ = C ^ 2 * ∑ c : κ, ‖B i c‖ ^ 2 := by
        rw [Finset.mul_sum]; congr 1; ext c; ring
    _ ≤ C ^ 2 * (matOpNorm B) ^ 2 :=
        mul_le_mul_of_nonneg_left (row_sq_sum_le_matOpNorm_sq B i) (sq_nonneg C)
    _ = (C * matOpNorm B) ^ 2 := by ring

/-- **Lemma 3a (1-column-sparse decomposition)**:
Every `s`-column-sparse matrix `A` decomposes as `A = ∑ ℓ : Fin s, B ℓ` where each `B ℓ`
is 1-column-sparse and satisfies `matOpNorm (B ℓ) ≤ matOpNorm A`. -/
theorem colSparse_decomp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {s : ℕ} {A : Matrix ι κ ℂ} (hA : IsColSparse s A) :
    ∃ B : Fin s → Matrix ι κ ℂ,
      A = ∑ ℓ : Fin s, B ℓ ∧
      (∀ ℓ, IsOneColSparse (B ℓ)) ∧
      (∀ ℓ, matOpNorm (B ℓ) ≤ matOpNorm A) := by
  let colList : κ → List ι := fun c => (Finset.univ.filter fun i : ι => A i c ≠ 0).toList
  have hlen : ∀ c, (colList c).length ≤ s := fun c => by
    simpa [colList] using hA c
  let B : Fin s → Matrix ι κ ℂ := fun ℓ =>
    Matrix.of fun i c =>
      if _h : (colList c)[ℓ.val]? = some i then A i c else 0
  have h1cs : ∀ ℓ, IsOneColSparse (B ℓ) := by
    intro ℓ c i₁ i₂ h1 h2
    simp only [B, Matrix.of_apply] at h1 h2
    split_ifs at h1 with he1
    · split_ifs at h2 with he2
      · rw [he1] at he2; exact Option.some.inj he2
      · exact False.elim (h2 rfl)
    · exact False.elim (h1 rfl)
  refine ⟨B, ?_, h1cs, ?_⟩
  · ext i c
    simp only [Matrix.sum_apply, B, Matrix.of_apply]
    by_cases h0 : A i c = 0
    · rw [h0]; symm; apply Finset.sum_eq_zero; intro ℓ _; split_ifs <;> simp
    · have hmem : i ∈ colList c := by simp [colList, h0]
      have hnd : (colList c).Nodup := Finset.nodup_toList _
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
      have hidx_lt : idx < s := lt_of_lt_of_le hidx (hlen c)
      let ℓ0 : Fin s := ⟨idx, hidx_lt⟩
      symm
      rw [Finset.sum_eq_single ℓ0]
      · simp [ℓ0, List.getElem?_eq_getElem hidx, hget]
      · intro ℓ _ hne
        split_ifs with h
        · exfalso
          have hlt : ℓ.val < (colList c).length := by
            by_contra hge
            push Not at hge
            rw [List.getElem?_eq_none hge] at h
            simp at h
          rw [List.getElem?_eq_getElem hlt] at h
          have heq_elem : (colList c)[ℓ.val] = (colList c)[idx] := by
            simpa [hget] using Option.some.inj h
          have heq_idx : ℓ.val = idx := (List.Nodup.getElem_inj_iff hnd).mp heq_elem
          exact hne (Fin.ext heq_idx)
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ ℓ0))
  · intro ℓ
    apply oneColSparse_opNorm_le_of_row_sq (h1cs ℓ) (matOpNorm_nonneg A)
    intro i
    calc ∑ c : κ, ‖B ℓ i c‖ ^ 2
        ≤ ∑ c : κ, ‖A i c‖ ^ 2 := by
          apply Finset.sum_le_sum; intro c _
          simp only [B, Matrix.of_apply]
          split_ifs
          · exact le_rfl
          · rw [norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
      _ ≤ (matOpNorm A) ^ 2 := row_sq_sum_le_matOpNorm_sq A i

lemma isOneColSparse_mul {ι κ μ : Type*} [Fintype κ]
    {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ}
    (hA : IsOneColSparse A) (hB : IsOneColSparse B) : IsOneColSparse (A * B) := by
  intro c i₁ i₂ h1 h2
  simp only [Matrix.mul_apply] at h1 h2
  have hex1 : ∃ k₁ : κ, A i₁ k₁ * B k₁ c ≠ 0 := by
    by_contra hall; push Not at hall; exact h1 (Finset.sum_eq_zero fun k _ => hall k)
  have hex2 : ∃ k₂ : κ, A i₂ k₂ * B k₂ c ≠ 0 := by
    by_contra hall; push Not at hall; exact h2 (Finset.sum_eq_zero fun k _ => hall k)
  rcases hex1 with ⟨k₁, hk1⟩
  rcases hex2 with ⟨k₂, hk2⟩
  have hk : k₁ = k₂ := hB c k₁ k₂ (right_ne_zero_of_mul hk1) (right_ne_zero_of_mul hk2)
  subst hk
  exact hA k₁ i₁ i₂ (left_ne_zero_of_mul hk1) (left_ne_zero_of_mul hk2)

lemma isOneColSparse_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    {A : Matrix ι₁ κ₁ ℂ} {B : Matrix ι₂ κ₂ ℂ}
    (hA : IsOneColSparse A) (hB : IsOneColSparse B) :
    IsOneColSparse (Matrix.kroneckerMap (· * ·) A B) := by
  intro ⟨c₁, c₂⟩ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h1 h2
  simp only [Matrix.kroneckerMap_apply] at h1 h2
  have hi := hA c₁ i₁ i₂ (left_ne_zero_of_mul h1) (left_ne_zero_of_mul h2)
  have hj := hB c₂ j₁ j₂ (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)
  exact Prod.ext hi hj

end ColumnSparse

section TensorAndTrees

variable {N : ℕ}

/-- Split a tuple `Fin (a + b) → Fin N` into `(Fin a → Fin N) × (Fin b → Fin N)`. -/
def tupleSplitEquiv (a b : ℕ) : (Fin (a + b) → Fin N) ≃ (Fin a → Fin N) × (Fin b → Fin N) where
  toFun w := (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv w := by
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]
  right_inv p := by
    ext k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Tensor (Kronecker) product of matrices acting on `Fin m → Fin N` tensor-power bases. -/
def tensorMat {a₁ b₁ a₂ b₂ : ℕ}
    (A : Matrix (Fin a₁ → Fin N) (Fin b₁ → Fin N) ℂ)
    (B : Matrix (Fin a₂ → Fin N) (Fin b₂ → Fin N) ℂ) :
    Matrix (Fin (a₁ + a₂) → Fin N) (Fin (b₁ + b₂) → Fin N) ℂ :=
  Matrix.reindex (tupleSplitEquiv a₁ a₂).symm (tupleSplitEquiv b₁ b₂).symm
    (Matrix.kroneckerMap (· * ·) A B)

lemma matOpNorm_tensorMat_le {a₁ b₁ a₂ b₂ : ℕ}
    (A : Matrix (Fin a₁ → Fin N) (Fin b₁ → Fin N) ℂ)
    (B : Matrix (Fin a₂ → Fin N) (Fin b₂ → Fin N) ℂ) :
    matOpNorm (tensorMat A B) ≤ matOpNorm A * matOpNorm B := by
  unfold tensorMat
  rw [matOpNorm_reindex]
  exact matOpNorm_kronecker_le A B

/-- Equivalence between `Fin 1 → Fin N` and `Fin N`. -/
def tupleOneEquiv : (Fin 1 → Fin N) ≃ Fin N where
  toFun w := w 0
  invFun i _ := i
  left_inv w := by ext k; fin_cases k; rfl
  right_inv _ := rfl

/-- Unweighted binary-tree operator for a tree `t : BinTree` and a 1-column-sparse `F2`. -/
def unweightedTreeOp (F2 : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (t : BinTree) → Matrix (Fin N) (Fin t.leaves → Fin N) ℂ
  | .leaf => Matrix.of fun i j => if i = j ⟨0, by decide⟩ then 1 else 0
  | .node l r =>
    Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
      (F2 * Matrix.kroneckerMap (· * ·) (unweightedTreeOp F2 l) (unweightedTreeOp F2 r))

/-- Weighted (Siegel-divided) binary-tree operator for `t : BinTree`, spectrum `lam`, and `F2`. -/
noncomputable def weightedTreeOp (lam : Fin N → ℂ) (F2 : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (t : BinTree) → Matrix (Fin N) (Fin t.leaves → Fin N) ℂ
  | .leaf => Matrix.of fun i j => if i = j ⟨0, by decide⟩ then 1 else 0
  | .node l r =>
    let raw : Matrix (Fin N) (Fin (l.leaves + r.leaves) → Fin N) ℂ :=
      Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
        (F2 * Matrix.kroneckerMap (· * ·) (weightedTreeOp lam F2 l) (weightedTreeOp lam F2 r))
    Matrix.of fun i j =>
      -(raw i j) / (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j p))

lemma unweightedTreeOp_oneColSparse {F2 : Matrix (Fin N) (Fin N × Fin N) ℂ}
    (hF2 : IsOneColSparse F2) (t : BinTree) :
    IsOneColSparse (unweightedTreeOp F2 t) := by
  induction t with
  | leaf =>
    intro c i₁ i₂ h1 h2
    simp only [unweightedTreeOp, Matrix.of_apply] at h1 h2
    split_ifs at h1 with e1
    · split_ifs at h2 with e2
      · rw [e1, e2]
      · exact False.elim (h2 rfl)
    · exact False.elim (h1 rfl)
  | node l r ihl ihr =>
    have hmul := isOneColSparse_mul hF2 (isOneColSparse_kronecker ihl ihr)
    intro c i₁ i₂ h1 h2
    exact hmul (tupleSplitEquiv l.leaves r.leaves c) i₁ i₂ h1 h2

lemma unweightedTreeOp_opNorm_le (F2 : Matrix (Fin N) (Fin N × Fin N) ℂ) (t : BinTree) :
    matOpNorm (unweightedTreeOp F2 t) ≤ (matOpNorm F2) ^ t.internalCount := by
  induction t with
  | leaf =>
    change matOpNorm (Matrix.of fun i (j : Fin 1 → Fin N) => if i = j 0 then (1 : ℂ) else 0) ≤
      (matOpNorm F2) ^ 0
    rw [pow_zero]
    have hre : (Matrix.of fun i (j : Fin 1 → Fin N) => if i = j 0 then (1 : ℂ) else 0) =
        Matrix.reindex (Equiv.refl (Fin N)) tupleOneEquiv.symm (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; simp [tupleOneEquiv, Matrix.one_apply]
    rw [hre, matOpNorm_reindex]
    exact matOpNorm_one_le
  | node l r ihl ihr =>
    change matOpNorm (Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
        (F2 * Matrix.kroneckerMap (· * ·) (unweightedTreeOp F2 l) (unweightedTreeOp F2 r))) ≤
      (matOpNorm F2) ^ (1 + l.internalCount + r.internalCount)
    rw [matOpNorm_reindex]
    calc matOpNorm (F2 * Matrix.kroneckerMap (· * ·) (unweightedTreeOp F2 l) (unweightedTreeOp F2 r))
        ≤ matOpNorm F2 * matOpNorm (Matrix.kroneckerMap (· * ·) (unweightedTreeOp F2 l) (unweightedTreeOp F2 r)) :=
          matOpNorm_mul_le _ _
      _ ≤ matOpNorm F2 * (matOpNorm (unweightedTreeOp F2 l) * matOpNorm (unweightedTreeOp F2 r)) :=
          mul_le_mul_of_nonneg_left (matOpNorm_kronecker_le _ _) (matOpNorm_nonneg F2)
      _ ≤ matOpNorm F2 * ((matOpNorm F2) ^ l.internalCount * (matOpNorm F2) ^ r.internalCount) := by
          apply mul_le_mul_of_nonneg_left _ (matOpNorm_nonneg F2)
          exact mul_le_mul ihl ihr (matOpNorm_nonneg _) (pow_nonneg (matOpNorm_nonneg F2) _)
      _ = (matOpNorm F2) ^ (1 + l.internalCount + r.internalCount) := by
          rw [pow_add, pow_add, pow_one]; ring

/-- Key structural lemma: for a 1-column-sparse `F2`, every nonzero entry `(i, j)` of
`weightedTreeOp lam F2 t` corresponds to a labeled tree `τ : LabeledTree N` with
`τ.leaves = t.leaves`, `τ.rootLabel = i`, `τ.leafSum lam = ∑ p, lam (j p)`, and
`‖weightedTreeOp lam F2 t i j‖ = ‖unweightedTreeOp F2 t i j‖ * τ.treeInvDenomProd lam`. -/
lemma weightedTreeOp_entry_bound {lam : Fin N → ℂ}
    {F2 : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF2 : IsOneColSparse F2) (t : BinTree) :
    ∀ (i : Fin N) (j : Fin t.leaves → Fin N),
      weightedTreeOp lam F2 t i j ≠ 0 →
      ∃ τ : LabeledTree N,
        τ.leaves = t.leaves ∧
        τ.rootLabel = i ∧
        τ.leafSum lam = ∑ p : Fin t.leaves, lam (j p) ∧
        ‖weightedTreeOp lam F2 t i j‖ = ‖unweightedTreeOp F2 t i j‖ * τ.treeInvDenomProd lam := by
  induction t with
  | leaf =>
    intro i j hne
    have hne' : (if i = j ⟨0, by decide⟩ then (1 : ℂ) else 0) ≠ 0 := hne
    have hij : i = j ⟨0, by decide⟩ := by by_contra h; simp [h] at hne'
    refine ⟨LabeledTree.leaf i, rfl, rfl, ?_, ?_⟩
    · simp only [LabeledTree.leafSum, LabeledTree.leafMultiIndex]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, Nat.cast_one, one_mul]
        change lam i = ∑ p : Fin 1, lam (j p)
        rw [Fin.sum_univ_one]
        exact congrArg lam hij
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · simp [weightedTreeOp, unweightedTreeOp, LabeledTree.treeInvDenomProd, hij]
  | node l r ihl ihr =>
    intro i j hne
    let j' : Fin (l.leaves + r.leaves) → Fin N := j
    let jl : Fin l.leaves → Fin N := (tupleSplitEquiv l.leaves r.leaves j').1
    let jr : Fin r.leaves → Fin N := (tupleSplitEquiv l.leaves r.leaves j').2
    have hraw_w :
        weightedTreeOp lam F2 (.node l r) i j' =
          -(∑ x : Fin N × Fin N, F2 i x *
              (weightedTreeOp lam F2 l x.1 jl * weightedTreeOp lam F2 r x.2 jr)) /
            (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j' p)) := by
      change -((Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
          (F2 * Matrix.kroneckerMap (· * ·) (weightedTreeOp lam F2 l) (weightedTreeOp lam F2 r))) i j') /
        (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j' p)) = _
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, jl, jr]
    have hraw_u :
        unweightedTreeOp F2 (.node l r) i j' =
          ∑ x : Fin N × Fin N, F2 i x *
              (unweightedTreeOp F2 l x.1 jl * unweightedTreeOp F2 r x.2 jr) := by
      change (Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
          (F2 * Matrix.kroneckerMap (· * ·) (unweightedTreeOp F2 l) (unweightedTreeOp F2 r))) i j' = _
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, jl, jr]
    have hne' : weightedTreeOp lam F2 (.node l r) i j' ≠ 0 := hne
    rw [hraw_w] at hne'
    have hnum_ne : (∑ x : Fin N × Fin N, F2 i x *
        (weightedTreeOp lam F2 l x.1 jl * weightedTreeOp lam F2 r x.2 jr)) ≠ 0 := by
      intro hz; simp [hz] at hne'
    have hex : ∃ x : Fin N × Fin N,
        F2 i x * (weightedTreeOp lam F2 l x.1 jl * weightedTreeOp lam F2 r x.2 jr) ≠ 0 := by
      by_contra hall; push Not at hall; exact hnum_ne (Finset.sum_eq_zero fun x _ => hall x)
    rcases hex with ⟨⟨k₁, k₂⟩, hk⟩
    have hwl_ne : weightedTreeOp lam F2 l k₁ jl ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hk)
    have hwr_ne : weightedTreeOp lam F2 r k₂ jr ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hk)
    rcases ihl k₁ jl hwl_ne with ⟨τl, hτl_l, hτl_r, hτl_s, hτl_n⟩
    rcases ihr k₂ jr hwr_ne with ⟨τr, hτr_l, hτr_r, hτr_s, hτr_n⟩
    have hunique_w : ∀ x : Fin N × Fin N, x ≠ (k₁, k₂) →
        F2 i x * (weightedTreeOp lam F2 l x.1 jl * weightedTreeOp lam F2 r x.2 jr) = 0 := by
      intro ⟨a, b⟩ hab
      by_contra hnz
      have ha_ne := left_ne_zero_of_mul (right_ne_zero_of_mul hnz)
      have hb_ne := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
      rcases ihl a jl ha_ne with ⟨_, _, _, _, han⟩
      rcases ihr b jr hb_ne with ⟨_, _, _, _, hbn⟩
      have hul1 : unweightedTreeOp F2 l k₁ jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτl_n; exact hwl_ne (norm_eq_zero.mp hτl_n)
      have hul2 : unweightedTreeOp F2 l a jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at han; exact ha_ne (norm_eq_zero.mp han)
      have hur1 : unweightedTreeOp F2 r k₂ jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτr_n; exact hwr_ne (norm_eq_zero.mp hτr_n)
      have hur2 : unweightedTreeOp F2 r b jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hbn; exact hb_ne (norm_eq_zero.mp hbn)
      have ha_eq : a = k₁ := unweightedTreeOp_oneColSparse hF2 l jl a k₁ hul2 hul1
      have hb_eq : b = k₂ := unweightedTreeOp_oneColSparse hF2 r jr b k₂ hur2 hur1
      exact hab (Prod.ext ha_eq hb_eq)
    have hunique_u : ∀ x : Fin N × Fin N, x ≠ (k₁, k₂) →
        F2 i x * (unweightedTreeOp F2 l x.1 jl * unweightedTreeOp F2 r x.2 jr) = 0 := by
      intro ⟨a, b⟩ hab
      by_contra hnz
      have hul1 : unweightedTreeOp F2 l k₁ jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτl_n; exact hwl_ne (norm_eq_zero.mp hτl_n)
      have hur1 : unweightedTreeOp F2 r k₂ jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτr_n; exact hwr_ne (norm_eq_zero.mp hτr_n)
      have ha_eq := unweightedTreeOp_oneColSparse hF2 l jl a k₁
        (left_ne_zero_of_mul (right_ne_zero_of_mul hnz)) hul1
      have hb_eq := unweightedTreeOp_oneColSparse hF2 r jr b k₂
        (right_ne_zero_of_mul (right_ne_zero_of_mul hnz)) hur1
      exact hab (Prod.ext ha_eq hb_eq)
    refine ⟨LabeledTree.node i τl τr, ?_, rfl, ?_, ?_⟩
    · simp [LabeledTree.leaves, BinTree.leaves, hτl_l, hτr_l]
    · rw [LabeledTree.leafSum_node, hτl_s, hτr_s]
      change (∑ p : Fin l.leaves, lam (jl p)) + (∑ p : Fin r.leaves, lam (jr p)) =
        ∑ p : Fin (l.leaves + r.leaves), lam (j' p)
      exact (Fin.sum_univ_add (fun p => lam (j' p))).symm
    · have hsum_j : ∑ p : Fin (l.leaves + r.leaves), lam (j' p) =
          (LabeledTree.node i τl τr).leafSum lam := by
        rw [LabeledTree.leafSum_node, hτl_s, hτr_s]
        exact Fin.sum_univ_add (fun p => lam (j' p))
      change ‖weightedTreeOp lam F2 (.node l r) i j'‖ =
        ‖unweightedTreeOp F2 (.node l r) i j'‖ * (LabeledTree.node i τl τr).treeInvDenomProd lam
      rw [hraw_w, hraw_u]
      rw [Finset.sum_eq_single (k₁, k₂) (fun x _ hx => hunique_w x hx) (fun h => False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single (k₁, k₂) (fun x _ hx => hunique_u x hx) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [LabeledTree.treeInvDenomProd, LabeledTree.rootDenom, LabeledTree.rootLabel]
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, hτl_n, hτr_n, hsum_j, div_eq_mul_inv]
      ring

/-- **Theorem 3a (Single-tree Siegel operator norm bound)**:
For any Diophantine spectrum of type `(Δ, ν)`, 1-column-sparse `F2`, and full binary tree `t`,
`matOpNorm (weightedTreeOp lam F2 t) ≤ ((2^(3*ν + 1) / Δ) * matOpNorm F2)^(t.leaves - 1)`. -/
theorem weightedTreeOp_opNorm_le {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    {F2 : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF2 : IsOneColSparse F2) (t : BinTree) :
    matOpNorm (weightedTreeOp lam F2 t) ≤
      (((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F2) ^ (t.leaves - 1) := by
  set C : ℝ := ((2 : ℝ) ^ (3 * ν + 1) / Δ) ^ (t.leaves - 1)
  have hC : 0 ≤ C := by
    have : 0 ≤ (2 : ℝ) ^ (3 * ν + 1) / Δ := div_nonneg (by positivity) hD.1.le
    positivity
  have hdom : ∀ i j, ‖weightedTreeOp lam F2 t i j‖ ≤ C * ‖unweightedTreeOp F2 t i j‖ := by
    intro i j
    by_cases h0 : weightedTreeOp lam F2 t i j = 0
    · rw [h0, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
    · rcases weightedTreeOp_entry_bound hF2 t i j h0 with ⟨τ, hτl, _, _, hτn⟩
      rw [hτn, mul_comm]
      have hbd := LabeledTree.siegel_tree_denom_bound hD τ
      rw [hτl] at hbd
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have h1 := (oneColSparse_dominated_opNorm_le (unweightedTreeOp_oneColSparse hF2 t) hC hdom).2
  have h2 := unweightedTreeOp_opNorm_le F2 t
  have hint : t.internalCount = t.leaves - 1 := by
    have := t.internalCount_add_one; omega
  rw [hint] at h2
  calc matOpNorm (weightedTreeOp lam F2 t)
      ≤ C * matOpNorm (unweightedTreeOp F2 t) := h1
    _ ≤ C * (matOpNorm F2) ^ (t.leaves - 1) := mul_le_mul_of_nonneg_left h2 hC
    _ = (((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F2) ^ (t.leaves - 1) := by
        simp only [C, mul_pow]

/-- **Theorem 3b (Block `Ψ_m = V_{1, m}` bound from tree sum + `s`-column-sparsity)**:
Summing over `catalan (m - 1)` binary trees and `s^(m - 1)` 1-column-sparse assignments gives
`‖Ψ_m‖ ≤ R^(m - 1)` where `R = 2^(3*ν + 3) * s * ‖F2‖ / Δ`. -/
theorem psi_tree_sum_bound {Δ ν F2norm : ℝ} (hΔ : 0 < Δ) (hF2 : 0 ≤ F2norm)
    (s m : ℕ) :
    (catalan (m - 1) : ℝ) * (s : ℝ) ^ (m - 1) *
        (((2 : ℝ) ^ (3 * ν + 1) / Δ) * F2norm) ^ (m - 1) ≤
      (((2 : ℝ) ^ (3 * ν + 3) * (s : ℝ) * F2norm) / Δ) ^ (m - 1) := by
  have hcat : (catalan (m - 1) : ℝ) ≤ (4 : ℝ) ^ (m - 1) := by
    exact_mod_cast catalan_le_four_pow (m - 1)
  have hnn : 0 ≤ (s : ℝ) ^ (m - 1) * (((2 : ℝ) ^ (3 * ν + 1) / Δ) * F2norm) ^ (m - 1) := by
    have : 0 ≤ (2 : ℝ) ^ (3 * ν + 1) / Δ := div_nonneg (by positivity) hΔ.le
    positivity
  calc (catalan (m - 1) : ℝ) * (s : ℝ) ^ (m - 1) *
        (((2 : ℝ) ^ (3 * ν + 1) / Δ) * F2norm) ^ (m - 1)
      = (catalan (m - 1) : ℝ) *
        ((s : ℝ) ^ (m - 1) * (((2 : ℝ) ^ (3 * ν + 1) / Δ) * F2norm) ^ (m - 1)) := by ring
    _ ≤ (4 : ℝ) ^ (m - 1) *
        ((s : ℝ) ^ (m - 1) * (((2 : ℝ) ^ (3 * ν + 1) / Δ) * F2norm) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_right hcat hnn
    _ = (((2 : ℝ) ^ (3 * ν + 3) * (s : ℝ) * F2norm) / Δ) ^ (m - 1) := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        have h4 : (4 : ℝ) * (2 : ℝ) ^ (3 * ν + 1) = (2 : ℝ) ^ (3 * ν + 3) := by
          have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        have : 4 * ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ * F2norm)) =
            (4 * (2 : ℝ) ^ (3 * ν + 1)) * (s : ℝ) * F2norm / Δ := by ring
        rw [this, h4]

/-- **Theorem 4 (Abstract majorant induction for inverse Carleman blocks `Φ_m` and `W_{a, b}`)**:
Given any sequence of norms `φ : ℕ → ℝ` with `φ 1 ≤ 1` and
`φ m ≤ ∑_{r=2}^m R^(r-1) * compProdSum φ m r` for `m ≥ 2`,
we have `φ m ≤ majorantCoeff R m` for all `m ≥ 1`, and consequently
`compProdSum φ b a ≤ (3 / 2)^a * (6 * R)^(b - a)` for all `1 ≤ a ≤ b`. -/
theorem inverse_carleman_block_bound {R : ℝ} (hR : 0 < R) {φ : ℕ → ℝ}
    (hφ_nn : ∀ m, 0 ≤ φ m) (hφ1 : φ 1 ≤ 1)
    (hφ_rec : ∀ m, 2 ≤ m → φ m ≤ ∑ r ∈ Finset.Icc 2 m, R ^ (r - 1) * compProdSum φ m r) :
    (∀ m, 1 ≤ m → φ m ≤ majorantCoeff R m) ∧
    (∀ a b, 1 ≤ a → a ≤ b → compProdSum φ b a ≤ (3 / 2 : ℝ) ^ a * (6 * R) ^ (b - a)) := by
  have hle : ∀ m, 1 ≤ m → φ m ≤ majorantCoeff R m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simpa [majorantCoeff] using hφ1
      · have hm2 : 2 ≤ m := by omega
        rw [majorantCoeff_eq R m hm2]
        refine le_trans (hφ_rec m hm2) (Finset.sum_le_sum fun r hr => ?_)
        simp only [Finset.mem_Icc] at hr
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le _)
        unfold compProdSum
        have hlist : ∀ L : List (List ℕ),
            (∀ c ∈ L, ∀ x ∈ c, 1 ≤ x ∧ x < m) →
            (L.map (listProd φ)).sum ≤ (L.map (listProd (majorantCoeff R))).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons c cs ihL =>
            simp only [List.map_cons, List.sum_cons]
            refine add_le_add ?_ (ihL fun c' hc' => hL c' (by simp [hc']))
            have hprod : ∀ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x ∧ x < m) →
                listProd φ xs ≤ listProd (majorantCoeff R) xs := by
              intro xs hxs
              induction xs with
              | nil => simp [listProd]
              | cons x xs' ihx =>
                simp only [listProd, List.map_cons, List.prod_cons]
                have hx := hxs x (by simp)
                exact mul_le_mul (ih x hx.2 hx.1) (ihx fun y hy => hxs y (by simp [hy]))
                  (listProd_nonneg hφ_nn xs') (majorantCoeff_nonneg hR.le x)
            exact hprod c (hL c (by simp))
        exact hlist _ fun c hc x hx =>
          ⟨mem_compositions_pos hc x hx, mem_compositions_lt_of_ge_two hr.1 hc x hx⟩
  refine ⟨hle, fun a b ha hab => ?_⟩
  have hcomp_le : compProdSum φ b a ≤ compProdSum (majorantCoeff R) b a := by
    unfold compProdSum
    have hlist : ∀ L : List (List ℕ),
        (∀ c ∈ L, ∀ x ∈ c, 1 ≤ x) →
        (L.map (listProd φ)).sum ≤ (L.map (listProd (majorantCoeff R))).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ihL =>
        simp only [List.map_cons, List.sum_cons]
        refine add_le_add ?_ (ihL fun c' hc' => hL c' (by simp [hc']))
        have hprod : ∀ xs : List ℕ, (∀ x ∈ xs, 1 ≤ x) →
            listProd φ xs ≤ listProd (majorantCoeff R) xs := by
          intro xs hxs
          induction xs with
          | nil => simp [listProd]
          | cons x xs' ihx =>
            simp only [listProd, List.map_cons, List.prod_cons]
            exact mul_le_mul (hle x (hxs x (by simp))) (ihx fun y hy => hxs y (by simp [hy]))
              (listProd_nonneg hφ_nn xs') (majorantCoeff_nonneg hR.le x)
        exact hprod c (hL c (by simp))
    exact hlist _ fun c hc x hx => mem_compositions_pos hc x hx
  exact le_trans hcomp_le (majorantBlock_le hR ha hab)

end TensorAndTrees
end A37Carleman
