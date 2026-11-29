import A37Carleman.ForestBlocks

/-!
# Support and degree-one projection of concrete composition blocks

These identities establish the triangular support needed for finite truncation
and identify the first output block with the original homogeneous coefficients.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

set_option maxHeartbeats 800000

theorem positiveList_length_le_sum (c : List ℕ)
    (h : ∀ x ∈ c, 1 ≤ x) : c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem compositions_empty_of_lt {a b : ℕ} (h : b < a) :
    compositions b a = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have hl := mem_compositions_length hc
  have hs := mem_compositions_sum hc
  have hp := positiveList_length_le_sum c (mem_compositions_pos hc)
  omega

theorem compositionBlock_zero_of_lt
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {a b : ℕ} (h : b < a) :
    compositionBlock P a b = 0 := by
  simp [compositionBlock, compositions_empty_of_lt h]

/-- The concrete coordinate transformations have no blocks below the diagonal. -/
theorem truncatedForwardMatrix_upper
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (i j : TruncatedIndex N k) (h : j.1.val < i.1.val) :
    truncatedForwardMatrix lam F k i j = 0 := by
  change compositionBlock (psiCoefficient lam F) (i.1.val + 1) (j.1.val + 1) i.2 j.2 = 0
  rw [compositionBlock_zero_of_lt _ (by omega)]
  rfl

theorem compositions_one {b : ℕ} (hb : 1 ≤ b) :
    compositions b 1 = [[b]] := by
  cases b with
  | zero => omega
  | succ b => simp [compositions]

/-- Explicit identification of the one-output tensor block.
The empty tail is the scalar identity on the zero-fold tensor product. -/
theorem forestTerm_single_apply
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (b : ℕ) (i : Fin 1 → Fin N) (w : Fin b → Fin N) :
    forestTerm P 1 b [b] i w = P b (i 0) w := by
  classical
  unfold forestTerm
  rw [dif_pos (by rfl : ([b] : List ℕ).length = 1),
    dif_pos (by simp : ([b] : List ℕ).sum = b)]
  simp only [forestBlock]
  change transportBlock _ _ (transportBlock _ _
    (tensorMat (oneOutputBlock (P b))
      (1 : Matrix (Fin 0 → Fin N) (Fin 0 → Fin N) ℂ))) i w = _
  simp only [transportBlock, tensorMat, oneOutputBlock, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.arrowCongr, Equiv.coe_fn_symm_mk,
    Equiv.refl_apply, Equiv.symm_symm, Function.comp_apply, Matrix.kroneckerMap_apply,
    tupleSplitEquiv, tupleOneEquiv]
  have he : ∀ (x y : Fin 0 → Fin N), x = y := fun x y => funext fun z => Fin.elim0 z
  simp only [Matrix.one_apply]
  split_ifs with h
  · simp only [mul_one]
    congr 1
    funext z
    congr 1
    apply Fin.ext
    rfl
  · exact False.elim (h (he _ _))

/-- Exact first row block of the composition matrix. -/
theorem compositionBlock_one_apply
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {b : ℕ} (hb : 1 ≤ b) (i : Fin 1 → Fin N) (w : Fin b → Fin N) :
    compositionBlock P 1 b i w = P b (i 0) w := by
  unfold compositionBlock
  rw [compositions_one hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact forestTerm_single_apply P b i w

/-- The degree-one projection of the concrete forward matrix is precisely
the Sylvester coefficient matrix of the corresponding input degree. -/
theorem truncatedForwardMatrix_first
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {k : ℕ} (hk : 0 < k) (i : Fin 1 → Fin N) (j : TruncatedIndex N k) :
    truncatedForwardMatrix lam F k ⟨⟨0, hk⟩, i⟩ j =
      psiCoefficient lam F (j.1.val + 1) (i 0) j.2 := by
  exact compositionBlock_one_apply (psiCoefficient lam F) (by omega) i j.2

end A37Carleman
