import A37Carleman.Operators

/-!
# Independently assigned sparse kernels on binary trees

Each internal node may use a different one-column-sparse component. This is
required by the multilinear expansion of a general column-sparse quadratic map.
A path is a list of left/right choices starting at the root.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

def assignedUnweightedTreeOp (F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (t : BinTree) → Matrix (Fin N) (Fin t.leaves → Fin N) ℂ
  | .leaf => Matrix.of fun i j => if i = j ⟨0, by decide⟩ then 1 else 0
  | .node l r =>
    Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
      (F2 [] * Matrix.kroneckerMap (· * ·) (assignedUnweightedTreeOp (fun p => F2 (false :: p)) l) (assignedUnweightedTreeOp (fun p => F2 (true :: p)) r))

/-- Weighted (Siegel-divided) binary-tree operator for `t : BinTree`, spectrum `lam`, and `F2`. -/
noncomputable def assignedWeightedTreeOp (lam : Fin N → ℂ) (F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (t : BinTree) → Matrix (Fin N) (Fin t.leaves → Fin N) ℂ
  | .leaf => Matrix.of fun i j => if i = j ⟨0, by decide⟩ then 1 else 0
  | .node l r =>
    let raw : Matrix (Fin N) (Fin (l.leaves + r.leaves) → Fin N) ℂ :=
      Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
        (F2 [] * Matrix.kroneckerMap (· * ·) (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l) (assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r))
    Matrix.of fun i j =>
      -(raw i j) / (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j p))

lemma assignedUnweightedTreeOp_oneColSparse {F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ}
    (hF2 : ∀ p, IsOneColSparse (F2 p)) (t : BinTree) :
    IsOneColSparse (assignedUnweightedTreeOp F2 t) := by
  induction t generalizing F2 with
  | leaf =>
    intro c i₁ i₂ h1 h2
    simp only [assignedUnweightedTreeOp, Matrix.of_apply] at h1 h2
    split_ifs at h1 with e1
    · split_ifs at h2 with e2
      · rw [e1, e2]
      · exact False.elim (h2 rfl)
    · exact False.elim (h1 rfl)
  | node l r ihl ihr =>
    have hl := ihl (F2 := fun p => F2 (false :: p)) (fun p => hF2 (false :: p))
    have hr := ihr (F2 := fun p => F2 (true :: p)) (fun p => hF2 (true :: p))
    have hmul := isOneColSparse_mul (hF2 []) (isOneColSparse_kronecker hl hr)
    intro c i₁ i₂ h1 h2
    exact hmul (tupleSplitEquiv l.leaves r.leaves c) i₁ i₂ h1 h2

lemma assignedUnweightedTreeOp_opNorm_le {B : ℝ} (hB : 0 ≤ B)
    (F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hF : ∀ p, matOpNorm (F2 p) ≤ B) (t : BinTree) :
    matOpNorm (assignedUnweightedTreeOp F2 t) ≤ B ^ t.internalCount := by
  induction t generalizing F2 with
  | leaf =>
    change matOpNorm (Matrix.of fun i (j : Fin 1 → Fin N) => if i = j 0 then (1 : ℂ) else 0) ≤ B ^ 0
    rw [pow_zero]
    have hre : (Matrix.of fun i (j : Fin 1 → Fin N) => if i = j 0 then (1 : ℂ) else 0) =
        Matrix.reindex (Equiv.refl (Fin N)) tupleOneEquiv.symm (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext i j; simp [tupleOneEquiv, Matrix.one_apply]
    rw [hre, matOpNorm_reindex]
    exact matOpNorm_one_le
  | node l r ihl ihr =>
    let L := assignedUnweightedTreeOp (fun p => F2 (false :: p)) l
    let R := assignedUnweightedTreeOp (fun p => F2 (true :: p)) r
    have hL : matOpNorm L ≤ B ^ l.internalCount :=
      ihl _ (fun p => hF (false :: p))
    have hR : matOpNorm R ≤ B ^ r.internalCount :=
      ihr _ (fun p => hF (true :: p))
    change matOpNorm (Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
      (F2 [] * Matrix.kroneckerMap (· * ·) L R)) ≤ B ^ (1 + l.internalCount + r.internalCount)
    rw [matOpNorm_reindex]
    calc matOpNorm (F2 [] * Matrix.kroneckerMap (· * ·) L R)
        ≤ matOpNorm (F2 []) * matOpNorm (Matrix.kroneckerMap (· * ·) L R) := matOpNorm_mul_le _ _
      _ ≤ matOpNorm (F2 []) * (matOpNorm L * matOpNorm R) :=
        mul_le_mul_of_nonneg_left (matOpNorm_kronecker_le _ _) (matOpNorm_nonneg _)
      _ ≤ B * (B ^ l.internalCount * B ^ r.internalCount) := by
        apply mul_le_mul (hF []) (mul_le_mul hL hR (matOpNorm_nonneg _) (pow_nonneg hB _))
          (mul_nonneg (matOpNorm_nonneg _) (matOpNorm_nonneg _)) hB
      _ = B ^ (1 + l.internalCount + r.internalCount) := by
        rw [pow_add, pow_add, pow_one]; ring

lemma assignedWeightedTreeOp_entry_bound {lam : Fin N → ℂ}
    {F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ} (hF2 : ∀ p, IsOneColSparse (F2 p)) (t : BinTree) :
    ∀ (i : Fin N) (j : Fin t.leaves → Fin N),
      assignedWeightedTreeOp lam F2 t i j ≠ 0 →
      ∃ τ : LabeledTree N,
        τ.leaves = t.leaves ∧
        τ.rootLabel = i ∧
        τ.leafSum lam = ∑ p : Fin t.leaves, lam (j p) ∧
        ‖assignedWeightedTreeOp lam F2 t i j‖ = ‖assignedUnweightedTreeOp F2 t i j‖ * τ.treeInvDenomProd lam := by
  induction t generalizing F2 with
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
    · simp [assignedWeightedTreeOp, assignedUnweightedTreeOp, LabeledTree.treeInvDenomProd, hij]
  | node l r ihl ihr =>
    have ihL := ihl (F2 := fun p => F2 (false :: p)) (fun p => hF2 (false :: p))
    have ihR := ihr (F2 := fun p => F2 (true :: p)) (fun p => hF2 (true :: p))
    intro i j hne
    let j' : Fin (l.leaves + r.leaves) → Fin N := j
    let jl : Fin l.leaves → Fin N := (tupleSplitEquiv l.leaves r.leaves j').1
    let jr : Fin r.leaves → Fin N := (tupleSplitEquiv l.leaves r.leaves j').2
    have hraw_w :
        assignedWeightedTreeOp lam F2 (.node l r) i j' =
          -(∑ x : Fin N × Fin N, F2 [] i x *
              (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l x.1 jl * assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r x.2 jr)) /
            (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j' p)) := by
      change -((Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
          (F2 [] * Matrix.kroneckerMap (· * ·) (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l) (assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r))) i j') /
        (lam i - ∑ p : Fin (l.leaves + r.leaves), lam (j' p)) = _
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, jl, jr]
    have hraw_u :
        assignedUnweightedTreeOp F2 (.node l r) i j' =
          ∑ x : Fin N × Fin N, F2 [] i x *
              (assignedUnweightedTreeOp (fun p => F2 (false :: p)) l x.1 jl * assignedUnweightedTreeOp (fun p => F2 (true :: p)) r x.2 jr) := by
      change (Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
          (F2 [] * Matrix.kroneckerMap (· * ·) (assignedUnweightedTreeOp (fun p => F2 (false :: p)) l) (assignedUnweightedTreeOp (fun p => F2 (true :: p)) r))) i j' = _
      simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, jl, jr]
    have hne' : assignedWeightedTreeOp lam F2 (.node l r) i j' ≠ 0 := hne
    rw [hraw_w] at hne'
    have hnum_ne : (∑ x : Fin N × Fin N, F2 [] i x *
        (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l x.1 jl * assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r x.2 jr)) ≠ 0 := by
      intro hz; simp [hz] at hne'
    have hex : ∃ x : Fin N × Fin N,
        F2 [] i x * (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l x.1 jl * assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r x.2 jr) ≠ 0 := by
      by_contra hall; push Not at hall; exact hnum_ne (Finset.sum_eq_zero fun x _ => hall x)
    rcases hex with ⟨⟨k₁, k₂⟩, hk⟩
    have hwl_ne : assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l k₁ jl ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hk)
    have hwr_ne : assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r k₂ jr ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hk)
    rcases ihL k₁ jl hwl_ne with ⟨τl, hτl_l, hτl_r, hτl_s, hτl_n⟩
    rcases ihR k₂ jr hwr_ne with ⟨τr, hτr_l, hτr_r, hτr_s, hτr_n⟩
    have hunique_w : ∀ x : Fin N × Fin N, x ≠ (k₁, k₂) →
        F2 [] i x * (assignedWeightedTreeOp lam (fun p => F2 (false :: p)) l x.1 jl * assignedWeightedTreeOp lam (fun p => F2 (true :: p)) r x.2 jr) = 0 := by
      intro ⟨a, b⟩ hab
      by_contra hnz
      have ha_ne := left_ne_zero_of_mul (right_ne_zero_of_mul hnz)
      have hb_ne := right_ne_zero_of_mul (right_ne_zero_of_mul hnz)
      rcases ihL a jl ha_ne with ⟨_, _, _, _, han⟩
      rcases ihR b jr hb_ne with ⟨_, _, _, _, hbn⟩
      have hul1 : assignedUnweightedTreeOp (fun p => F2 (false :: p)) l k₁ jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτl_n; exact hwl_ne (norm_eq_zero.mp hτl_n)
      have hul2 : assignedUnweightedTreeOp (fun p => F2 (false :: p)) l a jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at han; exact ha_ne (norm_eq_zero.mp han)
      have hur1 : assignedUnweightedTreeOp (fun p => F2 (true :: p)) r k₂ jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτr_n; exact hwr_ne (norm_eq_zero.mp hτr_n)
      have hur2 : assignedUnweightedTreeOp (fun p => F2 (true :: p)) r b jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hbn; exact hb_ne (norm_eq_zero.mp hbn)
      have ha_eq : a = k₁ := assignedUnweightedTreeOp_oneColSparse (fun p => hF2 (false :: p)) l jl a k₁ hul2 hul1
      have hb_eq : b = k₂ := assignedUnweightedTreeOp_oneColSparse (fun p => hF2 (true :: p)) r jr b k₂ hur2 hur1
      exact hab (Prod.ext ha_eq hb_eq)
    have hunique_u : ∀ x : Fin N × Fin N, x ≠ (k₁, k₂) →
        F2 [] i x * (assignedUnweightedTreeOp (fun p => F2 (false :: p)) l x.1 jl * assignedUnweightedTreeOp (fun p => F2 (true :: p)) r x.2 jr) = 0 := by
      intro ⟨a, b⟩ hab
      by_contra hnz
      have hul1 : assignedUnweightedTreeOp (fun p => F2 (false :: p)) l k₁ jl ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτl_n; exact hwl_ne (norm_eq_zero.mp hτl_n)
      have hur1 : assignedUnweightedTreeOp (fun p => F2 (true :: p)) r k₂ jr ≠ 0 := by
        intro hz; rw [hz, norm_zero, zero_mul] at hτr_n; exact hwr_ne (norm_eq_zero.mp hτr_n)
      have ha_eq := assignedUnweightedTreeOp_oneColSparse (fun p => hF2 (false :: p)) l jl a k₁
        (left_ne_zero_of_mul (right_ne_zero_of_mul hnz)) hul1
      have hb_eq := assignedUnweightedTreeOp_oneColSparse (fun p => hF2 (true :: p)) r jr b k₂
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
      change ‖assignedWeightedTreeOp lam F2 (.node l r) i j'‖ =
        ‖assignedUnweightedTreeOp F2 (.node l r) i j'‖ * (LabeledTree.node i τl τr).treeInvDenomProd lam
      rw [hraw_w, hraw_u]
      rw [Finset.sum_eq_single (k₁, k₂) (fun x _ hx => hunique_w x hx) (fun h => False.elim (h (Finset.mem_univ _))),
          Finset.sum_eq_single (k₁, k₂) (fun x _ hx => hunique_u x hx) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [LabeledTree.treeInvDenomProd, LabeledTree.rootDenom, LabeledTree.rootLabel]
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, hτl_n, hτr_n, hsum_j, div_eq_mul_inv]
      ring

theorem assignedWeightedTreeOp_opNorm_le {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    {F2 : List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ} (hF2 : ∀ p, IsOneColSparse (F2 p))
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ p, matOpNorm (F2 p) ≤ B) (t : BinTree) :
    matOpNorm (assignedWeightedTreeOp lam F2 t) ≤
      (((2 : ℝ) ^ (3 * ν + 1) / Δ) * B) ^ (t.leaves - 1) := by
  set C : ℝ := ((2 : ℝ) ^ (3 * ν + 1) / Δ) ^ (t.leaves - 1)
  have hC : 0 ≤ C := by
    have : 0 ≤ (2 : ℝ) ^ (3 * ν + 1) / Δ := div_nonneg (by positivity) hD.1.le
    positivity
  have hdom : ∀ i j, ‖assignedWeightedTreeOp lam F2 t i j‖ ≤ C * ‖assignedUnweightedTreeOp F2 t i j‖ := by
    intro i j
    by_cases h0 : assignedWeightedTreeOp lam F2 t i j = 0
    · rw [h0, norm_zero]; exact mul_nonneg hC (norm_nonneg _)
    · rcases assignedWeightedTreeOp_entry_bound hF2 t i j h0 with ⟨τ, hτl, _, _, hτn⟩
      rw [hτn, mul_comm]
      have hbd := LabeledTree.siegel_tree_denom_bound hD τ
      rw [hτl] at hbd
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have h1 := (oneColSparse_dominated_opNorm_le (assignedUnweightedTreeOp_oneColSparse hF2 t) hC hdom).2
  have h2 := assignedUnweightedTreeOp_opNorm_le hB F2 hF t
  have hint : t.internalCount = t.leaves - 1 := by
    have := t.internalCount_add_one; omega
  rw [hint] at h2
  calc matOpNorm (assignedWeightedTreeOp lam F2 t)
      ≤ C * matOpNorm (assignedUnweightedTreeOp F2 t) := h1
    _ ≤ C * (B) ^ (t.leaves - 1) := mul_le_mul_of_nonneg_left h2 hC
    _ = (((2 : ℝ) ^ (3 * ν + 1) / Δ) * B) ^ (t.leaves - 1) := by
        simp only [C, mul_pow]

end A37Carleman
