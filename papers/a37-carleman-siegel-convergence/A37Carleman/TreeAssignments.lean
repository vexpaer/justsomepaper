import Mathlib.Algebra.BigOperators.Field
import A37Carleman.AssignedTreeOperators

/-!
# Finite choices of sparse components at tree nodes

For a fixed binary tree, assign one of s components independently to each
internal node. The finite assignment type has precisely s^internalCount
elements. The assignment expansion below is a matrix identity, not a
scalar counting assumption.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

def TreeChoices (s : ℕ) : BinTree → Type
  | .leaf => Unit
  | .node l r => Fin s × (TreeChoices s l × TreeChoices s r)

noncomputable instance treeChoicesFintype (s : ℕ) (t : BinTree) :
    Fintype (TreeChoices s t) := by
  induction t with
  | leaf => change Fintype Unit; infer_instance
  | node l r ihl ihr =>
    letI := ihl
    letI := ihr
    change Fintype (Fin s × (TreeChoices s l × TreeChoices s r))
    infer_instance

theorem treeChoices_card (s : ℕ) (t : BinTree) :
    Fintype.card (TreeChoices s t) = s ^ t.internalCount := by
  induction t with
  | leaf =>
    change @Fintype.card Unit (treeChoicesFintype s .leaf) = s ^ 0
    rw [pow_zero]
    exact Fintype.card_unique
  | node l r ihl ihr =>
    let e : TreeChoices s (.node l r) ≃ Fin s × (TreeChoices s l × TreeChoices s r) :=
      { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    calc
      Fintype.card (TreeChoices s (.node l r)) = Fintype.card (Fin s × (TreeChoices s l × TreeChoices s r)) :=
        Fintype.card_congr e
      _ = _ := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ihl, ihr]
        simp only [BinTree.internalCount, pow_add, pow_one]
        ring

/-- Extend a finite assignment to a path-indexed family; invalid paths use zero. -/
def choiceKernel {s : ℕ} (B : Fin s → Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (t : BinTree) → TreeChoices s t → List Bool → Matrix (Fin N) (Fin N × Fin N) ℂ
  | .leaf, _, _ => 0
  | .node _ _, c, [] => B c.1
  | .node l _, c, false :: p => choiceKernel B l c.2.1 p
  | .node _ r, c, true :: p => choiceKernel B r c.2.2 p

theorem choiceKernel_property {s : ℕ} (B : Fin s → Matrix (Fin N) (Fin N × Fin N) ℂ)
    (P : Matrix (Fin N) (Fin N × Fin N) ℂ → Prop)
    (h0 : P 0) (hB : ∀ b, P (B b)) (t : BinTree) :
    ∀ (c : TreeChoices s t) (p : List Bool), P (choiceKernel B t c p) := by
  induction t with
  | leaf => intro c p; exact h0
  | node l r ihl ihr =>
    intro c p
    cases p with
    | nil => exact hB c.1
    | cons b p =>
      cases b
      · exact ihl c.2.1 p
      · exact ihr c.2.2 p

theorem choiceKernel_sparse {s : ℕ} (B : Fin s → Matrix (Fin N) (Fin N × Fin N) ℂ)
    (hB : ∀ b, IsOneColSparse (B b)) (t : BinTree)
    (c : TreeChoices s t) (p : List Bool) :
    IsOneColSparse (choiceKernel B t c p) := by
  apply choiceKernel_property B IsOneColSparse _ hB t c p
  intro q a b ha _
  exact False.elim (ha rfl)

theorem choiceKernel_norm_le {s : ℕ} (B : Fin s → Matrix (Fin N) (Fin N × Fin N) ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ b, matOpNorm (B b) ≤ M)
    (t : BinTree) (c : TreeChoices s t) (p : List Bool) :
    matOpNorm (choiceKernel B t c p) ≤ M := by
  apply choiceKernel_property B (fun X => matOpNorm X ≤ M) _ hB t c p
  simpa only [matOpNorm_zero] using hM

/-- Distribute three independent finite sums and move the common q-sum inside. -/
theorem sum_three_assignments {ι κ μ α : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α]
    (A : ι → α → ℂ) (L : κ → α → ℂ) (R : μ → α → ℂ) :
    (∑ q : α, (∑ b : ι, A b q) * ((∑ l : κ, L l q) * (∑ r : μ, R r q))) =
      ∑ c : ι × (κ × μ), ∑ q : α, A c.1 q * (L c.2.1 q * R c.2.2 q) := by
  classical
  simp only [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]

/-- Actual multilinear expansion of a fixed weighted tree into all independent
sparse component assignments. No sparsity hypothesis is needed for the identity. -/
theorem weightedTreeOp_sum_choices {s : ℕ}
    (lam : Fin N → ℂ) (B : Fin s → Matrix (Fin N) (Fin N × Fin N) ℂ)
    (t : BinTree) :
    weightedTreeOp lam (∑ b : Fin s, B b) t =
      ∑ c : TreeChoices s t, assignedWeightedTreeOp lam (choiceKernel B t c) t := by
  classical
  induction t with
  | leaf =>
    ext a w
    change (if a = w ⟨0, by decide⟩ then (1 : ℂ) else 0) =
      (∑ c : TreeChoices s BinTree.leaf, assignedWeightedTreeOp lam
        (choiceKernel B BinTree.leaf c) BinTree.leaf) a w
    simp only [Matrix.sum_apply, assignedWeightedTreeOp, Matrix.of_apply]
    simp [treeChoices_card, BinTree.internalCount]
  | node l r ihl ihr =>
    ext a w
    let wl := (tupleSplitEquiv l.leaves r.leaves w).1
    let wr := (tupleSplitEquiv l.leaves r.leaves w).2
    let d := lam a - ∑ p : Fin (l.leaves + r.leaves), lam (w p)
    let L := fun c : TreeChoices s l => assignedWeightedTreeOp lam (choiceKernel B l c) l
    let R := fun c : TreeChoices s r => assignedWeightedTreeOp lam (choiceKernel B r c) r
    have hleft : weightedTreeOp lam (∑ b : Fin s, B b) (.node l r) a w =
        -(∑ q : Fin N × Fin N, (∑ b : Fin s, B b a q) *
          ((∑ c : TreeChoices s l, L c q.1 wl) *
           (∑ c : TreeChoices s r, R c q.2 wr))) / d := by
      change -((Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
        ((∑ b : Fin s, B b) * Matrix.kroneckerMap (· * ·)
          (weightedTreeOp lam (∑ b : Fin s, B b) l)
          (weightedTreeOp lam (∑ b : Fin s, B b) r))) a w) / d = _
      rw [ihl, ihr]
      change -(((∑ b : Fin s, B b) * Matrix.kroneckerMap (· * ·)
        (∑ c : TreeChoices s l, L c) (∑ c : TreeChoices s r, R c)) a (wl, wr)) / d = _
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply]
    have hright (c : TreeChoices s (.node l r)) :
        assignedWeightedTreeOp lam (choiceKernel B (.node l r) c) (.node l r) a w =
        -(∑ q : Fin N × Fin N, B c.1 a q *
          (L c.2.1 q.1 wl * R c.2.2 q.2 wr)) / d := by
      change -((Matrix.reindex (Equiv.refl (Fin N)) (tupleSplitEquiv l.leaves r.leaves).symm
        (B c.1 * Matrix.kroneckerMap (· * ·) (L c.2.1) (R c.2.2))) a w) / d = _
      change -((B c.1 * Matrix.kroneckerMap (· * ·) (L c.2.1) (R c.2.2)) a (wl, wr)) / d = _
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [hleft, Matrix.sum_apply]
    simp_rw [hright]
    rw [← Finset.sum_div]
    simp only [Finset.sum_neg_distrib]
    apply congrArg (fun z : ℂ => -z / d)
    calc
      _ = ∑ c : Fin s × (TreeChoices s l × TreeChoices s r),
          ∑ q : Fin N × Fin N, B c.1 a q * (L c.2.1 q.1 wl * R c.2.2 q.2 wr) :=
        sum_three_assignments (fun b q => B b a q)
          (fun c q => L c q.1 wl) (fun c q => R c q.2 wr)
      _ = _ := by
        let e : (Fin s × (TreeChoices s l × TreeChoices s r)) ≃ TreeChoices s (.node l r) :=
          { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Norm estimate for the full tree of a column-sparse matrix, after expanding
each internal node independently. This removes the same-component restriction. -/
theorem weightedTreeOp_colSparse_norm_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {s : ℕ}
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F) (t : BinTree) :
    matOpNorm (weightedTreeOp lam F t) ≤
      ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (t.leaves - 1) := by
  classical
  rcases colSparse_decomp hF with ⟨B, hsum, hsp, hnorm⟩
  conv_lhs => rw [hsum, weightedTreeOp_sum_choices]
  have h := matOpNorm_sum_le Finset.univ
    (fun c : TreeChoices s t => assignedWeightedTreeOp lam (choiceKernel B t c) t)
  apply le_trans h
  have hb : ∀ c : TreeChoices s t,
      matOpNorm (assignedWeightedTreeOp lam (choiceKernel B t c) t) ≤
        (((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (t.leaves - 1) := by
    intro c
    exact assignedWeightedTreeOp_opNorm_le hD
      (choiceKernel_sparse B hsp t c) (matOpNorm_nonneg F)
      (choiceKernel_norm_le B (matOpNorm_nonneg F) hnorm t c) t
  calc
    _ ≤ ∑ _c : TreeChoices s t, (((2 : ℝ) ^ (3 * ν + 1) / Δ) *
          matOpNorm F) ^ (t.leaves - 1) :=
      Finset.sum_le_sum fun c _ => hb c
    _ = _ := by
      have ht : t.internalCount = t.leaves - 1 := by
        have := t.internalCount_add_one; omega
      simp only [Finset.sum_const, Finset.card_univ, treeChoices_card, ht, nsmul_eq_mul,
        Nat.cast_pow]
      rw [← mul_pow]
      congr 1
      ring

end A37Carleman
