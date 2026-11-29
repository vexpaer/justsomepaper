import A37Carleman.TreeCoefficients

/-!
# Root splitting and degree transport for the concrete tree expansion

These lemmas connect the Catalan enumeration to the ordered-word split in the
Sylvester recurrence. All tree sizes and index transports are explicit.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- Decompose the sum over trees with n+1 internal nodes into the root split
and the independent left and right subtrees. -/
theorem sum_trees_root_split {A : Type*} [AddCommMonoid A]
    (n : ℕ) (f : BinaryTree Unit → A) :
    (∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), f t) =
      ∑ r : Fin (n + 1),
        ∑ l ∈ BinaryTree.treesOfNumNodesEq r.val,
          ∑ q ∈ BinaryTree.treesOfNumNodesEq (n - r.val), f (.node () l q) := by
  classical
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · simp only [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ∑ l ∈ BinaryTree.treesOfNumNodesEq a,
        ∑ q ∈ BinaryTree.treesOfNumNodesEq b, f (.node () l q)) n, Finset.sum_range]
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
    aesop

/-- Entrywise form of degree transport: a word is transported via the canonical
finite ordinal cast, so no arbitrary choice of ordering enters the matrices. -/
theorem transportDegree_apply {a b : ℕ} (h : a = b)
    (M : Matrix (Fin N) (Fin a → Fin N) ℂ)
    (i : Fin N) (w : Fin b → Fin N) :
    transportDegree h M i w = M i (fun p => w (Fin.cast h p)) := by
  subst b
  simp [transportDegree, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr]

/-- Evaluation of a term on the exact degree of its tree. -/
theorem degreeTreeTerm_apply_of_nodes (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) {m : ℕ}
    (t : BinaryTree Unit) (ht : t.numNodes + 1 = m)
    (i : Fin N) (w : Fin m → Fin N) :
    degreeTreeTerm lam F m t i w =
      weightedTreeOp lam F (fromMathlibTree t) i
        (fun p => w (Fin.cast ((fromMathlibTree_leaves t).trans ht) p)) := by
  classical
  unfold degreeTreeTerm
  rw [dif_pos ((fromMathlibTree_leaves t).trans ht), transportDegree_apply]

/-- For a tree whose left and right subtrees have the given degrees, the
transported word splits into exactly the two words of the concrete recurrence. -/
theorem cast_split_left {n : ℕ} (r : Fin (n + 1))
    (a b : ℕ) (ha : a = r.val + 1) (hb : b = n + 1 - r.val)
    (h : a + b = n + 2) (w : Fin (n + 2) → Fin N) :
    (fun p : Fin a => w (Fin.cast h (Fin.castAdd b p))) =
      fun p : Fin a => leftSplitWord r w (Fin.cast ha p) := by
  funext p
  congr 1
  apply Fin.ext
  rfl

theorem cast_split_right {n : ℕ} (r : Fin (n + 1))
    (a b : ℕ) (ha : a = r.val + 1) (hb : b = n + 1 - r.val)
    (h : a + b = n + 2) (w : Fin (n + 2) → Fin N) :
    (fun p : Fin b => w (Fin.cast h (Fin.natAdd a p))) =
      fun p : Fin b => rightSplitWord r w (Fin.cast hb p) := by
  funext p
  congr 1
  apply Fin.ext
  change a + p.val = r.val + 1 + p.val
  rw [ha]

end A37Carleman
