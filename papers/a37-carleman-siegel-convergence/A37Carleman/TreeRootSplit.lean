import A37Carleman.TreeCoefficients
import Mathlib.Algebra.BigOperators.NatAntidiagonal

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
    change (∑ ij ∈ Finset.antidiagonal n, ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
      ∑ q ∈ BinaryTree.treesOfNumNodesEq ij.2, f (.node () l q)) = _
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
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

/-- A node term is the product of its two lower-degree terms with exactly
the same nonresonant divisor as the concrete Sylvester coefficient. -/
theorem degreeTreeTerm_node (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {n : ℕ} (r : Fin (n + 1)) (l q : BinaryTree Unit)
    (hl : l.numNodes = r.val) (hq : q.numNodes = n - r.val)
    (i : Fin N) (w : Fin (n + 2) → Fin N) :
    degreeTreeTerm lam F (n + 2) (.node () l q) i w =
      -(∑ p : Fin N × Fin N, F i p *
        (degreeTreeTerm lam F (r.val + 1) l p.1 (leftSplitWord r w) *
         degreeTreeTerm lam F (n + 1 - r.val) q p.2 (rightSplitWord r w))) /
        (lam i - ∑ z : Fin (n + 2), lam (w z)) := by
  classical
  let L := fromMathlibTree l
  let R := fromMathlibTree q
  have hL : l.numNodes + 1 = r.val + 1 := by omega
  have hR : q.numNodes + 1 = n + 1 - r.val := by
    have := r.isLt
    omega
  have hnode : (BinaryTree.node () l q).numNodes + 1 = n + 2 := by
    simp only [BinaryTree.numNodes, hl, hq]
    have := r.isLt
    omega
  have hA : L.leaves = r.val + 1 := (fromMathlibTree_leaves l).trans hL
  have hB : R.leaves = n + 1 - r.val := (fromMathlibTree_leaves q).trans hR
  have hD : L.leaves + R.leaves = n + 2 := by
    rw [hA, hB]
    have := r.isLt
    omega
  let v : Fin (L.leaves + R.leaves) → Fin N := fun z => w (Fin.cast hD z)
  have hleft : (tupleSplitEquiv L.leaves R.leaves v).1 =
      fun p => leftSplitWord r w (Fin.cast hA p) :=
    cast_split_left r _ _ hA hB hD w
  have hright : (tupleSplitEquiv L.leaves R.leaves v).2 =
      fun p => rightSplitWord r w (Fin.cast hB p) :=
    cast_split_right r _ _ hA hB hD w
  have hsum : (∑ z : Fin (L.leaves + R.leaves), lam (v z)) =
      ∑ z : Fin (n + 2), lam (w z) :=
    Fintype.sum_equiv (finCongr hD) _ _ (fun _ => rfl)
  rw [degreeTreeTerm_apply_of_nodes lam F (.node () l q) hnode]
  change -( (F * Matrix.kroneckerMap (· * ·)
      (weightedTreeOp lam F L) (weightedTreeOp lam F R)) i
        (tupleSplitEquiv L.leaves R.leaves v)) /
          (lam i - ∑ z : Fin (L.leaves + R.leaves), lam (v z)) = _
  rw [hsum]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, hleft, hright]
  simp_rw [degreeTreeTerm_apply_of_nodes lam F l hL,
    degreeTreeTerm_apply_of_nodes lam F q hR] <;> rfl

/-- Elementary finite distributivity used to sum independent child trees. -/
theorem sum_child_tree_products {A B Q : Type*} [Fintype Q]
    (S : Finset A) (T : Finset B) (F : Q → ℂ)
    (L : A → Q → ℂ) (R : B → Q → ℂ) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ q : Q, F q * (L a q * R b q)) =
      ∑ q : Q, F q * ((∑ a ∈ S, L a q) * ∑ b ∈ T, R b q) := by
  classical
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

/-- Degree one has precisely the single leaf and equals the identity. -/
theorem treeCoefficient_one (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    treeCoefficient lam F 1 = psiCoefficient lam F 1 := by
  classical
  ext i w
  simp only [treeCoefficient, Nat.sub_self, BinaryTree.treesOfNumNodesEq_zero,
    Finset.sum_singleton]
  rw [degreeTreeTerm_apply_of_nodes lam F BinaryTree.nil (by rfl)]
  rw [psiCoefficient_one]
  rfl

/-- The full tree sum obeys the same nonlinear recurrence as the concrete
Sylvester construction. -/
theorem treeCoefficient_step (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (n : ℕ) :
    treeCoefficient lam F (n + 2) =
      solveSpectralSylvester lam (n + 2) (psiSource F (treeCoefficient lam F) n) := by
  classical
  ext i w
  let d := lam i - ∑ z : Fin (n + 2), lam (w z)
  simp only [treeCoefficient, Matrix.sum_apply]
  rw [show n + 2 - 1 = n + 1 by omega, sum_trees_root_split]
  change _ = -(∑ r : Fin (n + 1), ∑ p : Fin N × Fin N, F i p *
    ((treeCoefficient lam F (r.val + 1)) p.1 (leftSplitWord r w) *
     (treeCoefficient lam F (n + 1 - r.val)) p.2 (rightSplitWord r w))) / d
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  let S := BinaryTree.treesOfNumNodesEq r.val
  let T := BinaryTree.treesOfNumNodesEq (n - r.val)
  let L := fun l : BinaryTree Unit => fun p : Fin N × Fin N =>
    degreeTreeTerm lam F (r.val + 1) l p.1 (leftSplitWord r w)
  let R := fun q : BinaryTree Unit => fun p : Fin N × Fin N =>
    degreeTreeTerm lam F (n + 1 - r.val) q p.2 (rightSplitWord r w)
  calc
    (∑ l ∈ S, ∑ q ∈ T, degreeTreeTerm lam F (n + 2) (.node () l q) i w) =
        ∑ l ∈ S, ∑ q ∈ T, -(∑ p : Fin N × Fin N, F i p * (L l p * R q p)) / d := by
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro q hq
      exact degreeTreeTerm_node lam F r l q
        (BinaryTree.mem_treesOfNumNodesEq.mp hl) (BinaryTree.mem_treesOfNumNodesEq.mp hq) i w
    _ = -(∑ p : Fin N × Fin N, F i p * ((∑ l ∈ S, L l p) * ∑ q ∈ T, R q p)) / d := by
      simp_rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [sum_child_tree_products]
    _ = _ := by
      have hR : n + 1 - r.val - 1 = n - r.val := by have := r.isLt; omega
      simp only [treeCoefficient, Matrix.sum_apply, Nat.add_sub_cancel, hR, S, T, L, R]

/-- Equality of the concrete recursively constructed coefficient and the full
Catalan tree sum, in every positive degree. -/
theorem psiCoefficient_eq_treeCoefficient (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (m : ℕ) (hm : 1 ≤ m) :
    psiCoefficient lam F m = treeCoefficient lam F m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => exact (treeCoefficient_one lam F).symm
    | n + 2 =>
      rw [psiCoefficient_step, treeCoefficient_step]
      congr 1
      ext i w
      unfold psiSource
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have hr := r.isLt
      have hl := ih (r.val + 1) (by omega) (by omega)
      have hq := ih (n + 1 - r.val) (by omega) (by omega)
      simp only [hl, hq]

/-- The concrete coefficients of the actual Sylvester change of coordinates
satisfy the dimension-independent geometric bound. -/
theorem psiCoefficient_norm_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {s : ℕ}
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (m : ℕ) (hm : 1 ≤ m) :
    matOpNorm (psiCoefficient lam F m) ≤
      (R_base Δ ν (matOpNorm F) s) ^ (m - 1) := by
  rw [psiCoefficient_eq_treeCoefficient lam F m hm]
  exact treeCoefficient_norm_le hD hF m


end A37Carleman
