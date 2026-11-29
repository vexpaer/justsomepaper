import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import A37Carleman.TreeAssignments
import A37Carleman.ConcreteCoefficients

/-!
# Finite enumeration of full binary trees and coefficient norm estimates

The enumeration uses Mathlib's independently established Catalan counting theorem.
Every term is a matrix of the requested degree, with an explicit word-index
transport, rather than a formal scalar majorant.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- Mathlib's empty binary tree corresponds to a single leaf. -/
def fromMathlibTree : BinaryTree Unit → BinTree
  | .nil => .leaf
  | .node _ l r => .node (fromMathlibTree l) (fromMathlibTree r)

theorem fromMathlibTree_leaves (t : BinaryTree Unit) :
    (fromMathlibTree t).leaves = t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    simp only [fromMathlibTree, BinTree.leaves, BinaryTree.numNodes, ihl, ihr]
    omega

/-- Reindex a coefficient matrix along equality of its tensor degrees. -/
def transportDegree {a b : ℕ} (h : a = b)
    (M : Matrix (Fin N) (Fin a → Fin N) ℂ) :
    Matrix (Fin N) (Fin b → Fin N) ℂ :=
  Matrix.reindex (Equiv.refl (Fin N))
    (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin N))) M

theorem transportDegree_norm {a b : ℕ} (h : a = b)
    (M : Matrix (Fin N) (Fin a → Fin N) ℂ) :
    matOpNorm (transportDegree h M) = matOpNorm M := by
  exact matOpNorm_reindex _ _ _

/-- A single tree term, padded by zero if its degree differs from m. -/
noncomputable def degreeTreeTerm (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (m : ℕ)
    (t : BinaryTree Unit) : Matrix (Fin N) (Fin m → Fin N) ℂ :=
  if h : (fromMathlibTree t).leaves = m then
    transportDegree h (weightedTreeOp lam F (fromMathlibTree t))
  else 0

/-- The concrete sum of all full binary trees of degree m, for m ≥ 1. -/
noncomputable def treeCoefficient (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (m : ℕ) :
    Matrix (Fin N) (Fin m → Fin N) ℂ :=
  ∑ t ∈ BinaryTree.treesOfNumNodesEq (m - 1), degreeTreeTerm lam F m t

theorem degreeTreeTerm_norm_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {s : ℕ}
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (m : ℕ) (t : BinaryTree Unit) :
    matOpNorm (degreeTreeTerm lam F m t) ≤
      ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (m - 1) := by
  classical
  unfold degreeTreeTerm
  split_ifs with h
  · rw [transportDegree_norm]
    have hb := weightedTreeOp_colSparse_norm_le hD hF (fromMathlibTree t)
    calc
      _ ≤ ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ ((fromMathlibTree t).leaves - 1) := hb
      _ = _ := congrArg (fun k : ℕ => ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (k - 1)) h
  · rw [matOpNorm_zero]
    have h0 : 0 ≤ (2 : ℝ) ^ (3 * ν + 1) / Δ :=
      div_nonneg (by positivity) hD.1.le
    exact pow_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) h0) (matOpNorm_nonneg F)) _

/-- Actual finite tree sum satisfies the degree-dependent geometric norm bound. -/
theorem treeCoefficient_norm_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {s : ℕ}
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F) (m : ℕ) :
    matOpNorm (treeCoefficient lam F m) ≤
      (R_base Δ ν (matOpNorm F) s) ^ (m - 1) := by
  classical
  unfold treeCoefficient
  calc
    _ ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq (m - 1), matOpNorm (degreeTreeTerm lam F m t) :=
      matOpNorm_sum_le _ _
    _ ≤ ∑ _t ∈ BinaryTree.treesOfNumNodesEq (m - 1),
        ((s : ℝ) * ((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (m - 1) :=
      Finset.sum_le_sum fun t _ => degreeTreeTerm_norm_le hD hF m t
    _ = (catalan (m - 1) : ℝ) * (s : ℝ) ^ (m - 1) *
        (((2 : ℝ) ^ (3 * ν + 1) / Δ) * matOpNorm F) ^ (m - 1) := by
      simp only [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan,
        nsmul_eq_mul, mul_pow]
      ring
    _ ≤ _ := by
      unfold R_base
      exact psi_tree_sum_bound hD.1 (matOpNorm_nonneg F) s m

end A37Carleman
