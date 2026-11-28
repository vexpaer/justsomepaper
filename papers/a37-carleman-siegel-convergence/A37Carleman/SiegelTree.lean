import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Siegel–Pöschel Tree-Cancellation Lemma for A37

This file formalizes the rooted full binary tree machinery and the dimension-free
Siegel–Pöschel small-denominator product bound used to prove Carleman convergence
for nonresonant systems in the Siegel domain (Open Quantum Problem A37).

Main results:
- `descendant_denom_sum_ge`: Diophantine separation between an internal node and any proper descendant.
- `smallNodeCount_le`: Siegel–Pöschel counting lemma `M * (n_M(t) + 1) ≤ 2 * t.leaves` for `M < t.leaves`.
- `dyadic_smallNodeCount_sum_le`: `∑_{q < K} n_{2^q}(t) ≤ 3 * (t.leaves - 1)`.
- `siegel_tree_denom_bound`: `∏_{u ∈ V_I(t)} δ(u)⁻¹ ≤ (2^(3*ν + 1) / Δ)^(t.leaves - 1)`.
- `catalan_le_four_pow`: `catalan n ≤ 4 ^ n`.
-/

namespace A37Carleman

open scoped BigOperators Classical

/-- Unlabeled rooted full binary trees. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree
  deriving DecidableEq, Repr

namespace BinTree

/-- Number of leaves of a binary tree. -/
def leaves : BinTree → ℕ
  | leaf => 1
  | node l r => l.leaves + r.leaves

/-- Number of internal nodes of a binary tree. -/
def internalCount : BinTree → ℕ
  | leaf => 0
  | node l r => 1 + l.internalCount + r.internalCount

lemma leaves_pos (t : BinTree) : 1 ≤ t.leaves := by
  induction t with
  | leaf => exact le_rfl
  | node l r ihl ihr => simp [leaves]; omega

lemma internalCount_add_one (t : BinTree) : t.internalCount + 1 = t.leaves := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => simp [internalCount, leaves]; omega

end BinTree

/-- Catalan number bound `catalan n ≤ 4 ^ n`. -/
theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h1 : catalan n * (n + 1) = (2 * n).choose n := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom n)
  have h2 : (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow (2 * n) n
  have h3 : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  have h4 : catalan n ≤ catalan n * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  omega

/-- Diophantine condition of type `(Δ, ν)` on a spectrum `lam : Fin N → ℂ`. -/
def IsDiophantine {N : ℕ} (lam : Fin N → ℂ) (Δ ν : ℝ) : Prop :=
  0 < Δ ∧ 0 < ν ∧
  ∀ (i : Fin N) (α : Fin N → ℕ), 2 ≤ ∑ j, α j →
    Δ * (((∑ j, α j : ℕ) : ℝ) - 1) ^ (-ν) ≤ ‖lam i - ∑ j, (α j : ℂ) * lam j‖

/-- Rooted full binary tree with node labels in `Fin N`. -/
inductive LabeledTree (N : ℕ) where
  | leaf (i : Fin N) : LabeledTree N
  | node (i : Fin N) (l r : LabeledTree N) : LabeledTree N
  deriving DecidableEq

namespace LabeledTree

variable {N : ℕ}

/-- Underlying unlabeled shape of a labeled tree. -/
def shape : LabeledTree N → BinTree
  | leaf _ => .leaf
  | node _ l r => .node l.shape r.shape

/-- Number of leaves. -/
def leaves : LabeledTree N → ℕ
  | leaf _ => 1
  | node _ l r => l.leaves + r.leaves

/-- Number of internal nodes. -/
def internalCount : LabeledTree N → ℕ
  | leaf _ => 0
  | node _ l r => 1 + l.internalCount + r.internalCount

lemma leaves_pos (t : LabeledTree N) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ => exact le_rfl
  | node _ l r ihl ihr => simp [leaves]; omega

lemma internalCount_add_one (t : LabeledTree N) : t.internalCount + 1 = t.leaves := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr => simp [internalCount, leaves]; omega

/-- Label at the root node. -/
def rootLabel : LabeledTree N → Fin N
  | leaf i => i
  | node i _ _ => i

/-- Multi-index counting how many leaves carry each label `j : Fin N`. -/
def leafMultiIndex : LabeledTree N → (Fin N → ℕ)
  | leaf i => Pi.single i 1
  | node _ l r => l.leafMultiIndex + r.leafMultiIndex

lemma sum_leafMultiIndex (t : LabeledTree N) : ∑ j, t.leafMultiIndex j = t.leaves := by
  induction t with
  | leaf i =>
    simp [leafMultiIndex, leaves]
  | node _ l r ihl ihr =>
    simp only [leafMultiIndex, Pi.add_apply, Finset.sum_add_distrib, leaves, ihl, ihr]

/-- Sum of eigenvalues over all leaves of `t`. -/
def leafSum (lam : Fin N → ℂ) (t : LabeledTree N) : ℂ :=
  ∑ j, (t.leafMultiIndex j : ℂ) * lam j

lemma leafSum_node (lam : Fin N → ℂ) (i : Fin N) (l r : LabeledTree N) :
    (node i l r).leafSum lam = l.leafSum lam + r.leafSum lam := by
  simp only [leafSum, leafMultiIndex, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- Small denominator `δ(u) = |λ_{h(u)} - ∑_{w ∈ B(u)} λ_{h(w)}|` at the root of `t`. -/
noncomputable def rootDenom (lam : Fin N → ℂ) (t : LabeledTree N) : ℝ :=
  ‖lam t.rootLabel - t.leafSum lam‖

/-- Product of inverse denominators `∏_{u ∈ V_I(t)} δ(u)⁻¹` over all internal nodes of `t`. -/
noncomputable def treeInvDenomProd (lam : Fin N → ℂ) : LabeledTree N → ℝ
  | leaf _ => 1
  | node i l r =>
    (rootDenom lam (node i l r))⁻¹ * l.treeInvDenomProd lam * r.treeInvDenomProd lam

lemma treeInvDenomProd_nonneg (lam : Fin N → ℂ) (t : LabeledTree N) :
    0 ≤ t.treeInvDenomProd lam := by
  induction t with
  | leaf _ => simp [treeInvDenomProd]
  | node i l r ihl ihr =>
    simp only [treeInvDenomProd]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ihl) ihr

/-- Reflexive-transitive subtree relation `IsSubtree v t` ("`v` is a subtree of `t`"). -/
inductive IsSubtree : LabeledTree N → LabeledTree N → Prop
  | refl (t : LabeledTree N) : IsSubtree t t
  | left {v l r : LabeledTree N} (i : Fin N) : IsSubtree v l → IsSubtree v (node i l r)
  | right {v l r : LabeledTree N} (i : Fin N) : IsSubtree v r → IsSubtree v (node i l r)

/-- Proper subtree relation: `v` is a subtree of either the left or right child of `t`. -/
def IsProperSubtree (v t : LabeledTree N) : Prop :=
  match t with
  | leaf _ => False
  | node _ l r => IsSubtree v l ∨ IsSubtree v r

lemma IsSubtree.leafMultiIndex_decomp {v t : LabeledTree N} (h : IsSubtree v t) :
    ∃ β : Fin N → ℕ, t.leafMultiIndex = v.leafMultiIndex + β := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @left l r i _ ih =>
    rcases ih with ⟨β, hβ⟩
    refine ⟨β + r.leafMultiIndex, ?_⟩
    simp [leafMultiIndex, hβ, add_assoc]
  | @right l r i _ ih =>
    rcases ih with ⟨β, hβ⟩
    refine ⟨l.leafMultiIndex + β, ?_⟩
    simp [leafMultiIndex, hβ, add_left_comm, add_comm]

lemma IsSubtree.leaves_le {v t : LabeledTree N} (h : IsSubtree v t) : v.leaves ≤ t.leaves := by
  induction h with
  | refl => exact le_rfl
  | left _ _ ih => simp [leaves]; omega
  | right _ _ ih => simp [leaves]; omega

lemma IsProperSubtree.leaves_lt {v t : LabeledTree N} (h : IsProperSubtree v t) :
    v.leaves < t.leaves := by
  cases t with
  | leaf _ => exact False.elim h
  | node _ l r =>
    simp only [leaves]
    rcases h with hl | hr
    · have := hl.leaves_le
      have := r.leaves_pos
      omega
    · have := hr.leaves_le
      have := l.leaves_pos
      omega

lemma IsProperSubtree.to_isSubtree {v t : LabeledTree N} (h : IsProperSubtree v t) :
    IsSubtree v t := by
  cases t with
  | leaf _ => exact False.elim h
  | node i l r =>
    rcases h with hl | hr
    · exact IsSubtree.left i hl
    · exact IsSubtree.right i hr

/-- **Lemma 1 (Proper-descendant Diophantine separation)**:
If `v` is a proper subtree of `u`, then `δ(u) + δ(v) ≥ Δ * (|B(u)| - |B(v)|)^(-ν)`. -/
theorem descendant_denom_sum_ge {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {v u : LabeledTree N} (hsub : IsProperSubtree v u) :
    Δ * ((u.leaves - v.leaves : ℕ) : ℝ) ^ (-ν) ≤ rootDenom lam u + rootDenom lam v := by
  rcases hsub.to_isSubtree.leafMultiIndex_decomp with ⟨β, hβ⟩
  have hlt : v.leaves < u.leaves := hsub.leaves_lt
  have hsumβ : ∑ j, β j = u.leaves - v.leaves := by
    have h1 : ∑ j, u.leafMultiIndex j = ∑ j, v.leafMultiIndex j + ∑ j, β j := by
      rw [hβ]
      simp [Finset.sum_add_distrib]
    rw [u.sum_leafMultiIndex, v.sum_leafMultiIndex] at h1
    omega
  let α : Fin N → ℕ := β + Pi.single v.rootLabel 1
  have hsumα : ∑ j, α j = (u.leaves - v.leaves) + 1 := by
    simp [α, Finset.sum_add_distrib, hsumβ]
  have hge2 : 2 ≤ ∑ j, α j := by omega
  have hdioph := hD.2.2 u.rootLabel α hge2
  have hcast : (((∑ j, α j : ℕ) : ℝ) - 1) = ((u.leaves - v.leaves : ℕ) : ℝ) := by
    rw [hsumα]
    push_cast
    ring
  rw [hcast] at hdioph
  have hsum_eq :
      lam u.rootLabel - ∑ j, (α j : ℂ) * lam j =
      (lam u.rootLabel - u.leafSum lam) - (lam v.rootLabel - v.leafSum lam) := by
    have hu : u.leafSum lam = v.leafSum lam + ∑ j, (β j : ℂ) * lam j := by
      simp only [leafSum, hβ, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have hαc : ∑ j, (α j : ℂ) * lam j = ∑ j, (β j : ℂ) * lam j + lam v.rootLabel := by
      simp only [α, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single v.rootLabel]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hu, hαc]
    ring
  have htri :
      ‖lam u.rootLabel - ∑ j, (α j : ℂ) * lam j‖ ≤ rootDenom lam u + rootDenom lam v := by
    rw [hsum_eq]
    exact norm_sub_le (lam u.rootLabel - u.leafSum lam) (lam v.rootLabel - v.leafSum lam)
  exact le_trans hdioph htri

/-- Predicate that the root of `t` has a small denominator at scale `M`. -/
noncomputable def isSmall (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) (t : LabeledTree N) : Prop :=
  rootDenom lam t < (Δ / 2) * (M : ℝ) ^ (-ν)

/-- Number of internal nodes `u` of `t` with `δ(u) < (Δ / 2) * M^(-ν)`. -/
noncomputable def smallNodeCount (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) : LabeledTree N → ℕ
  | leaf _ => 0
  | node i l r =>
    (if isSmall lam Δ ν M (node i l r) then 1 else 0) +
      l.smallNodeCount lam Δ ν M + r.smallNodeCount lam Δ ν M

/-- List of maximal (highest) small internal subtrees of `t`. -/
noncomputable def maxSmallList (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) : LabeledTree N → List (LabeledTree N)
  | leaf _ => []
  | node i l r =>
    if isSmall lam Δ ν M (node i l r) then [node i l r]
    else l.maxSmallList lam Δ ν M ++ r.maxSmallList lam Δ ν M

lemma not_leaf_mem_maxSmallList (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) (t : LabeledTree N)
    (j : Fin N) : leaf j ∉ t.maxSmallList lam Δ ν M := by
  induction t with
  | leaf _ => simp [maxSmallList]
  | node i l r ihl ihr =>
    simp only [maxSmallList]
    split_ifs
    · simp
    · simp [ihl, ihr]

lemma smallNodeCount_le_internalCount (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) (t : LabeledTree N) :
    t.smallNodeCount lam Δ ν M ≤ t.internalCount := by
  induction t with
  | leaf _ => exact le_rfl
  | node i l r ihl ihr =>
    simp only [smallNodeCount, internalCount]
    split_ifs <;> omega

lemma smallNodeCount_eq_sum_maxSmallList (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) (t : LabeledTree N) :
    t.smallNodeCount lam Δ ν M =
      ((t.maxSmallList lam Δ ν M).map (fun v => v.smallNodeCount lam Δ ν M)).sum := by
  induction t with
  | leaf _ => simp [smallNodeCount, maxSmallList]
  | node i l r ihl ihr =>
    by_cases h : isSmall lam Δ ν M (node i l r)
    · simp [maxSmallList, h]
    · simp [smallNodeCount, maxSmallList, h, ihl, ihr]

lemma sum_leaves_maxSmallList_le (lam : Fin N → ℂ) (Δ ν : ℝ) (M : ℕ) (t : LabeledTree N) :
    ((t.maxSmallList lam Δ ν M).map LabeledTree.leaves).sum ≤ t.leaves := by
  induction t with
  | leaf _ => simp [maxSmallList, leaves]
  | node i l r ihl ihr =>
    by_cases h : isSmall lam Δ ν M (node i l r)
    · simp [maxSmallList, h]
    · simp only [maxSmallList, h, ↓reduceIte, List.map_append, List.sum_append, leaves]
      omega

lemma mem_maxSmallList_isSmall {lam : Fin N → ℂ} {Δ ν : ℝ} {M : ℕ} {t v : LabeledTree N}
    (hv : v ∈ t.maxSmallList lam Δ ν M) : isSmall lam Δ ν M v := by
  induction t with
  | leaf _ => simp [maxSmallList] at hv
  | node i l r ihl ihr =>
    simp only [maxSmallList] at hv
    split_ifs at hv with h
    · simp at hv; rwa [hv]
    · rw [List.mem_append] at hv
      rcases hv with hl | hr
      · exact ihl hl
      · exact ihr hr

lemma mem_maxSmallList_isSubtree {lam : Fin N → ℂ} {Δ ν : ℝ} {M : ℕ} {t v : LabeledTree N}
    (hv : v ∈ t.maxSmallList lam Δ ν M) : IsSubtree v t := by
  induction t with
  | leaf _ => simp [maxSmallList] at hv
  | node i l r ihl ihr =>
    simp only [maxSmallList] at hv
    split_ifs at hv with h
    · simp at hv; rw [hv]; exact IsSubtree.refl _
    · rw [List.mem_append] at hv
      rcases hv with hl | hr
      · exact IsSubtree.left i (ihl hl)
      · exact IsSubtree.right i (ihr hr)

lemma rootDenom_ge_of_node {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (i : Fin N) (l r : LabeledTree N) :
    Δ * (((node i l r).leaves : ℝ) - 1) ^ (-ν) ≤ rootDenom lam (node i l r) := by
  have hge2 : 2 ≤ ∑ j, (node i l r).leafMultiIndex j := by
    rw [sum_leafMultiIndex]
    have := l.leaves_pos
    have := r.leaves_pos
    simp [leaves]; omega
  have h := hD.2.2 i (node i l r).leafMultiIndex hge2
  rw [sum_leafMultiIndex] at h
  exact h

lemma not_isSmall_of_leaves_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ} (hM : 1 ≤ M)
    {i : Fin N} {l r : LabeledTree N} (hle : (node i l r).leaves ≤ M) :
    ¬ isSmall lam Δ ν M (node i l r) := by
  intro hsmall
  have hge := rootDenom_ge_of_node hD i l r
  have hlpos := l.leaves_pos
  have hrpos := r.leaves_pos
  have hm1_pos : (0 : ℝ) < ((node i l r).leaves : ℝ) - 1 := by
    have : 2 ≤ (node i l r).leaves := by simp [leaves]; omega
    have : (2 : ℝ) ≤ ((node i l r).leaves : ℝ) := by exact_mod_cast this
    linarith
  have hm1_le : ((node i l r).leaves : ℝ) - 1 ≤ (M : ℝ) := by
    have : ((node i l r).leaves : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith
  have hpow : (M : ℝ) ^ (-ν) ≤ (((node i l r).leaves : ℝ) - 1) ^ (-ν) :=
    Real.rpow_le_rpow_of_nonpos hm1_pos hm1_le (by linarith [hD.2.1])
  have hpos_pow : 0 < (M : ℝ) ^ (-ν) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) _
  have h1 : Δ * (M : ℝ) ^ (-ν) ≤ rootDenom lam (node i l r) :=
    le_trans (mul_le_mul_of_nonneg_left hpow hD.1.le) hge
  have h2 : (Δ / 2) * (M : ℝ) ^ (-ν) < Δ * (M : ℝ) ^ (-ν) := by
    nlinarith [hD.1, hpos_pow]
  exact not_lt_of_ge h1 (lt_trans hsmall h2)

/-- If `t.leaves ≤ M`, then `t` has zero small internal nodes at scale `M`. -/
theorem smallNodeCount_eq_zero_of_leaves_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ} (hM : 1 ≤ M) {t : LabeledTree N} (hle : t.leaves ≤ M) :
    t.smallNodeCount lam Δ ν M = 0 := by
  induction t with
  | leaf _ => rfl
  | node i l r ihl ihr =>
    have hnot := not_isSmall_of_leaves_le hD hM hle
    have hll : l.leaves ≤ M := by simp [leaves] at hle; omega
    have hrl : r.leaves ≤ M := by simp [leaves] at hle; omega
    simp [smallNodeCount, hnot, ihl hll, ihr hrl]

lemma leaves_gt_of_isSmall {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ} (hM : 1 ≤ M)
    {t : LabeledTree N} (ht : t.leaves ≥ 2) (hsmall : isSmall lam Δ ν M t) :
    M < t.leaves := by
  cases t with
  | leaf _ => simp [leaves] at ht
  | node i l r =>
    by_contra hle
    push Not at hle
    exact not_isSmall_of_leaves_le hD hM hle hsmall

lemma leaves_diff_gt_of_both_isSmall {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ}
    {v u : LabeledTree N} (hsub : IsProperSubtree v u)
    (hu : isSmall lam Δ ν M u) (hv : isSmall lam Δ ν M v) :
    M < u.leaves - v.leaves := by
  by_contra hle
  push Not at hle
  have hsep := descendant_denom_sum_ge hD hsub
  have hdiff_pos : 0 < u.leaves - v.leaves := Nat.sub_pos_of_lt hsub.leaves_lt
  have hdiff_pos_r : (0 : ℝ) < ((u.leaves - v.leaves : ℕ) : ℝ) := by exact_mod_cast hdiff_pos
  have hdiff_le_r : ((u.leaves - v.leaves : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
  have hpow : (M : ℝ) ^ (-ν) ≤ ((u.leaves - v.leaves : ℕ) : ℝ) ^ (-ν) :=
    Real.rpow_le_rpow_of_nonpos hdiff_pos_r hdiff_le_r (by linarith [hD.2.1])
  have h1 : Δ * (M : ℝ) ^ (-ν) ≤ rootDenom lam u + rootDenom lam v :=
    le_trans (mul_le_mul_of_nonneg_left hpow hD.1.le) hsep
  unfold isSmall at hu hv
  linarith

/-- Helper: strong induction on `t.leaves` for the Siegel–Pöschel counting lemma. -/
private lemma smallNodeCount_le_aux {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ} (hM : 1 ≤ M) :
    ∀ n : ℕ, ∀ t : LabeledTree N, t.leaves ≤ n → M < t.leaves →
      M * (t.smallNodeCount lam Δ ν M + 1) ≤ 2 * t.leaves := by
  intro n
  induction n with
  | zero =>
    intro t hle hlt; omega
  | succ n ih =>
    intro t hle hlt
    cases t with
    | leaf _ =>
      simp [leaves] at hlt; omega
    | node i l r =>
      have hl_le : l.leaves ≤ n := by
        have := r.leaves_pos; simp [leaves] at hle; omega
      have hr_le : r.leaves ≤ n := by
        have := l.leaves_pos; simp [leaves] at hle; omega
      by_cases hroot : isSmall lam Δ ν M (node i l r)
      · -- Root is small: decompose via maximal small proper descendants S
        let S := l.maxSmallList lam Δ ν M ++ r.maxSmallList lam Δ ν M
        have hcount : (node i l r).smallNodeCount lam Δ ν M =
            1 + (S.map (fun v => v.smallNodeCount lam Δ ν M)).sum := by
          simp only [smallNodeCount, hroot, ↓reduceIte, S, List.map_append, List.sum_append]
          rw [smallNodeCount_eq_sum_maxSmallList lam Δ ν M l,
              smallNodeCount_eq_sum_maxSmallList lam Δ ν M r]
          omega
        have hsum_leaves : (S.map LabeledTree.leaves).sum ≤ (node i l r).leaves := by
          simp only [S, List.map_append, List.sum_append, leaves]
          have h1 := sum_leaves_maxSmallList_le lam Δ ν M l
          have h2 := sum_leaves_maxSmallList_le lam Δ ν M r
          omega
        have hmem_prop : ∀ v ∈ S, IsProperSubtree v (node i l r) ∧ isSmall lam Δ ν M v ∧
            M < v.leaves ∧ v.leaves ≤ n ∧ M < (node i l r).leaves - v.leaves := by
          intro v hv
          rw [List.mem_append] at hv
          have hsub : IsProperSubtree v (node i l r) := by
            rcases hv with hvl | hvr
            · exact Or.inl (mem_maxSmallList_isSubtree hvl)
            · exact Or.inr (mem_maxSmallList_isSubtree hvr)
          have hsm : isSmall lam Δ ν M v := by
            rcases hv with hvl | hvr
            · exact mem_maxSmallList_isSmall hvl
            · exact mem_maxSmallList_isSmall hvr
          have hdiff := leaves_diff_gt_of_both_isSmall hD hsub hroot hsm
          have hv_node : 2 ≤ v.leaves := by
            cases v with
            | leaf j =>
              rcases hv with hvl | hvr
              · exact False.elim (not_leaf_mem_maxSmallList lam Δ ν M l j hvl)
              · exact False.elim (not_leaf_mem_maxSmallList lam Δ ν M r j hvr)
            | node _ vl vr =>
              have := vl.leaves_pos; have := vr.leaves_pos; simp [leaves]; omega
          have hv_gt := leaves_gt_of_isSmall hD hM hv_node hsm
          have hv_lt := hsub.leaves_lt
          exact ⟨hsub, hsm, hv_gt, by omega, hdiff⟩
        have hS_bound : M * ((S.map (fun v => v.smallNodeCount lam Δ ν M)).sum + S.length) ≤
            2 * (S.map LabeledTree.leaves).sum := by
          have haux : ∀ L : List (LabeledTree N),
              (∀ v ∈ L, M * (v.smallNodeCount lam Δ ν M + 1) ≤ 2 * v.leaves) →
              M * ((L.map (fun v => v.smallNodeCount lam Δ ν M)).sum + L.length) ≤
                2 * (L.map LabeledTree.leaves).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons v vs ihL =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hv := hL v (by simp)
              have hvs := ihL (fun w hw => hL w (by simp [hw]))
              calc M * (v.smallNodeCount lam Δ ν M +
                      (vs.map (fun v => v.smallNodeCount lam Δ ν M)).sum + (vs.length + 1))
                  = M * (v.smallNodeCount lam Δ ν M + 1) +
                    M * ((vs.map (fun v => v.smallNodeCount lam Δ ν M)).sum + vs.length) := by ring
                _ ≤ 2 * v.leaves + 2 * (vs.map LabeledTree.leaves).sum := Nat.add_le_add hv hvs
                _ = 2 * (v.leaves + (vs.map LabeledTree.leaves).sum) := by ring
          exact haux S (fun v hv => by
            rcases hmem_prop v hv with ⟨_, _, hv_gt, hv_le, _⟩
            exact ih v hv_le hv_gt)
        rw [hcount]
        rcases hlen : S with _ | ⟨v, _ | ⟨w, rest⟩⟩
        · simp only [List.map_nil, List.sum_nil]
          omega
        · have hv_mem : v ∈ S := by rw [hlen]; simp
          rcases hmem_prop v hv_mem with ⟨_, _, hv_gt, hv_le, hdiff⟩
          have hiv := ih v hv_le hv_gt
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have : M * (1 + v.smallNodeCount lam Δ ν M + 1) =
              M * (v.smallNodeCount lam Δ ν M + 1) + M := by ring
          rw [this]
          omega
        · have hge2 : 2 ≤ S.length := by rw [hlen]; simp
          have hstep : M * (1 + (S.map (fun v => v.smallNodeCount lam Δ ν M)).sum + 1) ≤
              M * ((S.map (fun v => v.smallNodeCount lam Δ ν M)).sum + S.length) := by
            apply Nat.mul_le_mul_left
            omega
          rw [← hlen]
          exact le_trans hstep (le_trans hS_bound (by omega))
      · -- Root is NOT small
        simp only [smallNodeCount, hroot, ↓reduceIte, zero_add]
        by_cases hll : M < l.leaves
        · by_cases hrl : M < r.leaves
          · have h1 := ih l hl_le hll
            have h2 := ih r hr_le hrl
            simp only [leaves]
            calc M * (l.smallNodeCount lam Δ ν M + r.smallNodeCount lam Δ ν M + 1)
                ≤ M * (l.smallNodeCount lam Δ ν M + 1) + M * (r.smallNodeCount lam Δ ν M + 1) := by
                  nlinarith
              _ ≤ 2 * l.leaves + 2 * r.leaves := Nat.add_le_add h1 h2
              _ = 2 * (l.leaves + r.leaves) := by ring
          · push Not at hrl
            have hr0 := smallNodeCount_eq_zero_of_leaves_le hD hM hrl
            have h1 := ih l hl_le hll
            rw [hr0, add_zero]
            simp only [leaves]
            omega
        · push Not at hll
          have hl0 := smallNodeCount_eq_zero_of_leaves_le hD hM hll
          rw [hl0, zero_add]
          by_cases hrl : M < r.leaves
          · have h2 := ih r hr_le hrl
            simp only [leaves]
            omega
          · push Not at hrl
            have hr0 := smallNodeCount_eq_zero_of_leaves_le hD hM hrl
            rw [hr0]
            omega

/-- **Lemma 2 (Siegel–Pöschel small-denominator counting lemma)**:
For every `M ≥ 1` and labeled tree `t` with `M < t.leaves`,
`M * (n_M(t) + 1) ≤ 2 * t.leaves`. -/
theorem smallNodeCount_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {M : ℕ} (hM : 1 ≤ M) {t : LabeledTree N} (hlt : M < t.leaves) :
    M * (t.smallNodeCount lam Δ ν M + 1) ≤ 2 * t.leaves :=
  smallNodeCount_le_aux hD hM t.leaves t le_rfl hlt

/-- **Lemma 2b (Dyadic sum of small-node counts)**:
For any `K : ℕ`, `∑ q ∈ Finset.range K, n_{2^q}(t) ≤ 3 * (t.leaves - 1)`. -/
theorem dyadic_smallNodeCount_sum_le {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (t : LabeledTree N) (K : ℕ) :
    ∑ q ∈ Finset.range K, t.smallNodeCount lam Δ ν (2 ^ q) ≤ 3 * (t.leaves - 1) := by
  by_cases hK : K = 0
  · subst hK; simp
  have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK
  have hsplit : ∑ q ∈ Finset.range K, t.smallNodeCount lam Δ ν (2 ^ q) =
      t.smallNodeCount lam Δ ν 1 +
      ∑ q ∈ (Finset.range K).filter (fun q => 1 ≤ q), t.smallNodeCount lam Δ ν (2 ^ q) := by
    have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr hKpos
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [pow_zero]
    congr 1
    apply Finset.sum_congr
    · ext q
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
    · intro _ _; rfl
  rw [hsplit]
  have hn1 : t.smallNodeCount lam Δ ν 1 ≤ t.leaves - 1 := by
    have := t.smallNodeCount_le_internalCount lam Δ ν 1
    have := t.internalCount_add_one
    omega
  let Q := ((Finset.range K).filter (fun q => 1 ≤ q)).filter (fun q => 2 ^ q < t.leaves)
  have hsumQ : ∑ q ∈ (Finset.range K).filter (fun q => 1 ≤ q),
      t.smallNodeCount lam Δ ν (2 ^ q) = ∑ q ∈ Q, t.smallNodeCount lam Δ ν (2 ^ q) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hle : t.leaves ≤ 2 ^ q := by
      have : ¬ 2 ^ q < t.leaves := fun hlt => hnot (Finset.mem_filter.mpr ⟨hq, hlt⟩)
      omega
    exact smallNodeCount_eq_zero_of_leaves_le hD Nat.one_le_two_pow hle
  rw [hsumQ]
  by_cases hQempty : Q = ∅
  · rw [hQempty, Finset.sum_empty, add_zero]
    omega
  have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQempty
  have hreal : ((∑ q ∈ Q, t.smallNodeCount lam Δ ν (2 ^ q) : ℕ) : ℝ) < 2 * (t.leaves : ℝ) - 1 := by
    have hterm : ∀ q ∈ Q,
        ((t.smallNodeCount lam Δ ν (2 ^ q) : ℕ) : ℝ) ≤
          2 * (t.leaves : ℝ) * ((1 / 2 : ℝ) ^ q) - 1 := by
      intro q hq
      simp only [Q, Finset.mem_filter] at hq
      have hle_nat := smallNodeCount_le hD Nat.one_le_two_pow hq.2
      have hle_r : ((2 ^ q : ℕ) : ℝ) * (((t.smallNodeCount lam Δ ν (2 ^ q) : ℕ) : ℝ) + 1) ≤
          2 * (t.leaves : ℝ) := by exact_mod_cast hle_nat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      have hdiv : ((t.smallNodeCount lam Δ ν (2 ^ q) : ℕ) : ℝ) + 1 ≤
          2 * (t.leaves : ℝ) / ((2 : ℝ) ^ q) := by
        rw [le_div_iff₀ hpos]
        simpa [mul_comm] using hle_r
      have hpow : 2 * (t.leaves : ℝ) / ((2 : ℝ) ^ q) =
          2 * (t.leaves : ℝ) * ((1 / 2 : ℝ) ^ q) := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      linarith
    have hsum_le : ((∑ q ∈ Q, t.smallNodeCount lam Δ ν (2 ^ q) : ℕ) : ℝ) ≤
        ∑ q ∈ Q, (2 * (t.leaves : ℝ) * ((1 / 2 : ℝ) ^ q) - 1) := by
      push_cast
      exact Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have hsub : Q ⊆ (Finset.range K).erase 0 := by
      intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hq ⊢
      exact ⟨by omega, hq.1.1⟩
    have hgeom_le : ∑ q ∈ Q, (1 / 2 : ℝ) ^ q ≤ ∑ q ∈ (Finset.range K).erase 0, (1 / 2 : ℝ) ^ q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro _ _ _; positivity
    have hgeom_val : ∑ q ∈ (Finset.range K).erase 0, (1 / 2 : ℝ) ^ q = 1 - (1 / 2 : ℝ) ^ (K - 1) := by
      have h0 : (0 : ℕ) ∈ Finset.range K := Finset.mem_range.mpr hKpos
      have hfull := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) K
      have hsplit2 : ∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q =
          1 + ∑ q ∈ (Finset.range K).erase 0, (1 / 2 : ℝ) ^ q := by
        rw [← Finset.add_sum_erase _ _ h0, pow_zero]
      have hpowK : (1 / 2 : ℝ) ^ K = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (K - 1) := by
        have hKeq : K = (K - 1) + 1 := by omega
        conv_lhs => rw [hKeq, pow_succ']
      have hfull2 : ∑ q ∈ Finset.range K, (1 / 2 : ℝ) ^ q = 2 - (1 / 2 : ℝ) ^ (K - 1) := by
        rw [hfull, hpowK]
        ring
      linarith
    have hgeom_lt : ∑ q ∈ Q, (1 / 2 : ℝ) ^ q < 1 := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K - 1) := by positivity
      linarith
    have hcard : (1 : ℝ) ≤ ∑ _q ∈ Q, (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have : 1 ≤ Q.card := Finset.card_pos.mpr hQne
      exact_mod_cast this
    have htpos : (0 : ℝ) < (t.leaves : ℝ) := by exact_mod_cast (by have := t.leaves_pos; omega : 0 < t.leaves)
    nlinarith
  have hnat_lt : ∑ q ∈ Q, t.smallNodeCount lam Δ ν (2 ^ q) < 2 * t.leaves - 1 := by
    have h1 : 1 ≤ 2 * t.leaves := by have := t.leaves_pos; omega
    have hcast : ((2 * t.leaves - 1 : ℕ) : ℝ) = 2 * (t.leaves : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [← hcast] at hreal
    exact_mod_cast hreal
  omega

/-- Per-node count of dyadic scales `q < K` where the root of `t` is small. -/
noncomputable def rootSmallScales (lam : Fin N → ℂ) (Δ ν : ℝ) (K : ℕ) (t : LabeledTree N) : ℕ :=
  ((Finset.range K).filter (fun q => isSmall lam Δ ν (2 ^ q) t)).card

/-- Sum of `rootSmallScales` over all internal nodes of `t`. -/
noncomputable def totalSmallScales (lam : Fin N → ℂ) (Δ ν : ℝ) (K : ℕ) : LabeledTree N → ℕ
  | leaf _ => 0
  | node i l r =>
    rootSmallScales lam Δ ν K (node i l r) +
      l.totalSmallScales lam Δ ν K + r.totalSmallScales lam Δ ν K

lemma totalSmallScales_eq_sum_smallNodeCount (lam : Fin N → ℂ) (Δ ν : ℝ) (K : ℕ)
    (t : LabeledTree N) :
    t.totalSmallScales lam Δ ν K =
      ∑ q ∈ Finset.range K, t.smallNodeCount lam Δ ν (2 ^ q) := by
  induction t with
  | leaf _ => simp [totalSmallScales, smallNodeCount]
  | node i l r ihl ihr =>
    simp only [totalSmallScales, smallNodeCount, Finset.sum_add_distrib, ihl, ihr]
    congr 2
    simp only [rootSmallScales, Finset.card_filter]

lemma inv_rootDenom_le_dyadic {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {K : ℕ} {i : Fin N} {l r : LabeledTree N}
    (hle : (node i l r).leaves ≤ 2 ^ K) :
    (rootDenom lam (node i l r))⁻¹ ≤
      (2 / Δ) * ((2 : ℝ) ^ ν) ^ (rootSmallScales lam Δ ν K (node i l r)) := by
  set t := node i l r
  set q0 := rootSmallScales lam Δ ν K t
  have hq0_le : q0 ≤ K := by
    simpa [q0, rootSmallScales] using
      Finset.card_filter_le (Finset.range K) (fun q => isSmall lam Δ ν (2 ^ q) t)
  have hnot : ¬ isSmall lam Δ ν (2 ^ q0) t := by
    by_cases hlt : q0 < K
    · intro hsm
      have hsub : Finset.range (q0 + 1) ⊆ (Finset.range K).filter (fun q => isSmall lam Δ ν (2 ^ q) t) := by
        intro q hq
        rw [Finset.mem_range] at hq
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        unfold isSmall at hsm ⊢
        have h2le : ((2 ^ q : ℕ) : ℝ) ≤ ((2 ^ q0 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ q0)
        have hpos : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
        have hpow : ((2 ^ q0 : ℕ) : ℝ) ^ (-ν) ≤ ((2 ^ q : ℕ) : ℝ) ^ (-ν) :=
          Real.rpow_le_rpow_of_nonpos hpos h2le (by linarith [hD.2.1])
        exact lt_of_lt_of_le hsm (mul_le_mul_of_nonneg_left hpow (by linarith [hD.1]))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      change q0 + 1 ≤ q0 at hcard
      omega
    · have hEq : q0 = K := by omega
      rw [hEq]
      exact not_isSmall_of_leaves_le hD Nat.one_le_two_pow hle
  unfold isSmall at hnot
  push Not at hnot
  have hpos_rhs : 0 < (Δ / 2) * ((2 ^ q0 : ℕ) : ℝ) ^ (-ν) := by
    have hpos2 : (0 : ℝ) < ((2 ^ q0 : ℕ) : ℝ) := by positivity
    exact mul_pos (by linarith [hD.1]) (Real.rpow_pos_of_pos hpos2 _)
  have hinv := inv_anti₀ hpos_rhs hnot
  have hsimp : ((Δ / 2) * ((2 ^ q0 : ℕ) : ℝ) ^ (-ν))⁻¹ = (2 / Δ) * ((2 : ℝ) ^ ν) ^ q0 := by
    rw [mul_inv, inv_div, Real.rpow_neg (by positivity), inv_inv]
    congr 1
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hsimp] at hinv
  exact hinv

private lemma treeInvDenomProd_le_totalSmallScales {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {K : ℕ} (t : LabeledTree N) (hle : t.leaves ≤ 2 ^ K) :
    t.treeInvDenomProd lam ≤
      (2 / Δ) ^ t.internalCount * ((2 : ℝ) ^ ν) ^ (t.totalSmallScales lam Δ ν K) := by
  induction t with
  | leaf _ => simp [treeInvDenomProd, internalCount, totalSmallScales]
  | node i l r ihl ihr =>
    have hll : l.leaves ≤ 2 ^ K := by simp [leaves] at hle; omega
    have hrl : r.leaves ≤ 2 ^ K := by simp [leaves] at hle; omega
    have hroot := inv_rootDenom_le_dyadic hD hle
    have h1 := ihl hll
    have h2 := ihr hrl
    have hnn_l : 0 ≤ l.treeInvDenomProd lam := l.treeInvDenomProd_nonneg lam
    have hnn_r : 0 ≤ r.treeInvDenomProd lam := r.treeInvDenomProd_nonneg lam
    have hnn_b1 : 0 ≤ (2 / Δ) * ((2 : ℝ) ^ ν) ^ (rootSmallScales lam Δ ν K (node i l r)) := by
      have : 0 ≤ 2 / Δ := div_nonneg (by norm_num) hD.1.le
      positivity
    have hnn_b2 : 0 ≤ (2 / Δ) ^ l.internalCount * ((2 : ℝ) ^ ν) ^ (l.totalSmallScales lam Δ ν K) := by
      have : 0 ≤ 2 / Δ := div_nonneg (by norm_num) hD.1.le
      positivity
    simp only [treeInvDenomProd, internalCount, totalSmallScales]
    calc (rootDenom lam (node i l r))⁻¹ * l.treeInvDenomProd lam * r.treeInvDenomProd lam
        ≤ ((2 / Δ) * ((2 : ℝ) ^ ν) ^ (rootSmallScales lam Δ ν K (node i l r))) *
          ((2 / Δ) ^ l.internalCount * ((2 : ℝ) ^ ν) ^ (l.totalSmallScales lam Δ ν K)) *
          ((2 / Δ) ^ r.internalCount * ((2 : ℝ) ^ ν) ^ (r.totalSmallScales lam Δ ν K)) := by
          exact mul_le_mul (mul_le_mul hroot h1 hnn_l hnn_b1) h2 hnn_r (mul_nonneg hnn_b1 hnn_b2)
      _ = (2 / Δ) ^ (1 + l.internalCount + r.internalCount) *
          ((2 : ℝ) ^ ν) ^ (rootSmallScales lam Δ ν K (node i l r) +
            l.totalSmallScales lam Δ ν K + r.totalSmallScales lam Δ ν K) := by
          rw [pow_add, pow_add, pow_one, pow_add, pow_add]
          ring

/-- **Theorem 1 (Dimension-free Siegel–Pöschel tree denominator bound)**:
For any Diophantine spectrum of type `(Δ, ν)` and any labeled full binary tree `t`,
`∏_{u ∈ V_I(t)} δ(u)⁻¹ ≤ (2^(3*ν + 1) / Δ)^(t.leaves - 1)`. -/
theorem siegel_tree_denom_bound {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (t : LabeledTree N) :
    t.treeInvDenomProd lam ≤ ((2 : ℝ) ^ (3 * ν + 1) / Δ) ^ (t.leaves - 1) := by
  have hle : t.leaves ≤ 2 ^ t.leaves := le_of_lt (Nat.lt_two_pow_self)
  have h1 := treeInvDenomProd_le_totalSmallScales hD t hle
  rw [totalSmallScales_eq_sum_smallNodeCount] at h1
  have hsum := dyadic_smallNodeCount_sum_le hD t t.leaves
  have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ν :=
    Real.one_le_rpow (by norm_num) hD.2.1.le
  have hpow_le : ((2 : ℝ) ^ ν) ^ (∑ q ∈ Finset.range t.leaves, t.smallNodeCount lam Δ ν (2 ^ q)) ≤
      ((2 : ℝ) ^ ν) ^ (3 * (t.leaves - 1)) :=
    pow_le_pow_right₀ hbase_ge1 hsum
  have hint : t.internalCount = t.leaves - 1 := by
    have := t.internalCount_add_one; omega
  rw [hint] at h1
  have hnn : 0 ≤ (2 / Δ) ^ (t.leaves - 1) := by
    have : 0 ≤ 2 / Δ := div_nonneg (by norm_num) hD.1.le
    positivity
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hpow_le hnn)
  have hEq : (2 / Δ) ^ (t.leaves - 1) * ((2 : ℝ) ^ ν) ^ (3 * (t.leaves - 1)) =
      ((2 : ℝ) ^ (3 * ν + 1) / Δ) ^ (t.leaves - 1) := by
    rw [pow_mul, ← mul_pow]
    congr 1
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        mul_comm 3 ν, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rwa [hEq] at h2

end LabeledTree
end A37Carleman
