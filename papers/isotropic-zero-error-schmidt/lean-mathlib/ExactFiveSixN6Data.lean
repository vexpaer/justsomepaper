import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore
import ExactFiveSixN6X0
import ExactFiveSixN6X1

namespace IsotropicZeroErrorSchmidt.ExactFiveSixN6

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore
private abbrev L {α : Type} := @BinTree.leaf α
private abbrev N {α : Type} {k : ℕ} := @BinTree.node α k

def fn6 (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

def mkPerm6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Fin 6)
    (h1 : ∀ i : Fin 6, fn6 b0 b1 b2 b3 b4 b5 (fn6 a0 a1 a2 a3 a4 a5 i) = i)
    (h2 : ∀ i : Fin 6, fn6 a0 a1 a2 a3 a4 a5 (fn6 b0 b1 b2 b3 b4 b5 i) = i) : Equiv.Perm (Fin 6) :=
  ⟨fn6 a0 a1 a2 a3 a4 a5, fn6 b0 b1 b2 b3 b4 b5, h1, h2⟩

def X6 : Fin 6 → BinTree Vec5 6
  | ⟨0, _⟩ => X6_0 | ⟨1, _⟩ => X6_1 | ⟨2, _⟩ => X6_2 | ⟨3, _⟩ => X6_3 | ⟨4, _⟩ => X6_4 | ⟨5, _⟩ => X6_5
def A6 : Fin 6 → Mat5
  | ⟨0, _⟩ => A6_0 | ⟨1, _⟩ => A6_1 | ⟨2, _⟩ => A6_2 | ⟨3, _⟩ => A6_3 | ⟨4, _⟩ => A6_4 | ⟨5, _⟩ => A6_5
def d6 : Fin 6 → ℤ
  | ⟨0, _⟩ => d6_0 | ⟨1, _⟩ => d6_1 | ⟨2, _⟩ => d6_2 | ⟨3, _⟩ => d6_3 | ⟨4, _⟩ => d6_4 | ⟨5, _⟩ => d6_5
def M6 : Fin 6 → BinTree ℤ 6
  | ⟨0, _⟩ => M6_0 | ⟨1, _⟩ => M6_1 | ⟨2, _⟩ => M6_2 | ⟨3, _⟩ => M6_3 | ⟨4, _⟩ => M6_4 | ⟨5, _⟩ => M6_5

lemma hAdj6 : ∀ k : Fin 6, checkGramAdj (X6 k) (A6 k) (d6 k) = true := fun k => by
  fin_cases k <;> [exact hAdj6_0; exact hAdj6_1; exact hAdj6_2; exact hAdj6_3; exact hAdj6_4; exact hAdj6_5]
lemma hM6 : ∀ k : Fin 6, projMomentsTree (X6 k) (A6 k) = M6 k := fun k => by
  fin_cases k <;> [exact hM6_0; exact hM6_1; exact hM6_2; exact hM6_3; exact hM6_4; exact hM6_5]
lemma hD6_pos : ∀ k : Fin 6, 0 < evalTree (M6 k) 0 := fun k => by
  fin_cases k <;> [exact hD6_0; exact hD6_1; exact hD6_2; exact hD6_3; exact hD6_4; exact hD6_5]
lemma hBell6 : ∀ k : Fin 6, sumTree (M6 k) = 5 * evalTree (M6 k) 0 := fun k => by
  fin_cases k <;> [exact hBell6_0; exact hBell6_1; exact hBell6_2; exact hBell6_3; exact hBell6_4; exact hBell6_5]

noncomputable def w6_base : Fin 6 → ℝ
  | ⟨0, _⟩ => (1615027630259267 : ℝ) / (2500000000000000 : ℝ)
  | ⟨1, _⟩ => (178575437817 : ℝ) / (312500000000000 : ℝ)
  | ⟨2, _⟩ => (170497739670091 : ℝ) / (10000000000000000 : ℝ)
  | ⟨3, _⟩ => (360229360309957 : ℝ) / (2000000000000000 : ℝ)
  | ⟨4, _⟩ => (777780910079917 : ℝ) / (5000000000000000 : ℝ)
  | ⟨5, _⟩ => (6968703573077 : ℝ) / (10000000000000000 : ℝ)
noncomputable def w6_min : ℝ := (178575437817 : ℝ) / (312500000000000 : ℝ)
lemma hw6_min : ∀ k : Fin 6, w6_min ≤ w6_base k := fun k => by
  fin_cases k <;> (simp only [w6_min, w6_base]; norm_num)

noncomputable def r6_lo : ℝ := (3076604860118305 : ℝ) / (10000000000000000 : ℝ)
noncomputable def r6_hi : ℝ := (3076604860118306 : ℝ) / (10000000000000000 : ℝ)
lemma hr6_bracket : (1 + r6_lo) ^ 6 < (5 : ℝ) ∧ (5 : ℝ) < (1 + r6_hi) ^ 6 := by
  simp only [r6_lo, r6_hi]; exact ⟨by norm_num, by norm_num⟩

lemma h6_base_match_bounds (c : Fin 6) :
    r6_hi ^ c.val - (1 / 10 ^ 14 : ℝ) ≤
      (∑ k : Fin 6, w6_base k * (((cardSumsTree (M6 k)).getD c.val 0 : ℝ) /
        (((6 : ℕ).choose c.val : ℝ) * ((evalTree (M6 k) 0 : ℤ) : ℝ)))) ∧
    (∑ k : Fin 6, w6_base k * (((cardSumsTree (M6 k)).getD c.val 0 : ℝ) /
      (((6 : ℕ).choose c.val : ℝ) * ((evalTree (M6 k) 0 : ℤ) : ℝ)))) ≤
      r6_lo ^ c.val + (1 / 10 ^ 14 : ℝ) := by
  fin_cases c <;>
    (rw [Fin.sum_univ_six]; simp only [M6, cs6_0, cs6_1, cs6_2, cs6_3, cs6_4, cs6_5, den6_0, den6_1, den6_2, den6_3, den6_4, den6_5, w6_base, r6_lo, r6_hi]; exact ⟨by norm_num [List.getD, Nat.choose], by norm_num [List.getD, Nat.choose]⟩)

def pivK6 : BinTree (Fin 6) 6 := (N (N (N (N (N (N (L ⟨3, by decide⟩) (L ⟨3, by decide⟩)) (N (L ⟨1, by decide⟩) (L ⟨1, by decide⟩))) (N (N (L ⟨1, by decide⟩) (L ⟨3, by decide⟩)) (N (L ⟨3, by decide⟩) (L ⟨3, by decide⟩)))) (N (N (N (L ⟨3, by decide⟩) (L ⟨1, by decide⟩)) (N (L ⟨1, by decide⟩) (L ⟨4, by decide⟩))) (N (N (L ⟨4, by decide⟩) (L ⟨1, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩))))) (N (N (N (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩))) (N (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩)))) (N (N (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨1, by decide⟩))) (N (N (L ⟨1, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨1, by decide⟩) (L ⟨4, by decide⟩)))))) (N (N (N (N (N (L ⟨3, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨3, by decide⟩) (L ⟨3, by decide⟩))) (N (N (L ⟨1, by decide⟩) (L ⟨3, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨3, by decide⟩)))) (N (N (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨3, by decide⟩) (L ⟨4, by decide⟩))) (N (N (L ⟨3, by decide⟩) (L ⟨1, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨0, by decide⟩))))) (N (N (N (N (L ⟨4, by decide⟩) (L ⟨1, by decide⟩)) (N (L ⟨1, by decide⟩) (L ⟨4, by decide⟩))) (N (N (L ⟨1, by decide⟩) (L ⟨4, by decide⟩)) (N (L ⟨0, by decide⟩) (L ⟨1, by decide⟩)))) (N (N (N (L ⟨1, by decide⟩) (L ⟨0, by decide⟩)) (N (L ⟨4, by decide⟩) (L ⟨4, by decide⟩))) (N (N (L ⟨5, by decide⟩) (L ⟨2, by decide⟩)) (N (L ⟨0, by decide⟩) (L ⟨0, by decide⟩)))))))
def pivP6 : BinTree (Equiv.Perm (Fin 6)) 6 := (N (N (N (N (N (N (L (mkPerm6 0 1 2 3 4 5 0 1 2 3 4 5 (by decide) (by decide))) (L (mkPerm6 4 2 1 5 0 3 4 2 1 5 0 3 (by decide) (by decide)))) (N (L (mkPerm6 0 2 3 4 1 5 0 4 1 2 3 5 (by decide) (by decide))) (L (mkPerm6 1 4 5 2 3 0 5 0 3 4 1 2 (by decide) (by decide))))) (N (N (L (mkPerm6 1 5 3 2 0 4 4 0 3 2 5 1 (by decide) (by decide))) (L (mkPerm6 3 2 0 5 4 1 2 5 1 0 4 3 (by decide) (by decide)))) (N (L (mkPerm6 0 2 3 4 5 1 0 5 1 2 3 4 (by decide) (by decide))) (L (mkPerm6 5 1 4 0 3 2 3 1 5 4 2 0 (by decide) (by decide)))))) (N (N (N (L (mkPerm6 4 1 5 3 2 0 5 1 4 3 0 2 (by decide) (by decide))) (L (mkPerm6 2 3 0 4 5 1 2 5 0 1 3 4 (by decide) (by decide)))) (N (L (mkPerm6 2 0 3 5 4 1 1 5 0 2 4 3 (by decide) (by decide))) (L (mkPerm6 4 5 2 0 1 3 3 4 2 5 0 1 (by decide) (by decide))))) (N (N (L (mkPerm6 1 2 5 0 3 4 3 0 1 4 5 2 (by decide) (by decide))) (L (mkPerm6 2 1 4 5 0 3 4 1 0 5 2 3 (by decide) (by decide)))) (N (L (mkPerm6 3 2 5 1 0 4 4 3 1 0 5 2 (by decide) (by decide))) (L (mkPerm6 0 3 1 5 4 2 0 2 5 1 4 3 (by decide) (by decide))))))) (N (N (N (N (L (mkPerm6 1 5 0 3 2 4 2 0 4 3 5 1 (by decide) (by decide))) (L (mkPerm6 4 1 3 2 0 5 4 1 3 2 0 5 (by decide) (by decide)))) (N (L (mkPerm6 2 0 4 5 1 3 1 4 0 5 2 3 (by decide) (by decide))) (L (mkPerm6 3 1 0 4 5 2 2 1 5 0 3 4 (by decide) (by decide))))) (N (N (L (mkPerm6 3 4 1 0 2 5 3 2 4 0 1 5 (by decide) (by decide))) (L (mkPerm6 5 2 4 3 0 1 4 5 1 3 2 0 (by decide) (by decide)))) (N (L (mkPerm6 4 2 5 3 1 0 5 4 1 3 0 2 (by decide) (by decide))) (L (mkPerm6 5 3 2 1 4 0 5 3 2 1 4 0 (by decide) (by decide)))))) (N (N (N (L (mkPerm6 0 4 3 1 5 2 0 3 5 2 1 4 (by decide) (by decide))) (L (mkPerm6 0 5 2 4 3 1 0 5 2 4 3 1 (by decide) (by decide)))) (N (L (mkPerm6 1 0 4 3 5 2 1 0 5 3 2 4 (by decide) (by decide))) (L (mkPerm6 4 0 1 5 2 3 1 2 4 5 0 3 (by decide) (by decide))))) (N (N (L (mkPerm6 1 4 0 3 2 5 2 0 4 3 1 5 (by decide) (by decide))) (L (mkPerm6 2 5 4 0 3 1 3 5 0 4 2 1 (by decide) (by decide)))) (N (L (mkPerm6 4 1 0 3 5 2 2 1 5 3 0 4 (by decide) (by decide))) (L (mkPerm6 1 3 2 5 4 0 5 0 2 1 4 3 (by decide) (by decide)))))))) (N (N (N (N (N (L (mkPerm6 4 2 0 1 5 3 2 3 1 5 0 4 (by decide) (by decide))) (L (mkPerm6 0 1 2 5 3 4 0 1 2 4 5 3 (by decide) (by decide)))) (N (L (mkPerm6 3 0 4 5 2 1 1 5 4 0 2 3 (by decide) (by decide))) (L (mkPerm6 0 2 4 5 3 1 0 5 1 4 2 3 (by decide) (by decide))))) (N (N (L (mkPerm6 2 3 4 5 0 1 4 5 0 1 2 3 (by decide) (by decide))) (L (mkPerm6 5 3 2 1 0 4 4 3 2 1 5 0 (by decide) (by decide)))) (N (L (mkPerm6 1 4 3 0 2 5 3 0 4 2 1 5 (by decide) (by decide))) (L (mkPerm6 1 4 3 0 5 2 3 0 5 2 1 4 (by decide) (by decide)))))) (N (N (N (L (mkPerm6 0 2 3 1 4 5 0 3 1 2 4 5 (by decide) (by decide))) (L (mkPerm6 5 4 3 1 2 0 5 3 4 2 1 0 (by decide) (by decide)))) (N (L (mkPerm6 0 1 5 2 4 3 0 1 3 5 4 2 (by decide) (by decide))) (L (mkPerm6 3 2 5 0 4 1 3 5 1 0 4 2 (by decide) (by decide))))) (N (N (L (mkPerm6 2 1 4 3 0 5 4 1 0 3 2 5 (by decide) (by decide))) (L (mkPerm6 1 5 2 0 4 3 3 0 2 5 4 1 (by decide) (by decide)))) (N (L (mkPerm6 0 3 2 4 5 1 0 5 2 1 3 4 (by decide) (by decide))) (L (mkPerm6 3 4 5 2 0 1 4 5 3 0 1 2 (by decide) (by decide))))))) (N (N (N (N (L (mkPerm6 0 4 3 5 1 2 0 4 5 2 1 3 (by decide) (by decide))) (L (mkPerm6 0 2 3 1 5 4 0 3 1 2 5 4 (by decide) (by decide)))) (N (L (mkPerm6 5 1 4 0 3 2 3 1 5 4 2 0 (by decide) (by decide))) (L (mkPerm6 1 2 0 3 5 4 2 0 1 3 5 4 (by decide) (by decide))))) (N (N (L (mkPerm6 5 4 3 2 1 0 5 4 3 2 1 0 (by decide) (by decide))) (L (mkPerm6 5 0 1 3 4 2 1 2 5 3 4 0 (by decide) (by decide)))) (N (L (mkPerm6 2 3 4 0 1 5 3 4 0 1 2 5 (by decide) (by decide))) (L (mkPerm6 5 0 4 2 1 3 1 4 3 5 2 0 (by decide) (by decide)))))) (N (N (N (L (mkPerm6 1 3 0 5 4 2 2 0 5 1 4 3 (by decide) (by decide))) (L (mkPerm6 0 2 3 1 4 5 0 3 1 2 4 5 (by decide) (by decide)))) (N (L (mkPerm6 1 5 4 2 3 0 5 0 3 4 2 1 (by decide) (by decide))) (L (mkPerm6 1 2 5 3 4 0 5 0 1 3 4 2 (by decide) (by decide))))) (N (N (L (mkPerm6 5 3 4 2 1 0 5 4 3 1 2 0 (by decide) (by decide))) (L (mkPerm6 4 2 1 5 3 0 5 2 1 4 0 3 (by decide) (by decide)))) (N (L (mkPerm6 1 2 5 4 0 3 4 0 1 5 3 2 (by decide) (by decide))) (L (mkPerm6 0 1 2 3 4 5 0 1 2 3 4 5 (by decide) (by decide)))))))))

private def pivKey6 (p : Fin 6 × Equiv.Perm (Fin 6)) : ℕ :=
  p.1.val * 46656 + (p.2 0).val * 7776 + (p.2 1).val * 1296 + (p.2 2).val * 216 + (p.2 3).val * 36 + (p.2 4).val * 6 + (p.2 5).val

private def pivKey6Tree : BinTree (Option ℕ) 6 :=
  buildTree 6 (fun j => if j = allOnes 6 then none else some (pivKey6 (evalTree pivK6 j, evalTree pivP6 j)))

lemma h_piv6_inj : ∀ j1 j2 : G2 6, j1 ≠ allOnes 6 → j2 ≠ allOnes 6 →
    (evalTree pivK6 j1, evalTree pivP6 j1) = (evalTree pivK6 j2, evalTree pivP6 j2) → j1 = j2 := by
  have hnd : (treeToList pivKey6Tree).Nodup := by decide
  have hinj := treeToList_nodup_injective hnd
  intro j1 j2 h1 h2 h
  apply hinj
  simp only [pivKey6Tree, evalTree_buildTree, h1, h2, ↓reduceIte, h]

def cCols6 : BinTree (BinTree ℤ 6) 6 :=
  setRightmost (unitRightmost 6)
    (buildTree 6 (fun j =>
      setRightmost 0
        (buildTree 6 (fun u => evalTree (M6 (evalTree pivK6 j)) (permG2 (evalTree pivP6 j) u)))))

def cDens6 : BinTree ℤ 6 :=
  setRightmost 1 (buildTree 6 (fun j => evalTree (M6 (evalTree pivK6 j)) 0))

lemma hcCols6 : ∀ j u : G2 6,
    evalTree (evalTree cCols6 j) u =
      if j = allOnes 6 then (if u = allOnes 6 then 1 else 0)
      else (if u = allOnes 6 then 0 else evalTree (M6 (evalTree pivK6 j)) (permG2 (evalTree pivP6 j) u)) := by
  intro j u
  by_cases hj : j = allOnes 6
  · simp [cCols6, evalTree_setRightmost, evalTree_unitRightmost, hj]
  · simp [cCols6, evalTree_setRightmost, evalTree_buildTree, hj]

lemma hcDens6 : ∀ j : G2 6,
    evalTree cDens6 j = if j = allOnes 6 then 1 else evalTree (M6 (evalTree pivK6 j)) 0 := by
  intro j
  simp [cDens6, evalTree_setRightmost, evalTree_buildTree]

end IsotropicZeroErrorSchmidt.ExactFiveSixN6
