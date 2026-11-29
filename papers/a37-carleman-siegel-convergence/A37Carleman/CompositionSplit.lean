import A37Carleman.SpectralLeibniz
import A37Carleman.BlockSupport

/-!
# Composition blocks split at their first output

The finite composition sum admits a first-factor recursion, with every
ordered word-index transport made explicit. This is used to induct on the
number of output slots in the substitution and intertwining identities.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

set_option maxHeartbeats 1000000

theorem transportBlock_trans {a b c d e f : ℕ}
    (ha : a = c) (hb : b = d) (hc : c = e) (hd : d = f)
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    transportBlock hc hd (transportBlock ha hb A) =
      transportBlock (ha.trans hc) (hb.trans hd) A := by
  subst c
  subst d
  subst e
  subst f
  rfl

theorem tensorMat_transportRight {a b c d e f : ℕ}
    (ha : c = e) (hb : d = f)
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) :
    tensorMat A (transportBlock ha hb B) =
      transportBlock (congrArg (a + ·) ha) (congrArg (b + ·) hb)
        (tensorMat A B) := by
  subst e
  subst f
  rfl

theorem transportBlock_add {a b c d : ℕ} (ha : a = c) (hb : b = d)
    (A B : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    transportBlock ha hb (A + B) = transportBlock ha hb A + transportBlock ha hb B := by
  ext i j
  rfl

theorem transportBlock_zero {a b c d : ℕ} (ha : a = c) (hb : b = d) :
    transportBlock ha hb (0 : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) = 0 := by
  ext i j
  rfl

theorem tensorMat_add_right {a b c d : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B C : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) :
    tensorMat A (B + C) = tensorMat A B + tensorMat A C := by
  ext i j
  simp only [tensorMat_entry, Matrix.add_apply, mul_add]

theorem tensorMat_zero_right {a b c d : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) :
    tensorMat A (0 : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) = 0 := by
  ext i j
  simp only [tensorMat_entry, Matrix.zero_apply, mul_zero]

/-- Tensor a first coefficient onto a rectangular tail and transport to the
full ordered degrees. -/
def attachBlock {a b r : ℕ} (h : r ≤ b)
    (A : Matrix (Fin N) (Fin r → Fin N) ℂ) :
    Matrix (Fin a → Fin N) (Fin (b - r) → Fin N) ℂ →+
      Matrix (Fin (a + 1) → Fin N) (Fin b → Fin N) ℂ where
  toFun B := transportBlock (by omega : 1 + a = a + 1) (by omega : r + (b-r) = b)
    (tensorMat (oneOutputBlock A) B)
  map_zero' := by
    rw [tensorMat_zero_right, transportBlock_zero]
  map_add' B C := by
    rw [tensorMat_add_right, transportBlock_add]

/-- A forest with a specified first part equals that part tensored with the
remaining forest. The assumption is just membership in the finite list. -/
theorem forestTerm_cons_split
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    {a b r : ℕ} (h : r ≤ b) {c : List ℕ}
    (hc : c ∈ compositions (b - r) a) :
    forestTerm P (a + 1) b (r :: c) =
      attachBlock h (P r) (forestTerm P a (b - r) c) := by
  have hlen := mem_compositions_length hc
  have hsum := mem_compositions_sum hc
  have hlen' : (r :: c).length = a + 1 := by simp [hlen]
  have hsum' : (r :: c).sum = b := by simp only [List.sum_cons, hsum]; omega
  unfold forestTerm
  rw [dif_pos hlen', dif_pos hsum', dif_pos hlen, dif_pos hsum]
  have hlen'' : c.length + 1 = a + 1 := hlen'
  have hsum'' : r + c.sum = b := hsum'
  change transportBlock hlen'' hsum''
    (transportBlock (by omega : 1 + c.length = c.length + 1)
      (rfl : r + c.sum = r + c.sum)
      (tensorMat (oneOutputBlock (P r)) (forestBlock P c))) =
    transportBlock (by omega : 1 + a = a + 1) (by omega : r + (b-r) = b)
      (tensorMat (oneOutputBlock (P r)) (transportBlock hlen hsum (forestBlock P c)))
  simp only [tensorMat_transportRight, transportBlock_trans]

/-- Distribute a list sum over a flatMap without any assumption of distinctness. -/
theorem sum_map_flatMap_local {α β M : Type*} [AddMonoid M]
    (L : List α) (f : α → List β) (g : β → M) :
    ((L.flatMap f).map g).sum =
      (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- First-factor decomposition of all composition blocks with at least two
outputs. The strict bound on the first part leaves a nonempty tail. -/
theorem compositionBlock_first_split
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (a b : ℕ) :
    compositionBlock P (a + 2) b =
      ((List.range b).map fun i =>
        if h : i + 1 < b then
          attachBlock (a := a + 1) (b := b) (r := i + 1) (le_of_lt h) (P (i + 1))
            (compositionBlock P (a + 1) (b - (i + 1)))
        else 0).sum := by
  classical
  cases b with
  | zero => simp [compositionBlock, compositions]
  | succ b =>
    conv_lhs => unfold compositionBlock
    rw [compositions, sum_map_flatMap_local] <;> try omega
    congr 1
    apply List.map_congr_left
    intro i hi
    dsimp only
    split_ifs with h
    · rw [List.map_map]
      change ((compositions (b + 1 - (i + 1)) (a + 1)).map
        (fun c => forestTerm P (a + 2) (b + 1) ((i + 1) :: c))).sum = _
      unfold compositionBlock
      rw [map_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro c hc
      exact forestTerm_cons_split P (le_of_lt h) hc
    · rfl

end A37Carleman
