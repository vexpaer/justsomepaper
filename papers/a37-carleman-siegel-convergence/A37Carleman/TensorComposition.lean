import A37Carleman.CompositionSplit

/-!
# Tensor composition and ordered slot insertion

Matrix multiplication distributes over the ordered tensor product. The
slot insertion identities separate the first output from every later
output, matching the first-factor recursion of composition blocks.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

theorem tensorMat_mul_tensorMat {a b c d e f : ℕ}
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ)
    (C : Matrix (Fin b → Fin N) (Fin e → Fin N) ℂ)
    (D : Matrix (Fin d → Fin N) (Fin f → Fin N) ℂ) :
    tensorMat A B * tensorMat C D = tensorMat (A * C) (B * D) := by
  classical
  ext i j
  rw [Matrix.mul_apply, tensorMat_entry]
  simp only [tensorMat_entry, Matrix.mul_apply]
  let h := fun (p : (Fin b → Fin N) × (Fin d → Fin N)) =>
    (A (tupleSplitEquiv a c i).1 p.1 * B (tupleSplitEquiv a c i).2 p.2) *
    (C p.1 (tupleSplitEquiv e f j).1 * D p.2 (tupleSplitEquiv e f j).2)
  change (∑ w, h (tupleSplitEquiv b d w)) = _
  rw [(tupleSplitEquiv b d).bijective.sum_comp h, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  dsimp [h]
  ring

theorem transportBlock_mul {a b c d e f : ℕ}
    (ha : a = d) (hb : b = e) (hc : c = f)
    (A : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (B : Matrix (Fin b → Fin N) (Fin c → Fin N) ℂ) :
    transportBlock ha hb A * transportBlock hb hc B =
      transportBlock ha hc (A * B) := by
  subst d
  subst e
  subst f
  rfl

theorem tensorMat_add_left {a b c d : ℕ}
    (A B : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ)
    (C : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) :
    tensorMat (A + B) C = tensorMat A C + tensorMat B C := by
  ext i j
  simp only [tensorMat_entry, Matrix.add_apply, add_mul]

theorem tensorMat_zero_left {a b c d : ℕ}
    (B : Matrix (Fin c → Fin N) (Fin d → Fin N) ℂ) :
    tensorMat (0 : Matrix (Fin a → Fin N) (Fin b → Fin N) ℂ) B = 0 := by
  ext i j
  simp only [tensorMat_entry, Matrix.zero_apply, zero_mul]

/-- Inserting at the first output replaces exactly that letter with a pair. -/
theorem expandSlot_cons_zero {a : ℕ} (i : Fin N) (v : Fin a → Fin N)
    (q : Fin N × Fin N) :
    expandSlot (Fin.cons i v) 0 q = Fin.cons q.1 (Fin.cons q.2 v) := by
  unfold expandSlot
  have hz : (0 : Fin (a + 1)).castSucc = 0 := rfl
  rw [hz, Fin.insertNth_zero']
  congr 1
  funext r
  refine Fin.cases ?_ (fun j => ?_) r
  · simp
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rfl

/-- Inserting at a later output leaves the first letter untouched. -/
theorem expandSlot_cons_succ {a : ℕ} (i : Fin N) (v : Fin a → Fin N)
    (r : Fin a) (q : Fin N × Fin N) :
    expandSlot (Fin.cons i v) r.succ q = Fin.cons i (expandSlot v r q) := by
  unfold expandSlot
  have hc : r.succ.castSucc = r.castSucc.succ := by
    apply Fin.ext
    rfl
  rw [hc]
  have hu : Function.update (β := fun _ : Fin (a+1) => Fin N) (Fin.cons i v) r.succ q.2 =
      Fin.cons i (Function.update (β := fun _ : Fin a => Fin N) v r q.2) := by
    funext j
    refine Fin.cases ?_ (fun p => ?_) j
    · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero r))]
      rfl
    · by_cases hp : p = r
      · subst p
        simp
      · rw [Function.update_of_ne (fun he => hp (Fin.succ_injective _ he))]
        simp [Function.update_of_ne hp]
  rw [hu, Fin.insertNth_succ_cons]

/-- The quadratic coupling separates into the first slot and the tail slots.
The result applies to an arbitrary tensor, not only pure tensor powers. -/
theorem quadraticBlock_mulVec_cons {a : ℕ}
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (i : Fin N) (v : Fin a → Fin N) (z : (Fin (a + 2) → Fin N) → ℂ) :
    (quadraticBlock F (a + 1)).mulVec z (Fin.cons i v) =
      (∑ q : Fin N × Fin N, F i q * z (Fin.cons q.1 (Fin.cons q.2 v))) +
      (∑ r : Fin a, ∑ q : Fin N × Fin N,
        F (v r) q * z (Fin.cons i (expandSlot v r q))) := by
  rw [quadraticBlock_mulVec, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, expandSlot_cons_zero, expandSlot_cons_succ]

end A37Carleman
