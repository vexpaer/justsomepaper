import A37Carleman.WordMatrixBridge
import A37Carleman.TruncatedMultiplication
import A37Carleman.DiagonalBlocks

/-!
# Intertwining at the first degree and reduction to block identities

The single-output Sylvester equation is rewritten using the actual two-output
forest block. The finite matrix relation is reduced to the corresponding
rectangular block identity, including the top-degree boundary.
-/

namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

theorem list_range_sum_eq_fin {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (n : ℕ) :
    ((List.range n).map f).sum = ∑ r : Fin n, f r.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]
    rfl

theorem compositionBlock_two_entry
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (n : ℕ) (q : Fin N × Fin N) (w : Fin (n+2) → Fin N) :
    compositionBlock P 2 (n+2) (Fin.cons q.1 (fun _ : Fin 1 => q.2)) w =
      ∑ r : Fin (n+1), P (r.val+1) q.1 (leftSplitWord r w) *
        P (n+1-r.val) q.2 (rightSplitWord r w) := by
  rw [compositionBlock_cons_entry P 0 (n+2), list_range_sum_eq_fin,
    Fin.sum_univ_castSucc]
  have hn : ¬ (Fin.last (n+1)).val + 1 < n+2 := by simp
  simp only [dif_neg hn, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  have hr : r.castSucc.val + 1 < n+2 := by have := r.isLt; change r.val + 1 < n+2; omega
  rw [dif_pos hr, compositionBlock_one_apply P (by omega)]
  have hdeg : n+2-(r.castSucc.val+1) = n+1-r.val := by
    change n+2-(r.val+1) = n+1-r.val
    omega
  have hpre : prefixWord (le_of_lt hr) w = leftSplitWord r w := by rfl
  have htail :
      P (n+2-(r.castSucc.val+1)) q.2 (suffixWord (le_of_lt hr) w) =
        P (n+1-r.val) q.2 (rightSplitWord r w) := by
    -- Compare the input words after transporting their equal lengths.
    have he : (⟨n+2-(r.castSucc.val+1), suffixWord (le_of_lt hr) w⟩ : Σ m, Fin m → Fin N) =
        ⟨n+1-r.val, rightSplitWord r w⟩ := by
      apply List.ofFn_inj'.mp
      rw [ofFn_suffixWord]
      apply List.ext_getElem
      · simp [hdeg]
      · intro j hj hj'
        simp only [List.getElem_drop, List.getElem_ofFn]
        rfl
    exact congrArg (fun z : Σ m, Fin m → Fin N => P z.1 q.2 z.2) he
  rw [hpre, htail]
  rfl

theorem expandSlot_one (i : Fin 1 → Fin N) (q : Fin N × Fin N) :
    expandSlot i 0 q = Fin.cons q.1 (fun _ : Fin 1 => q.2) := by
  unfold expandSlot
  have hz : (0 : Fin 1).castSucc = 0 := rfl
  rw [hz, Fin.insertNth_zero']
  congr 1
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp

/-- Actual first rectangular block of the intertwining equation. -/
theorem spectralDifference_forward_one {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (b : ℕ) :
    spectralDifference lam (forwardBlock lam F 1 b) =
      -(quadraticBlock F 1 * forwardBlock lam F 2 b) := by
  classical
  cases b with
  | zero =>
    have h1 := compositionBlock_zero_of_lt (psiCoefficient lam F) (a := 1) (b := 0) (by omega)
    have h2 := compositionBlock_zero_of_lt (psiCoefficient lam F) (a := 2) (b := 0) (by omega)
    change spectralDifference lam (compositionBlock (psiCoefficient lam F) 1 0) =
      -(quadraticBlock F 1 * compositionBlock (psiCoefficient lam F) 2 0)
    rw [h1, h2, Matrix.mul_zero, neg_zero]
    ext i j
    simp [spectralDifference]
  | succ b =>
    cases b with
    | zero =>
      rw [forwardBlock_diagonal]
      have h2 := compositionBlock_zero_of_lt (psiCoefficient lam F) (a := 2) (b := 1) (by omega)
      change spectralDifference lam 1 =
        -(quadraticBlock F 1 * compositionBlock (psiCoefficient lam F) 2 1)
      rw [h2, Matrix.mul_zero, neg_zero, spectralDifference_eq, mul_one, one_mul, sub_self]
    | succ n =>
      ext i w
      change (wordEigenvalue lam i - wordEigenvalue lam w) *
        compositionBlock (psiCoefficient lam F) 1 (n+2) i w =
        -(quadraticBlock F 1 * compositionBlock (psiCoefficient lam F) 2 (n+2)) i w
      rw [compositionBlock_one_apply _ (by omega)]
      have hs := spectralDifference_psiEntry hD F n i w
      change (wordEigenvalue lam i - wordEigenvalue lam w) *
        psiCoefficient lam F (n+2) (i 0) w = _ at hs
      rw [hs]
      change psiSource F (psiCoefficient lam F) n (i 0) w =
        -((quadraticBlock F 1 * compositionBlock (psiCoefficient lam F) 2 (n+2)) i w)
      unfold psiSource
      rw [Matrix.neg_apply, neg_inj]
      change (∑ r : Fin (n+1), ∑ q : Fin N × Fin N, F (i 0) q *
        (psiCoefficient lam F (r.val+1) q.1 (leftSplitWord r w) *
         psiCoefficient lam F (n+1-r.val) q.2 (rightSplitWord r w))) = _
      change _ = (quadraticBlock F 1).mulVec
        (fun v => compositionBlock (psiCoefficient lam F) 2 (n+2) v w) i
      rw [quadraticBlock_mulVec, Fin.sum_univ_one, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [expandSlot_one, compositionBlock_two_entry, Finset.mul_sum]

/-- If the rectangular forest intertwining law holds at every positive
output degree, it yields the actual finite matrix identity. The top
boundary is handled by the already proved triangular support. -/
theorem truncatedForward_intertwining_of_blocks
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ)
    (hblock : ∀ a b : ℕ, 1 ≤ a →
      spectralDifference lam (forwardBlock lam F a b) =
        -(quadraticBlock F a * forwardBlock lam F (a+1) b)) :
    truncatedCarlemanMatrix lam F k * truncatedForwardMatrix lam F k =
      truncatedForwardMatrix lam F k * truncatedSpectralMatrix lam k := by
  apply (truncated_intertwining_iff lam F _).2
  intro i j
  have hb := congrArg
    (fun M : Matrix (Fin (i.1.val+1) → Fin N) (Fin (j.1.val+1) → Fin N) ℂ =>
      M i.2 j.2) (hblock (i.1.val+1) (j.1.val+1) (by omega))
  change (truncatedEigenvalue lam i - truncatedEigenvalue lam j) *
    truncatedForwardMatrix lam F k i j =
    -((quadraticBlock F (i.1.val+1) * forwardBlock lam F (i.1.val+2) (j.1.val+1)) i.2 j.2) at hb
  by_cases hi : i.1.val+1 < k
  · rw [dif_pos hi]
    exact hb
  · rw [dif_neg hi]
    have hlt : j.1.val+1 < i.1.val+2 := by have := j.1.isLt; omega
    have hz : forwardBlock lam F (i.1.val+2) (j.1.val+1) = 0 :=
      compositionBlock_zero_of_lt _ hlt
    rw [hz, Matrix.mul_zero] at hb
    exact hb

end A37Carleman
