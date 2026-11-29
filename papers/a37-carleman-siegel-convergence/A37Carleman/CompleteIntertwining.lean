import A37Carleman.IntertwiningBlocks
import A37Carleman.TensorComposition

/-!
# Complete concrete finite intertwining

Transport the general ordered-word derivation to the actual finite tensor
matrices. The single-letter law is supplied by the actual Sylvester
recursion, not assumed for the forward matrix.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

theorem wordInsertionSum_ofFn
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (H : List (Fin N) → ℂ) (a : ℕ) (v : Fin a → Fin N) :
    wordInsertionSum F H (List.ofFn v) =
      ∑ r : Fin a, ∑ q : Fin N × Fin N,
        F (v r) q * H (List.ofFn (expandSlot v r q)) := by
  induction a generalizing H with
  | zero => simp [wordInsertionSum]
  | succ a ih =>
    let tail : Fin a → Fin N := fun j => v j.succ
    have hv : Fin.cons (v 0) tail = v := by
      funext j
      refine Fin.cases ?_ (fun p => ?_) j
      · simp
      · simp [tail]
    -- Fix the output word while changing only the summation indices.
    have hl : List.ofFn v = v 0 :: List.ofFn tail := by
      exact List.ofFn_succ
    rw [hl]
    change (∑ q : Fin N × Fin N, F (v 0) q * H (q.1 :: q.2 :: List.ofFn tail)) +
      wordInsertionSum F (fun u => H (v 0 :: u)) (List.ofFn tail) = _
    conv_rhs => rw [← hv, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, expandSlot_cons_zero,
      expandSlot_cons_succ, List.ofFn_cons]
    rw [ih (fun u => H (v 0 :: u)) tail]

theorem wordCoefficient_psi_base {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (a : Fin N) (w : List (Fin N)) :
    wordDifference lam (lam a) (wordCoefficient (psiCoefficient lam F) a) w =
      -(∑ q : Fin N × Fin N, F a q *
        wordConv (wordCoefficient (psiCoefficient lam F) q.1)
          (wordCoefficient (psiCoefficient lam F) q.2) w) := by
  classical
  let P := psiCoefficient lam F
  have hP : P 0 = 0 := by simp [P, psiCoefficient]
  let v : Fin w.length → Fin N := fun j => w[j.val]
  have hv : List.ofFn v = w := List.ofFn_getElem
  rw [← hv]
  have hs := congrArg (fun M : Matrix (Fin 1 → Fin N) (Fin w.length → Fin N) ℂ =>
    M (fun _ => a) v) (spectralDifference_forward_one hD F w.length)
  change (wordEigenvalue lam (fun _ : Fin 1 => a) - wordEigenvalue lam v) *
    compositionBlock P 1 w.length (fun _ => a) v =
      -(quadraticBlock F 1 * compositionBlock P 2 w.length) (fun _ => a) v at hs
  change wordDifference lam (lam a) (wordCoefficient P a) (List.ofFn v) = _
  unfold wordDifference
  rw [listEigenvalue_ofFn, wordCoefficient_ofFn]
  have hsingle : compositionBlock P 1 w.length (fun _ => a) v = P w.length a v := by
    by_cases h : 1 ≤ w.length
    · exact compositionBlock_one_apply P h _ _
    · have hz : w.length = 0 := by omega
      have hh := compositionBlock_eq_wordForest P hP 0 w.length (fun _ => a) v
      simpa [wordForest, wordConv_unit_right, wordCoefficient_ofFn, List.ofFn_const] using hh
  rw [hsingle] at hs
  have hweight : wordEigenvalue lam (fun _ : Fin 1 => a) = lam a := by
    simp [wordEigenvalue, Fin.sum_univ_one]
  rw [hweight] at hs
  rw [hs]
  rw [neg_inj]

  change (quadraticBlock F 1).mulVec (fun j => compositionBlock P 2 w.length j v)
    (fun _ => a) = _
  rw [quadraticBlock_mulVec, Fin.sum_univ_one]
  apply Finset.sum_congr rfl
  intro q _
  rw [expandSlot_one, compositionBlock_eq_wordForest P hP 1,
    List.ofFn_cons, List.ofFn_const]
  change F a q * wordConv (wordCoefficient P q.1)
    (wordConv (wordCoefficient P q.2) wordUnit) (List.ofFn v) = _
  have he : wordConv (wordCoefficient P q.2) wordUnit = wordCoefficient P q.2 :=
    funext (wordConv_unit_right _)
  rw [he]

/-- All rectangular forward blocks satisfy the actual spectral recurrence. -/
theorem spectralDifference_forward_all {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (a b : ℕ) (ha : 1 ≤ a) :
    spectralDifference lam (forwardBlock lam F a b) =
      -(quadraticBlock F a * forwardBlock lam F (a+1) b) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  let P := psiCoefficient lam F
  have hP : P 0 = 0 := by simp [P, psiCoefficient]
  ext i w
  have h := wordForest_spectral_intertwining lam (wordCoefficient P) F
    (wordCoefficient_psi_base hD F) (List.ofFn i) (List.ofFn w)
  unfold wordDifference at h
  rw [listEigenvalue_ofFn, listEigenvalue_ofFn, ← compositionBlock_eq_wordForest P hP] at h
  rw [wordInsertionSum_ofFn] at h
  simp_rw [← compositionBlock_eq_wordForest P hP (n+1)] at h
  change (wordEigenvalue lam i - wordEigenvalue lam w) *
      compositionBlock P (n+1) b i w =
      -((quadraticBlock F (n+1)).mulVec
        (fun v => compositionBlock P (n+2) b v w) i)
  rw [quadraticBlock_mulVec]
  exact h

/-- Complete finite matrix intertwining for the recursively constructed
forward substitution, at every truncation order. -/
theorem truncatedForward_intertwining {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ) :
    truncatedCarlemanMatrix lam F k * truncatedForwardMatrix lam F k =
      truncatedForwardMatrix lam F k * truncatedSpectralMatrix lam k :=
  truncatedForward_intertwining_of_blocks lam F k (spectralDifference_forward_all hD F)

end A37Carleman
