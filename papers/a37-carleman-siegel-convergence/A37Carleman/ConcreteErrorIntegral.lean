import A37Carleman.FactorizedProjection
import A37Carleman.VariationConstants
import A37Carleman.UnitSubstitution

/-!
# Concrete error integral in the finite Carleman model

The previously verified scalar variation-of-constants formula is applied to
the actual lifted ODE. The only additional algebraic inputs are the two
matrix identities still needed for the concrete substitution matrices.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

theorem truncatedDefect_eq_embedLast
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (n : ℕ) :
    truncatedDefect F (fun i => x i) (n + 1) =
      embedLastTensor (fun w => topDegreeDefect F x (n + 1) w) := by
  funext j
  obtain ⟨r, v⟩ := j
  by_cases hr : r.val = n
  · have he : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hr
    subst r
    change (if n + 1 < n + 1 then 0 else
      (quadraticBlock F (n + 1)).mulVec (tensorPower (fun i => x i) (n + 2)) v) =
      (if h : n = n then topDegreeDefect F x (n + 1)
        (fun r => v (Fin.cast (congrArg (· + 1) h.symm) r)) else 0)
    rw [if_neg (Nat.lt_irrefl _), dif_pos rfl, topDegreeDefect_eq_block]
    rfl
  · have hlt : r.val + 1 < n + 1 := by have := r.isLt; omega
    change (if r.val + 1 < n + 1 then 0 else
      (quadraticBlock F (r.val + 1)).mulVec (tensorPower (fun i => x i) (r.val + 2)) v) =
      (if h : r.val = n then topDegreeDefect F x (n + 1)
        (fun j => v (Fin.cast (congrArg (· + 1) h.symm) j)) else 0)
    rw [if_pos hlt, dif_neg hr]

theorem truncatedDefect_continuousOn
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : ℝ → Fin N → ℂ) {S : Set ℝ} (hx : ∀ i, ContinuousOn (fun u => x u i) S)
    (n : ℕ) (j : TruncatedIndex N (n + 1)) :
    ContinuousOn (fun u => truncatedDefect F (x u) (n + 1) j) S := by
  classical
  unfold truncatedDefect
  split_ifs
  · exact continuousOn_const
  · simp only [Matrix.mulVec, dotProduct, tensorPower]
    apply continuousOn_finsetSum
    intro w _
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_finsetProd _ (fun r _ => hx (w r))

/-- The factorized matrix action has exactly the spectral coordinate sum
in the proven finite-dimensional variation-of-constants formula. -/
theorem truncatedFactorizedMatrix_mulVec
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (τ : ℝ) (g : TruncatedIndex N k → ℂ) (i : TruncatedIndex N k) :
    (truncatedFactorizedMatrix lam F k τ).mulVec g i =
      ∑ j : TruncatedIndex N k,
        truncatedForwardMatrix lam F k i j *
          (Complex.exp (truncatedEigenvalue lam j * (τ : ℂ)) *
            (truncatedInverseMatrix lam F k).mulVec g j) := by
  classical
  unfold truncatedFactorizedMatrix truncatedExpDiagonal
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_diagonal]

/-- Exact first-degree error in eigen-coordinates. No error integral or
propagator norm is assumed; the two concrete matrix identities are the
remaining inputs. -/
theorem concrete_first_error_integral
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ)
    (hCV : truncatedCarlemanMatrix lam F (n + 1) * truncatedForwardMatrix lam F (n + 1) =
      truncatedForwardMatrix lam F (n + 1) * truncatedSpectralMatrix lam (n + 1))
    (hVW : truncatedForwardMatrix lam F (n + 1) * truncatedInverseMatrix lam F (n + 1) = 1)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (y : ℝ → TruncatedIndex N (n + 1) → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ u ∈ Set.Icc 0 t, ∀ a, HasDerivAt (fun v => x v a)
      (lam a * x u a + ∑ q : Fin N × Fin N, F a q * (x u q.1 * x u q.2)) u)
    (hy : ∀ u ∈ Set.Icc 0 t, ∀ j,
      HasDerivAt (fun v => y v j) ((truncatedCarlemanMatrix lam F (n + 1)).mulVec (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n + 1))
    (i : Fin N) :
    x t i - y t (firstTensorIndex n i) =
      ∫ u in (0 : ℝ)..t,
        (factorizedPropagatorBlock lam F (n + 1) (t-u)).mulVec
          (fun w => topDegreeDefect F (x u) (n + 1) w) i := by
  let z := fun u : ℝ => fun j => truncatedTensorState (fun a => x u a) (n + 1) j - y u j
  let g := fun u : ℝ => truncatedDefect F (fun a => x u a) (n + 1)
  have hz : ∀ u ∈ Set.Icc 0 t, ∀ j,
      HasDerivAt (fun v => z v j)
        ((truncatedCarlemanMatrix lam F (n + 1)).mulVec (z u) j + g u j) u := by
    intro u hu j
    exact truncatedError_hasDerivAt lam F (fun v a => x v a) y u j (hx u hu) (hy u hu j)
  have hg : ∀ j, ContinuousOn (fun u => g u j) (Set.Icc 0 t) := by
    intro j
    exact truncatedDefect_continuousOn F (fun v a => x v a)
      (fun a => fun u hu => (hx u hu a).continuousAt.continuousWithinAt) n j
  have h0 : z 0 = 0 := by
    funext j
    simp only [z, hinit, sub_self, Pi.zero_apply]
  have hWV := truncated_inverse_left_of_right lam F (n + 1) hVW
  have hh := diagonalized_forced_solution_original
    (truncatedCarlemanMatrix lam F (n + 1))
    (truncatedForwardMatrix lam F (n + 1)) (truncatedInverseMatrix lam F (n + 1))
    (truncatedEigenvalue lam) hCV hVW hWV z g ht hz hg h0 (firstTensorIndex n i)
  have hfirst : z t (firstTensorIndex n i) = x t i - y t (firstTensorIndex n i) := by
    change (∏ p : Fin 1, x t i) - y t (firstTensorIndex n i) = _
    rw [Fin.prod_univ_one]
  rw [hfirst] at hh
  rw [hh]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [← truncatedFactorizedMatrix_mulVec lam F (n+1) (t-u) (g u) (firstTensorIndex n i)]
  change (truncatedFactorizedMatrix lam F (n+1) (t-u)).mulVec
    (truncatedDefect F (fun a => x u a) (n+1)) (firstTensorIndex n i) = _
  rw [truncatedDefect_eq_embedLast, truncatedFactorizedMatrix_mulVec_last]

end A37Carleman
