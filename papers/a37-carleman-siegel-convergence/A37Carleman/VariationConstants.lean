import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import A37Carleman.TruncatedODE

/-!
# Variation of constants in finite spectral coordinates

The scalar integrating-factor identity follows from the ordinary derivative
rule and the fundamental theorem of calculus. A fixed change of basis then
gives the exact finite forced-system formula, conditional only on the
algebraic intertwining and inverse identities.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem spectralWeight_hasDerivAt (l : ℂ) (t u : ℝ) :
    HasDerivAt (fun v : ℝ => Complex.exp (l * (↑(t - v) : ℂ)))
      (Complex.exp (l * (↑(t - u) : ℂ)) * (-l)) u := by
  have h := (((hasDerivAt_id' u).const_sub t).ofReal_comp.const_mul l).cexp
  simpa using h

/-- Scalar inhomogeneous equation, including the homogeneous initial term. -/
theorem scalar_variation_of_constants
    (l : ℂ) (z g : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ u ∈ Set.Icc 0 t, HasDerivAt z (l * z u + g u) u)
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    z t = Complex.exp (l * (t : ℂ)) * z 0 +
      ∫ u in (0 : ℝ)..t, Complex.exp (l * (↑(t - u) : ℂ)) * g u := by
  let E := fun u : ℝ => Complex.exp (l * (↑(t - u) : ℂ))
  have hE : Continuous E := by
    dsimp [E]
    fun_prop
  have hder : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun v => E v * z v) (E u * g u) u := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    have h := (spectralWeight_hasDerivAt l t u).mul (hz u hu)
    change HasDerivAt (fun v => E v * z v)
      ((E u * (-l)) * z u + E u * (l * z u + g u)) u at h
    have he : E u * (-l) * z u + E u * (l * z u + g u) = E u * g u := by ring
    rw [he] at h
    exact h
  have hint : IntervalIntegrable (fun u => E u * g u) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact hE.continuousOn.mul hg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  change (∫ u in (0 : ℝ)..t, E u * g u) = E t * z t - E 0 * z 0 at hFTC
  have hEt : E t = 1 := by simp [E]
  have hE0 : E 0 = Complex.exp (l * (t : ℂ)) := by simp [E]
  rw [hEt, hE0, one_mul] at hFTC
  change z t = Complex.exp (l * (t : ℂ)) * z 0 + ∫ u in (0 : ℝ)..t, E u * g u
  linear_combination -hFTC

/-- A fixed finite matrix acts on coordinate derivatives by a finite sum. -/
theorem matrix_mulVec_hasDerivAt (A : Matrix I I ℂ)
    (z : ℝ → I → ℂ) (d : I → ℂ) (u : ℝ)
    (hz : ∀ i, HasDerivAt (fun v => z v i) (d i) u) (i : I) :
    HasDerivAt (fun v => A.mulVec (z v) i) (A.mulVec d i) u := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum (fun j _ => (hz j).const_mul (A i j))

theorem mulVec_add_pointwise (A : Matrix I I ℂ) (x y : I → ℂ) :
    A.mulVec (fun i => x i + y i) = fun i => A.mulVec x i + A.mulVec y i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- If C V = V D and V W = W V = I, the inverse coordinates obey W C = D W. -/
theorem inverse_intertwining (C D V W : Matrix I I ℂ)
    (hCV : C * V = V * D) (hVW : V * W = 1) (hWV : W * V = 1) :
    W * C = D * W := by
  calc
    W * C = (W * C) * (V * W) := by rw [hVW, mul_one]
    _ = W * (C * V) * W := by noncomm_ring
    _ = W * (V * D) * W := by rw [hCV]
    _ = (W * V) * D * W := by noncomm_ring
    _ = D * W := by rw [hWV, one_mul]

/-- Coordinate variation of constants for an arbitrary diagonalizable finite
matrix, with no propagator identity or error integral assumed. -/
theorem diagonalized_forced_solution
    (C V W : Matrix I I ℂ) (l : I → ℂ)
    (hCV : C * V = V * Matrix.diagonal l)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (z g : ℝ → I → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ u ∈ Set.Icc 0 t, ∀ i,
      HasDerivAt (fun v => z v i) (C.mulVec (z u) i + g u i) u)
    (hg : ∀ i, ContinuousOn (fun u => g u i) (Set.Icc 0 t))
    (h0 : z 0 = 0) (i : I) :
    W.mulVec (z t) i =
      ∫ u in (0 : ℝ)..t, Complex.exp (l i * (↑(t - u) : ℂ)) * W.mulVec (g u) i := by
  have hWC := inverse_intertwining C (Matrix.diagonal l) V W hCV hVW hWV
  have hder : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt (fun v => W.mulVec (z v) i)
        (l i * W.mulVec (z u) i + W.mulVec (g u) i) u := by
    intro u hu
    have h := matrix_mulVec_hasDerivAt W z (fun j => C.mulVec (z u) j + g u j) u (hz u hu) i
    rw [mulVec_add_pointwise] at h
    have he : W.mulVec (C.mulVec (z u)) i = l i * W.mulVec (z u) i := by
      rw [Matrix.mulVec_mulVec, hWC, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    change HasDerivAt (fun v => W.mulVec (z v) i)
      (W.mulVec (C.mulVec (z u)) i + W.mulVec (g u) i) u at h
    rwa [he] at h
  have hgc : ContinuousOn (fun u => W.mulVec (g u) i) (Set.Icc 0 t) := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul (hg j))
  have h := scalar_variation_of_constants (l i) (fun u => W.mulVec (z u) i)
    (fun u => W.mulVec (g u) i) ht hder hgc
  rw [h0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, zero_add] at h
  exact h

/-- Transform the integrated spectral coordinates back to the original basis.
All time-dependent factors are continuous on the interval, justifying the
exchange of the finite matrix sum and the integral. -/
theorem diagonalized_forced_solution_original
    (C V W : Matrix I I ℂ) (l : I → ℂ)
    (hCV : C * V = V * Matrix.diagonal l)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (z g : ℝ → I → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ u ∈ Set.Icc 0 t, ∀ i,
      HasDerivAt (fun v => z v i) (C.mulVec (z u) i + g u i) u)
    (hg : ∀ i, ContinuousOn (fun u => g u i) (Set.Icc 0 t))
    (h0 : z 0 = 0) (i : I) :
    z t i = ∫ u in (0 : ℝ)..t,
      ∑ j : I, V i j * (Complex.exp (l j * (↑(t - u) : ℂ)) * W.mulVec (g u) j) := by
  classical
  let f := fun (j : I) (u : ℝ) =>
    Complex.exp (l j * (↑(t - u) : ℂ)) * W.mulVec (g u) j
  have hcont (j : I) : ContinuousOn (f j) (Set.Icc 0 t) := by
    unfold f
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      fun_prop
    · simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finset_sum _ (fun q _ => continuousOn_const.mul (hg q))
  have hint (j : I) : IntervalIntegrable (fun u => V i j * f j u) MeasureTheory.volume 0 t :=
    (continuousOn_const.mul (hcont j)).intervalIntegrable_of_Icc ht
  have hback : V.mulVec (W.mulVec (z t)) i = z t i := by
    rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  calc
    z t i = V.mulVec (W.mulVec (z t)) i := hback.symm
    _ = ∑ j : I, V i j * (∫ u in (0 : ℝ)..t, f j u) := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      change V i j * W.mulVec (z t) j = V i j * (∫ u in (0 : ℝ)..t, f j u)
      exact congrArg (fun v : ℂ => V i j * v)
        (diagonalized_forced_solution C V W l hCV hVW hWV z g ht hz hg h0 j)
    _ = ∑ j : I, ∫ u in (0 : ℝ)..t, V i j * f j u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul]
    _ = _ := (intervalIntegral.integral_finsetSum (fun j _ => hint j)).symm

end A37Carleman
