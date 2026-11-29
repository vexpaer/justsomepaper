import A37Carleman.TruncatedMultiplication
import A37Carleman.ConcreteDefect

/-!
# Exact finite truncation equation for the lifted nonlinear solution

This connects the actual finite Carleman matrix to the coordinatewise
quadratic ODE and identifies the unique top-degree forcing term.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

set_option maxHeartbeats 1000000

variable {N k : ℕ}

/-- Vector version of the concrete banded matrix action. -/
theorem truncatedCarleman_mulVec_apply
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (v : TruncatedIndex N k → ℂ) (i : TruncatedIndex N k) :
    (truncatedCarlemanMatrix lam F k).mulVec v i =
      truncatedEigenvalue lam i * v i +
        if h : i.1.val + 1 < k then
          ∑ w : Fin (i.1.val + 2) → Fin N,
            quadraticBlock F (i.1.val + 1) i.2 w *
              v ⟨⟨i.1.val + 1, h⟩, w⟩
        else 0 := by
  let V : Matrix (TruncatedIndex N k) Unit ℂ := Matrix.of fun a _ => v a
  have h := truncatedCarleman_mul_apply lam F V i ()
  simpa only [V, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct] using h

/-- The exact forcing vector in the finite lift. All but the top-degree block
vanish; the top block is precisely the quadratic insertion on the next tensor
power. -/
noncomputable def truncatedDefect
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : Fin N → ℂ) (k : ℕ) : TruncatedIndex N k → ℂ :=
  fun i => if i.1.val + 1 < k then 0 else
    (quadraticBlock F (i.1.val + 1)).mulVec
      (tensorPower x (i.1.val + 2)) i.2

theorem truncatedDefect_lower_zero
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : Fin N → ℂ) (i : TruncatedIndex N k)
    (h : i.1.val + 1 < k) :
    truncatedDefect F x k i = 0 := by
  simp [truncatedDefect, h]

/-- Exact finite equation derived from the original quadratic ODE, with the
inhomogeneous term supported on the last block. -/
theorem truncatedTensorState_hasDerivAt
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : ℝ → Fin N → ℂ) (t : ℝ) (i : TruncatedIndex N k)
    (hx : ∀ a, HasDerivAt (fun u => x u a)
      (lam a * x t a + ∑ q : Fin N × Fin N, F a q * (x t q.1 * x t q.2)) t) :
    HasDerivAt (fun u => truncatedTensorState (x u) k i)
      ((truncatedCarlemanMatrix lam F k).mulVec
        (truncatedTensorState (x t) k) i + truncatedDefect F (x t) k i) t := by
  have h := tensorPower_hasDerivAt_carleman lam F x t (i.1.val + 1) i.2 hx
  rw [spectralBlock_apply_mulVec] at h
  rw [truncatedCarleman_mulVec_apply]
  by_cases hi : i.1.val + 1 < k
  · rw [dif_pos hi]
    simp only [truncatedDefect, if_pos hi, add_zero]
    exact h
  · rw [dif_neg hi]
    simp only [truncatedDefect, if_neg hi, add_zero]
    exact h

/-- Difference between the actual finite lift and a solution of the homogeneous
truncated linear system obeys the exact forced linear error equation. -/
theorem truncatedError_hasDerivAt
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (x : ℝ → Fin N → ℂ) (y : ℝ → TruncatedIndex N k → ℂ)
    (t : ℝ) (i : TruncatedIndex N k)
    (hx : ∀ a, HasDerivAt (fun u => x u a)
      (lam a * x t a + ∑ q : Fin N × Fin N, F a q * (x t q.1 * x t q.2)) t)
    (hy : HasDerivAt (fun u => y u i)
      ((truncatedCarlemanMatrix lam F k).mulVec (y t) i) t) :
    HasDerivAt (fun u => truncatedTensorState (x u) k i - y u i)
      ((truncatedCarlemanMatrix lam F k).mulVec
        (fun j => truncatedTensorState (x t) k j - y t j) i +
          truncatedDefect F (x t) k i) t := by
  have h := (truncatedTensorState_hasDerivAt lam F x t i hx).sub hy
  have he : (truncatedCarlemanMatrix lam F k).mulVec
        (fun j => truncatedTensorState (x t) k j - y t j) i =
      (truncatedCarlemanMatrix lam F k).mulVec (truncatedTensorState (x t) k) i -
        (truncatedCarlemanMatrix lam F k).mulVec (y t) i := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  have hd : (truncatedCarlemanMatrix lam F k).mulVec (truncatedTensorState (x t) k) i +
      truncatedDefect F (x t) k i - (truncatedCarlemanMatrix lam F k).mulVec (y t) i =
      (truncatedCarlemanMatrix lam F k).mulVec (truncatedTensorState (x t) k) i -
      (truncatedCarlemanMatrix lam F k).mulVec (y t) i + truncatedDefect F (x t) k i := by ring
  rw [hd] at h
  exact h

end A37Carleman
