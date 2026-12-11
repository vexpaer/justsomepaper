import Mathlib
import PN6_Necessity

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace PN6ThreeCopySLD.Refinement

noncomputable section

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- A rank-one positive effect, including the zero-vector case. -/
def effect (v : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star v)

theorem effect_posSemidef (v : n → ℂ) : (effect v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

/-- Every positive effect has a square Gram factor, with no rank hypothesis. -/
theorem exists_effect_factor (E : Matrix n n ℂ) (hE : E.PosSemidef) :
    ∃ X : Matrix n n ℂ, E = X * Xᴴ := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n n ℂ, E = star Y * Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  refine ⟨Yᴴ, ?_⟩
  simpa [star_eq_conjTranspose] using hY

theorem factor_eq_sum_effects (X : Matrix n n ℂ) :
    X * Xᴴ = ∑ l : n, effect (fun i => X i l) := by
  ext i j
  simp [effect, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec, Matrix.sum_apply]

/-- Every finite POVM has a finite refinement by positive rank-one effects.
The original outcome is recovered by forgetting the second index. -/
theorem exists_rankOne_refinement (E : m → Matrix n n ℂ)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1) :
    ∃ v : m × n → n → ℂ,
      (∀ k, E k = ∑ l : n, effect (v (k,l))) ∧
      (∀ q, (effect (v q)).PosSemidef) ∧
      (∑ q : m × n, effect (v q)) = 1 := by
  classical
  choose X hX using fun k => exists_effect_factor (E k) (hE k)
  let v : m × n → n → ℂ := fun q i => X q.1 i q.2
  have hRef : ∀ k, E k = ∑ l : n, effect (v (k,l)) := by
    intro k
    rw [hX k]
    exact factor_eq_sum_effects (X k)
  refine ⟨v, hRef, fun q => effect_posSemidef (v q), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← hRef]
  exact hComplete

/-- Refinement preserves every estimator-weighted real-linear functional
of the effects, including probabilities and their local derivatives. -/
theorem refinement_preserves_statistic (E : m → Matrix n n ℂ)
    (v : m × n → n → ℂ)
    (hRef : ∀ k, E k = ∑ l : n, effect (v (k,l)))
    (L : Matrix n n ℂ →ₗ[ℝ] ℝ) (w : m → ℝ) :
    (∑ q : m × n, w q.1 * L (effect (v q))) =
      ∑ k : m, w k * L (E k) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [hRef k, map_sum, Finset.mul_sum]

/-- The complement components of a complete rank-one measurement form
a Parseval frame. Thus the contraction needed in the obstruction follows
from actual POVM normalization. -/
theorem complement_frame_complete
    {s c : Type*} [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c]
    (z : m → (s ⊕ c) → ℂ)
    (hComplete : (∑ k : m, effect (z k)) = 1) :
    let W : Matrix c m ℂ := fun l k => z k (Sum.inr l)
    W * Wᴴ = 1 := by
  classical
  dsimp
  ext i j
  have h := congrArg
    (fun A : Matrix (s ⊕ c) (s ⊕ c) ℂ => A (Sum.inr i) (Sum.inr j))
    hComplete
  simpa [effect, Matrix.vecMulVec, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply] using h

end
end PN6ThreeCopySLD.Refinement
