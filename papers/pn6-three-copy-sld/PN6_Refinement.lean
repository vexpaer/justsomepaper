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

omit [Fintype n] [DecidableEq n] in
theorem effect_posSemidef (v : n → ℂ) : (effect v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

/-- Every positive effect has a square Gram factor, with no rank hypothesis. -/
theorem exists_effect_factor (E : Matrix n n ℂ) (hE : E.PosSemidef) :
    ∃ X : Matrix n n ℂ, E = X * Xᴴ := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix n n ℂ, E = star Y * Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  refine ⟨Yᴴ, ?_⟩
  simpa [star_eq_conjTranspose] using hY

omit [DecidableEq n] in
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

omit [DecidableEq n] in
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
  intro W
  ext i j
  have h := congrArg
    (fun A : Matrix (s ⊕ c) (s ⊕ c) ℂ => A (Sum.inr i) (Sum.inr j))
    hComplete
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simpa [W, effect, Matrix.vecMulVec, Matrix.sum_apply, Matrix.one_apply] using h


/-! ## From arbitrary finite POVMs to the equality obstruction

The unnormalized probability and derivative are the support trace and
the real support-complement contraction. Dividing both by the support
dimension gives the physical probability and directional derivative.
No rank assumption is imposed on the original effects.
-/

def rawProbability {s c : Type*} [Fintype s]
    (E : Matrix (s ⊕ c) (s ⊕ c) ℂ) : ℝ :=
  ∑ a : s, (E (Sum.inl a) (Sum.inl a)).re

def rawDerivative {p s c : Type*} [Fintype s] [Fintype c]
    (B : Matrix (p × s) c ℂ) (i : p)
    (E : Matrix (s ⊕ c) (s ⊕ c) ℂ) : ℝ :=
  ∑ a : s, ∑ l : c, (B (i,a) l * E (Sum.inr l) (Sum.inl a)).re

theorem rawProbability_sum {s c q : Type*} [Fintype s] [Fintype q]
    (E : q → Matrix (s ⊕ c) (s ⊕ c) ℂ) :
    rawProbability (∑ k, E k) = ∑ k, rawProbability (E k) := by
  unfold rawProbability
  simp only [Matrix.sum_apply, Complex.re_sum]
  exact Finset.sum_comm

theorem rawDerivative_sum {p s c q : Type*}
    [Fintype s] [Fintype c] [Fintype q]
    (B : Matrix (p × s) c ℂ) (i : p)
    (E : q → Matrix (s ⊕ c) (s ⊕ c) ℂ) :
    rawDerivative B i (∑ k, E k) = ∑ k, rawDerivative B i (E k) := by
  unfold rawDerivative
  simp only [Matrix.sum_apply, Finset.mul_sum, Complex.re_sum]
  calc
    _ = ∑ a : s, ∑ k : q, ∑ l : c,
        (B (i,a) l * E k (Sum.inr l) (Sum.inl a)).re := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem rawProbability_effect {s c : Type*} [Fintype s]
    (z : (s ⊕ c) → ℂ) :
    rawProbability (effect z) = ∑ a : s, Necessity.absSq (z (Sum.inl a)) := by
  unfold rawProbability
  apply Finset.sum_congr rfl
  intro a _
  simp [effect, Matrix.vecMulVec, Necessity.absSq, Complex.mul_re, pow_two]

theorem rawDerivative_effect {p s c q : Type*}
    [Fintype s] [Fintype c]
    (B : Matrix (p × s) c ℂ) (i : p) (z : q → (s ⊕ c) → ℂ) (k : q) :
    rawDerivative B i (effect (z k)) =
      ∑ a : s, (star (z k (Sum.inl a)) *
        (B * Matrix.of (fun l j => z j (Sum.inr l))) (i,a) k).re := by
  unfold rawDerivative
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp [effect, Matrix.vecMulVec, mul_assoc, mul_left_comm, mul_comm]

omit [DecidableEq n] in
/-- Refinement preserves the sums over outcomes and parameters, with
arbitrary estimator weights and any additive effect statistic. -/
theorem refinement_preserves_parameter_statistic
    {p : Type*} [Fintype p]
    (E : m → Matrix n n ℂ) (z : m × n → n → ℂ)
    (hRef : ∀ k, E k = ∑ l : n, effect (z (k,l)))
    (L : p → Matrix n n ℂ → ℝ)
    (hL : ∀ i (F : n → Matrix n n ℂ), L i (∑ l, F l) = ∑ l, L i (F l))
    (w : m → p → ℝ) :
    (∑ q : m × n, ∑ i : p, w q.1 i * L i (effect (z q))) =
      ∑ k : m, ∑ i : p, w k i * L i (E k) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ i : p, ∑ l : n, w k i * L i (effect (z (k,l))) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRef k, hL, Finset.mul_sum]

theorem estimatorEnergy_eq_rawProbability {p s c q : Type*}
    [Fintype p] [Fintype s] [Fintype q]
    (theta : q → p → ℝ) (z : q → (s ⊕ c) → ℂ) :
    Necessity.estimatorEnergy theta (fun k a => z k (Sum.inl a)) =
      ∑ k : q, ∑ i : p, (theta k i)^2 * rawProbability (effect (z k)) := by
  unfold Necessity.estimatorEnergy
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : p, ∑ k : q, ∑ a : s,
        (theta k i)^2 * Necessity.absSq (z k (Sum.inl a)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k : q, ∑ i : p, ∑ a : s,
        (theta k i)^2 * Necessity.absSq (z k (Sum.inl a)) :=
      Finset.sum_comm
    _ = _ := by simp_rw [rawProbability_effect, Finset.mul_sum]

theorem crossEnergy_eq_rawDerivative {p s c q : Type*}
    [Fintype p] [Fintype s] [Fintype c] [Fintype q]
    (B : Matrix (p × s) c ℂ) (theta : q → p → ℝ)
    (z : q → (s ⊕ c) → ℂ) :
    Necessity.crossEnergy theta (fun k a => z k (Sum.inl a))
      (B * Matrix.of (fun l k => z k (Sum.inr l))) =
      ∑ k : q, ∑ i : p, theta k i * rawDerivative B i (effect (z k)) := by
  unfold Necessity.crossEnergy
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : p, ∑ k : q, ∑ a : s, theta k i *
        (star (z k (Sum.inl a)) *
          (B * Matrix.of (fun l j => z j (Sum.inr l))) (i,a) k).re := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k : q, ∑ i : p, ∑ a : s, theta k i *
        (star (z k (Sum.inl a)) *
          (B * Matrix.of (fun l j => z j (Sum.inr l))) (i,a) k).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [rawDerivative_effect, Finset.mul_sum]

/-- A negative compressed witness excludes equality for arbitrary finite
POVMs, not just rank-one measurements. The raw local and covariance sums
are those of the original effects. The physical state/SLD normalization
is a separate model identity. -/
theorem finitePOVM_trace_saturation_excluded_by_witness
    {p s c t : Type*} [Fintype p] [Fintype s] [Fintype c] [Fintype t]
    [DecidableEq s] [DecidableEq c]
    (B : Matrix (p × s) c ℂ) (E : m → Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (theta : m → p → ℝ) (d lam : ℝ) (hlam : 0 < lam)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hTrace : (∑ r : p × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card p : ℝ))
    (hLocal : (∑ k : m, ∑ i : p, theta k i * rawDerivative B i (E k)) =
      d * (Fintype.card p : ℝ))
    (f : t → s) (Q : Matrix (p × t) (p × t) ℝ)
    (hWitness : ∀ (u : p → ℝ) (z : t → ℂ),
      0 ≤ ∑ r : p × t, ∑ a : p × t,
        Q r a * (u r.1 * u a.1 * (z r.2 * star (z a.2)).re))
    (hNegative : (∑ r : p × t, ∑ a : p × t,
      Q r a * ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0) :
    (∑ k : m, ∑ i : p, (theta k i)^2 * rawProbability (E k)) ≠
      d * (Fintype.card p : ℝ) / lam := by
  classical
  intro hCov
  obtain ⟨z, hRef, _, hZComplete⟩ := exists_rankOne_refinement E hE hComplete
  let W : Matrix c (m × (s ⊕ c)) ℂ := Matrix.of (fun l k => z k (Sum.inr l))
  let v : m × (s ⊕ c) → s → ℂ := fun k a => z k (Sum.inl a)
  let theta' : m × (s ⊕ c) → p → ℝ := fun k => theta k.1
  have hW : W * Wᴴ = 1 := complement_frame_complete z hZComplete
  have hLocal' : Necessity.crossEnergy theta' v (B * W) =
      d * (Fintype.card p : ℝ) := by
    calc
      _ = ∑ k : m × (s ⊕ c), ∑ i : p,
          theta k.1 i * rawDerivative B i (effect (z k)) :=
        crossEnergy_eq_rawDerivative B theta' z
      _ = ∑ k : m, ∑ i : p, theta k i * rawDerivative B i (E k) :=
        refinement_preserves_parameter_statistic E z hRef (rawDerivative B)
          (fun i F => rawDerivative_sum B i F) theta
      _ = _ := hLocal
  have hCov' : Necessity.estimatorEnergy theta' v =
      d * (Fintype.card p : ℝ) / lam := by
    calc
      _ = ∑ k : m × (s ⊕ c), ∑ i : p,
          (theta k.1 i)^2 * rawProbability (effect (z k)) :=
        estimatorEnergy_eq_rawProbability theta' z
      _ = ∑ k : m, ∑ i : p, (theta k i)^2 * rawProbability (E k) :=
        refinement_preserves_parameter_statistic E z hRef
          (fun _ : p => rawProbability) (fun _ F => rawProbability_sum F)
          (fun k i => (theta k i)^2)
      _ = _ := hCov
  exact Necessity.trace_saturation_excluded_by_witness B W theta' v d lam
    hlam hW hTrace hLocal' f Q hWitness hNegative hCov'


end
end PN6ThreeCopySLD.Refinement

#print axioms PN6ThreeCopySLD.Refinement.finitePOVM_trace_saturation_excluded_by_witness
