import Mathlib
import KrausChannel

/-!
# Convex Mixtures, Simplex Extreme-Point Optimality & Ensemble Bounds

Lean 4.36.0 + Mathlib module formalizing:
1. Convexity of the finite probability simplex `probSimplex m`.
2. Extreme-point optimality: any linear functional on `probSimplex m` (`m > 0`)
   is bounded above by, and attains its maximum at, some vertex `i : Fin m`.
3. Convex mixtures `convexMix p ρ = ∑ j, (p j : ℂ) • ρ j`:
   preservation of Hermiticity, unit trace, and positive semidefiniteness;
   linearity of trace pairing; and attainment of ensemble overlap upper bounds
   at a single ensemble component.
-/

namespace IsotropicZeroErrorSchmidt.ConvexCompact

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel

/-- Finite convex mixture of complex matrices `∑ j, p_j ρ_j`. -/
noncomputable def convexMix {m : ℕ} {n : Type*}
    (p : Fin m → ℝ) (ρ : Fin m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j : Fin m, (p j : ℂ) • ρ j

theorem probSimplex_convex (m : ℕ) : Convex ℝ (probSimplex m) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun j => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hp.1 j)) (mul_nonneg hb (hq.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
    linarith

theorem probSimplex_linear_le_max_vertex (m : ℕ) (hm : 0 < m)
    (v : Fin m → ℝ) (p : Fin m → ℝ) (hp : p ∈ probSimplex m) :
    ∃ i : Fin m, ∑ j : Fin m, p j * v j ≤ v i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v hne
  refine ⟨i, ?_⟩
  calc
    ∑ j : Fin m, p j * v j
        ≤ ∑ j : Fin m, p j * v i :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hp.1 j)
    _ = (∑ j : Fin m, p j) * v i := by rw [← Finset.sum_mul]
    _ = 1 * v i := by rw [hp.2]
    _ = v i := one_mul _

theorem probSimplex_linear_max_eq_sup (m : ℕ) (hm : 0 < m) (v : Fin m → ℝ) :
    ∃ i : Fin m, ∀ p ∈ probSimplex m, ∑ j : Fin m, p j * v j ≤ v i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v hne
  refine ⟨i, fun p hp => ?_⟩
  calc
    ∑ j : Fin m, p j * v j
        ≤ ∑ j : Fin m, p j * v i :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hp.1 j)
    _ = (∑ j : Fin m, p j) * v i := by rw [← Finset.sum_mul]
    _ = 1 * v i := by rw [hp.2]
    _ = v i := one_mul _

theorem convexMix_preserves_hermitian {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (p : Fin m → ℝ) (ρ : Fin m → Matrix n n ℂ)
    (hρ : ∀ j : Fin m, (ρ j).IsHermitian) :
    (convexMix p ρ).IsHermitian := by
  show (convexMix p ρ)ᴴ = convexMix p ρ
  unfold convexMix
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, (hρ j).eq, Complex.star_def, Complex.conj_ofReal]

theorem convexMix_preserves_trace {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (p : Fin m → ℝ) (hp : p ∈ probSimplex m)
    (ρ : Fin m → Matrix n n ℂ) (htr : ∀ j : Fin m, Matrix.trace (ρ j) = 1) :
    Matrix.trace (convexMix p ρ) = 1 := by
  unfold convexMix
  rw [Matrix.trace_sum]
  have hterm : ∀ j : Fin m, Matrix.trace ((p j : ℂ) • ρ j) = (p j : ℂ) := fun j => by
    rw [Matrix.trace_smul, htr j, smul_eq_mul, mul_one]
  simp_rw [hterm]
  rw [← Complex.ofReal_sum, hp.2, Complex.ofReal_one]

theorem convexMix_preserves_psd {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (p : Fin m → ℝ) (hp : p ∈ probSimplex m)
    (ρ : Fin m → Matrix n n ℂ)
    (hρ : ∀ j : Fin m, ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (ρ j).mulVec x).re)
    (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ (convexMix p ρ).mulVec x).re := by
  unfold convexMix
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact mul_nonneg (hp.1 j) (hρ j x)

theorem convexMix_trace_linear {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (p : Fin m → ℝ) (ρ : Fin m → Matrix n n ℂ) :
    Matrix.trace (M * convexMix p ρ) =
      ∑ j : Fin m, (p j : ℂ) * Matrix.trace (M * ρ j) := by
  unfold convexMix
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem convexMix_fidelity_le_max_component {m : ℕ} (hm : 0 < m)
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (ρ : Fin m → Matrix n n ℂ) :
    ∃ i : Fin m, ∀ p ∈ probSimplex m,
      (Matrix.trace (M * convexMix p ρ)).re ≤ (Matrix.trace (M * ρ i)).re := by
  obtain ⟨i, hi⟩ := probSimplex_linear_max_eq_sup m hm (fun j => (Matrix.trace (M * ρ j)).re)
  refine ⟨i, fun p hp => ?_⟩
  rw [convexMix_trace_linear, Complex.re_sum]
  have hre : ∀ j : Fin m,
      ((p j : ℂ) * Matrix.trace (M * ρ j)).re = p j * (Matrix.trace (M * ρ j)).re :=
    fun j => Complex.re_ofReal_mul (p j) (Matrix.trace (M * ρ j))
  simp_rw [hre]
  exact hi p hp

end IsotropicZeroErrorSchmidt.ConvexCompact
