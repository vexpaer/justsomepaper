import Mathlib
import IsotropicCost

/-!
# Isotropic Twirling & `U ⊗ U*` Invariance over Finite-Dimensional Complex Matrices

Lean 4.36.0 + Mathlib module formalizing the unitary-conjugation group action
`U ↦ U ⊗ U*` on bipartite operators over `Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ`:
1. `kronConj U` satisfies identity, multiplicativity, and `†`-compatibility.
2. Unitaries act unitarily via `U ⊗ U*` and fix the maximally entangled vector `bellVec d`.
3. Exact `U ⊗ U*` invariance of `bellProj d` and `isoState d F`.
4. Exact Bell-fidelity invariance under conjugation and finite-ensemble twirling.
5. Preservation of trace and positive semidefiniteness under finite-ensemble twirling.
-/

namespace IsotropicZeroErrorSchmidt.Twirling

open Matrix BigOperators IsotropicZeroErrorSchmidt.Mathlib

/-- Bipartite tensor product `U ⊗ U*` acting on `Fin d × Fin d`. -/
def kronConj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => U p.1 q.1 * star (U p.2 q.2)

/-- Finite-ensemble twirling channel `ρ ↦ ∑ a, p_a (U_a ⊗ U_a*) ρ (U_a ⊗ U_a*)ᴴ`. -/
noncomputable def twirl {m d : ℕ} (p : Fin m → ℝ)
    (U : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ a : Fin m, (p a : ℂ) • (kronConj (U a) * ρ * (kronConj (U a))ᴴ)

theorem kronConj_one (d : ℕ) :
    kronConj (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kronConj, Matrix.one_apply, Prod.mk.injEq]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

theorem kronConj_mul {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) :
    kronConj (U * V) = kronConj U * kronConj V := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kronConj, Matrix.mul_apply, Fintype.sum_prod_type, star_sum, star_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem kronConj_conjTranspose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    (kronConj U)ᴴ = kronConj Uᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kronConj, Matrix.conjTranspose_apply, star_mul, star_star]
  ring

theorem kronConj_unitary {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1) :
    (kronConj U)ᴴ * kronConj U = 1 ∧ kronConj U * (kronConj U)ᴴ = 1 := by
  constructor
  · rw [kronConj_conjTranspose, ← kronConj_mul, hL, kronConj_one]
  · rw [kronConj_conjTranspose, ← kronConj_mul, hR, kronConj_one]

theorem bellVec_kronConj {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hR : U * Uᴴ = 1) :
    (kronConj U).mulVec (bellVec d) = bellVec d := by
  ext ⟨i, j⟩
  have h := congr_fun (congr_fun hR i) j
  simp only [Matrix.mulVec, dotProduct, kronConj, bellVec, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

theorem kronConj_bellProj_inv {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hR : U * Uᴴ = 1) :
    kronConj U * bellProj d * (kronConj U)ᴴ = bellProj d := by
  ext p q
  have hmul_vec := bellVec_kronConj U hR
  have hp : ∑ r : Fin d × Fin d, kronConj U p r * bellVec d r = bellVec d p := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul_vec p
  have hq : ∑ s : Fin d × Fin d, kronConj U q s * bellVec d s = bellVec d q := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hmul_vec q
  calc
    (kronConj U * bellProj d * (kronConj U)ᴴ) p q
        = ∑ s : Fin d × Fin d,
            (∑ r : Fin d × Fin d,
              kronConj U p r * (((1 / (d : ℝ) : ℝ) : ℂ) * bellVec d r * star (bellVec d s))) *
            star (kronConj U q s) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bellProj]
    _ = ((1 / (d : ℝ) : ℝ) : ℂ) *
          (∑ r : Fin d × Fin d, kronConj U p r * bellVec d r) *
          star (∑ s : Fin d × Fin d, kronConj U q s * bellVec d s) := by
          simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ((1 / (d : ℝ) : ℝ) : ℂ) * bellVec d p * star (bellVec d q) := by
          rw [hp, hq]
    _ = bellProj d p q := rfl

theorem kronConj_isoState_inv {d : ℕ} (F : ℝ) (U : Matrix (Fin d) (Fin d) ℂ)
    (hR : U * Uᴴ = 1) :
    kronConj U * isoState d F * (kronConj U)ᴴ = isoState d F := by
  have hK : kronConj U * (kronConj U)ᴴ = 1 := by
    rw [kronConj_conjTranspose, ← kronConj_mul, hR, kronConj_one]
  have hP := kronConj_bellProj_inv U hR
  unfold isoState
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK, hP]

theorem bellProj_fidelity_invariant {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hL : Uᴴ * U = 1) (hR : U * Uᴴ = 1)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix.trace (bellProj d * (kronConj U * ρ * (kronConj U)ᴴ)) =
      Matrix.trace (bellProj d * ρ) := by
  have hinv := kronConj_bellProj_inv Uᴴ (by simpa [Matrix.conjTranspose_conjTranspose] using hL)
  rw [Matrix.conjTranspose_conjTranspose] at hinv
  have hcomm : (kronConj U)ᴴ * bellProj d * kronConj U = bellProj d := by
    simpa [kronConj_conjTranspose] using hinv
  calc
    Matrix.trace (bellProj d * (kronConj U * ρ * (kronConj U)ᴴ))
        = Matrix.trace ((kronConj U)ᴴ * (bellProj d * (kronConj U * ρ))) := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = Matrix.trace (((kronConj U)ᴴ * bellProj d * kronConj U) * ρ) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (bellProj d * ρ) := by rw [hcomm]

theorem twirl_preserves_trace_and_fidelity {m d : ℕ}
    (p : Fin m → ℝ) (hp_sum : ∑ a : Fin m, p a = 1)
    (U : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hL : ∀ a, (U a)ᴴ * U a = 1) (hR : ∀ a, U a * (U a)ᴴ = 1)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix.trace (twirl p U ρ) = Matrix.trace ρ ∧
      Matrix.trace (bellProj d * twirl p U ρ) = Matrix.trace (bellProj d * ρ) := by
  constructor
  · unfold twirl
    rw [Matrix.trace_sum]
    have hterm : ∀ a : Fin m,
        Matrix.trace ((p a : ℂ) • (kronConj (U a) * ρ * (kronConj (U a))ᴴ)) =
          (p a : ℂ) * Matrix.trace ρ := fun a => by
      rw [Matrix.trace_smul, smul_eq_mul]
      congr 1
      have hKL := (kronConj_unitary (U a) (hL a) (hR a)).1
      calc
        Matrix.trace (kronConj (U a) * ρ * (kronConj (U a))ᴴ)
            = Matrix.trace ((kronConj (U a))ᴴ * (kronConj (U a) * ρ)) := by
              rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (((kronConj (U a))ᴴ * kronConj (U a)) * ρ) := by
              rw [Matrix.mul_assoc]
        _ = Matrix.trace ρ := by rw [hKL, Matrix.one_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have hsumC : ∑ a : Fin m, (p a : ℂ) = 1 := by
      exact_mod_cast hp_sum
    rw [hsumC, one_mul]
  · unfold twirl
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ a : Fin m,
        Matrix.trace (bellProj d * ((p a : ℂ) • (kronConj (U a) * ρ * (kronConj (U a))ᴴ))) =
          (p a : ℂ) * Matrix.trace (bellProj d * ρ) := fun a => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        bellProj_fidelity_invariant (U a) (hL a) (hR a) ρ]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have hsumC : ∑ a : Fin m, (p a : ℂ) = 1 := by
      exact_mod_cast hp_sum
    rw [hsumC, one_mul]

theorem twirl_preserves_psd {m d : ℕ}
    (p : Fin m → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a)
    (U : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hρ : ∀ x : Fin d × Fin d → ℂ, 0 ≤ (star x ⬝ᵥ ρ.mulVec x).re)
    (x : Fin d × Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ (twirl p U ρ).mulVec x).re := by
  unfold twirl
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun a _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hp_nonneg a) ?_
  have hquad :
      star x ⬝ᵥ (kronConj (U a) * ρ * (kronConj (U a))ᴴ).mulVec x =
        star ((kronConj (U a))ᴴ.mulVec x) ⬝ᵥ ρ.mulVec ((kronConj (U a))ᴴ.mulVec x) := by
    calc
      star x ⬝ᵥ (kronConj (U a) * ρ * (kronConj (U a))ᴴ).mulVec x
          = star x ⬝ᵥ (kronConj (U a)).mulVec (ρ.mulVec ((kronConj (U a))ᴴ.mulVec x)) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (star x ᵥ* kronConj (U a)) ⬝ᵥ ρ.mulVec ((kronConj (U a))ᴴ.mulVec x) := by
            rw [dotProduct_mulVec]
      _ = star ((kronConj (U a))ᴴ.mulVec x) ⬝ᵥ ρ.mulVec ((kronConj (U a))ᴴ.mulVec x) := by
            congr 1; ext i
            simp only [vecMul, mulVec, dotProduct, Pi.star_apply,
              Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  rw [hquad]
  exact hρ _

end IsotropicZeroErrorSchmidt.Twirling
