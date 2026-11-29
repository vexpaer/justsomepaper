import A37Carleman.ConcreteHierarchy

/-!
# Concrete Sylvester equation in spectral coordinates

The Diophantine hypothesis implies nonvanishing of every ordered-word
denominator of degree at least two. This gives existence and uniqueness of
the individual Sylvester step used by the Carleman change of coordinates.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- Multiplicity of each letter in a tensor word. -/
def wordMultiplicity {j : ℕ} (w : Fin j → Fin N) (a : Fin N) : ℕ :=
  ∑ p : Fin j, if w p = a then 1 else 0

theorem wordMultiplicity_sum {j : ℕ} (w : Fin j → Fin N) :
    ∑ a : Fin N, wordMultiplicity w a = j := by
  classical
  unfold wordMultiplicity
  rw [Finset.sum_comm]
  simp [eq_comm]

theorem wordMultiplicity_weighted_sum {j : ℕ} (w : Fin j → Fin N)
    (lam : Fin N → ℂ) :
    ∑ a : Fin N, (wordMultiplicity w a : ℂ) * lam a =
      ∑ p : Fin j, lam (w p) := by
  classical
  simp only [wordMultiplicity, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [apply_ite, ite_mul, eq_comm]

theorem wordDenominator_ne_zero {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {j : ℕ} (hj : 2 ≤ j)
    (a : Fin N) (w : Fin j → Fin N) :
    lam a - ∑ p : Fin j, lam (w p) ≠ 0 := by
  have hb := hD.2.2 a (wordMultiplicity w) (by rw [wordMultiplicity_sum]; exact hj)
  rw [wordMultiplicity_sum, wordMultiplicity_weighted_sum w lam] at hb
  have hjr : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have hp : 0 < Δ * ((j : ℝ) - 1) ^ (-ν) :=
    mul_pos hD.1 (Real.rpow_pos_of_pos (sub_pos.mpr hjr) _)
  exact norm_pos_iff.mp (lt_of_lt_of_le hp hb)

/-- Entrywise inverse of the spectral Sylvester operator. -/
noncomputable def solveSpectralSylvester (lam : Fin N → ℂ) (j : ℕ)
    (G : Matrix (Fin N) (Fin j → Fin N) ℂ) :
    Matrix (Fin N) (Fin j → Fin N) ℂ :=
  fun a w => G a w / (lam a - ∑ p : Fin j, lam (w p))

theorem spectralSylvester_entry (lam : Fin N → ℂ) (j : ℕ)
    (X : Matrix (Fin N) (Fin j → Fin N) ℂ)
    (a : Fin N) (w : Fin j → Fin N) :
    (Matrix.diagonal lam * X - X * spectralBlock lam j) a w =
      (lam a - ∑ p : Fin j, lam (w p)) * X a w := by
  classical
  simp only [Matrix.sub_apply, spectralBlock, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Existence of the concrete Sylvester step under the spectral condition. -/
theorem solveSpectralSylvester_spec {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {j : ℕ} (hj : 2 ≤ j)
    (G : Matrix (Fin N) (Fin j → Fin N) ℂ) :
    Matrix.diagonal lam * solveSpectralSylvester lam j G -
      solveSpectralSylvester lam j G * spectralBlock lam j = G := by
  ext a w
  rw [spectralSylvester_entry]
  unfold solveSpectralSylvester
  have hn := wordDenominator_ne_zero hD hj a w
  field_simp [hn]

/-- Uniqueness: the equation determines every coefficient. -/
theorem solveSpectralSylvester_unique {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν) {j : ℕ} (hj : 2 ≤ j)
    (G X : Matrix (Fin N) (Fin j → Fin N) ℂ)
    (hX : Matrix.diagonal lam * X - X * spectralBlock lam j = G) :
    X = solveSpectralSylvester lam j G := by
  ext a w
  have h := congrArg (fun A : Matrix (Fin N) (Fin j → Fin N) ℂ => A a w) hX
  rw [spectralSylvester_entry] at h
  unfold solveSpectralSylvester
  apply (eq_div_iff (wordDenominator_ne_zero hD hj a w)).2
  simpa [mul_comm] using h

end A37Carleman
