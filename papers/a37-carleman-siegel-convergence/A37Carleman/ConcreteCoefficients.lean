import A37Carleman.ConcreteSylvester

/-!
# Concrete recursively defined Carleman eigenvector coefficients

This module defines the homogeneous coefficient matrices directly, at every
degree, using the ordered tensor basis. Both subwords of a split are strictly
shorter than the full word, so the construction is a well-founded recursion.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- A split of a word of length n+2 into nonempty consecutive subwords. -/
def leftSplitWord {n : ℕ} (r : Fin (n + 1)) (w : Fin (n + 2) → Fin N) :
    Fin (r.val + 1) → Fin N :=
  fun i => w ⟨i.val, by have hr := r.isLt; have hi := i.isLt; omega⟩

def rightSplitWord {n : ℕ} (r : Fin (n + 1)) (w : Fin (n + 2) → Fin N) :
    Fin (n + 1 - r.val) → Fin N :=
  fun i => w ⟨r.val + 1 + i.val, by have hr := r.isLt; have hi := i.isLt; omega⟩

/-- Homogeneous coefficient matrices Ψ_m of the nonlinear change of coordinates.
The degree-one block is the identity in the ordered one-letter basis. -/
noncomputable def psiCoefficient (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) :
    (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ
  | 0 => 0
  | 1 => fun a w => if a = w 0 then 1 else 0
  | n + 2 => fun a w =>
      -(∑ r : Fin (n + 1), ∑ q : Fin N × Fin N, F a q *
        (psiCoefficient lam F (r.val + 1) q.1 (leftSplitWord r w) *
         psiCoefficient lam F (n + 1 - r.val) q.2 (rightSplitWord r w))) /
        (lam a - ∑ i : Fin (n + 2), lam (w i))
termination_by m => m
decreasing_by
  all_goals
    have hr := r.isLt
    omega

/-- The concrete right-hand side of the degree-(n+2) Sylvester recurrence. -/
noncomputable def psiSource (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (P : (m : ℕ) → Matrix (Fin N) (Fin m → Fin N) ℂ)
    (n : ℕ) : Matrix (Fin N) (Fin (n + 2) → Fin N) ℂ :=
  fun a w => -(∑ r : Fin (n + 1), ∑ q : Fin N × Fin N, F a q *
    (P (r.val + 1) q.1 (leftSplitWord r w) *
     P (n + 1 - r.val) q.2 (rightSplitWord r w)))

theorem psiCoefficient_one (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (a : Fin N) (w : Fin 1 → Fin N) :
    psiCoefficient lam F 1 a w = if a = w 0 then 1 else 0 := by
  rw [psiCoefficient]

theorem psiCoefficient_step (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (n : ℕ) :
    psiCoefficient lam F (n + 2) =
      solveSpectralSylvester lam (n + 2) (psiSource F (psiCoefficient lam F) n) := by
  rw [psiCoefficient] <;> rfl

/-- The actual recursively constructed coefficients satisfy the spectral
Sylvester equation at every nonlinear degree, without assuming the recurrence
as a property of an abstract sequence of matrices. -/
theorem psiCoefficient_sylvester {lam : Fin N → ℂ} {Δ ν : ℝ}
    (hD : IsDiophantine lam Δ ν)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (n : ℕ) :
    Matrix.diagonal lam * psiCoefficient lam F (n + 2) -
      psiCoefficient lam F (n + 2) * spectralBlock lam (n + 2) =
        psiSource F (psiCoefficient lam F) n := by
  calc
    Matrix.diagonal lam * psiCoefficient lam F (n + 2) -
        psiCoefficient lam F (n + 2) * spectralBlock lam (n + 2) =
      Matrix.diagonal lam * solveSpectralSylvester lam (n + 2)
          (psiSource F (psiCoefficient lam F) n) -
        solveSpectralSylvester lam (n + 2) (psiSource F (psiCoefficient lam F) n) *
          spectralBlock lam (n + 2) := by
            exact congrArg (fun X => Matrix.diagonal lam * X - X * spectralBlock lam (n + 2))
              (psiCoefficient_step lam F n)
    _ = _ := solveSpectralSylvester_spec hD (by omega) _

end A37Carleman
