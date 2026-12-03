module

public import Mathlib

@[expose] public section

/-! For explicit planar Wigner and Husimi series of a nonnegative number-diagonal mixture. This does not formalize their identification with quantum operators. -/

namespace F19

open MeasureTheory Set

open scoped ENNReal BigOperators

noncomputable def laguerre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-1 : ℝ)^j * (n.choose j : ℝ) / (j.factorial : ℝ) * x^j

noncomputable def radialFock (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t)*laguerre n (2*t)

noncomputable def radialWigner (n : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ)^n * radialFock n t

noncomputable def radialHusimiRoot (n : ℕ) (t : ℝ) : ℝ :=
  ((2 : ℝ)^((n : ℝ)/2)/(Real.sqrt 2*Real.sqrt (n.factorial : ℝ))) *
    (Real.exp (-((1/4 : ℝ)*t))*(((1/4 : ℝ)*t)^((n : ℝ)/2)))

noncomputable def mixtureRoot {α : Type*} (p : ℕ → ℝ≥0∞)
    (f : ℕ → α → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  (∑' i, p i * f i x ^ 2) ^ (1/2 : ℝ)

noncomputable def diagonalWigner (p : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n, p n * radialWigner n t

noncomputable def diagonalHusimiRoot (p : ℕ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  mixtureRoot (fun n => ENNReal.ofReal (p n))
    (fun n t => ENNReal.ofReal (radialHusimiRoot n t)) t

noncomputable def planarDiagonalWigner (p : ℕ → ℝ) (z : ℂ) : ℝ :=
  diagonalWigner p (‖z‖^2) / Real.pi

noncomputable def planarDiagonalHusimiRoot (p : ℕ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (Real.sqrt Real.pi))⁻¹ * diagonalHusimiRoot p (‖z‖^2)

theorem planar_diagonal_inequality (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) :
    8 * ENNReal.ofReal Real.pi *
      (∫⁻ z : ℂ, ENNReal.ofReal |planarDiagonalWigner p z|) ≤
      (∫⁻ z : ℂ, planarDiagonalHusimiRoot p z)^2  := by
  sorry

theorem planar_diagonal_strict (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (n : ℕ) (hn : 1 ≤ n) (hpn : 0 < p n)
    (hfinite : (∫⁻ t in Ioi (0 : ℝ), diagonalHusimiRoot p t) ≠ ⊤) :
    8 * ENNReal.ofReal Real.pi *
      (∫⁻ z : ℂ, ENNReal.ofReal |planarDiagonalWigner p z|) <
      (∫⁻ z : ℂ, planarDiagonalHusimiRoot p z)^2  := by
  sorry

end F19
