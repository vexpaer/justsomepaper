module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
namespace HowardContinuum
open Set
noncomputable section
structure Profile where
  D : ℝ
  U : ℝ → ℝ
  rho : ℝ → ℝ
  N2 : ℝ → ℝ
  D_pos : 0 < D
  U_smooth : ContDiffOn ℝ 2 U (Icc 0 D)
  rho_smooth : ContDiffOn ℝ 2 rho (Icc 0 D)
  N2_cont : ContinuousOn N2 (Icc 0 D)
  rho_pos : ∀ z ∈ Icc 0 D, 0 < rho z
  N2_nonneg : ∀ z ∈ Icc 0 D, 0 ≤ N2 z

def gap (P : Profile) (c : ℂ) (z : ℝ) : ℂ := (P.U z : ℂ) - c

def tgJet (r rp A b d n k w w1 w2 : ℂ) : ℂ :=
  r * w2 + rp * w1 - (k^2*r + (rp*b+r*d)/A - r*n/A^2)*w

def residual (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ) (z : ℝ) : ℂ :=
  tgJet (P.rho z) ((deriv P.rho z : ℝ) : ℂ) (gap P c z)
    ((deriv P.U z : ℝ) : ℂ) ((deriv (deriv P.U) z : ℝ) : ℂ) (P.N2 z) k
    (W z) (deriv W z) (deriv (deriv W) z)

/-- Nontrivial classical eigenmode with rigid-lid boundary values. -/
def UnstableMode (P : Profile) (k : ℝ) (c : ℂ) (W : ℝ → ℂ) : Prop :=
  0 < k ∧ 0 < c.im ∧ ContDiffOn ℝ 2 W (Icc 0 P.D) ∧
  W 0 = 0 ∧ W P.D = 0 ∧ (∃ z ∈ Ioo 0 P.D, W z ≠ 0) ∧
  ∀ z ∈ Ioo 0 P.D, residual P k c W z = 0

/-- Quantifier form avoids a supremum over an empty mode set. -/
def HowardStatement (P : Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ k : ℝ, K ≤ k →
    ∀ (c : ℂ) (W : ℝ → ℂ), UnstableMode P k c W → k*c.im < ε

theorem howard_end_to_end (P : Profile) : HowardStatement P := by sorry

end
end HowardContinuum
