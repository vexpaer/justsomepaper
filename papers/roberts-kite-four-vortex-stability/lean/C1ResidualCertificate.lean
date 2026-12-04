module

public import C1Intervals
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace KiteDynamics.C1Intervals

open Matrix Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A finite bound on absolute row sums bounds multiplication in the
supremum norm. This uses real matrix multiplication, not a computed inverse. -/
theorem c1_mulVec_norm_of_rows (M : Matrix ι ι ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ i, (∑ j, |M i j|) ≤ r) (x : ι → ℝ) :
    ‖M *ᵥ x‖ ≤ r*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg x))).2
  intro i
  rw [Real.norm_eq_abs,Matrix.mulVec,dotProduct]
  calc
    |∑ j, M i j*x j| ≤ ∑ j, |M i j*x j| := abs_sum_le_sum_abs _ _
    _ = ∑ j, |M i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, |M i j| * ‖x‖ := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _)
    _ ≤ r*‖x‖ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)

/-- A box certificate for the error of an approximate solution. Only row
sums of I−BA and the preconditioned residual have to be bounded. The true
solution may come from an independent existence proof. -/
theorem c1_linear_solution_residual_error [DecidableEq ι] (A B : Matrix ι ι ℝ)
    (b x x₀ : ι → ℝ) {ρ δ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hδ : 0 ≤ δ)
    (hrows : ∀ i, (∑ j, |(1-B*A) i j|) ≤ ρ)
    (hres : ∀ i, |(B *ᵥ (b-A *ᵥ x₀)) i| ≤ δ)
    (hx : A *ᵥ x = b) :
    ‖x-x₀‖ ≤ δ/(1-ρ) := by
  let e := x-x₀
  let d := B *ᵥ (b-A *ᵥ x₀)
  have hd : B *ᵥ (A *ᵥ e) = d := by
    simp only [d,e,mulVec_sub,hx]
  have hid : e = (1-B*A) *ᵥ e + d := by
    rw [sub_mulVec,one_mulVec,←mulVec_mulVec,hd,sub_add_cancel]
  have hh := c1_mulVec_norm_of_rows (1-B*A) hρ₀ hrows e
  have hdd : ‖d‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 fun i => by
    simpa [d,Real.norm_eq_abs] using hres i
  have hE : ‖e‖ ≤ ρ*‖e‖+δ := calc
    ‖e‖ = ‖(1-B*A) *ᵥ e+d‖ := congrArg norm hid
    _ ≤ ‖(1-B*A) *ᵥ e‖ + ‖d‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hh hdd
  apply (le_div_iff₀ (sub_pos.mpr hρ)).2
  change ‖e‖*(1-ρ) ≤ δ
  nlinarith only [hE]

/-- Translate a residual certificate into one rigorous bracket per unknown. -/
theorem c1_linear_solution_component_error [DecidableEq ι] (A B : Matrix ι ι ℝ)
    (b x x₀ : ι → ℝ) {ρ δ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hδ : 0 ≤ δ)
    (hrows : ∀ i, (∑ j, |(1-B*A) i j|) ≤ ρ)
    (hres : ∀ i, |(B *ᵥ (b-A *ᵥ x₀)) i| ≤ δ)
    (hx : A *ᵥ x = b) (i : ι) :
    x₀ i - δ/(1-ρ) ≤ x i ∧ x i ≤ x₀ i + δ/(1-ρ) := by
  have he := c1_linear_solution_residual_error A B b x x₀ hρ₀ hρ hδ hrows hres hx
  have h := (norm_le_pi_norm (x-x₀) i).trans he
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end KiteDynamics.C1Intervals
