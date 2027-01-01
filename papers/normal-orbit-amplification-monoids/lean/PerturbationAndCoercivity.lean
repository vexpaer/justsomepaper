import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import CyclicQuotient
import ReferenceModel

namespace NormalOrbitMonoids.Perturbation

open Matrix NormalOrbitMonoids NormalOrbitMonoids.Reference

/-- Exact fourth-order diagonal coefficients `e_j = -κ - K_{jj} b_j^2` (Section 3 of the main paper). -/
def eMain (j : Fin 3) : ℚ := -kappaMain - KMain j j * (bMain j) ^ 2

/-- Exact order-two cross-coupling coefficients `G_{4j}` from the square completion in Section 3. -/
def G4Main : Fin 3 → ℚ
  | 0 => 1 / 28
  | 1 => -83 / 28
  | 2 => -33 / 56

/-- Traced order-two quadratic form in the four scalar coefficients `(z₁, z₂, z₃, z₄)` (Section 3). -/
noncomputable def reducedQuadForm (z : Fin 3 → ℝ) (z4 : ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, (KMain i j : ℝ) * z i * z j) +
    (1 / 52 : ℝ) * (z4 + 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j) ^ 2

/-- Stationary value of `z₄` minimizing `reducedQuadForm z z4`. -/
def stationaryZ4 (z : Fin 3 → ℝ) : ℝ :=
  -52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j

/-- Unconditional lower bound of the order-two square completion (Section 3). -/
theorem reducedQuadForm_ge_stationary (z : Fin 3 → ℝ) (z4 : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (KMain i j : ℝ) * z i * z j) ≤ reducedQuadForm z z4 := by
  unfold reducedQuadForm
  have hsq : 0 ≤ (1 / 52 : ℝ) * (z4 + 52 * ∑ j : Fin 3, (G4Main j : ℝ) * z j) ^ 2 := by
    positivity
  linarith

/-- Exact attainment of the stationary value at `z₄ = -52 ∑ G_{4j} z_j`. -/
theorem reducedQuadForm_eq_stationary (z : Fin 3 → ℝ) :
    reducedQuadForm z (stationaryZ4 z) =
      ∑ i : Fin 3, ∑ j : Fin 3, (KMain i j : ℝ) * z i * z j := by
  unfold reducedQuadForm stationaryZ4
  ring

/-- Exact stationary fourth-order scalar coefficient identity (Section 3):
`∑ K_{ij} (b_i y_i²)(b_j y_j²) + ∑ e_j y_j⁴ = κ H(y₁, y₂, y₃)`. -/
theorem stationary_fourth_order_eq_kappa_heron (y : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        (KMain i j : ℝ) * ((bMain i : ℝ) * (y i) ^ 2) * ((bMain j : ℝ) * (y j) ^ 2)) +
      (∑ j : Fin 3, (eMain j : ℝ) * (y j) ^ 4) =
      (kappaMain : ℝ) * heronPoly (y 0) (y 1) (y 2) := by
  simp only [Fin.sum_univ_three, eMain, KMain, bMain, kappaMain, heronPoly]
  push_cast
  ring

/-- On every zero-sum scalar triple `y₁ + y₂ + y₃ = 0`, the stationary fourth-order
scalar coefficient vanishes identically. -/
theorem stationary_fourth_order_zero_on_zero_sum (y : Fin 3 → ℝ)
    (hsum : y 0 + y 1 + y 2 = 0) :
    (∑ i : Fin 3, ∑ j : Fin 3,
        (KMain i j : ℝ) * ((bMain i : ℝ) * (y i) ^ 2) * ((bMain j : ℝ) * (y j) ^ 2)) +
      (∑ j : Fin 3, (eMain j : ℝ) * (y j) ^ 4) = 0 := by
  rw [stationary_fourth_order_eq_kappa_heron, scalar_heron_eq_mul_quotient, hsum]
  ring

/-- Noncommutative Hermitian matrix fourth-order trace identity with exact constant `κ`:
`κ tr(H) - κ tr(S₀ Q) = κ tr([X, Z]ᴴ [X, Z])` (Sections 2 & 4). -/
theorem noncomm_fourth_order_sub_S0_eq_commutator {n : Type*} [Fintype n] [DecidableEq n]
    (X Z C : Matrix n n ℂ) (hX : Xᴴ = X) (hZ : Zᴴ = Z) (hC : Cᴴ = C) :
    (kappaMain : ℂ) * Matrix.trace (heronPoly X Z C) -
      (kappaMain : ℂ) * Matrix.trace ((X + Z + C) * quotientPolySym X Z C) =
      (kappaMain : ℂ) * Matrix.trace ((X * Z - Z * X)ᴴ * (X * Z - Z * X)) := by
  rw [← mul_sub, trace_heron_sub_S0_quotientSym X Z C hX hZ hC]

/-- Singular-value polar extension inequality 1 (Section 5.1):
`|σ - 1| ≤ |σ² - 1|` for every `σ ≥ 0`. -/
theorem abs_sub_one_le_abs_sq_sub_one {σ : ℝ} (hσ : 0 ≤ σ) :
    |σ - 1| ≤ |σ ^ 2 - 1| := by
  have hfac : σ ^ 2 - 1 = (σ - 1) * (σ + 1) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (by linarith : 0 ≤ σ + 1)]
  nlinarith [abs_nonneg (σ - 1)]

/-- Singular-value polar extension inequality 2 (Section 5.1):
`(1 - σ)² ≤ 1 - σ²` for every `0 ≤ σ ≤ 1`. -/
theorem one_sub_sq_le_one_sub_sq_of_mem_Icc {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (1 - σ) ^ 2 ≤ 1 - σ ^ 2 := by
  nlinarith

/-- Exact Schur graph residual identity `(J - γ I) L_g = S` (Section 5.2),
holding unconditionally for any idempotent `E`, complementary `F = I - E`,
matrix `J`, scalar `γ`, and `F`-block resolvent `R_F` of `γ F - F J F`. -/
theorem schur_graph_residual {n : Type*} [Fintype n] [DecidableEq n]
    (E J R_F : Matrix n n ℂ) (γ : ℂ)
    (hE : E * E = E)
    (hRF_left : (1 - E) * R_F = R_F)
    (hRF_inv : (γ • (1 - E) - (1 - E) * J * (1 - E)) * R_F = 1 - E) :
    let F := 1 - E
    let L_g := E + R_F * (F * J * E)
    let S := E * J * E + E * J * R_F * (F * J * E) - γ • E
    (J - γ • (1 : Matrix n n ℂ)) * L_g = S := by
  intro F L_g S
  have hEF : E * F = 0 := by
    dsimp [F]; rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have hFE : F * E = 0 := by
    dsimp [F]; rw [Matrix.sub_mul, Matrix.one_mul, hE, sub_self]
  have hFF : F * F = F := by
    dsimp [F]; rw [Matrix.sub_mul, Matrix.one_mul, hEF, sub_zero]
  have hERF : E * R_F = 0 := by
    calc E * R_F = E * (F * R_F) := by rw [hRF_left]
    _ = (E * F) * R_F := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hEF, Matrix.zero_mul]
  have hE_part : E * (J - γ • (1 : Matrix n n ℂ)) * L_g = S := by
    dsimp [L_g, S]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.smul_mul, hE,
      ← Matrix.mul_assoc E R_F, hERF, Matrix.zero_mul, smul_zero, add_zero]
    simp only [Matrix.mul_assoc]
  have hF_part : F * (J - γ • (1 : Matrix n n ℂ)) * L_g = 0 := by
    have hFJRF : F * J * R_F = F * J * F * R_F := by
      calc F * J * R_F = F * J * (F * R_F) := by rw [hRF_left]
      _ = F * J * F * R_F := by simp only [Matrix.mul_assoc]
    have hcancel : (F * J - γ • F) * R_F = -F := by
      have h1 : (F * J - γ • F) * R_F = -((γ • F - F * J * F) * R_F) := by
        calc (F * J - γ • F) * R_F
            = F * J * R_F - (γ • F) * R_F := Matrix.sub_mul (F * J) (γ • F) R_F
          _ = F * J * F * R_F - (γ • F) * R_F := by rw [hFJRF]
          _ = -((γ • F) * R_F - F * J * F * R_F) := by rw [neg_sub]
          _ = -((γ • F - F * J * F) * R_F) := by rw [Matrix.sub_mul (γ • F) (F * J * F) R_F]
      rw [h1, hRF_inv]
    dsimp [L_g]
    calc F * (J - γ • (1 : Matrix n n ℂ)) * (E + R_F * (F * J * E))
        = (F * J - γ • F) * (E + R_F * (F * J * E)) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = (F * J - γ • F) * E + ((F * J - γ • F) * R_F) * (F * J * E) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = (F * J * E - γ • (F * E)) + (-F) * (F * J * E) := by
            rw [Matrix.sub_mul, Matrix.smul_mul, hcancel]
      _ = F * J * E - (F * F) * (J * E) := by
            rw [hFE, smul_zero, sub_zero, Matrix.neg_mul, sub_eq_add_neg]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [hFF, ← Matrix.mul_assoc, sub_self]
  have hsplit : (J - γ • (1 : Matrix n n ℂ)) * L_g =
      E * (J - γ • (1 : Matrix n n ℂ)) * L_g + F * (J - γ • (1 : Matrix n n ℂ)) * L_g := by
    calc (J - γ • (1 : Matrix n n ℂ)) * L_g
        = (E + F) * (J - γ • (1 : Matrix n n ℂ)) * L_g := by
            have : E + F = 1 := by dsimp [F]; abel
            rw [this, Matrix.one_mul]
      _ = E * (J - γ • (1 : Matrix n n ℂ)) * L_g + F * (J - γ • (1 : Matrix n n ℂ)) * L_g := by
            rw [Matrix.add_mul, Matrix.add_mul]
  rw [hsplit, hE_part, hF_part, add_zero]

/-- Exact Schur graph pullback identity `L_gᴴ (J - γ I) L_g = S` (Section 5.2). -/
theorem schur_graph_pullback {n : Type*} [Fintype n] [DecidableEq n]
    (E J R_F : Matrix n n ℂ) (γ : ℂ)
    (hEherm : Eᴴ = E)
    (hE : E * E = E)
    (hRF_left : (1 - E) * R_F = R_F)
    (hRF_inv : (γ • (1 - E) - (1 - E) * J * (1 - E)) * R_F = 1 - E) :
    let F := 1 - E
    let L_g := E + R_F * (F * J * E)
    let S := E * J * E + E * J * R_F * (F * J * E) - γ • E
    L_gᴴ * ((J - γ • (1 : Matrix n n ℂ)) * L_g) = S := by
  intro F L_g S
  have hres : (J - γ • (1 : Matrix n n ℂ)) * L_g = S :=
    schur_graph_residual E J R_F γ hE hRF_left hRF_inv
  rw [hres]
  have hEF : E * F = 0 := by
    dsimp [F]; rw [Matrix.mul_sub, Matrix.mul_one, hE, sub_self]
  have hERF : E * R_F = 0 := by
    calc E * R_F = E * (F * R_F) := by rw [hRF_left]
    _ = (E * F) * R_F := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hEF, Matrix.zero_mul]
  have hRFhE : R_Fᴴ * E = 0 := by
    have h := congrArg Matrix.conjTranspose hERF
    rw [Matrix.conjTranspose_mul, hEherm, Matrix.conjTranspose_zero] at h
    exact h
  have hES : E * S = S := by
    dsimp [S]
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, hE]
  have hRFhS : R_Fᴴ * S = 0 := by
    calc R_Fᴴ * S = R_Fᴴ * (E * S) := by rw [hES]
    _ = (R_Fᴴ * E) * S := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hRFhE, Matrix.zero_mul]
  dsimp [L_g]
  rw [Matrix.conjTranspose_add, hEherm, Matrix.conjTranspose_mul,
    Matrix.add_mul, hES, Matrix.mul_assoc, hRFhS, Matrix.mul_zero, add_zero]

/-- Nearest deformed reference Lipschitz comparison (Section 5.3):
from `r ≤ a + C_L t² (r + a)` with `C_L t² ≤ 1/2`, we obtain `r ≤ 3 a`. -/
theorem nearest_deformed_ref_bound {r a C_L t : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hCLt : C_L * t ^ 2 ≤ 1 / 2)
    (hineq : r ≤ a + C_L * t ^ 2 * (r + a)) :
    r ≤ 3 * a := by
  nlinarith

/-- Global coercivity inequality `G_t ≥ (c/2) t⁴ D² + (c₀/18) r²` (Equation (6) of Section 5.3)
derived unconditionally via Young's inequality from Equation (5) and the nearest-reference bound. -/
theorem young_coercivity_from_global_bound {G_t c c0 C1 C2 t D r a : ℝ}
    (hc : 0 < c) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hra : r ≤ 3 * a)
    (ht1 : C2 * t ≤ c0 / 36)
    (ht2 : C1 ^ 2 * t ^ 2 ≤ c * c0 / 18)
    (hglobal : c * t ^ 4 * D ^ 2 + c0 * a ^ 2 - C1 * t ^ 3 * D * r - C2 * t * r ^ 2 ≤ G_t) :
    (c / 2) * t ^ 4 * D ^ 2 + (c0 / 18) * r ^ 2 ≤ G_t := by
  have hsq : 0 ≤ (c * t ^ 2 * D - C1 * t * r) ^ 2 := sq_nonneg _
  have hyoung : 2 * c * (C1 * t ^ 3 * D * r) ≤ c ^ 2 * t ^ 4 * D ^ 2 + C1 ^ 2 * t ^ 2 * r ^ 2 := by
    nlinarith
  have hyoung' : C1 * t ^ 3 * D * r ≤ (c / 2) * t ^ 4 * D ^ 2 + (c0 / 36) * r ^ 2 := by
    have hmul : C1 ^ 2 * t ^ 2 * r ^ 2 ≤ (c * c0 / 18) * r ^ 2 :=
      mul_le_mul_of_nonneg_right ht2 (sq_nonneg r)
    have hcomb : 2 * c * (C1 * t ^ 3 * D * r) ≤
        2 * c * ((c / 2) * t ^ 4 * D ^ 2 + (c0 / 36) * r ^ 2) := by
      nlinarith
    nlinarith
  have ha2 : r ^ 2 / 9 ≤ a ^ 2 := by nlinarith
  have hC2r : C2 * t * r ^ 2 ≤ (c0 / 36) * r ^ 2 :=
    mul_le_mul_of_nonneg_right ht1 (sq_nonneg r)
  nlinarith

/-- Nonpositive `G_t` forces exact vanishing of both defect `D` and model distance `r` (Section 5.3). -/
theorem zero_defect_from_nonpos_Gt {G_t c1 c2 t D r : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 < c2) (ht : 0 < t)
    (hcoerce : c1 * t ^ 4 * D ^ 2 + c2 * r ^ 2 ≤ G_t)
    (hnonpos : G_t ≤ 0) :
    D = 0 ∧ r = 0 := by
  have ht4 : 0 < c1 * t ^ 4 := by positivity
  have hD2 : D ^ 2 = 0 := by nlinarith [sq_nonneg D, sq_nonneg r]
  have hr2 : r ^ 2 = 0 := by nlinarith [sq_nonneg D, sq_nonneg r]
  exact ⟨sq_eq_zero_iff.mp hD2, sq_eq_zero_iff.mp hr2⟩

/-- Explicit `c' t⁴ / h` nonmember squared-norm gap lower bound (Section 5.3 / Theorem 1). -/
theorem nonmember_norm_gap_lower_bound {G_t c1 c2 Cw m0 h t cd D r eps : ℝ}
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hCw : 0 < Cw) (hm0 : 0 < m0) (hh : 0 < h)
    (hcoerce : c1 * t ^ 4 * D ^ 2 + c2 * r ^ 2 ≤ G_t)
    (hupper : G_t ≤ Cw * eps)
    (hDlow : cd ^ 2 / (m0 * h) ≤ D ^ 2) :
    (c1 * cd ^ 2 / (Cw * m0)) * t ^ 4 / h ≤ eps := by
  have h1 : c1 * t ^ 4 * D ^ 2 ≤ Cw * eps := by nlinarith [sq_nonneg r]
  have h2 : c1 * t ^ 4 * (cd ^ 2 / (m0 * h)) ≤ c1 * t ^ 4 * D ^ 2 :=
    mul_le_mul_of_nonneg_left hDlow (by positivity)
  have h3 : c1 * t ^ 4 * (cd ^ 2 / (m0 * h)) ≤ Cw * eps := le_trans h2 h1
  have hrew : (c1 * cd ^ 2 / (Cw * m0)) * t ^ 4 / h =
      (c1 * t ^ 4 * (cd ^ 2 / (m0 * h))) / Cw := by
    field_simp
  rw [hrew]
  exact (div_le_iff₀ hCw).mpr (by linarith)

end NormalOrbitMonoids.Perturbation
