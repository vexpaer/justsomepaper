import Mathlib

/-!
# Exact Rational Certificates for Four Qubit Isotropic Copies at Schmidt Number Three

Lean 4.36.0 + Mathlib formalization of the algebraic core and exact rational
certificates from `four-copy-rank-three-near-bell/paper.tex` (2026-12-28):
1. Compact 3-site rank-three seed parametrization `(a(u), b(u))` with `a² + 2b² = 1`,
   Pauli sector sums `A₀, A₁, A₂, A₃` summing to `8`, and Krawtchouk moments `V₁, V₂, V₃`.
2. Certified equal-fidelity upper bound `(2 * 658037006477 / 10¹²)⁴ > 3` and bracket
   width `< 97 / 10⁸`.
3. Certified equal-fidelity lower-endpoint residual inequalities at
   `F = 65803603703/10¹¹`, `s = 9067932133466302/10¹⁶`, `w = 9850097938101843/10¹⁶`,
   `u = 3649308219131109/10¹⁶`, including Bell bound `2 < (2F)⁴ < 3`, strict positivity
   of all 4 odd-pair type weights, total probability 1, and exact marginal identities.
4. Parity obstruction algebraic witness for the two heterogeneous tuples
   `(0.659, 0.657, 0.657, 0.657)` and `(0.660, 0.657, 0.657, 0.657)`:
   Bell bound `2 < ∏ (2 Fᵢ) < 3`, `1/2 < v < 1/√2`, and `E₀ + O₀² / (8 E₀) > 1`.
-/

namespace IsotropicZeroErrorSchmidt.FourCopyNearBell

/-- Amplitude `a(u) = (1 - 2u²) / (1 + 2u²)` of the compact rank-three seed. -/
def seedA (u : ℚ) : ℚ := (1 - 2 * u ^ 2) / (1 + 2 * u ^ 2)

/-- Amplitude `b(u) = 2u / (1 + 2u²)` of the compact rank-three seed. -/
def seedB (u : ℚ) : ℚ := 2 * u / (1 + 2 * u ^ 2)

theorem seed_norm_eq_one (u : ℚ) : seedA u ^ 2 + 2 * seedB u ^ 2 = 1 := by
  have hden : 1 + 2 * u ^ 2 ≠ 0 := by positivity
  unfold seedA seedB
  field_simp [hden]
  ring

/-- Pauli sector sums `A₀, A₁, A₂, A₃` of the 3-site spin-flip seed. -/
def secA0 (_s u : ℚ) : ℚ := (seedA u + 2 * seedB u) ^ 2
def secA1 (s u : ℚ) : ℚ := (seedA u + 2 * seedB u * s) ^ 2 + 2 * seedA u ^ 2
def secA3 (s u : ℚ) : ℚ := (seedA u - 2 * seedB u * s) ^ 2
def secA2 (s u : ℚ) : ℚ := 8 - secA0 s u - secA1 s u - secA3 s u

theorem sec_sum_eq_eight (s u : ℚ) :
    secA0 s u + secA1 s u + secA2 s u + secA3 s u = 8 := by
  unfold secA2
  ring

theorem secA0_nonneg (s u : ℚ) : 0 ≤ secA0 s u := sq_nonneg _
theorem secA1_nonneg (s u : ℚ) : 0 ≤ secA1 s u := by
  unfold secA1; positivity
theorem secA3_nonneg (s u : ℚ) : 0 ≤ secA3 s u := sq_nonneg _

/-- Exact Krawtchouk-transformed moments `V₁, V₂, V₃` (normalized by `1/8`). -/
def seedV1 (s u : ℚ) : ℚ := (3 * secA0 s u + secA1 s u - secA2 s u - 3 * secA3 s u) / 8
def seedV2 (s u : ℚ) : ℚ := (3 * secA0 s u - secA1 s u - secA2 s u + 3 * secA3 s u) / 8
def seedV3 (s u : ℚ) : ℚ := (secA0 s u - secA1 s u + secA2 s u - secA3 s u) / 8

/-- Certified rational parameters for the equal-fidelity four-copy rank-three endpoint. -/
def F_eq : ℚ := 65803603703 / 100000000000
def F_hi : ℚ := 658037006477 / 1000000000000
def s_eq : ℚ := 9067932133466302 / 10000000000000000
def u_eq : ℚ := 3649308219131109 / 10000000000000000
def w_eq : ℚ := 9850097938101843 / 10000000000000000

theorem equal_upper_bell_bound : 3 < (2 * F_hi) ^ 4 := by
  unfold F_hi
  norm_num

theorem equal_bracket_gap : F_hi - F_eq < 97 / 100000000 := by
  unfold F_hi F_eq
  norm_num

theorem equal_lower_bell_range : 2 < (2 * F_eq) ^ 4 ∧ (2 * F_eq) ^ 4 < 3 := by
  unfold F_eq
  constructor <;> norm_num

/-- Residual distance totals `D₁, D₂, D₃, D₄` for the equal-fidelity certificate. -/
def resD1 : ℚ := (4 * (2 * F_eq - 1) - w_eq * seedV1 s_eq u_eq) / (1 - w_eq)
def resD2 : ℚ := (6 * (2 * F_eq - 1) ^ 2 - w_eq * seedV2 s_eq u_eq) / (1 - w_eq)
def resD3 : ℚ := (4 * (2 * F_eq - 1) ^ 3 - w_eq * seedV3 s_eq u_eq) / (1 - w_eq)
def resD4 : ℚ := (2 * F_eq - 1) ^ 4 / (1 - w_eq)

def resE : ℚ := resD2 + resD4
def resO : ℚ := resD1 + resD3

theorem equal_residual_pos :
    0 < resD1 ∧ 0 < resD2 ∧ 0 < resD3 ∧ 0 < resD4 := by
  simp only [resD1, resD2, resD3, resD4, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB, F_eq, s_eq, u_eq, w_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem equal_residual_matching_bounds :
    0 < resE ∧ resE < 1 ∧ 0 < resO ∧ resO ^ 2 < 8 * resE * (1 - resE) ∧
    resO * resD4 < 2 * resE * resD1 ∧ resO * resD4 < 2 * resE * resD3 := by
  simp only [resE, resO, resD1, resD2, resD3, resD4, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB, F_eq, s_eq, u_eq, w_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Type-mixture weights `f₄, f₂, p` for the 4 odd-mask pair types. -/
def f4_eq : ℚ := resD4 / resE
def f2_eq : ℚ := 1 - f4_eq
def p_eq : ℚ := (resD3 / resO - f4_eq / 2) / f2_eq

theorem equal_type_weights_valid :
    0 < f4_eq ∧ f4_eq < 1 ∧ 0 < p_eq ∧ p_eq < 1 ∧
    f2_eq * (1 - p_eq) ^ 2 + 2 * f2_eq * p_eq * (1 - p_eq) + f2_eq * p_eq ^ 2 + f4_eq = 1 ∧
    f2_eq * p_eq + f4_eq / 2 = resD3 / resO := by
  have hE : 0 < resE := equal_residual_matching_bounds.1
  have hO : 0 < resO := equal_residual_matching_bounds.2.2.1
  have hD1 : 0 < resD1 := equal_residual_pos.1
  have hD2 : 0 < resD2 := equal_residual_pos.2.1
  have hD3 : 0 < resD3 := equal_residual_pos.2.2.1
  have hD4 : 0 < resD4 := equal_residual_pos.2.2.2
  have h_eD1 : resO * resD4 < 2 * resE * resD1 := equal_residual_matching_bounds.2.2.2.2.1
  have h_eD3 : resO * resD4 < 2 * resE * resD3 := equal_residual_matching_bounds.2.2.2.2.2
  have hf4_pos : 0 < f4_eq := div_pos hD4 hE
  have hf4_lt1 : f4_eq < 1 := by
    unfold f4_eq resE
    rw [div_lt_one (by linarith)]
    linarith
  have hf2_pos : 0 < f2_eq := by unfold f2_eq; linarith
  have hp_pos : 0 < p_eq := by
    unfold p_eq f4_eq
    apply div_pos _ hf2_pos
    rw [sub_pos]
    field_simp [hO.ne', hE.ne']
    linarith
  have hp_lt1 : p_eq < 1 := by
    unfold p_eq
    rw [div_lt_one hf2_pos]
    unfold f2_eq f4_eq
    have hD1_eq : resD1 = resO - resD3 := by unfold resO; ring
    field_simp [hO.ne', hE.ne']
    nlinarith
  refine ⟨hf4_pos, hf4_lt1, hp_pos, hp_lt1, ?_, ?_⟩
  · unfold f2_eq; ring
  · unfold p_eq; field_simp [hf2_pos.ne']; ring

/-- Even and odd target moment totals `E₀, O₀` for a four-copy product `(F₁, F₂, F₃, F₄)`. -/
def targetE0 (F1 F2 F3 F4 : ℚ) : ℚ :=
  let t1 := 2 * F1 - 1; let t2 := 2 * F2 - 1; let t3 := 2 * F3 - 1; let t4 := 2 * F4 - 1
  t1*t2 + t1*t3 + t1*t4 + t2*t3 + t2*t4 + t3*t4 + t1*t2*t3*t4

def targetO0 (F1 F2 F3 F4 : ℚ) : ℚ :=
  let t1 := 2 * F1 - 1; let t2 := 2 * F2 - 1; let t3 := 2 * F3 - 1; let t4 := 2 * F4 - 1
  t1 + t2 + t3 + t4 + t1*t2*t3 + t1*t2*t4 + t1*t3*t4 + t2*t3*t4

/-- Heterogeneous tuple 1: `(0.659, 0.657, 0.657, 0.657)` satisfies Bell bound 3
    and violates the diagonal factor-width-three parity bound. -/
theorem het1_bell_and_parity_obstruction :
    let F1 : ℚ := 659 / 1000
    let F2 : ℚ := 657 / 1000
    let E0 := targetE0 F1 F2 F2 F2
    let O0 := targetO0 F1 F2 F2 F2
    let v := O0 / (4 * E0)
    2 < (2 * F1) * (2 * F2) ^ 3 ∧ (2 * F1) * (2 * F2) ^ 3 < 3 ∧
    1 / 2 < v ∧ v ^ 2 < 1 / 2 ∧
    1 < E0 + O0 ^ 2 / (8 * E0) := by
  unfold targetE0 targetO0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Heterogeneous tuple 2: `(0.660, 0.657, 0.657, 0.657)` satisfies Bell bound 3
    and violates the diagonal factor-width-three parity bound. -/
theorem het2_bell_and_parity_obstruction :
    let F1 : ℚ := 660 / 1000
    let F2 : ℚ := 657 / 1000
    let E0 := targetE0 F1 F2 F2 F2
    let O0 := targetO0 F1 F2 F2 F2
    let v := O0 / (4 * E0)
    2 < (2 * F1) * (2 * F2) ^ 3 ∧ (2 * F1) * (2 * F2) ^ 3 < 3 ∧
    1 / 2 < v ∧ v ^ 2 < 1 / 2 ∧
    1 < E0 + O0 ^ 2 / (8 * E0) := by
  unfold targetE0 targetO0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end IsotropicZeroErrorSchmidt.FourCopyNearBell
