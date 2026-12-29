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
5. Exact 14×14 pivot basis inverse (`2 * C` and `2 * C⁻¹` over `ℤ`) proving
   `‖C⁻¹‖_∞ = 28`, certified open-box radius `ρ = 10⁻¹⁶` around `F_eq`, and
   exact positive 14-edge support solutions matching all 15 incidence equations
   for both heterogeneous tuples.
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

/-- Scaled `2 * C` for the lexicographically first 14 pivot columns of the 14×28
    odd-mask incidence matrix (omitting the final odd-marginal row). -/
def twoC (i j : Fin 14) : ℤ :=
  let rows : List (List ℤ) := [
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2],
    [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0],
    [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
  ]
  (rows.getD i.val []).getD j.val 0

/-- Scaled `2 * C⁻¹` for the exact rational inverse of the 14×14 pivot basis. -/
def twoCi (i j : Fin 14) : ℤ :=
  let rows : List (List ℤ) := [
    [-2, -3, -3, -3, -3, -2, -2, 4, 4, 2, 2, 2, 2, 0],
    [-1, 0, -1, -2, -1, -2, -1, 2, 0, 2, 0, 2, 0, 2],
    [-3, -3, -2, -4, -3, -3, -2, 4, 2, 2, 4, 4, 2, 2],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, -2, -2, -1, -1, -1, -1, 2, 2, 2, 2, 0, 4, 0],
    [4, 4, 4, 4, 4, 4, 2, -4, -4, -4, -4, -4, -4, 0],
    [4, 4, 4, 4, 4, 4, 4, -4, -4, -4, -4, -4, -4, -4],
    [3, 3, 4, 4, 3, 3, 2, -4, -2, -2, -4, -4, -2, -2],
    [1, 2, 1, 2, 1, 2, 1, -2, 0, -2, 0, -2, 0, -2],
    [2, 2, 2, 1, 3, 1, 1, -2, -2, -2, -2, 0, -4, 0],
    [-4, -4, -4, -4, -4, -4, -2, 4, 4, 4, 4, 4, 4, 4],
    [2, 1, 1, 2, 2, 1, 1, -2, -2, 0, 0, -2, -2, 0],
    [-4, -4, -4, -4, -4, -2, -2, 4, 4, 4, 4, 4, 4, 0],
    [2, 2, 2, 1, 1, 1, 1, -2, -2, -2, -2, 0, 0, 0]
  ]
  (rows.getD i.val []).getD j.val 0

theorem piv_basis_mul_inv (i j : Fin 14) :
    (∑ k : Fin 14, twoC i k * twoCi k j) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem piv_inv_row_abs_sum_le_56 (i : Fin 14) :
    (∑ j : Fin 14, |twoCi i j|) ≤ 56 := by
  fin_cases i <;> decide

theorem piv_inv_row6_abs_sum_eq_56 :
    (∑ j : Fin 14, |twoCi ⟨6, by omega⟩ j|) = 56 := by
  decide

/-- Smallest of the 28 edge weights in the equal-fidelity type-average solution. -/
def min_w_eq : ℚ := min (min (f2_eq * (1 - p_eq) ^ 2 / 6) (f2_eq * p_eq ^ 2 / 6))
  (min (f2_eq * 2 * p_eq * (1 - p_eq) / 12) (f4_eq / 4))

/-- Certified open-box radius `ρ = 10⁻¹⁶` around `F_eq` via linear repair on `twoC`. -/
theorem equal_open_box_repair_bounds :
    let rho : ℚ := 1 / 10000000000000000
    let delta : ℚ := 8 * rho / (1 - w_eq)
    let de : ℚ := 7 * delta
    let do_ : ℚ := 8 * delta
    let errE : ℚ := 2 * (delta + de) / resE
    let errO : ℚ := 2 * (delta + do_) / resO
    116 / 100000000000 < min_w_eq ∧
    de < resE / 2 ∧ de < (1 - resE) / 2 ∧ do_ < resO / 2 ∧ resO + do_ < 2 ∧
    8 * de + 4 * do_ < 8 * resE * (1 - resE) - resO ^ 2 ∧
    28 * errE < min_w_eq ∧ 28 * errO < min_w_eq := by
  simp only [min_w_eq, f2_eq, f4_eq, p_eq, resE, resO, resD1, resD2, resD3, resD4,
    seedV1, seedV2, seedV3, secA0, secA1, secA2, secA3, seedA, seedB,
    F_eq, s_eq, u_eq, w_eq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- Mask-level residual moment `R_m(F₁, F₂, F₃, F₄; s, u, w)` for `m ∈ {1..15}`. -/
def maskTarget (F1 F2 F3 F4 : ℚ) : Nat → ℚ
  | 1 => 2 * F1 - 1
  | 2 => 2 * F2 - 1
  | 3 => (2 * F1 - 1) * (2 * F2 - 1)
  | 4 => 2 * F3 - 1
  | 5 => (2 * F1 - 1) * (2 * F3 - 1)
  | 6 => (2 * F2 - 1) * (2 * F3 - 1)
  | 7 => (2 * F1 - 1) * (2 * F2 - 1) * (2 * F3 - 1)
  | 8 => 2 * F4 - 1
  | 9 => (2 * F1 - 1) * (2 * F4 - 1)
  | 10 => (2 * F2 - 1) * (2 * F4 - 1)
  | 11 => (2 * F1 - 1) * (2 * F2 - 1) * (2 * F4 - 1)
  | 12 => (2 * F3 - 1) * (2 * F4 - 1)
  | 13 => (2 * F1 - 1) * (2 * F3 - 1) * (2 * F4 - 1)
  | 14 => (2 * F2 - 1) * (2 * F3 - 1) * (2 * F4 - 1)
  | 15 => (2 * F1 - 1) * (2 * F2 - 1) * (2 * F3 - 1) * (2 * F4 - 1)
  | _ => 1

def maskSeed (s u : ℚ) : Nat → ℚ
  | 1 | 2 | 4 | 8 => seedV1 s u / 4
  | 3 | 5 | 6 | 9 | 10 | 12 => seedV2 s u / 6
  | 7 | 11 | 13 | 14 => seedV3 s u / 4
  | _ => 0

def maskRes (F1 F2 F3 F4 s u w : ℚ) (m : Nat) : ℚ :=
  (maskTarget F1 F2 F3 F4 m - w * maskSeed s u m) / (1 - w)

def resE_of (F1 F2 F3 F4 s u w : ℚ) : ℚ :=
  maskRes F1 F2 F3 F4 s u w 3 + maskRes F1 F2 F3 F4 s u w 5 + maskRes F1 F2 F3 F4 s u w 6 +
  maskRes F1 F2 F3 F4 s u w 9 + maskRes F1 F2 F3 F4 s u w 10 + maskRes F1 F2 F3 F4 s u w 12 +
  maskRes F1 F2 F3 F4 s u w 15

def resO_of (F1 F2 F3 F4 s u w : ℚ) : ℚ :=
  maskRes F1 F2 F3 F4 s u w 1 + maskRes F1 F2 F3 F4 s u w 2 + maskRes F1 F2 F3 F4 s u w 4 +
  maskRes F1 F2 F3 F4 s u w 7 + maskRes F1 F2 F3 F4 s u w 8 + maskRes F1 F2 F3 F4 s u w 11 +
  maskRes F1 F2 F3 F4 s u w 13 + maskRes F1 F2 F3 F4 s u w 14

/-- Exact rational 14-edge support weights for `het1`. -/
def het1_w0 : ℚ := 2786800090700750000 / 16958962916168481147
def het1_w1 : ℚ := 3101137687016481872925943011585619 / 24970201034417139358892867310828762
def het1_w2 : ℚ := 295499527981265454358215680559029 / 8323400344805713119630955770276254
def het1_w3 : ℚ := 1618893311729274202194148190631353 / 12485100517208569679446433655414381
def het1_w4 : ℚ := 7009889741330323467681729479931 / 8323400344805713119630955770276254
def het1_w5 : ℚ := 91256342276637734858556749678265 / 8323400344805713119630955770276254
def het1_w6 : ℚ := 3144280699704217213528603101822913 / 24970201034417139358892867310828762
def het1_w7 : ℚ := 45549645480688843820784456559029 / 8323400344805713119630955770276254
def het1_w8 : ℚ := 2737576533742250000 / 16958962916168481147
def het1_w9 : ℚ := 4009749614424022606200204955060207 / 24970201034417139358892867310828762
def het1_w10 : ℚ := 98109180702708011109250642597989 / 8323400344805713119630955770276254
def het1_w11 : ℚ := 144244819119967565445266975539549 / 4161700172402856559815477885138127
def het1_w12 : ℚ := 45549645480688843820784456559029 / 8323400344805713119630955770276254
def het1_w13 : ℚ := 242939992759246287069749494520069 / 8323400344805713119630955770276254

theorem het1_weights_pos_and_sum_one :
    (84 / 100000 < het1_w0 ∧ 84 / 100000 < het1_w1 ∧ 84 / 100000 < het1_w2 ∧ 84 / 100000 < het1_w3 ∧ 84 / 100000 < het1_w4 ∧ 84 / 100000 < het1_w5 ∧ 84 / 100000 < het1_w6 ∧ 84 / 100000 < het1_w7 ∧ 84 / 100000 < het1_w8 ∧ 84 / 100000 < het1_w9 ∧ 84 / 100000 < het1_w10 ∧ 84 / 100000 < het1_w11 ∧ 84 / 100000 < het1_w12 ∧ 84 / 100000 < het1_w13) ∧ (het1_w0 + het1_w1 + het1_w2 + het1_w3 + het1_w4 + het1_w5 + het1_w6 + het1_w7 + het1_w8 + het1_w9 + het1_w10 + het1_w11 + het1_w12 + het1_w13 = 1) := by
  simp only [het1_w0, het1_w1, het1_w2, het1_w3, het1_w4, het1_w5, het1_w6, het1_w7, het1_w8, het1_w9, het1_w10, het1_w11, het1_w12, het1_w13]
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

theorem het1_residual_bounds :
    let e := resE_of (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10)
    let o := resO_of (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10)
    0 < e ∧ e < 1 ∧ 0 < o ∧ o ^ 2 < 8 * e * (1 - e) := by
  simp only [resE_of, resO_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem het1_even_incidence_exact :
    let e := resE_of (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10)
    het1_w0 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 3 / e ∧
    het1_w1 + het1_w7 + het1_w12 + het1_w13 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 5 / e ∧
    het1_w2 + het1_w6 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 6 / e ∧
    het1_w3 + het1_w11 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 9 / e ∧
    het1_w8 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 10 / e ∧
    het1_w4 + het1_w9 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 12 / e ∧
    het1_w5 + het1_w10 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 15 / e := by
  simp only [het1_w0, het1_w1, het1_w2, het1_w3, het1_w4, het1_w5, het1_w6, het1_w7, het1_w8, het1_w9, het1_w10, het1_w11, het1_w12, het1_w13,
    resE_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem het1_odd_incidence_exact :
    let o := resO_of (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10)
    (het1_w0 + het1_w1 + het1_w2 + het1_w3 + het1_w4 + het1_w5) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 1 / o ∧
    (het1_w0 + het1_w6 + het1_w7 + het1_w8) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 2 / o ∧
    (het1_w1 + het1_w6 + het1_w9 + het1_w10 + het1_w11) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 4 / o ∧
    (het1_w2 + het1_w7) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 7 / o ∧
    (het1_w3 + het1_w8 + het1_w9 + het1_w12) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 8 / o ∧
    (het1_w10 + het1_w13) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 11 / o ∧
    (het1_w4 + het1_w11 + het1_w12) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 13 / o ∧
    (het1_w5 + het1_w13) / 2 = maskRes (659/1000) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (3/10) 14 / o := by
  simp only [het1_w0, het1_w1, het1_w2, het1_w3, het1_w4, het1_w5, het1_w6, het1_w7, het1_w8, het1_w9, het1_w10, het1_w11, het1_w12, het1_w13,
    resO_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact rational 14-edge support weights for `het2`. -/
def het2_w0 : ℚ := 104019854234875000 / 630372387638143923
def het2_w1 : ℚ := 344461402639417077396189228584834 / 2750626295064997235244729213402207
def het2_w2 : ℚ := 32664440000319244681101922774045 / 916875431688332411748243071134069
def het2_w3 : ℚ := 359434856235528202934105669138219 / 2750626295064997235244729213402207
def het2_w4 : ℚ := 1179379788633942468697203695118 / 916875431688332411748243071134069
def het2_w5 : ℚ := 10015428099666871133288066331486 / 916875431688332411748243071134069
def het2_w6 : ℚ := 343814964531082337506354579374740 / 2750626295064997235244729213402207
def het2_w7 : ℚ := 4991151198703708512638813517795 / 916875431688332411748243071134069
def het2_w8 : ℚ := 101251029155959375 / 630372387638143923
def het2_w9 : ℚ := 438270145166138244143568736611521 / 2750626295064997235244729213402207
def het2_w10 : ℚ := 11161682186041359493974830730708 / 916875431688332411748243071134069
def het2_w11 : ℚ := 31485060211685302212404719078927 / 916875431688332411748243071134069
def het2_w12 : ℚ := 4991151198703708512638813517795 / 916875431688332411748243071134069
def het2_w13 : ℚ := 26493909012981593699765905561132 / 916875431688332411748243071134069

theorem het2_weights_pos_and_sum_one :
    (128 / 100000 < het2_w0 ∧ 128 / 100000 < het2_w1 ∧ 128 / 100000 < het2_w2 ∧ 128 / 100000 < het2_w3 ∧ 128 / 100000 < het2_w4 ∧ 128 / 100000 < het2_w5 ∧ 128 / 100000 < het2_w6 ∧ 128 / 100000 < het2_w7 ∧ 128 / 100000 < het2_w8 ∧ 128 / 100000 < het2_w9 ∧ 128 / 100000 < het2_w10 ∧ 128 / 100000 < het2_w11 ∧ 128 / 100000 < het2_w12 ∧ 128 / 100000 < het2_w13) ∧ (het2_w0 + het2_w1 + het2_w2 + het2_w3 + het2_w4 + het2_w5 + het2_w6 + het2_w7 + het2_w8 + het2_w9 + het2_w10 + het2_w11 + het2_w12 + het2_w13 = 1) := by
  simp only [het2_w0, het2_w1, het2_w2, het2_w3, het2_w4, het2_w5, het2_w6, het2_w7, het2_w8, het2_w9, het2_w10, het2_w11, het2_w12, het2_w13]
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num

theorem het2_residual_bounds :
    let e := resE_of (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100)
    let o := resO_of (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100)
    0 < e ∧ e < 1 ∧ 0 < o ∧ o ^ 2 < 8 * e * (1 - e) := by
  simp only [resE_of, resO_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem het2_even_incidence_exact :
    let e := resE_of (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100)
    het2_w0 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 3 / e ∧
    het2_w1 + het2_w7 + het2_w12 + het2_w13 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 5 / e ∧
    het2_w2 + het2_w6 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 6 / e ∧
    het2_w3 + het2_w11 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 9 / e ∧
    het2_w8 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 10 / e ∧
    het2_w4 + het2_w9 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 12 / e ∧
    het2_w5 + het2_w10 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 15 / e := by
  simp only [het2_w0, het2_w1, het2_w2, het2_w3, het2_w4, het2_w5, het2_w6, het2_w7, het2_w8, het2_w9, het2_w10, het2_w11, het2_w12, het2_w13,
    resE_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem het2_odd_incidence_exact :
    let o := resO_of (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100)
    (het2_w0 + het2_w1 + het2_w2 + het2_w3 + het2_w4 + het2_w5) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 1 / o ∧
    (het2_w0 + het2_w6 + het2_w7 + het2_w8) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 2 / o ∧
    (het2_w1 + het2_w6 + het2_w9 + het2_w10 + het2_w11) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 4 / o ∧
    (het2_w2 + het2_w7) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 7 / o ∧
    (het2_w3 + het2_w8 + het2_w9 + het2_w12) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 8 / o ∧
    (het2_w10 + het2_w13) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 11 / o ∧
    (het2_w4 + het2_w11 + het2_w12) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 13 / o ∧
    (het2_w5 + het2_w13) / 2 = maskRes (33/50) (657/1000) (657/1000) (657/1000) (87/100) (355/1000) (31/100) 14 / o := by
  simp only [het2_w0, het2_w1, het2_w2, het2_w3, het2_w4, het2_w5, het2_w6, het2_w7, het2_w8, het2_w9, het2_w10, het2_w11, het2_w12, het2_w13,
    resO_of, maskRes, maskTarget, maskSeed, seedV1, seedV2, seedV3,
    secA0, secA1, secA2, secA3, seedA, seedB]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end IsotropicZeroErrorSchmidt.FourCopyNearBell
