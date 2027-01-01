import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace NormalOrbitMonoids.OrderNine

/-- Exact constants from Sections 1–2 of the order-nine supplement. -/
def b9 : Fin 3 → ℚ
  | 0 => 5015
  | 1 => 215
  | 2 => 850

def kappa9 : ℚ := 12367875 / 49
def lam9 : ℚ := 1755 / 7

def a9 : Fin 3 → ℚ
  | 0 => -195 / 28
  | 1 => 39 / 14
  | 2 => 65 / 7

def v9 : Fin 3 → ℚ
  | 0 => 5 * 5015 / 3332
  | 1 => 215 / 196
  | 2 => -25 * 850 / 6664

def x9z : Fin 3 → ℤ
  | 0 => -1 | 1 => 1 | 2 => -2

def y9z : Fin 3 → ℤ
  | 0 => -4 | 1 => -7 | 2 => -6

def z9z : Fin 3 → ℤ
  | 0 => 5 | 1 => 6 | 2 => 8

def x9 (i : Fin 3) : ℚ := (x9z i : ℚ)
def y9 (j : Fin 3) : ℚ := (y9z j : ℚ)
def z9 (k : Fin 3) : ℚ := (z9z k : ℚ)

def Fe9 (i j k : Fin 3) : ℚ :=
  a9 0 * x9 i + v9 0 * x9 i ^ 2 +
  a9 1 * y9 j + v9 1 * y9 j ^ 2 +
  a9 2 * z9 k + v9 2 * z9 k ^ 2

def theta1 : ℚ := -17103 / 392
def theta2 : ℚ := -1095 / 98
def c9 : ℚ := 73 / 1638

theorem c9_eq_neg_theta2_div_lam : c9 = -theta2 / lam9 := by
  unfold c9 theta2 lam9; norm_num

/-- Exact characterization of all zero-sum triples among the `3^3 = 27` tuples. -/
theorem order9_zero_sum_iff (i j k : Fin 3) :
    x9 i + y9 j + z9 k = 0 ↔
      (j = i ∧ k = i) ∨ (j = i + 1 ∧ k = i + 2) := by
  have hcast : x9 i + y9 j + z9 k = 0 ↔ x9z i + y9z j + z9z k = 0 := by
    unfold x9 y9 z9
    exact_mod_cast Iff.rfl
  rw [hcast]
  clear hcast; revert i j k; decide

/-- The 6 valid zero-sum triples ordered by `Fe9`: `O0, D2, D1, D0, O1, O2`. -/
def validTriple : Fin 6 → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 1, 2) -- O0
  | 1 => (2, 2, 2) -- D2
  | 2 => (1, 1, 1) -- D1
  | 3 => (0, 0, 0) -- D0
  | 4 => (1, 2, 0) -- O1
  | 5 => (2, 0, 1) -- O2

def targetColor : Fin 6 → Fin 3
  | 0 => 0 -- color +1
  | 1 => 0 -- color +1
  | 2 => 1 -- color 0
  | 3 => 1 -- color 0
  | 4 => 2 -- color -1
  | 5 => 2 -- color -1

def colorVal : Fin 3 → ℚ
  | 0 => 1
  | 1 => 0
  | 2 => -1

def psi9 : Fin 3 → ℚ
  | 0 => theta1 - theta2
  | 1 => 0
  | 2 => 0

/-- Exact table of `196 * Fe9` on the 6 zero-sum triples. -/
theorem order9_Fe_table :
    196 * Fe9 0 1 2 = -15887 ∧
    196 * Fe9 2 2 2 = -12346 ∧
    196 * Fe9 1 1 1 = -4757 ∧
    196 * Fe9 0 0 0 = -2429 ∧
    196 * Fe9 1 2 0 = -1951 ∧
    196 * Fe9 2 0 1 = -1694 := by
  unfold Fe9 a9 v9 x9 y9 z9 x9z y9z z9z
  norm_num

/-- Exact midpoint identities for `theta1` and `theta2`. -/
theorem order9_thresholds_midpoints :
    theta1 = (Fe9 2 2 2 + Fe9 1 1 1) / 2 ∧
    theta2 = (Fe9 0 0 0 + Fe9 1 2 0) / 2 := by
  unfold theta1 theta2 Fe9 a9 v9 x9 y9 z9 x9z y9z z9z
  norm_num

/-- The dual potential identity `ψ(w_e) = ψ(1) * 1_{z=8}` on all 6 valid triples. -/
theorem order9_dual_potential_marginal (e : Fin 6) :
    psi9 (targetColor e) = if (validTriple e).2.2 = 2 then psi9 0 else 0 := by
  fin_cases e <;> rfl

/-- Strict dual color gap `≥ 239/196` for every valid triple and every wrong color. -/
theorem order9_strict_dual_gap (e : Fin 6) (w : Fin 3) (hw : w ≠ targetColor e) :
    let t := validTriple e
    let f := Fe9 t.1 t.2.1 t.2.2 - theta2
    (colorVal w * f - psi9 w) - (colorVal (targetColor e) * f - psi9 (targetColor e)) ≥
      239 / 196 := by
  fin_cases e <;> fin_cases w <;>
    simp_all [validTriple, targetColor, colorVal, psi9, Fe9, a9, v9, x9, y9, z9,
      x9z, y9z, z9z, theta1, theta2] <;>
    norm_num

def isSelected9 (i j k l : Fin 3) : Prop :=
  ∃ e : Fin 6, validTriple e = (i, j, k) ∧ targetColor e = l

instance (i j k l : Fin 3) : Decidable (isSelected9 i j k l) := by
  unfold isSelected9; infer_instance

/-- Exact parity obstruction for the order-nine colored matching:
a nonnegative integer matching supported on the 6 selected quadruples with all four
marginals equal to `h` exists if and only if `h` is even. -/
theorem order9_matching_iff_even (h : ℕ) :
    (∃ m : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ,
      (∀ i j k l, m i j k l ≠ 0 → isSelected9 i j k l) ∧
      (∀ i, ∑ j, ∑ k, ∑ l, m i j k l = h) ∧
      (∀ j, ∑ i, ∑ k, ∑ l, m i j k l = h) ∧
      (∀ k, ∑ i, ∑ j, ∑ l, m i j k l = h) ∧
      (∀ l, ∑ i, ∑ j, ∑ k, m i j k l = h)) ↔ Even h := by
  constructor
  · rintro ⟨m, hsupp, hmx, hmy, _, hmw⟩
    have hzero : ∀ i j k l, ¬ isSelected9 i j k l → m i j k l = 0 := by
      intro i j k l hns
      by_contra hne
      exact hns (hsupp i j k l hne)
    set d0 := m 0 0 0 1
    set d1 := m 1 1 1 1
    set d2 := m 2 2 2 0
    set o0 := m 0 1 2 0
    set o1 := m 1 2 0 2
    set o2 := m 2 0 1 2
    have hclear : ∀ i j k l, m i j k l =
        if (i, j, k, l) = (0, 0, 0, 1) then d0
        else if (i, j, k, l) = (1, 1, 1, 1) then d1
        else if (i, j, k, l) = (2, 2, 2, 0) then d2
        else if (i, j, k, l) = (0, 1, 2, 0) then o0
        else if (i, j, k, l) = (1, 2, 0, 2) then o1
        else if (i, j, k, l) = (2, 0, 1, 2) then o2
        else 0 := by
      intro i j k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | rfl
        | exact hzero _ _ _ _ (by decide)
    have hx1 : d1 + o1 = h := by
      have := hmx 1
      simp only [Fin.sum_univ_three, hclear] at this
      simpa using this
    have hx2 : o2 + d2 = h := by
      have := hmx 2
      simp only [Fin.sum_univ_three, hclear] at this
      simpa using this
    have hy2 : o1 + d2 = h := by
      have := hmy 2
      simp only [Fin.sum_univ_three, hclear] at this
      simpa using this
    have hw2 : o1 + o2 = h := by
      have := hmw 2
      simp only [Fin.sum_univ_three, hclear] at this
      simpa using this
    refine ⟨o1, ?_⟩
    omega
  · rintro ⟨u, rfl⟩
    let m : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ := fun i j k l =>
      if (i, j, k, l) = (0, 0, 0, 1) ∨ (i, j, k, l) = (1, 1, 1, 1) ∨
         (i, j, k, l) = (2, 2, 2, 0) ∨ (i, j, k, l) = (0, 1, 2, 0) ∨
         (i, j, k, l) = (1, 2, 0, 2) ∨ (i, j, k, l) = (2, 0, 1, 2) then u else 0
    refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j k l hne
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | decide
        | (exfalso; simp [m] at hne)
    · intro i; fin_cases i <;> simp [m, Fin.sum_univ_three]
    · intro j; fin_cases j <;> simp [m, Fin.sum_univ_three]
    · intro k; fin_cases k <;> simp [m, Fin.sum_univ_three]
    · intro l; fin_cases l <;> simp [m, Fin.sum_univ_three]

/-- Nonzero tangential derivative difference at `x = -1` (`y₀ = -4` vs `y₁ = -7`). -/
theorem order9_tangential_nonzero :
    (4 * kappa9 / b9 0) * (y9 0 - y9 1) * (y9 0 + y9 1 + x9 0) ≠ 0 := by
  unfold kappa9 b9 x9 y9 x9z y9z
  norm_num

/-- Full row rank of the extended 6-row incidence + tangential derivative system:
any left-null vector `u : Fin 6 → ℚ` (ordered as `D0, D1, D2, O0, O1, O2`)
vanishes identically. -/
theorem order9_extended_incidence_full_row_rank (u : Fin 6 → ℚ)
    (hx0 : u 0 + u 3 = 0) (hx1 : u 1 + u 4 = 0) (hx2 : u 2 + u 5 = 0)
    (hy0 : u 0 + u 5 = 0) (hy1 : u 1 + u 3 = 0) (_hy2 : u 2 + u 4 = 0)
    (htan : u 0 * (y9 0 ^ 2 + z9 0 ^ 2) + u 3 * (y9 1 ^ 2 + z9 2 ^ 2) = 0) :
    ∀ r : Fin 6, u r = 0 := by
  simp only [y9, z9, y9z, z9z] at htan
  norm_num at htan
  intro r
  fin_cases r <;> dsimp <;> linarith

end NormalOrbitMonoids.OrderNine
