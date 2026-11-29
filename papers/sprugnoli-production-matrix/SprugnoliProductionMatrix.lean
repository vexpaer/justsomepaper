/-
Copyright (c) 2026 Ximing Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ximing Wang
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Production Matrix Characterization of Sprugnoli Arrays (Resolution of Barry's Conjecture 38)

This file formalizes the complete resolution of Conjecture 38 of Paul Barry,
*A New Group in the Riordan Family of Matrix Groups: the Sprugnoli Group*,
Electronic Journal of Combinatorics 33(4) (2026), #P4.29 (DOI: 10.37236/15613).

## Main Results
- `matrix_eq_of_production`: A lower-triangular matrix is uniquely determined by its `(0, 0)`
  entry and its production matrix.
- `diag_even`, `diag_odd`: Exact closed forms for the diagonal entries of a lower-triangular
  matrix with a two-striped production matrix `P(z, a, b)`.
- `uSeries_master_eq`, `f1Series_eq`, `uSeries_eq_E2`, `gSeries_eq`: Division-free
  constructive existence of formal power series `u`, `f1`, `g` over any commutative ring `R`
  solving the coupled bisection functional equations.
- `genSprugnoli_hasProduction`: Every generalized Sprugnoli array `(g, f1, u)` solving the
  functional equations has two-striped production matrix `P(z, a, b)`.
- `genSprugnoli_of_twoStriped`: Every lower-triangular matrix over an integral domain with
  nonzero diagonal and two-striped production matrix `P(z, a, b)` is a generalized Sprugnoli
  array `(g, f1, u)`.
- `uSeries_even_of_parity`: If `A(x) + B(x)` is even (`∀ r, a (2*r+1) + b (2*r+1) = 0`),
  then `u(x)` is an even power series.
- `conjecture_38`: **Resolution of Barry's Conjecture 38** — every lower-triangular matrix
  over an integral domain with nonzero diagonal and a two-striped production matrix
  `P(z, a, b)` satisfying `A(x) + B(x)` even is a Sprugnoli matrix `(g, f1, f2)`.
- `first_odd_obstruction`: Sharpness theorem giving the exact leading odd coefficient
  `[x^(2*r0+3)] u(x) = (a 0 * b 0)^(r0+1) * (a (2*r0+1) + b (2*r0+1))` when `A + B` fails
  to be even.
- `sprugnoli_parity_necessity`: Characteristic-free converse — if a Sprugnoli matrix
  `(g, f1, f2)` over an integral domain has two-striped production matrix `P(z, a, b)`,
  then `A(x) + B(x)` is even.
- `sprugnoli_iff_twoStriped_even`: Complete necessary and sufficient characterization.
- `integer_sprugnoli_of_twoStriped`: Automatic integrality over `ℤ`.
- `barry_example_37_sprugnoli`: Direct verification on Barry's Example 37 (orthogonal
  polynomials on two intervals / OEIS A055879).
-/

open PowerSeries Finset BigOperators

namespace SprugnoliProductionMatrix

noncomputable section

section Definitions

variable {R : Type*} [CommRing R]

/-- A lower-triangular infinite matrix indexed by `ℕ × ℕ`. -/
def IsLowerTriangular (M : ℕ → ℕ → R) : Prop :=
  ∀ n k, n < k → M n k = 0

/-- The two-striped production matrix `P(z, a, b)` of equation (10) in Barry (2026). -/
def twoStripedProd (z a b : ℕ → R) (i k : ℕ) : R :=
  match k with
  | 0 => z i
  | k' + 1 =>
    if k' % 2 = 0 then
      if k' ≤ i then a (i - k') else 0
    else
      if k' ≤ i then b (i - k') else 0

/-- The production matrix recurrence `M * P = M̄` for a lower-triangular matrix `M`. -/
def HasProductionMatrix (M P : ℕ → ℕ → R) : Prop :=
  ∀ n k, M (n + 1) k = ∑ i ∈ Finset.range (n + 1), M n i * P i k

/-- Generating function of column `k` of a matrix `M`. -/
def colGF (M : ℕ → ℕ → R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun n => M n k)

/-- A formal power series is even if all its odd-indexed coefficients vanish. -/
def IsEvenSeries (f : PowerSeries R) : Prop :=
  ∀ k, PowerSeries.coeff (2 * k + 1) f = 0

/-- A formal power series is odd if all its even-indexed coefficients vanish. -/
def IsOddSeries (f : PowerSeries R) : Prop :=
  ∀ k, PowerSeries.coeff (2 * k) f = 0

/-- A generalized Sprugnoli array `(g, f1, u)` with `g ∈ F_0`, `f1 ∈ F_1`, `u ∈ F_2`. -/
def IsGenSprugnoli (M : ℕ → ℕ → R) (g f1 u : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 g ≠ 0 ∧
  PowerSeries.coeff 0 f1 = 0 ∧ PowerSeries.coeff 1 f1 ≠ 0 ∧
  PowerSeries.coeff 0 u = 0 ∧ PowerSeries.coeff 1 u = 0 ∧ PowerSeries.coeff 2 u ≠ 0 ∧
  (∀ m, colGF M (2 * m) = g * u ^ m) ∧
  (∀ m, colGF M (2 * m + 1) = g * f1 * u ^ m)

/-- A Sprugnoli array `(g, f1, f2)` per Definition 3 of Barry (2026):
`g ∈ F_0`, `f1 ∈ F_1`, `f2 ∈ F_1` odd, with columns `g * (X * f2)^m` and
`g * f1 * (X * f2)^m`. -/
def IsSprugnoli (M : ℕ → ℕ → R) (g f1 f2 : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 g ≠ 0 ∧
  PowerSeries.coeff 0 f1 = 0 ∧ PowerSeries.coeff 1 f1 ≠ 0 ∧
  PowerSeries.coeff 0 f2 = 0 ∧ PowerSeries.coeff 1 f2 ≠ 0 ∧
  IsOddSeries f2 ∧
  (∀ m, colGF M (2 * m) = g * (PowerSeries.X * f2) ^ m) ∧
  (∀ m, colGF M (2 * m + 1) = g * f1 * (PowerSeries.X * f2) ^ m)

/-- Even bisection composition `c^e(u) = ∑ r, c(2r) u^r` (well-defined when `coeff 0 u = 0`). -/
def compEven (c : ℕ → R) (u : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), c (2 * r) * PowerSeries.coeff n (u ^ r))

/-- Odd bisection composition `c^o(u) = ∑ r, c(2r+1) u^r` (well-defined when `coeff 0 u = 0`). -/
def compOdd (c : ℕ → R) (u : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n + 1), c (2 * r + 1) * PowerSeries.coeff n (u ^ r))

end Definitions

section BasicLemmas

variable {R : Type*} [CommRing R]

@[simp]
lemma twoStripedProd_zero (z a b : ℕ → R) (i : ℕ) :
    twoStripedProd z a b i 0 = z i := rfl

lemma twoStripedProd_odd (z a b : ℕ → R) (i m : ℕ) :
    twoStripedProd z a b i (2 * m + 1) = if 2 * m ≤ i then a (i - 2 * m) else 0 := by
  simp [twoStripedProd]

lemma twoStripedProd_even_succ (z a b : ℕ → R) (i m : ℕ) :
    twoStripedProd z a b i (2 * m + 2) = if 2 * m + 1 ≤ i then b (i - (2 * m + 1)) else 0 := by
  simp [twoStripedProd]

/-- Uniqueness of a lower-triangular matrix from its `(0, 0)` entry and production matrix. -/
theorem matrix_eq_of_production {M N P : ℕ → ℕ → R}
    (hM_lt : IsLowerTriangular M) (hN_lt : IsLowerTriangular N)
    (hM_prod : HasProductionMatrix M P) (hN_prod : HasProductionMatrix N P)
    (h0 : M 0 0 = N 0 0) :
    M = N := by
  funext n k
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact h0
    | succ k' =>
      rw [hM_lt 0 (k' + 1) (Nat.zero_lt_succ k'), hN_lt 0 (k' + 1) (Nat.zero_lt_succ k')]
  | succ n ih =>
    rw [hM_prod n k, hN_prod n k]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih i]

/-- Diagonal recurrence steps for a matrix with two-striped production matrix. -/
lemma diag_step_odd {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b)) (m : ℕ) :
    M (2 * m + 1) (2 * m + 1) = M (2 * m) (2 * m) * a 0 := by
  rw [hM_prod (2 * m) (2 * m + 1)]
  rw [Finset.sum_eq_single (2 * m)]
  · simp [twoStripedProd_odd]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [twoStripedProd_odd, if_neg (by omega), mul_zero]
  · intro h
    simp at h

lemma diag_step_even {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b)) (m : ℕ) :
    M (2 * m + 2) (2 * m + 2) = M (2 * m + 1) (2 * m + 1) * b 0 := by
  rw [hM_prod (2 * m + 1) (2 * m + 2)]
  rw [Finset.sum_eq_single (2 * m + 1)]
  · simp [twoStripedProd_even_succ]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rw [twoStripedProd_even_succ, if_neg (by omega), mul_zero]
  · intro h
    simp at h

theorem diag_even {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b)) (m : ℕ) :
    M (2 * m) (2 * m) = M 0 0 * (a 0 * b 0) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, diag_step_even hM_prod m, diag_step_odd hM_prod m, ih]
    ring

theorem diag_odd {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b)) (m : ℕ) :
    M (2 * m + 1) (2 * m + 1) = M 0 0 * a 0 * (a 0 * b 0) ^ m := by
  rw [diag_step_odd hM_prod m, diag_even hM_prod m]
  ring

/-- Nonzero diagonal forces `M 0 0 ≠ 0`, `a 0 ≠ 0`, and `b 0 ≠ 0`. -/
lemma nonzero_params_of_diag_ne_zero {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0) :
    M 0 0 ≠ 0 ∧ a 0 ≠ 0 ∧ b 0 ≠ 0 := by
  refine ⟨hdiag 0, ?_, ?_⟩
  · intro ha
    have h1 := diag_odd hM_prod 0
    simp [ha] at h1
    exact hdiag 1 h1
  · intro hb
    have h2 := diag_even hM_prod 1
    simp [hb] at h2
    exact hdiag 2 h2

/-- Coefficient of `u^r` vanishes below `r` when `coeff 0 u = 0`. -/
lemma coeff_pow_eq_zero_of_lt {u : PowerSeries R} (hu0 : PowerSeries.coeff 0 u = 0) :
    ∀ r n, n < r → PowerSeries.coeff n (u ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro n hn; omega
  | succ r ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hu0, mul_zero]
    · have hp1 : p.1 < r := by omega
      rw [ih p.1 hp1, zero_mul]

/-- Coefficient of `u^r` vanishes below `2 * r` when `coeff 0 u = 0` and `coeff 1 u = 0`. -/
lemma coeff_pow_eq_zero_of_lt_two_mul {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u = 0) :
    ∀ r n, n < 2 * r → PowerSeries.coeff n (u ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro n hn; omega
  | succ r ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 < 2
    · interval_cases p.2
      · rw [hu0, mul_zero]
      · rw [hu1, mul_zero]
    · have hp1 : p.1 < 2 * r := by omega
      rw [ih p.1 hp1, zero_mul]

/-- Leading coefficient of `u^r` at `2*r` when `coeff 0 u = 0` and `coeff 1 u = 0`. -/
lemma coeff_two_mul_pow {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u = 0) :
    ∀ r, PowerSeries.coeff (2 * r) (u ^ r) = (PowerSeries.coeff 2 u) ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (2 * r, 2)]
    · rw [ih]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 < 2
      · interval_cases p.2
        · rw [hu0, mul_zero]
        · rw [hu1, mul_zero]
      · have hp1 : p.1 < 2 * r := by
          by_contra hge
          push Not at hge
          have h2 : p.2 = 2 := by omega
          have h1 : p.1 = 2 * r := by omega
          exact hne (Prod.ext h1 h2)
        rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 r p.1 hp1, zero_mul]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_antidiagonal]
      omega

/-- Shifting `coeff n (X * f)`. -/
lemma coeff_X_mul_succ (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (1, n)]
  · rw [PowerSeries.coeff_X, if_pos rfl, one_mul]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 1 := by
      intro h1
      have h2 : p.2 = n := by omega
      exact hne (Prod.ext h1 h2)
    rw [PowerSeries.coeff_X, if_neg hp1, zero_mul]
  · intro h
    exfalso; apply h; rw [Finset.mem_antidiagonal]; omega

lemma coeff_X_mul_zero (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

lemma coeff_X_sq_mul_add_two (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ]

lemma coeff_X_sq_mul_zero (f : PowerSeries R) :
    PowerSeries.coeff 0 (PowerSeries.X ^ 2 * f) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_zero]

lemma coeff_X_sq_mul_one (f : PowerSeries R) :
    PowerSeries.coeff 1 (PowerSeries.X ^ 2 * f) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_zero]

/-- Parity preservation lemmas for `PowerSeries R`. -/
lemma isEvenSeries_mul {f g : PowerSeries R} (hf : IsEvenSeries f) (hg : IsEvenSeries g) :
    IsEvenSeries (f * g) := by
  intro k
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.even_or_odd p.1 with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hb : p.2 = 2 * (k - a) + 1 := by omega
    rw [hb, hg (k - a), mul_zero]
  · rw [ha, hf a, zero_mul]

lemma isEvenSeries_sub {f g : PowerSeries R} (hf : IsEvenSeries f) (hg : IsEvenSeries g) :
    IsEvenSeries (f - g) := by
  intro k
  rw [map_sub, hf k, hg k, sub_zero]

lemma isEvenSeries_one : IsEvenSeries (1 : PowerSeries R) := by
  intro k
  rw [PowerSeries.coeff_one]
  simp

lemma isEvenSeries_pow {f : PowerSeries R} (hf : IsEvenSeries f) :
    ∀ r, IsEvenSeries (f ^ r) := by
  intro r
  induction r with
  | zero => simpa using isEvenSeries_one
  | succ r ih =>
    rw [pow_succ]
    exact isEvenSeries_mul ih hf

lemma isEvenSeries_compEven (c : ℕ → R) {u : PowerSeries R} (hu : IsEvenSeries u) :
    IsEvenSeries (compEven c u) := by
  intro k
  simp only [compEven, PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro r _
  rw [isEvenSeries_pow hu r k, mul_zero]

lemma isEvenSeries_compOdd (c : ℕ → R) {u : PowerSeries R} (hu : IsEvenSeries u) :
    IsEvenSeries (compOdd c u) := by
  intro k
  simp only [compOdd, PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro r _
  rw [isEvenSeries_pow hu r k, mul_zero]

lemma isEvenSeries_X_mul_iff_isOddSeries (f : PowerSeries R) :
    IsEvenSeries (PowerSeries.X * f) ↔ IsOddSeries f := by
  constructor
  · intro h k
    have hk := h k
    rw [coeff_X_mul_succ] at hk
    exact hk
  · intro h k
    rw [coeff_X_mul_succ]
    exact h k

/-- Converting between `IsSprugnoli` and `IsGenSprugnoli` with `u` even. -/
theorem isSprugnoli_iff_genSprugnoli_even {M : ℕ → ℕ → R} {g f1 : PowerSeries R} :
    (∃ f2, IsSprugnoli M g f1 f2) ↔ (∃ u, IsGenSprugnoli M g f1 u ∧ IsEvenSeries u) := by
  constructor
  · rintro ⟨f2, hg0, hf10, hf11, hf20, hf21, hf2odd, heven, hodd⟩
    refine ⟨PowerSeries.X * f2, ?_, (isEvenSeries_X_mul_iff_isOddSeries f2).2 hf2odd⟩
    refine ⟨hg0, hf10, hf11, coeff_X_mul_zero f2, ?_, ?_, heven, hodd⟩
    · rw [coeff_X_mul_succ, hf20]
    · rw [coeff_X_mul_succ]; exact hf21
  · rintro ⟨u, ⟨hg0, hf10, hf11, hu0, hu1, hu2, heven, hodd⟩, hueven⟩
    let f2 : PowerSeries R := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) u)
    have hXf2 : PowerSeries.X * f2 = u := by
      ext n
      cases n with
      | zero => rw [coeff_X_mul_zero, hu0]
      | succ n => rw [coeff_X_mul_succ]; simp [f2]
    refine ⟨f2, hg0, hf10, hf11, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f2, hu1]
    · simp [f2, hu2]
    · rw [← isEvenSeries_X_mul_iff_isOddSeries, hXf2]; exact hueven
    · simpa [hXf2] using heven
    · simpa [hXf2] using hodd

/-- Extending the summation range in `compEven` and `compOdd` when `coeff 0 u = 0`. -/
lemma coeff_compEven_eq_sum (c : ℕ → R) {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (compEven c u) =
      ∑ r ∈ Finset.range N, c (2 * r) * PowerSeries.coeff n (u ^ r) := by
  simp only [compEven, PowerSeries.coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N))
  intro r _ hr
  rw [Finset.mem_range] at hr
  rw [coeff_pow_eq_zero_of_lt hu0 r n (by omega), mul_zero]

lemma coeff_compOdd_eq_sum (c : ℕ → R) {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (compOdd c u) =
      ∑ r ∈ Finset.range N, c (2 * r + 1) * PowerSeries.coeff n (u ^ r) := by
  simp only [compOdd, PowerSeries.coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N))
  intro r _ hr
  rw [Finset.mem_range] at hr
  rw [coeff_pow_eq_zero_of_lt hu0 r n (by omega), mul_zero]

/-- Key algebraic identity: multiplying a power series `h` by `compEven c u` or `compOdd c u`
matches the finite sum over columns `∑ r, c(2r) * coeff n (h * u^r)`. -/
lemma coeff_mul_compEven (h : PowerSeries R) (c : ℕ → R) {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (h * compEven c u) =
      ∑ r ∈ Finset.range N, c (2 * r) * PowerSeries.coeff n (h * u ^ r) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (compEven c u) =
      ∑ r ∈ Finset.range N, c (2 * r) * (PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (u ^ r)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_compEven_eq_sum c hu0 p.2 N (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

lemma coeff_mul_compOdd (h : PowerSeries R) (c : ℕ → R) {u : PowerSeries R}
    (hu0 : PowerSeries.coeff 0 u = 0) (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (h * compOdd c u) =
      ∑ r ∈ Finset.range N, c (2 * r + 1) * PowerSeries.coeff n (h * u ^ r) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (compOdd c u) =
      ∑ r ∈ Finset.range N, c (2 * r + 1) * (PowerSeries.coeff p.1 h * PowerSeries.coeff p.2 (u ^ r)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_compOdd_eq_sum c hu0 p.2 N (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

/-- Even/odd sum splitting over `Finset.range (2 * N)`. -/
lemma sum_range_two_mul (f : ℕ → R) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i =
      (∑ r ∈ Finset.range N, f (2 * r)) + (∑ r ∈ Finset.range N, f (2 * r + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    ring

end BasicLemmas

section FunctionalEquationsAndMatrix

variable {R : Type*} [CommRing R]

/-- Construct the matrix `M` associated with `(g, f1, u)`. -/
def genSprugnoliMatrix (g f1 u : PowerSeries R) (n k : ℕ) : R :=
  if k % 2 = 0 then
    PowerSeries.coeff n (g * u ^ (k / 2))
  else
    PowerSeries.coeff n (g * f1 * u ^ (k / 2))

lemma colGF_genSprugnoliMatrix_even (g f1 u : PowerSeries R) (m : ℕ) :
    colGF (genSprugnoliMatrix g f1 u) (2 * m) = g * u ^ m := by
  ext n
  simp [colGF, genSprugnoliMatrix]

lemma colGF_genSprugnoliMatrix_odd (g f1 u : PowerSeries R) (m : ℕ) :
    colGF (genSprugnoliMatrix g f1 u) (2 * m + 1) = g * f1 * u ^ m := by
  ext n
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [colGF, genSprugnoliMatrix, h2]

lemma genSprugnoliMatrix_lowerTriangular {g f1 u : PowerSeries R}
    (hf10 : PowerSeries.coeff 0 f1 = 0)
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u = 0) :
    IsLowerTriangular (genSprugnoliMatrix g f1 u) := by
  intro n k hnk
  unfold genSprugnoliMatrix
  split_ifs with hk
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hlt : p.2 < 2 * (k / 2) := by omega
    rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 (k / 2) p.2 hlt, mul_zero]
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, PowerSeries.coeff_mul]
      have hz : ∑ x ∈ Finset.antidiagonal 0, PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 f1 = 0 := by
        simp [hf10]
      rw [hz, zero_mul]
    · have hlt : p.2 < 2 * (k / 2) := by omega
      rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 (k / 2) p.2 hlt, mul_zero]

lemma genSprugnoliMatrix_zero_zero (g f1 u : PowerSeries R) :
    genSprugnoliMatrix g f1 u 0 0 = PowerSeries.coeff 0 g := by
  simp [genSprugnoliMatrix]

/-- If `(g, f1, u)` satisfies the three functional equations `(E0), (E1), (E2)`,
then `genSprugnoliMatrix g f1 u` has two-striped production matrix `twoStripedProd z a b`. -/
theorem genSprugnoli_hasProduction {t00 : R} {z a b : ℕ → R} {g f1 u : PowerSeries R}
    (hf10 : PowerSeries.coeff 0 f1 = 0)
    (hu0 : PowerSeries.coeff 0 u = 0) (hu1 : PowerSeries.coeff 1 u = 0)
    (hE0 : g = PowerSeries.C t00 + PowerSeries.X * g * (compEven z u + f1 * compOdd z u))
    (hE1 : f1 = PowerSeries.X * (compEven a u + f1 * compOdd a u))
    (hE2 : u = PowerSeries.X * (f1 * compEven b u + u * compOdd b u)) :
    HasProductionMatrix (genSprugnoliMatrix g f1 u) (twoStripedProd z a b) := by
  have hlt := genSprugnoliMatrix_lowerTriangular (g := g) hf10 hu0 hu1
  intro n k
  have hext : ∑ i ∈ Finset.range (n + 1), genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i k =
      ∑ i ∈ Finset.range (2 * (n + 1)), genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [hlt n i (by omega), zero_mul]
  rw [hext]
  cases k with
  | zero =>
    rw [sum_range_two_mul]
    have hLHS : genSprugnoliMatrix g f1 u (n + 1) 0 =
        PowerSeries.coeff n (g * compEven z u + g * f1 * compOdd z u) := by
      simp only [genSprugnoliMatrix, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, mul_one]
      have hcol : g = PowerSeries.C t00 + PowerSeries.X * (g * compEven z u + g * f1 * compOdd z u) := by
        calc g = PowerSeries.C t00 + PowerSeries.X * g * (compEven z u + f1 * compOdd z u) := hE0
          _ = PowerSeries.C t00 + PowerSeries.X * (g * compEven z u + g * f1 * compOdd z u) := by ring
      conv_lhs => rw [hcol]
      rw [map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n), zero_add, coeff_X_mul_succ]
    rw [hLHS, map_add,
        coeff_mul_compEven g z hu0 n (n + 1) (by omega),
        coeff_mul_compOdd (g * f1) z hu0 n (n + 1) (by omega)]
    congr 1
    · apply Finset.sum_congr rfl
      intro r _
      simp only [genSprugnoliMatrix, twoStripedProd_zero, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]
      ring
    · apply Finset.sum_congr rfl
      intro r _
      have hm : (2 * r + 1) % 2 ≠ 0 := by omega
      have hd : (2 * r + 1) / 2 = r := by omega
      simp only [genSprugnoliMatrix, twoStripedProd_zero, hm, ↓reduceIte, hd]
      ring
  | succ k' =>
    rcases Nat.even_or_odd k' with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- Odd column `k = 2 * m + 1`
      have hk : k' + 1 = 2 * m + 1 := by omega
      rw [hk]
      have hLHS : genSprugnoliMatrix g f1 u (n + 1) (2 * m + 1) =
          PowerSeries.coeff n ((g * u ^ m) * compEven a u + (g * f1 * u ^ m) * compOdd a u) := by
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [genSprugnoliMatrix, hmod, ↓reduceIte, hdiv]
        have hcol : g * f1 * u ^ m =
            PowerSeries.X * ((g * u ^ m) * compEven a u + (g * f1 * u ^ m) * compOdd a u) := by
          calc g * f1 * u ^ m
              = g * (PowerSeries.X * (compEven a u + f1 * compOdd a u)) * u ^ m := by nth_rw 1 [hE1]
            _ = PowerSeries.X * ((g * u ^ m) * compEven a u + (g * f1 * u ^ m) * compOdd a u) := by ring
        conv_lhs => rw [hcol]
        rw [coeff_X_mul_succ]
      rw [hLHS, map_add,
          coeff_mul_compEven (g * u ^ m) a hu0 n (n + 1) (by omega),
          coeff_mul_compOdd (g * f1 * u ^ m) a hu0 n (n + 1) (by omega)]
      have hshift : ∑ i ∈ Finset.range (2 * (n + 1)),
          genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 1) =
          ∑ j ∈ Finset.range (2 * (n + 1)),
          genSprugnoliMatrix g f1 u n (2 * m + j) * a j := by
        have hbig1 : ∑ i ∈ Finset.range (2 * (n + 1)),
            genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 1) =
            ∑ i ∈ Finset.range (2 * m + 2 * (n + 1)),
            genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 1) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi
          rw [Finset.mem_range] at hi
          rw [hlt n i (by omega), zero_mul]
        rw [hbig1, Finset.sum_range_add]
        have hzero : ∑ x ∈ Finset.range (2 * m),
            genSprugnoliMatrix g f1 u n x * twoStripedProd z a b x (2 * m + 1) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_range] at hx
          rw [twoStripedProd_odd, if_neg (by omega), mul_zero]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl
        intro j _
        rw [twoStripedProd_odd, if_pos (by omega)]
        simp
      rw [hshift, sum_range_two_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro r _
        have h1 : 2 * m + 2 * r = 2 * (m + r) := by omega
        rw [h1]
        simp only [genSprugnoliMatrix, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2), pow_add]
        ring_nf
      · apply Finset.sum_congr rfl
        intro r _
        have h1 : 2 * m + (2 * r + 1) = 2 * (m + r) + 1 := by omega
        have hmod : (2 * (m + r) + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (m + r) + 1) / 2 = m + r := by omega
        rw [h1]
        simp only [genSprugnoliMatrix, hmod, ↓reduceIte, hdiv, pow_add]
        ring_nf
    · -- Even column `k = 2 * m + 2`
      have hk : k' + 1 = 2 * m + 2 := by omega
      rw [hk]
      have hLHS : genSprugnoliMatrix g f1 u (n + 1) (2 * m + 2) =
          PowerSeries.coeff n ((g * f1 * u ^ m) * compEven b u + (g * u ^ (m + 1)) * compOdd b u) := by
        have h1 : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [h1]
        simp only [genSprugnoliMatrix, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2)]
        have hcol : g * u ^ (m + 1) =
            PowerSeries.X * ((g * f1 * u ^ m) * compEven b u + (g * u ^ (m + 1)) * compOdd b u) := by
          calc g * u ^ (m + 1)
              = g * u ^ m * u := by rw [pow_succ]; ring
            _ = g * u ^ m * (PowerSeries.X * (f1 * compEven b u + u * compOdd b u)) := by nth_rw 2 [hE2]
            _ = PowerSeries.X * ((g * f1 * u ^ m) * compEven b u + (g * u ^ (m + 1)) * compOdd b u) := by
                rw [pow_succ]; ring
        conv_lhs => rw [hcol]
        rw [coeff_X_mul_succ]
      rw [hLHS, map_add,
          coeff_mul_compEven (g * f1 * u ^ m) b hu0 n (n + 1) (by omega),
          coeff_mul_compOdd (g * u ^ (m + 1)) b hu0 n (n + 1) (by omega)]
      have hshift : ∑ i ∈ Finset.range (2 * (n + 1)),
          genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 2) =
          ∑ j ∈ Finset.range (2 * (n + 1)),
          genSprugnoliMatrix g f1 u n (2 * m + 1 + j) * b j := by
        have hbig1 : ∑ i ∈ Finset.range (2 * (n + 1)),
            genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 2) =
            ∑ i ∈ Finset.range ((2 * m + 1) + 2 * (n + 1)),
            genSprugnoliMatrix g f1 u n i * twoStripedProd z a b i (2 * m + 2) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi
          rw [Finset.mem_range] at hi
          rw [hlt n i (by omega), zero_mul]
        rw [hbig1, Finset.sum_range_add]
        have hzero : ∑ x ∈ Finset.range (2 * m + 1),
            genSprugnoliMatrix g f1 u n x * twoStripedProd z a b x (2 * m + 2) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          rw [Finset.mem_range] at hx
          rw [twoStripedProd_even_succ, if_neg (by omega), mul_zero]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl
        intro j _
        rw [twoStripedProd_even_succ, if_pos (by omega)]
        simp
      rw [hshift, sum_range_two_mul]
      congr 1
      · apply Finset.sum_congr rfl
        intro r _
        have h1 : 2 * m + 1 + 2 * r = 2 * (m + r) + 1 := by omega
        have hmod : (2 * (m + r) + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * (m + r) + 1) / 2 = m + r := by omega
        rw [h1]
        simp only [genSprugnoliMatrix, hmod, ↓reduceIte, hdiv, pow_add]
        ring_nf
      · apply Finset.sum_congr rfl
        intro r _
        have h1 : 2 * m + 1 + (2 * r + 1) = 2 * (m + 1 + r) := by omega
        rw [h1]
        simp only [genSprugnoliMatrix, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2), pow_add]
        ring_nf

end FunctionalEquationsAndMatrix

section ConstructiveSolution

variable {R : Type*} [CommRing R]

/-- Truncated power series constructed from a coefficient function `f : ∀ k < n, R`. -/
def truncPS (n : ℕ) (f : ∀ k, k < n → R) : PowerSeries R :=
  PowerSeries.mk (fun k => if hk : k < n then f k hk else 0)

/-- Truncated series agrees with any series matching it below `n` on powers and products. -/
lemma coeff_pow_congr_lt {u v : PowerSeries R} (N : ℕ)
    (huv : ∀ k < N, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ r k, k < N → PowerSeries.coeff k (u ^ r) = PowerSeries.coeff k (v ^ r) := by
  intro r
  induction r with
  | zero => intro k _; simp
  | succ r ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), huv p.2 (by omega)]

lemma coeff_mul_congr_lt {f₁ f₂ g₁ g₂ : PowerSeries R} (N : ℕ)
    (hf : ∀ k < N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k < N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k < N, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma coeff_compEven_congr_lt (c : ℕ → R) {u v : PowerSeries R} (N : ℕ)
    (huv : ∀ k < N, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ k < N, PowerSeries.coeff k (compEven c u) = PowerSeries.coeff k (compEven c v) := by
  intro k hk
  simp only [compEven, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeff_pow_congr_lt N huv r k hk]

lemma coeff_compOdd_congr_lt (c : ℕ → R) {u v : PowerSeries R} (N : ℕ)
    (huv : ∀ k < N, PowerSeries.coeff k u = PowerSeries.coeff k v) :
    ∀ k < N, PowerSeries.coeff k (compOdd c u) = PowerSeries.coeff k (compOdd c v) := by
  intro k hk
  simp only [compOdd, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeff_pow_congr_lt N huv r k hk]

/-- Constructive coefficient recursion for `u(x)` solving the Master Equation:
`u = X * (A^o(u) + B^o(u)) * u + X^2 * (A^e(u) * B^e(u) - A^o(u) * B^o(u) * u)`. -/
def uCoeff (a b : ℕ → R) : ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => 0
    | 1 => 0
    | m + 2 =>
      let uTrunc := truncPS (m + 2) rec
      PowerSeries.coeff (m + 1) ((compOdd a uTrunc + compOdd b uTrunc) * uTrunc) +
      PowerSeries.coeff m (compEven a uTrunc * compEven b uTrunc -
        compOdd a uTrunc * compOdd b uTrunc * uTrunc)

def uSeries (a b : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (uCoeff a b)

lemma uCoeff_zero (a b : ℕ → R) : uCoeff a b 0 = 0 := by
  rw [uCoeff, WellFounded.fix_eq]

lemma uCoeff_one (a b : ℕ → R) : uCoeff a b 1 = 0 := by
  rw [uCoeff, WellFounded.fix_eq]

lemma uSeries_coeff_zero (a b : ℕ → R) : PowerSeries.coeff 0 (uSeries a b) = 0 := by
  simp [uSeries, uCoeff_zero]

lemma uSeries_coeff_one (a b : ℕ → R) : PowerSeries.coeff 1 (uSeries a b) = 0 := by
  simp [uSeries, uCoeff_one]

/-- `uSeries a b` satisfies the Master Equation exactly! -/
theorem uSeries_master_eq (a b : ℕ → R) :
    uSeries a b =
      PowerSeries.X * ((compOdd a (uSeries a b) + compOdd b (uSeries a b)) * uSeries a b) +
      PowerSeries.X ^ 2 * (compEven a (uSeries a b) * compEven b (uSeries a b) -
        compOdd a (uSeries a b) * compOdd b (uSeries a b) * uSeries a b) := by
  set u := uSeries a b
  ext n
  cases n with
  | zero =>
    rw [uSeries_coeff_zero, map_add, coeff_X_mul_zero, coeff_X_sq_mul_zero, add_zero]
  | succ n' =>
    cases n' with
    | zero =>
      rw [uSeries_coeff_one, map_add, coeff_X_mul_succ, coeff_X_sq_mul_one, add_zero]
      rw [PowerSeries.coeff_mul]
      simp [u, uSeries_coeff_zero]
    | succ m =>
      rw [map_add, coeff_X_mul_succ, coeff_X_sq_mul_add_two]
      rw [show PowerSeries.coeff (m + 2) u = uCoeff a b (m + 2) from PowerSeries.coeff_mk _ _]
      rw [uCoeff, WellFounded.fix_eq]
      dsimp only
      set uT := truncPS (m + 2) (fun k _ => uCoeff a b k)
      change PowerSeries.coeff (m + 1) ((compOdd a uT + compOdd b uT) * uT) +
        PowerSeries.coeff m (compEven a uT * compEven b uT - compOdd a uT * compOdd b uT * uT) = _
      have hagree : ∀ k < m + 2, PowerSeries.coeff k uT = PowerSeries.coeff k u := by
        intro k hk
        simp only [uT, truncPS, u, uSeries, PowerSeries.coeff_mk, dif_pos hk]
      have h1 : PowerSeries.coeff (m + 1) ((compOdd a uT + compOdd b uT) * uT) =
          PowerSeries.coeff (m + 1) ((compOdd a u + compOdd b u) * u) := by
        apply coeff_mul_congr_lt (m + 2) _ hagree (m + 1) (by omega)
        intro k hk
        rw [map_add, map_add,
            coeff_compOdd_congr_lt a (m + 2) hagree k hk,
            coeff_compOdd_congr_lt b (m + 2) hagree k hk]
      have h2 : PowerSeries.coeff m (compEven a uT * compEven b uT -
            compOdd a uT * compOdd b uT * uT) =
          PowerSeries.coeff m (compEven a u * compEven b u -
            compOdd a u * compOdd b u * u) := by
        rw [map_sub, map_sub]
        congr 1
        · exact coeff_mul_congr_lt (m + 2)
            (coeff_compEven_congr_lt a (m + 2) hagree)
            (coeff_compEven_congr_lt b (m + 2) hagree) m (by omega)
        · exact coeff_mul_congr_lt (m + 2)
            (coeff_mul_congr_lt (m + 2)
              (coeff_compOdd_congr_lt a (m + 2) hagree)
              (coeff_compOdd_congr_lt b (m + 2) hagree))
            hagree m (by omega)
      rw [h1, h2]

/-- Leading coefficient `[x^2] u(x) = a 0 * b 0`. -/
theorem uSeries_coeff_two (a b : ℕ → R) :
    PowerSeries.coeff 2 (uSeries a b) = a 0 * b 0 := by
  have hm := congrArg (PowerSeries.coeff 2) (uSeries_master_eq a b)
  rw [map_add, coeff_X_mul_succ, coeff_X_sq_mul_add_two] at hm
  rw [hm]
  have h1 : PowerSeries.coeff 1 ((compOdd a (uSeries a b) + compOdd b (uSeries a b)) * uSeries a b) = 0 := by
    rw [PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, uSeries_coeff_zero, uSeries_coeff_one]
  rw [h1, zero_add, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  simp [compEven, uSeries_coeff_zero]

/-- Constructive coefficient recursion for `f1(x)` solving
`f1 = X * compEven a u + X * f1 * compOdd a u`. -/
def f1Coeff (a b : ℕ → R) : ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => 0
    | m + 1 =>
      let u := uSeries a b
      let f1T := truncPS (m + 1) rec
      PowerSeries.coeff m (compEven a u + f1T * compOdd a u)

def f1Series (a b : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (f1Coeff a b)

lemma f1Series_coeff_zero (a b : ℕ → R) : PowerSeries.coeff 0 (f1Series a b) = 0 := by
  simp only [f1Series, PowerSeries.coeff_mk]
  rw [f1Coeff, WellFounded.fix_eq]

/-- `f1Series a b` satisfies `(E1)`. -/
theorem f1Series_eq (a b : ℕ → R) :
    f1Series a b = PowerSeries.X * (compEven a (uSeries a b) + f1Series a b * compOdd a (uSeries a b)) := by
  ext n
  cases n with
  | zero =>
    rw [f1Series_coeff_zero, coeff_X_mul_zero]
  | succ m =>
    rw [coeff_X_mul_succ]
    rw [show PowerSeries.coeff (m + 1) (f1Series a b) = f1Coeff a b (m + 1) from PowerSeries.coeff_mk _ _]
    rw [f1Coeff, WellFounded.fix_eq]
    dsimp only
    rw [map_add, map_add]
    congr 1
    set f1T := truncPS (m + 1) (fun k _ => f1Coeff a b k)
    change PowerSeries.coeff m (f1T * compOdd a (uSeries a b)) = _
    have hagree : ∀ k < m + 1, PowerSeries.coeff k f1T = PowerSeries.coeff k (f1Series a b) := by
      intro k hk
      simp only [f1T, truncPS, f1Series, PowerSeries.coeff_mk, dif_pos hk]
    exact coeff_mul_congr_lt (m + 1) hagree (fun _ _ => rfl) m (by omega)

theorem f1Series_coeff_one (a b : ℕ → R) : PowerSeries.coeff 1 (f1Series a b) = a 0 := by
  have h := congrArg (PowerSeries.coeff 1) (f1Series_eq a b)
  rw [coeff_X_mul_succ, map_add, PowerSeries.coeff_mul] at h
  simp [compEven, f1Series_coeff_zero] at h
  exact h

/-- `uSeries a b` and `f1Series a b` satisfy `(E2)` automatically! -/
theorem uSeries_eq_E2 (a b : ℕ → R) :
    uSeries a b = PowerSeries.X * (f1Series a b * compEven b (uSeries a b) + uSeries a b * compOdd b (uSeries a b)) := by
  set u := uSeries a b
  set f1 := f1Series a b
  set D := u - PowerSeries.X * (f1 * compEven b u + u * compOdd b u)
  have h1 : (1 - PowerSeries.X * compOdd a u) * f1 = PowerSeries.X * compEven a u := by
    have hf : f1 = PowerSeries.X * (compEven a u + f1 * compOdd a u) := f1Series_eq a b
    calc (1 - PowerSeries.X * compOdd a u) * f1
        = f1 - PowerSeries.X * (f1 * compOdd a u) := by ring
      _ = PowerSeries.X * (compEven a u + f1 * compOdd a u) - PowerSeries.X * (f1 * compOdd a u) := by
          nth_rw 1 [hf]
      _ = PowerSeries.X * compEven a u := by ring
  have hprod : (1 - PowerSeries.X * compOdd a u) * D = 0 := by
    have hm : u = PowerSeries.X * ((compOdd a u + compOdd b u) * u) +
        PowerSeries.X ^ 2 * (compEven a u * compEven b u - compOdd a u * compOdd b u * u) :=
      uSeries_master_eq a b
    calc (1 - PowerSeries.X * compOdd a u) * D
        = (1 - PowerSeries.X * compOdd a u) * u
          - PowerSeries.X * ((1 - PowerSeries.X * compOdd a u) * f1) * compEven b u
          - (1 - PowerSeries.X * compOdd a u) * (PowerSeries.X * u * compOdd b u) := by
            simp only [D]; ring
      _ = (1 - PowerSeries.X * compOdd a u) * u
          - PowerSeries.X * (PowerSeries.X * compEven a u) * compEven b u
          - (1 - PowerSeries.X * compOdd a u) * (PowerSeries.X * u * compOdd b u) := by
            rw [h1]
      _ = u - (PowerSeries.X * ((compOdd a u + compOdd b u) * u) +
            PowerSeries.X ^ 2 * (compEven a u * compEven b u -
              compOdd a u * compOdd b u * u)) := by ring
      _ = 0 := by rw [← hm, sub_self]
  have hD : D = 0 := by
    ext n
    rw [map_zero]
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h0 := congrArg (PowerSeries.coeff n) hprod
      rw [map_zero, PowerSeries.coeff_mul] at h0
      rw [Finset.sum_eq_single (0, n)] at h0
      · have hc0 : PowerSeries.coeff 0 (1 - PowerSeries.X * compOdd a u) = 1 := by
          rw [map_sub, PowerSeries.coeff_one, if_pos rfl, coeff_X_mul_zero, sub_zero]
        rw [hc0, one_mul] at h0
        exact h0
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have hp2 : p.2 < n := by
          by_contra hge
          push Not at hge
          have h1' : p.1 = 0 := by omega
          have h2' : p.2 = n := by omega
          exact hne (Prod.ext h1' h2')
        rw [ih p.2 hp2, mul_zero]
      · intro h
        exfalso; apply h; rw [Finset.mem_antidiagonal]; omega
  exact sub_eq_zero.mp hD

/-- Constructive coefficient recursion for `g(x)` solving
`g = C t00 + X * g * (compEven z u + f1 * compOdd z u)`. -/
def gCoeff (t00 : R) (z a b : ℕ → R) : ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    match n with
    | 0 => t00
    | m + 1 =>
      let u := uSeries a b
      let f1 := f1Series a b
      let gT := truncPS (m + 1) rec
      PowerSeries.coeff m (gT * (compEven z u + f1 * compOdd z u))

def gSeries (t00 : R) (z a b : ℕ → R) : PowerSeries R :=
  PowerSeries.mk (gCoeff t00 z a b)

lemma gSeries_coeff_zero (t00 : R) (z a b : ℕ → R) :
    PowerSeries.coeff 0 (gSeries t00 z a b) = t00 := by
  simp only [gSeries, PowerSeries.coeff_mk]
  rw [gCoeff, WellFounded.fix_eq]

/-- `gSeries t00 z a b` satisfies `(E0)`. -/
theorem gSeries_eq (t00 : R) (z a b : ℕ → R) :
    gSeries t00 z a b =
      PowerSeries.C t00 +
      PowerSeries.X * gSeries t00 z a b *
        (compEven z (uSeries a b) + f1Series a b * compOdd z (uSeries a b)) := by
  set u := uSeries a b
  set f1 := f1Series a b
  set g := gSeries t00 z a b
  ext n
  cases n with
  | zero =>
    rw [gSeries_coeff_zero, map_add, PowerSeries.coeff_C, if_pos rfl, mul_assoc,
        coeff_X_mul_zero, add_zero]
  | succ m =>
    rw [map_add, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero m), zero_add, mul_assoc,
        coeff_X_mul_succ]
    rw [show PowerSeries.coeff (m + 1) g = gCoeff t00 z a b (m + 1) from PowerSeries.coeff_mk _ _]
    rw [gCoeff, WellFounded.fix_eq]
    dsimp only
    set gT := truncPS (m + 1) (fun k _ => gCoeff t00 z a b k)
    change PowerSeries.coeff m (gT * (compEven z u + f1 * compOdd z u)) = _
    have hagree : ∀ k < m + 1, PowerSeries.coeff k gT = PowerSeries.coeff k g := by
      intro k hk
      simp only [gT, truncPS, g, gSeries, PowerSeries.coeff_mk, dif_pos hk]
    exact coeff_mul_congr_lt (m + 1) hagree (fun _ _ => rfl) m (by omega)

end ConstructiveSolution

section MainTheorems

variable {R : Type*} [CommRing R]

/-- **Theorem 1 (Generalized Sprugnoli Representation)**:
Every lower-triangular matrix `M` over an integral domain `R` with nonzero diagonal
and two-striped production matrix `twoStripedProd z a b` is the generalized Sprugnoli
array `(gSeries (M 0 0) z a b, f1Series a b, uSeries a b)`. -/
theorem genSprugnoli_of_twoStriped [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0) :
    IsGenSprugnoli M (gSeries (M 0 0) z a b) (f1Series a b) (uSeries a b) := by
  obtain ⟨ht0, ha0, hb0⟩ := nonzero_params_of_diag_ne_zero hM_prod hdiag
  set g := gSeries (M 0 0) z a b
  set f1 := f1Series a b
  set u := uSeries a b
  have hM'_lt : IsLowerTriangular (genSprugnoliMatrix g f1 u) :=
    genSprugnoliMatrix_lowerTriangular (f1Series_coeff_zero a b)
      (uSeries_coeff_zero a b) (uSeries_coeff_one a b)
  have hM'_prod : HasProductionMatrix (genSprugnoliMatrix g f1 u) (twoStripedProd z a b) :=
    genSprugnoli_hasProduction (f1Series_coeff_zero a b)
      (uSeries_coeff_zero a b) (uSeries_coeff_one a b)
      (gSeries_eq (M 0 0) z a b) (f1Series_eq a b) (uSeries_eq_E2 a b)
  have h00 : M 0 0 = genSprugnoliMatrix g f1 u 0 0 := by
    rw [genSprugnoliMatrix_zero_zero, gSeries_coeff_zero]
  have hMeq : M = genSprugnoliMatrix g f1 u :=
    matrix_eq_of_production hM_lt hM'_lt hM_prod hM'_prod h00
  have heven : ∀ m, colGF M (2 * m) = g * u ^ m := fun m => by
    rw [hMeq, colGF_genSprugnoliMatrix_even]
  have hodd : ∀ m, colGF M (2 * m + 1) = g * f1 * u ^ m := fun m => by
    rw [hMeq, colGF_genSprugnoliMatrix_odd]
  refine ⟨?_, f1Series_coeff_zero a b, ?_, uSeries_coeff_zero a b, uSeries_coeff_one a b, ?_,
    heven, hodd⟩
  · rw [gSeries_coeff_zero]; exact ht0
  · rw [f1Series_coeff_one]; exact ha0
  · rw [uSeries_coeff_two]; exact mul_ne_zero ha0 hb0

/-- **Theorem 2 (Parity Sufficiency for `u`)**:
If `A(x) + B(x)` is even (`∀ r, a (2*r+1) + b (2*r+1) = 0`), then `uSeries a b` is even. -/
theorem uSeries_even_of_parity {a b : ℕ → R}
    (hpar : ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) :
    IsEvenSeries (uSeries a b) := by
  have hsum_zero : compOdd a (uSeries a b) + compOdd b (uSeries a b) = 0 := by
    ext n
    simp only [map_add, map_zero, compOdd, PowerSeries.coeff_mk]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    rw [← add_mul, hpar r, zero_mul]
  have hmaster : uSeries a b = PowerSeries.X ^ 2 * (compEven a (uSeries a b) * compEven b (uSeries a b) -
      compOdd a (uSeries a b) * compOdd b (uSeries a b) * uSeries a b) := by
    have hm := uSeries_master_eq a b
    rw [hsum_zero, zero_mul, mul_zero, zero_add] at hm
    exact hm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact uSeries_coeff_one a b
    | succ k' =>
      have h2k : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
      rw [h2k]
      conv_lhs => rw [hmaster]
      rw [coeff_X_sq_mul_add_two]
      set u := uSeries a b
      set v : PowerSeries R := PowerSeries.mk (fun n => if n % 2 = 0 then PowerSeries.coeff n u else 0)
      have hv_even : IsEvenSeries v := by
        intro j
        simp [v]
      have hagree : ∀ n < 2 * k' + 2, PowerSeries.coeff n u = PowerSeries.coeff n v := by
        intro n hn
        rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hmod : n % 2 = 0 := by omega
          simp [v, hmod]
        · have hjk : j < k' + 1 := by omega
          simp [v, hj, ih j hjk]
      have hsub : PowerSeries.coeff (2 * k' + 1)
            (compEven a u * compEven b u - compOdd a u * compOdd b u * u) =
          PowerSeries.coeff (2 * k' + 1)
            (compEven a v * compEven b v - compOdd a v * compOdd b v * v) := by
        rw [map_sub, map_sub]
        congr 1
        · exact coeff_mul_congr_lt (2 * k' + 2)
            (coeff_compEven_congr_lt a (2 * k' + 2) hagree)
            (coeff_compEven_congr_lt b (2 * k' + 2) hagree) (2 * k' + 1) (by omega)
        · exact coeff_mul_congr_lt (2 * k' + 2)
            (coeff_mul_congr_lt (2 * k' + 2)
              (coeff_compOdd_congr_lt a (2 * k' + 2) hagree)
              (coeff_compOdd_congr_lt b (2 * k' + 2) hagree))
            hagree (2 * k' + 1) (by omega)
      rw [hsub]
      exact isEvenSeries_sub
        (isEvenSeries_mul (isEvenSeries_compEven a hv_even) (isEvenSeries_compEven b hv_even))
        (isEvenSeries_mul (isEvenSeries_mul (isEvenSeries_compOdd a hv_even)
          (isEvenSeries_compOdd b hv_even)) hv_even) k'

/-- **Theorem 3 (Resolution of Barry's Conjecture 38 — Sufficiency)**:
If a lower-triangular matrix `M` over an integral domain `R` with nonzero diagonal has a
two-striped production matrix `P(z, a, b)` with `A(x) + B(x)` even, then `M` is a
Sprugnoli matrix `(g, f1, f2)`. -/
theorem conjecture_38 [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0)
    (hpar : ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) :
    ∃ g f1 f2, IsSprugnoli M g f1 f2 := by
  refine ⟨gSeries (M 0 0) z a b, f1Series a b, ?_⟩
  rw [isSprugnoli_iff_genSprugnoli_even]
  exact ⟨uSeries a b, genSprugnoli_of_twoStriped hM_lt hM_prod hdiag,
    uSeries_even_of_parity hpar⟩

/-- Uniqueness of the representation `(g, f1, u)` for a generalized Sprugnoli matrix over a domain. -/
lemma genSprugnoli_unique_u [IsDomain R] {M : ℕ → ℕ → R} {g f1 u g' f1' u' : PowerSeries R}
    (h1 : IsGenSprugnoli M g f1 u) (h2 : IsGenSprugnoli M g' f1' u') :
    g = g' ∧ f1 = f1' ∧ u = u' := by
  obtain ⟨hg0, _, _, _, _, _, he1, ho1⟩ := h1
  obtain ⟨_, _, _, _, _, _, he2, ho2⟩ := h2
  have hg : g = g' := by
    have h0 := (he1 0).symm.trans (he2 0)
    simpa using h0
  have hg_ne : g ≠ 0 := by
    intro h; rw [h, map_zero] at hg0; exact hg0 rfl
  have hf1 : f1 = f1' := by
    have h0 := (ho1 0).symm.trans (ho2 0)
    simp only [pow_zero, mul_one, ← hg] at h0
    exact mul_left_cancel₀ hg_ne h0
  have hu : u = u' := by
    have h1' := (he1 1).symm.trans (he2 1)
    simp only [pow_one, ← hg] at h1'
    exact mul_left_cancel₀ hg_ne h1'
  exact ⟨hg, hf1, hu⟩

/-- **Theorem 4 (Sharpness / Exact First-Obstruction Formula)**:
If `a(2r+1) + b(2r+1) = 0` for all `r < r0`, then `uSeries a b` has zero odd coefficients
up to `2*r0 + 1`, and its `(2*r0 + 3)`-th coefficient equals
`(a 0 * b 0)^(r0 + 1) * (a (2*r0 + 1) + b (2*r0 + 1))`. -/
theorem first_odd_obstruction {a b : ℕ → R} (r0 : ℕ)
    (hvan : ∀ r < r0, a (2 * r + 1) + b (2 * r + 1) = 0) :
    (∀ r ≤ r0, PowerSeries.coeff (2 * r + 1) (uSeries a b) = 0) ∧
    PowerSeries.coeff (2 * r0 + 3) (uSeries a b) =
      (a 0 * b 0) ^ (r0 + 1) * (a (2 * r0 + 1) + b (2 * r0 + 1)) := by
  set u := uSeries a b
  have hu0 : PowerSeries.coeff 0 u = 0 := uSeries_coeff_zero a b
  have hu1 : PowerSeries.coeff 1 u = 0 := uSeries_coeff_one a b
  have hu2 : PowerSeries.coeff 2 u = a 0 * b 0 := uSeries_coeff_two a b
  have hfirst_lt : ∀ n < 2 * r0 + 2,
      PowerSeries.coeff n ((compOdd a u + compOdd b u) * u) = 0 := by
    intro n hn
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 < 2
    · interval_cases p.2
      · rw [hu0, mul_zero]
      · rw [hu1, mul_zero]
    · have hp1 : p.1 < 2 * r0 := by omega
      have hc : PowerSeries.coeff p.1 (compOdd a u + compOdd b u) = 0 := by
        simp only [map_add, compOdd, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro r _
        rw [← add_mul]
        by_cases hr : r < r0
        · rw [hvan r hr, zero_mul]
        · rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 r p.1 (by omega), mul_zero]
      rw [hc, zero_mul]
  have hodd_van : ∀ r ≤ r0, PowerSeries.coeff (2 * r + 1) u = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      cases r with
      | zero => exact hu1
      | succ r' =>
        have h2r : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by omega
        rw [h2r]
        have hm := congrArg (PowerSeries.coeff ((2 * r' + 1) + 2)) (uSeries_master_eq a b)
        rw [map_add, coeff_X_mul_succ, coeff_X_sq_mul_add_two] at hm
        rw [hm, hfirst_lt (2 * r' + 2) (by omega), zero_add]
        set v : PowerSeries R := PowerSeries.mk (fun n => if n % 2 = 0 then PowerSeries.coeff n u else 0)
        have hv_even : IsEvenSeries v := by
          intro j
          simp [v]
        have hagree : ∀ n < 2 * r' + 2, PowerSeries.coeff n u = PowerSeries.coeff n v := by
          intro n hn
          rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
          · have hmod : n % 2 = 0 := by omega
            simp [v, hmod]
          · have hjr : j < r' + 1 := by omega
            simp [v, hj, ih j hjr (by omega)]
        have hsub : PowerSeries.coeff (2 * r' + 1)
              (compEven a u * compEven b u - compOdd a u * compOdd b u * u) =
            PowerSeries.coeff (2 * r' + 1)
              (compEven a v * compEven b v - compOdd a v * compOdd b v * v) := by
          rw [map_sub, map_sub]
          congr 1
          · exact coeff_mul_congr_lt (2 * r' + 2)
              (coeff_compEven_congr_lt a (2 * r' + 2) hagree)
              (coeff_compEven_congr_lt b (2 * r' + 2) hagree) (2 * r' + 1) (by omega)
          · exact coeff_mul_congr_lt (2 * r' + 2)
              (coeff_mul_congr_lt (2 * r' + 2)
                (coeff_compOdd_congr_lt a (2 * r' + 2) hagree)
                (coeff_compOdd_congr_lt b (2 * r' + 2) hagree))
              hagree (2 * r' + 1) (by omega)
        rw [hsub]
        exact isEvenSeries_sub
          (isEvenSeries_mul (isEvenSeries_compEven a hv_even) (isEvenSeries_compEven b hv_even))
          (isEvenSeries_mul (isEvenSeries_mul (isEvenSeries_compOdd a hv_even)
            (isEvenSeries_compOdd b hv_even)) hv_even) r'
  refine ⟨hodd_van, ?_⟩
  have h2r0 : 2 * r0 + 3 = (2 * r0 + 1) + 2 := by omega
  rw [h2r0]
  have hm := congrArg (PowerSeries.coeff ((2 * r0 + 1) + 2)) (uSeries_master_eq a b)
  rw [map_add, coeff_X_mul_succ, coeff_X_sq_mul_add_two] at hm
  rw [hm]
  have hsec : PowerSeries.coeff (2 * r0 + 1)
      (compEven a u * compEven b u - compOdd a u * compOdd b u * u) = 0 := by
    set v : PowerSeries R := PowerSeries.mk (fun n => if n % 2 = 0 then PowerSeries.coeff n u else 0)
    have hv_even : IsEvenSeries v := by
      intro j
      simp [v]
    have hagree : ∀ n < 2 * r0 + 2, PowerSeries.coeff n u = PowerSeries.coeff n v := by
      intro n hn
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hmod : n % 2 = 0 := by omega
        simp [v, hmod]
      · simp [v, hj, hodd_van j (by omega)]
    have hsub : PowerSeries.coeff (2 * r0 + 1)
          (compEven a u * compEven b u - compOdd a u * compOdd b u * u) =
        PowerSeries.coeff (2 * r0 + 1)
          (compEven a v * compEven b v - compOdd a v * compOdd b v * v) := by
      rw [map_sub, map_sub]
      congr 1
      · exact coeff_mul_congr_lt (2 * r0 + 2)
          (coeff_compEven_congr_lt a (2 * r0 + 2) hagree)
          (coeff_compEven_congr_lt b (2 * r0 + 2) hagree) (2 * r0 + 1) (by omega)
      · exact coeff_mul_congr_lt (2 * r0 + 2)
          (coeff_mul_congr_lt (2 * r0 + 2)
            (coeff_compOdd_congr_lt a (2 * r0 + 2) hagree)
            (coeff_compOdd_congr_lt b (2 * r0 + 2) hagree))
          hagree (2 * r0 + 1) (by omega)
    rw [hsub]
    exact isEvenSeries_sub
      (isEvenSeries_mul (isEvenSeries_compEven a hv_even) (isEvenSeries_compEven b hv_even))
      (isEvenSeries_mul (isEvenSeries_mul (isEvenSeries_compOdd a hv_even)
        (isEvenSeries_compOdd b hv_even)) hv_even) r0
  rw [hsec, add_zero]
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (2 * r0, 2)]
  · have hc : PowerSeries.coeff (2 * r0) (compOdd a u + compOdd b u) =
        (a (2 * r0 + 1) + b (2 * r0 + 1)) * (a 0 * b 0) ^ r0 := by
      simp only [map_add, compOdd, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single r0]
      · rw [← add_mul, coeff_two_mul_pow hu0 hu1 r0, hu2]
      · intro r _ hne
        rw [← add_mul]
        by_cases hr : r < r0
        · rw [hvan r hr, zero_mul]
        · rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 r (2 * r0) (by omega), mul_zero]
      · intro h
        exfalso; apply h; rw [Finset.mem_range]; omega
    rw [hc, hu2, pow_succ]
    ring
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 < 2
    · interval_cases p.2
      · rw [hu0, mul_zero]
      · rw [hu1, mul_zero]
    · have hp1 : p.1 < 2 * r0 := by
        by_contra hge
        push Not at hge
        have h2 : p.2 = 2 := by omega
        have h1 : p.1 = 2 * r0 := by omega
        exact hne (Prod.ext h1 h2)
      have hc : PowerSeries.coeff p.1 (compOdd a u + compOdd b u) = 0 := by
        simp only [map_add, compOdd, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro r _
        rw [← add_mul]
        by_cases hr : r < r0
        · rw [hvan r hr, zero_mul]
        · rw [coeff_pow_eq_zero_of_lt_two_mul hu0 hu1 r p.1 (by omega), mul_zero]
      rw [hc, zero_mul]
  · intro h
    exfalso; apply h; rw [Finset.mem_antidiagonal]

/-- **Theorem 5 (Characteristic-Free Necessity of Parity)**:
If a Sprugnoli matrix `(g, f1, f2)` over an integral domain `R` has two-striped production
matrix `twoStripedProd z a b`, then `A(x) + B(x)` is even (even in characteristic 2!). -/
theorem sprugnoli_parity_necessity [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    {g f1 f2 : PowerSeries R}
    (hSp : IsSprugnoli M g f1 f2)
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0) :
    ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0 := by
  obtain ⟨_, ha0, hb0⟩ := nonzero_params_of_diag_ne_zero hM_prod hdiag
  have hgen1 : IsGenSprugnoli M (gSeries (M 0 0) z a b) (f1Series a b) (uSeries a b) :=
    genSprugnoli_of_twoStriped hM_lt hM_prod hdiag
  have hgen2 : ∃ u, IsGenSprugnoli M g f1 u ∧ IsEvenSeries u :=
    isSprugnoli_iff_genSprugnoli_even.mp ⟨f2, hSp⟩
  obtain ⟨u, hu_gen, hu_even⟩ := hgen2
  have hu_eq : uSeries a b = u := (genSprugnoli_unique_u hgen1 hu_gen).2.2
  have huS_even : IsEvenSeries (uSeries a b) := by rw [hu_eq]; exact hu_even
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hobs := (first_odd_obstruction (a := a) (b := b) r ih).2
    have hzero : PowerSeries.coeff (2 * r + 3) (uSeries a b) = 0 := huS_even (r + 1)
    rw [hzero] at hobs
    have hpow_ne : (a 0 * b 0) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (mul_ne_zero ha0 hb0)
    rcases mul_eq_zero.mp hobs.symm with h1 | h2
    · exact absurd h1 hpow_ne
    · exact h2

/-- **Theorem 6 (Complete Necessary and Sufficient Characterization)**:
A lower-triangular matrix `M` over an integral domain `R` with nonzero diagonal and
two-striped production matrix `P(z, a, b)` is a Sprugnoli matrix **if and only if**
`A(x) + B(x)` is even. -/
theorem sprugnoli_iff_twoStriped_even [IsDomain R] {M : ℕ → ℕ → R} {z a b : ℕ → R}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0) :
    (∃ g f1 f2, IsSprugnoli M g f1 f2) ↔ (∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) := by
  constructor
  · rintro ⟨g, f1, f2, hSp⟩
    exact sprugnoli_parity_necessity hSp hM_lt hM_prod hdiag
  · exact conjecture_38 hM_lt hM_prod hdiag

/-- **Corollary 7 (Automatic Integrality over `ℤ`)**:
If an integer lower-triangular matrix `M : ℕ → ℕ → ℤ` has nonzero diagonal
and an integer two-striped production matrix `P(z, a, b)` with `A + B` even, then its
Sprugnoli generating series `(g, f1, f2)` all lie in `ℤ[[x]]`. -/
theorem integer_sprugnoli_of_twoStriped {M : ℕ → ℕ → ℤ} {z a b : ℕ → ℤ}
    (hM_lt : IsLowerTriangular M)
    (hM_prod : HasProductionMatrix M (twoStripedProd z a b))
    (hdiag : ∀ n, M n n ≠ 0)
    (hpar : ∀ r, a (2 * r + 1) + b (2 * r + 1) = 0) :
    ∃ g f1 f2 : PowerSeries ℤ, IsSprugnoli M g f1 f2 :=
  conjecture_38 hM_lt hM_prod hdiag hpar

/-- **Corollary 8 (Barry's Example 37 — Orthogonal Polynomials on Two Intervals / A055879)**:
The two-striped production matrix with `Z(x) = 1 + x`, `A(x) = 1 - x + x^2`,
`B(x) = 1 + x + x^2` satisfies the parity condition and generates a genuine integer
Sprugnoli matrix. -/
def ex37Z : ℕ → ℤ | 0 => 1 | 1 => 1 | _ => 0
def ex37A : ℕ → ℤ | 0 => 1 | 1 => -1 | 2 => 1 | _ => 0
def ex37B : ℕ → ℤ | 0 => 1 | 1 => 1 | 2 => 1 | _ => 0

lemma ex37_parity : ∀ r, ex37A (2 * r + 1) + ex37B (2 * r + 1) = 0 := by
  intro r
  cases r with
  | zero => decide
  | succ r' =>
    simp [ex37A, ex37B]

theorem barry_example_37_sprugnoli :
    ∃ g f1 f2 : PowerSeries ℤ,
      IsSprugnoli (genSprugnoliMatrix (gSeries 1 ex37Z ex37A ex37B)
        (f1Series ex37A ex37B) (uSeries ex37A ex37B)) g f1 f2 := by
  refine ⟨gSeries 1 ex37Z ex37A ex37B, f1Series ex37A ex37B, ?_⟩
  rw [isSprugnoli_iff_genSprugnoli_even]
  refine ⟨uSeries ex37A ex37B, ?_, uSeries_even_of_parity ex37_parity⟩
  refine ⟨?_, f1Series_coeff_zero _ _, ?_, uSeries_coeff_zero _ _, uSeries_coeff_one _ _, ?_, ?_, ?_⟩
  · simp [gSeries_coeff_zero]
  · simp [f1Series_coeff_one, ex37A]
  · simp [uSeries_coeff_two, ex37A, ex37B]
  · intro m; exact colGF_genSprugnoliMatrix_even _ _ _ m
  · intro m; exact colGF_genSprugnoliMatrix_odd _ _ _ m

end MainTheorems

end

end SprugnoliProductionMatrix
