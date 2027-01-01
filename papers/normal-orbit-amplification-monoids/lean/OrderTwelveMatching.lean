import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace NormalOrbitMonoids.OrderTwelve

/-- Exact 4x4 reduced Gram matrix `K` from Section 1 of the order-twelve supplement. -/
def K12 : Fin 4 → Fin 4 → ℚ
  | 0, 0 => 20631 / 14161
  | 0, 1 => 195 / 833
  | 0, 2 => 1677 / 28322
  | 0, 3 => 5 / 3332
  | 1, 0 => 195 / 833
  | 1, 1 => -2262 / 245
  | 1, 2 => 2301 / 1666
  | 1, 3 => 1 / 196
  | 2, 0 => 1677 / 28322
  | 2, 1 => 2301 / 1666
  | 2, 2 => 20631 / 14161
  | 2, 3 => -25 / 6664
  | 3, 0 => 5 / 3332
  | 3, 1 => 1 / 196
  | 3, 2 => -25 / 6664
  | 3, 3 => 3865 / 30576

def lam12 : ℚ := K12 3 3
def b12 : Fin 3 → ℚ
  | 0 => 9231
  | 1 => 396
  | 2 => 1564

def kappa12 : ℚ := 4629122784 / 5411

def q12 : Fin 3 → ℚ
  | 0 => -84708 / 773
  | 1 => -61776 / 3865
  | 2 => 35880 / 773

def K12Reduced (i j : Fin 3) : ℚ :=
  K12 i.castSucc j.castSucc - K12 i.castSucc 3 * K12 3 j.castSucc / lam12

theorem lam12_pos : 0 < lam12 := by
  unfold lam12 K12; norm_num

theorem kappa12_pos : 0 < kappa12 := by
  unfold kappa12; norm_num

theorem q12_exact (i : Fin 3) :
    q12 i = -(K12 i.castSucc 3 * b12 i) / lam12 := by
  fin_cases i <;> simp [q12, K12, b12, lam12] <;> norm_num

theorem K12Reduced_offdiag_kappa (i j : Fin 3) (hij : i ≠ j) :
    K12Reduced i j * b12 i * b12 j = kappa12 := by
  fin_cases i <;> fin_cases j <;> simp_all [K12Reduced, K12, b12, lam12, kappa12] <;> norm_num

/-- Exact integer coordinates for the 4-cycle lists and cleared-denominator color (`3865 * w`). -/
def x12z : Fin 4 → ℤ
  | 0 => -4 | 1 => 1 | 2 => 4 | 3 => -1

def y12z : Fin 4 → ℤ
  | 0 => 5 | 1 => 3 | 2 => -5 | 3 => -3

def z12z : Fin 4 → ℤ
  | 0 => -1 | 1 => -4 | 2 => 1 | 3 => 4

def w12Num : Fin 4 → ℤ
  | 0 => -8141640
  | 1 => 1890876
  | 2 => -7153224
  | 3 => 902460

def color12Num (x y z : ℤ) : ℤ :=
  -423540 * x ^ 2 - 61776 * y ^ 2 + 179400 * z ^ 2

/-- Rational 4-cycle spectral lists `x, y, z, w` from Section 2 of the order-twelve supplement. -/
def x12 (i : Fin 4) : ℚ := (x12z i : ℚ)
def y12 (j : Fin 4) : ℚ := (y12z j : ℚ)
def z12 (k : Fin 4) : ℚ := (z12z k : ℚ)
def w12 (l : Fin 4) : ℚ := (w12Num l : ℚ) / 3865

theorem w12_values :
    w12 0 = -1628328 / 773 ∧ w12 1 = 1890876 / 3865 ∧
    w12 2 = -7153224 / 3865 ∧ w12 3 = 180492 / 773 := by
  unfold w12 w12Num; norm_num

def color12 (x y z : ℚ) : ℚ :=
  q12 0 * x ^ 2 + q12 1 * y ^ 2 + q12 2 * z ^ 2

def isAllowed12 (i j k l : Fin 4) : Prop :=
  x12 i + y12 j + z12 k = 0 ∧ color12 (x12 i) (y12 j) (z12 k) = w12 l

private theorem isAllowed12_iff_int (i j k l : Fin 4) :
    isAllowed12 i j k l ↔
      x12z i + y12z j + z12z k = 0 ∧ color12Num (x12z i) (y12z j) (z12z k) = w12Num l := by
  unfold isAllowed12 x12 y12 z12 w12 color12 q12 color12Num
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    have h2' : ((color12Num (x12z i) (y12z j) (z12z k) : ℚ)) = (w12Num l : ℚ) := by
      unfold color12Num
      push_cast
      linarith
    exact_mod_cast h2'
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    have h2' : ((color12Num (x12z i) (y12z j) (z12z k) : ℚ)) = (w12Num l : ℚ) := by
      exact_mod_cast h2
    unfold color12Num at h2'
    push_cast at h2'
    linarith

theorem x12_injective : Function.Injective x12 := by
  intro i j h
  have : x12z i = x12z j := by unfold x12 at h; exact_mod_cast h
  clear h; revert i j this; decide

theorem y12_injective : Function.Injective y12 := by
  intro i j h
  have : y12z i = y12z j := by unfold y12 at h; exact_mod_cast h
  clear h; revert i j this; decide

theorem z12_injective : Function.Injective z12 := by
  intro i j h
  have : z12z i = z12z j := by unfold z12 at h; exact_mod_cast h
  clear h; revert i j this; decide

theorem w12_injective : Function.Injective w12 := by
  intro i j h
  have h' : (w12Num i : ℚ) = (w12Num j : ℚ) := by
    unfold w12 at h; linarith
  have : w12Num i = w12Num j := by exact_mod_cast h'
  clear h h'; revert i j this; decide

/-- Exact characterization of all allowed quadruples among the `4^4 = 256` tuples. -/
theorem order12_allowed_iff (i j k l : Fin 4) :
    isAllowed12 i j k l ↔
      (j = i ∧ k = i ∧ l.val = i.val % 2) ∨
      (j = i + 1 ∧ k = i + 2 ∧ l.val = 2 + i.val % 2) := by
  rw [isAllowed12_iff_int]
  revert i j k l; decide

/-- Exact parity obstruction for the order-twelve 4-cycle:
a nonnegative integer matching supported on the 8 allowed quadruples with all four
marginals equal to `h` exists if and only if `h` is even. -/
theorem order12_matching_iff_even (h : ℕ) :
    (∃ m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ,
      (∀ i j k l, m i j k l ≠ 0 → isAllowed12 i j k l) ∧
      (∀ i, ∑ j, ∑ k, ∑ l, m i j k l = h) ∧
      (∀ j, ∑ i, ∑ k, ∑ l, m i j k l = h) ∧
      (∀ k, ∑ i, ∑ j, ∑ l, m i j k l = h) ∧
      (∀ l, ∑ i, ∑ j, ∑ k, m i j k l = h)) ↔ Even h := by
  constructor
  · rintro ⟨m, hsupp, hmx, hmy, _, hmw⟩
    have hzero : ∀ i j k l, ¬ isAllowed12 i j k l → m i j k l = 0 := by
      intro i j k l hna
      by_contra hne
      exact hna (hsupp i j k l hne)
    set d0 := m 0 0 0 0
    set d1 := m 1 1 1 1
    set d2 := m 2 2 2 0
    set d3 := m 3 3 3 1
    set o0 := m 0 1 2 2
    set o1 := m 1 2 3 3
    set o2 := m 2 3 0 2
    set o3 := m 3 0 1 3
    have hclear : ∀ i j k l, m i j k l =
        if (i, j, k, l) = (0, 0, 0, 0) then d0
        else if (i, j, k, l) = (1, 1, 1, 1) then d1
        else if (i, j, k, l) = (2, 2, 2, 0) then d2
        else if (i, j, k, l) = (3, 3, 3, 1) then d3
        else if (i, j, k, l) = (0, 1, 2, 2) then o0
        else if (i, j, k, l) = (1, 2, 3, 3) then o1
        else if (i, j, k, l) = (2, 3, 0, 2) then o2
        else if (i, j, k, l) = (3, 0, 1, 3) then o3
        else 0 := by
      intro i j k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first
        | rfl
        | exact hzero _ _ _ _ (by rw [order12_allowed_iff]; decide)
    have hx0 : d0 + o0 = h := by
      have := hmx 0
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    have hx1 : d1 + o1 = h := by
      have := hmx 1
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    have hx2 : d2 + o2 = h := by
      have := hmx 2
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    have hy1 : o0 + d1 = h := by
      have := hmy 1
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    have hy2 : o1 + d2 = h := by
      have := hmy 2
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    have hw2 : o0 + o2 = h := by
      have := hmw 2
      simp only [Fin.sum_univ_four, hclear] at this
      simpa using this
    refine ⟨o0, ?_⟩
    omega
  · rintro ⟨u, rfl⟩
    let m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := fun i j k l =>
      if (j = i ∧ k = i ∧ l.val = i.val % 2) ∨
         (j = i + 1 ∧ k = i + 2 ∧ l.val = 2 + i.val % 2) then u else 0
    refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j k l hne
      rw [order12_allowed_iff]
      by_contra h
      simp [m, h] at hne
    · intro i; fin_cases i <;> simp [m, Fin.sum_univ_four]
    · intro j; fin_cases j <;> simp [m, Fin.sum_univ_four]
    · intro k; fin_cases k <;> simp [m, Fin.sum_univ_four]
    · intro l; fin_cases l <;> simp [m, Fin.sum_univ_four]

/-- Nonzero tangential derivative difference at `x = -4` (`y₀ = 5` vs `y₁ = 3`). -/
theorem order12_tangential_nonzero :
    (4 * kappa12 / b12 0) * (y12 0 - y12 1) * (y12 0 + y12 1 + x12 0) ≠ 0 := by
  unfold kappa12 b12 x12 y12 x12z y12z
  norm_num

/-- Full row rank of the extended 8-row incidence + tangential derivative system:
any left-null vector `u : Fin 8 → ℚ` (ordered as `d0, d1, d2, d3, o0, o1, o2, o3`)
vanishes identically. -/
theorem order12_extended_incidence_full_row_rank (u : Fin 8 → ℚ)
    (hx0 : u 0 + u 4 = 0) (hx1 : u 1 + u 5 = 0)
    (hx2 : u 2 + u 6 = 0) (hx3 : u 3 + u 7 = 0)
    (hy0 : u 0 + u 7 = 0) (hy1 : u 1 + u 4 = 0)
    (hy2 : u 2 + u 5 = 0) (_hy3 : u 3 + u 6 = 0)
    (htan : u 0 * (y12 0 ^ 2 + z12 0 ^ 2) + u 4 * (y12 1 ^ 2 + z12 2 ^ 2) = 0) :
    ∀ r : Fin 8, u r = 0 := by
  simp only [y12, z12, y12z, z12z] at htan
  norm_num at htan
  intro r
  fin_cases r <;> dsimp <;> linarith

end NormalOrbitMonoids.OrderTwelve
