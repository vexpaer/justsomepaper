module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

namespace OddPowerPermMax


open Finset BigOperators

/-! ### 1. Core Definitions -/

/-- The odd-power displacement functional `F_{q,n}(σ) = ∑_{k=0}^{n-1} (k - σ(k))^q`. -/
def F (n q : ℕ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ k : Fin n, ((k : ℤ) - (σ k : ℤ)) ^ q

/-- The shift-and-reverse permutation `σ_{n,s}` on `Fin n` (for `s ≤ n`):
shifts `0, …, n - s - 1` forward by `s`, and reverses `n - s, …, n - 1` onto `s - 1, …, 0`. -/
def shiftRevPerm (n s : ℕ) (hs : s ≤ n) : Equiv.Perm (Fin n) where
  toFun k :=
    if h : k.1 < n - s then ⟨k.1 + s, by omega⟩
    else ⟨n - 1 - k.1, by omega⟩
  invFun j :=
    if h : j.1 < s then ⟨n - 1 - j.1, by omega⟩
    else ⟨j.1 - s, by omega⟩
  left_inv k := by
    ext
    by_cases h : k.1 < n - s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(k.1 + s < s) := by omega
      simp [h2]
    · simp only [h, ↓reduceDIte]
      have h2 : n - 1 - k.1 < s := by omega
      simp only [h2, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    by_cases h : j.1 < s
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(n - 1 - j.1 < n - s) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.1 - s < n - s := by omega
      simp only [h2, ↓reduceDIte]
      omega

/-- The closed-form value `G(n, q, s) = F_{q,n}(σ_{n,s})`. -/
def G (n q s : ℕ) : ℤ :=
  (∑ j ∈ Finset.range s, ((n : ℤ) - 2 * s + 1 + 2 * j) ^ q) - ((n : ℤ) - s) * (s : ℤ) ^ q


abbrev boundedShiftRevPerm (n s : ℕ) (h : s ≤ n / 2) : Equiv.Perm (Fin n) :=
  shiftRevPerm n s (by omega)

abbrev cubicShiftRevPerm (n : ℕ) (hn : 1 ≤ n) : Equiv.Perm (Fin n) :=
  shiftRevPerm n ((n + 1) / 4) (by omega)

end OddPowerPermMax

@[expose] public section

namespace OddPowerPermMax

theorem odd_power_perm_max_eq (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ s : ℕ, ∃ hs : s ≤ n / 2,
      (3 ≤ n → 1 ≤ s ∧ 3 * s ≤ n) ∧
      (∀ σ : Equiv.Perm (Fin n), F n (2 * r + 1) σ ≤ G n (2 * r + 1) s) ∧
      F n (2 * r + 1) (boundedShiftRevPerm n s hs) = G n (2 * r + 1) s := by
  sorry

theorem G_cube_closed_form (n s : ℕ) :
    G n 3 s = (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  sorry

theorem cube_perm_max_exact (n : ℕ) (hn : 1 ≤ n) :
    let s := (n + 1) / 4
    (∀ σ : Equiv.Perm (Fin n),
      F n 3 σ ≤ (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1)) ∧
    F n 3 (cubicShiftRevPerm n hn) =
      (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) := by
  sorry

theorem G_fifth_closed_form (n s : ℕ) :
    3 * G n 5 s = (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1) *
      (3 * (n : ℤ) ^ 2 - 6 * (n : ℤ) * s + 13 * (s : ℤ) ^ 2 - 7) := by
  sorry

theorem cube_asymptotic_sandwich (n : ℕ) :
    let s := (n + 1) / 4
    let M : ℤ := (s : ℤ) * ((n : ℤ) - s - 1) * ((n : ℤ) - s) * ((n : ℤ) - s + 1)
    27 * (n : ℤ) ^ 4 - 120 * (n : ℤ) ^ 2 ≤ 256 * M ∧ 256 * M ≤ 27 * (n : ℤ) ^ 4 := by
  sorry

end OddPowerPermMax
