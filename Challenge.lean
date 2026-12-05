module
public import Defs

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
