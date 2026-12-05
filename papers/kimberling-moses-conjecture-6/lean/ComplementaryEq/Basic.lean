namespace ComplementaryEq

/-!
# Complementary Equations with Advanced Subscripts: Foundations & Uniqueness

We formalize the basic definitions and the uniqueness theorem (Theorem 1 of
C. Kimberling and P. J. C. Moses, *Complementary Equations with Advanced Subscripts*,
Journal of Integer Sequences 24 (2021), Article 21.3.3) for complementary sequences
`a, b : Nat → Nat` satisfying
  `a n = b (h * n) + b (k * h * n) + c`
with `b 0 = 1`, `h ≥ 2`, `k ≥ 2`, `c ≥ 0`.
-/

/-- A pair of sequences `a, b : Nat → Nat` is *complementary* (on `ℤ_{≥ 1}`) if both are
    strictly increasing sequences of positive integers whose ranges partition `ℤ_{≥ 1}`. -/
structure IsComplementary (a b : Nat → Nat) : Prop where
  a_pos : ∀ n, 1 ≤ a n
  b_pos : ∀ n, 1 ≤ b n
  a_strict : ∀ n, a n < a (n + 1)
  b_strict : ∀ n, b n < b (n + 1)
  disjoint : ∀ m n, a m ≠ b n
  cover : ∀ x, 1 ≤ x → (∃ n, a n = x) ∨ (∃ n, b n = x)

/-- `(a, b)` is a solution of `a n = b (h * n) + b (k * h * n) + c` with `b 0 = 1`. -/
structure IsSolution (h k c : Nat) (a b : Nat → Nat) : Prop where
  comp : IsComplementary a b
  b_zero : b 0 = 1
  eq : ∀ n, a n = b (h * n) + b (k * h * n) + c

theorem strict_mono_lt {f : Nat → Nat} (hf : ∀ n, f n < f (n + 1)) :
    ∀ {m n}, m < n → f m < f n := by
  intro m n hlt
  induction hlt with
  | refl => exact hf m
  | step _ ih => exact Nat.lt_trans ih (hf _)

theorem strict_mono_le {f : Nat → Nat} (hf : ∀ n, f n < f (n + 1)) :
    ∀ {m n}, m ≤ n → f m ≤ f n := by
  intro m n hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (strict_mono_lt hf hlt)

theorem strict_mono_inj {f : Nat → Nat} (hf : ∀ n, f n < f (n + 1)) {m n : Nat}
    (heq : f m = f n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | rfl | h
  · exact False.elim (Nat.ne_of_lt (strict_mono_lt hf h) heq)
  · rfl
  · exact False.elim (Nat.ne_of_gt (strict_mono_lt hf h) heq)

theorem strict_mono_ge_add {f : Nat → Nat} (hf : ∀ n, f n < f (n + 1)) (n : Nat) :
    f 0 + n ≤ f n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := hf n; omega

/-- **Uniqueness Theorem**: For all `h ≥ 2`, `k ≥ 2`, `c ≥ 0`, the complementary equation
    `a n = b (h * n) + b (k * h * n) + c` with `b 0 = 1` has at most one solution.

    Proof: By strong induction on `v : Nat`, we show that every positive integer `x ≤ v`
    appears in `(a, b)` at the exact same sequence and index as in `(a', b')`.
    Specifically, we prove by strong induction on `v` that:
      `(∀ n, a n ≤ v → a' n = a n) ∧ (∀ n, a' n ≤ v → a n = a' n) ∧`
      `(∀ m, b m ≤ v → b' m = b m) ∧ (∀ m, b' m ≤ v → b m = b' m)`. -/
theorem solution_unique {h k c : Nat}
    {a b a' b' : Nat → Nat}
    (hs : IsSolution h k c a b) (hs' : IsSolution h k c a' b') :
    (∀ n, a n = a' n) ∧ (∀ m, b m = b' m) := by
  have hbound : ∀ v : Nat,
      (∀ n, a n ≤ v → a n = a' n) ∧
      (∀ n, a' n ≤ v → a n = a' n) ∧
      (∀ m, b m ≤ v → b m = b' m) ∧
      (∀ m, b' m ≤ v → b m = b' m) := by
    intro v
    induction v with
    | zero =>
      refine ⟨fun n hn => ?_, fun n hn => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · have := hs.comp.a_pos n; omega
      · have := hs'.comp.a_pos n; omega
      · have := hs.comp.b_pos m; omega
      · have := hs'.comp.b_pos m; omega
    | succ v ih =>
      rcases ih with ⟨ha_le, ha'_le, hb_le, hb'_le⟩
      -- Helper: if `a n = v + 1`, then `a' n = v + 1`!
      -- Why? First show `a n = v + 1 → a n = a' n` using `a n = b (h*n) + b (k*h*n) + c`:
      -- both `b (h*n) ≤ v` and `b (k*h*n) ≤ v` since `b ≥ 1`!
      have ha_eq_at : ∀ n, a n = v + 1 → a n = a' n := by
        intro n han
        have heq := hs.eq n
        have heq' := hs'.eq n
        have hp1 := hs.comp.b_pos (h * n)
        have hp2 := hs.comp.b_pos (k * h * n)
        have h1 : b (h * n) = b' (h * n) := hb_le (h * n) (by omega)
        have h2 : b (k * h * n) = b' (k * h * n) := hb_le (k * h * n) (by omega)
        omega
      have ha'_eq_at : ∀ n, a' n = v + 1 → a n = a' n := by
        intro n han'
        have heq := hs.eq n
        have heq' := hs'.eq n
        have hp1 := hs'.comp.b_pos (h * n)
        have hp2 := hs'.comp.b_pos (k * h * n)
        have h1 : b (h * n) = b' (h * n) := hb'_le (h * n) (by omega)
        have h2 : b (k * h * n) = b' (k * h * n) := hb'_le (k * h * n) (by omega)
        omega
      -- Helper: if `b m = v + 1`, then `b' m = v + 1`!
      have hb_eq_at : ∀ m, b m = v + 1 → b m = b' m := by
        intro m hbm
        -- All `j < m` satisfy `b j ≤ v`, hence `b' j = b j ≤ v`.
        have hprev : ∀ j < m, b' j = b j := fun j hj =>
          (hb_le j (by have := strict_mono_lt hs.comp.b_strict hj; omega)).symm
        -- By cover of `(a', b')`, `v + 1` is either `a' n` or `b' m'`.
        rcases hs'.comp.cover (v + 1) (by omega) with ⟨n, han'⟩ | ⟨m', hbm'⟩
        · -- Cannot be `a' n = v + 1`, since then `a n = a' n = v + 1 = b m`, contradicting `disjoint`!
          have heq := ha'_eq_at n han'
          exact False.elim (hs.comp.disjoint n m (by omega))
        · -- So `b' m' = v + 1`. Show `m' = m`!
          rcases Nat.lt_trichotomy m' m with hlt | rfl | hgt
          · have h1 := hprev m' hlt
            have h2 := strict_mono_lt hs.comp.b_strict hlt
            omega
          · omega
          · -- `m < m'`: then `b' m < b' m' = v + 1`, so `b' m ≤ v`, hence `b m = b' m ≤ v`, contradicting `b m = v + 1`!
            have hlt' := strict_mono_lt hs'.comp.b_strict hgt
            have := hb'_le m (by omega)
            omega
      have hb'_eq_at : ∀ m, b' m = v + 1 → b m = b' m := by
        intro m hbm'
        have hprev : ∀ j < m, b j = b' j := fun j hj =>
          hb'_le j (by have := strict_mono_lt hs'.comp.b_strict hj; omega)
        rcases hs.comp.cover (v + 1) (by omega) with ⟨n, han⟩ | ⟨m', hbm⟩
        · have heq := ha_eq_at n han
          exact False.elim (hs'.comp.disjoint n m (by omega))
        · rcases Nat.lt_trichotomy m' m with hlt | rfl | hgt
          · have h1 := hprev m' hlt
            have h2 := strict_mono_lt hs'.comp.b_strict hlt
            omega
          · omega
          · have hlt' := strict_mono_lt hs.comp.b_strict hgt
            have := hb_le m (by omega)
            omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n hn; rcases Nat.eq_or_lt_of_le hn with h | h
        · exact ha_eq_at n h
        · exact ha_le n (by omega)
      · intro n hn; rcases Nat.eq_or_lt_of_le hn with h | h
        · exact ha'_eq_at n h
        · exact ha'_le n (by omega)
      · intro m hm; rcases Nat.eq_or_lt_of_le hm with h | h
        · exact hb_eq_at m h
        · exact hb_le m (by omega)
      · intro m hm; rcases Nat.eq_or_lt_of_le hm with h | h
        · exact hb'_eq_at m h
        · exact hb'_le m (by omega)
  exact ⟨fun n => (hbound (a n)).1 n (Nat.le_refl _),
         fun m => (hbound (b m)).2.2.1 m (Nat.le_refl _)⟩

end ComplementaryEq
