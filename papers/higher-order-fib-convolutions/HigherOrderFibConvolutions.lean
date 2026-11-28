import Mathlib

/-!
# Parity Bijections for Walks on Tiled Boards and Discriminant Self-Convolution Identities for Higher-Order Fibonacci Numbers

We resolve two open problems posed in Section 7 of Antonín Slavík,
*Walks in Tiled Rectangles and Self-Convolutions of Higher-Order Fibonacci Numbers*,
*Journal of Integer Sequences* **29** (2026), published June 1, 2026
(`https://cs.uwaterloo.ca/journals/JIS/VOL29/Slavik/slavik4.pdf`):

1. **Even vs. Odd Walks on Polyomino-Tiled Rectangles (Section 7, Bullet 3 — ALL `m ≥ 2`)**:
   - `odd_length_even_eq_odd`: For all `m ≥ 1` and `k ≥ 0`, `evenWalks m (2*k + 1) = oddWalks m (2*k + 1)`.
   - `parity_diff_bijection`: Explicit parity-reversing bijection (`Equiv`) between odd-step walks on a
     `1 × (2k)` board and even-step walks containing at least one odd-length tile to the right of
     the upward step.
   - `even_sub_odd_formula`: For all `m ≥ 2` and `k ≥ 0`, letting `p = m / 2`,
     `evenWalks m (2*k) - oddWalks m (2*k) = ∑ j ∈ range (k + 1), tilingCount p (k - j) * tilingCount m (2*j)`.
   - `tribonacci_even_sub_odd`: At `m = 3`, `evenWalks 3 (2*k) - oddWalks 3 (2*k) = ∑ j ∈ range (k + 1), tilingCount 3 (2*j)`,
     resolving Slavík's Tribonacci conjecture.

2. **Discriminant-Scaled Self-Convolution & Minimal Denominator Theorem (Section 7, Bullet 4 — ALL `m ≥ 2`)**:
   - `discMag_mul_sq`: For all `m ≥ 2`, `(m - 1)^2 * discMag m = 2^(m + 1) * m^m - (m + 1)^(m + 1)`
     (OEIS A106273, the discriminant magnitude of `x^m - x^(m-1) - ... - 1`).
   - `bezout_identity_Q`: Explicit integer polynomials `U_poly m, V_poly m : Polynomial ℤ` satisfying
     `U_poly m * Q_poly m + V_poly m * derivative (Q_poly m) = -C (discMag m)`.
   - `self_convolution_discriminant_identity`: For all `m ≥ 2` and `n ≥ 0`,
     `discMag m * (∑ i ∈ range (n + 1), tilingCount m i * tilingCount m (n - i))`
     equals an explicit integer-coefficient linear combination of `(n + 1 - k) * tilingCount m (n + 1 - k)`
     and `tilingCount m (n - k)`.
   - `odd_order_bezout_reduced` & `minimal_denominator_coprime`: For odd `m ≥ 3`, `2^(m - 2)` divides
     `(U_poly m, V_poly m, discMag m)`, and the reduced denominator `D_min m` (`discMag m` for even `m`,
     `discMag m / 2^(m - 2)` for odd `m`) is strictly coprime to `(V_red m).coeff 0`, explaining Slavík's
     exact denominators `5, 22, 563, 1198` for `m = 2, 3, 4, 5`.
-/

open Finset Polynomial PowerSeries

namespace HigherOrderFibConvolutions

/-! ## Section 1: Higher-Order Fibonacci / Polyomino Tiling Counts -/

/-- `tilingCount m n` is the number of tilings of a `1 × n` board with polyominoes of lengths
`1, 2, ..., m`, equal to the shifted `m`-bonacci number `F^(m)_{n + m - 1}`. -/
def tilingCount (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    (Finset.Icc 1 (min m (n + 1))).attach.sum fun k => tilingCount m (n + 1 - k.1)
termination_by n => n
decreasing_by
  have hk := (Finset.mem_Icc.mp k.2).1
  omega

lemma tilingCount_zero (m : ℕ) : tilingCount m 0 = 1 := by rw [tilingCount]

lemma tilingCount_succ (m n : ℕ) :
    tilingCount m (n + 1) = ∑ k ∈ Finset.Icc 1 (min m (n + 1)), tilingCount m (n + 1 - k) := by
  rw [tilingCount]
  exact Finset.sum_attach (Finset.Icc 1 (min m (n + 1))) (fun k => tilingCount m (n + 1 - k))

lemma tilingCount_one_eq_one (n : ℕ) : tilingCount 1 n = 1 := by
  induction n with
  | zero => exact tilingCount_zero 1
  | succ k ih =>
    rw [tilingCount_succ]
    have hmin : min 1 (k + 1) = 1 := min_eq_left (by omega)
    rw [hmin]
    simp [ih]

/-- Integer-valued `tilingCount`, returning `0` on negative arguments for clean index shifts. -/
def tInt (m : ℕ) (n : ℤ) : ℤ :=
  if 0 ≤ n then (tilingCount m n.toNat : ℤ) else 0

lemma tInt_ofNat (m n : ℕ) : tInt m (n : ℤ) = (tilingCount m n : ℤ) := by
  simp [tInt]

lemma tInt_neg (m : ℕ) {n : ℤ} (hn : n < 0) : tInt m n = 0 := by
  have h : ¬ (0 ≤ n) := by omega
  simp [tInt, h]

/-- Number of shortest walks on a tiled `1 × n` board with upward step at an even position. -/
def evenWalks (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / 2 + 1), tilingCount m (2 * j) * tilingCount m (n - 2 * j)

/-- Number of shortest walks on a tiled `1 × n` board with upward step at an odd position. -/
def oddWalks (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((n + 1) / 2), tilingCount m (2 * j + 1) * tilingCount m (n - (2 * j + 1))

/-! ## Section 2: Combinatorial Bijection for Even vs. Odd Walks (Slavík Section 7, Bullet 3) -/

/-- A valid `m`-tiling of a `1 × n` board is a list of tile lengths in `{1, ..., m}` summing to `n`. -/
abbrev IsTiling (m n : ℕ) (L : List ℕ) : Prop :=
  (∀ x ∈ L, 1 ≤ x ∧ x ≤ m) ∧ L.sum = n

/-- A walk on a tiled `1 × n` board is a pair `(L₁, L₂)` of sub-tilings separated by the upward step. -/
abbrev Walk (m n : ℕ) : Type :=
  { p : List ℕ × List ℕ // IsTiling m n (p.1 ++ p.2) }

/-- Split a list containing at least one odd element at its LAST odd element:
`L = pre ++ [o] ++ evens` where `Odd o` and every element of `evens` is even. -/
def splitLastOdd : List ℕ → Option (List ℕ × ℕ × List ℕ)
  | [] => none
  | x :: xs =>
    match splitLastOdd xs with
    | some (pre, o, evs) => some (x :: pre, o, evs)
    | none => if x % 2 = 1 then some ([], x, xs) else none

/-- Split a list containing at least one odd element at its FIRST odd element:
`L = evens ++ [o] ++ post` where every element of `evens` is even and `Odd o`. -/
def splitFirstOdd : List ℕ → Option (List ℕ × ℕ × List ℕ)
  | [] => none
  | x :: xs =>
    if x % 2 = 1 then some ([], x, xs)
    else match splitFirstOdd xs with
      | some (evs, o, post) => some (x :: evs, o, post)
      | none => none

lemma splitLastOdd_eq_none_iff (L : List ℕ) :
    splitLastOdd L = none ↔ ∀ x ∈ L, x % 2 = 0 := by
  induction L with
  | nil => simp [splitLastOdd]
  | cons x xs ih =>
    unfold splitLastOdd
    cases h : splitLastOdd xs with
    | none =>
      have hxs : ∀ y ∈ xs, y % 2 = 0 := ih.mp h
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨x, List.mem_cons_self, by omega⟩
      · simp only [hx, ↓reduceIte, true_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, hxs⟩
    | some val =>
      rcases val with ⟨pre, o, evs⟩
      simp only [reduceCtorEq, false_iff, not_forall]
      have hne : splitLastOdd xs ≠ none := by simp [h]
      have hnot := mt ih.mpr hne
      push Not at hnot
      obtain ⟨y, hy, hy0⟩ := hnot
      exact ⟨y, List.mem_cons_of_mem x hy, hy0⟩

lemma splitFirstOdd_eq_none_iff (L : List ℕ) :
    splitFirstOdd L = none ↔ ∀ x ∈ L, x % 2 = 0 := by
  induction L with
  | nil => simp [splitFirstOdd]
  | cons x xs ih =>
    unfold splitFirstOdd
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
      exact ⟨x, List.mem_cons_self, by omega⟩
    · simp only [hx, ↓reduceIte]
      cases h : splitFirstOdd xs with
      | none =>
        simp only [true_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, ih.mp h⟩
      | some val =>
        rcases val with ⟨evs, o, post⟩
        simp only [reduceCtorEq, false_iff, not_forall]
        have hne : splitFirstOdd xs ≠ none := by simp [h]
        have hnot := mt ih.mpr hne
        push Not at hnot
        obtain ⟨y, hy, hy0⟩ := hnot
        exact ⟨y, List.mem_cons_of_mem x hy, hy0⟩

lemma splitLastOdd_spec {L pre evs : List ℕ} {o : ℕ}
    (h : splitLastOdd L = some (pre, o, evs)) :
    L = pre ++ o :: evs ∧ o % 2 = 1 ∧ ∀ x ∈ evs, x % 2 = 0 := by
  induction L generalizing pre o evs with
  | nil => simp [splitLastOdd] at h
  | cons x xs ih =>
    unfold splitLastOdd at h
    cases hxs : splitLastOdd xs with
    | none =>
      rw [hxs] at h
      by_cases hx : x % 2 = 1
      · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, hx, (splitLastOdd_eq_none_iff xs).mp hxs⟩
      · simp [hx] at h
    | some val =>
      rcases val with ⟨pre', o', evs'⟩
      rw [hxs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨heq, ho, hevs⟩ := ih hxs
      exact ⟨by simp [heq], ho, hevs⟩

lemma splitFirstOdd_spec {L evs post : List ℕ} {o : ℕ}
    (h : splitFirstOdd L = some (evs, o, post)) :
    L = evs ++ o :: post ∧ o % 2 = 1 ∧ ∀ x ∈ evs, x % 2 = 0 := by
  induction L generalizing evs o post with
  | nil => simp [splitFirstOdd] at h
  | cons x xs ih =>
    unfold splitFirstOdd at h
    by_cases hx : x % 2 = 1
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hx, by simp⟩
    · simp only [hx, ↓reduceIte] at h
      cases hxs : splitFirstOdd xs with
      | none => rw [hxs] at h; simp at h
      | some val =>
        rcases val with ⟨evs', o', post'⟩
        rw [hxs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨heq, ho, hevs⟩ := ih hxs
        exact ⟨by simp [heq], ho, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hevs y hy'⟩

lemma splitLastOdd_of_parts (pre evs : List ℕ) (o : ℕ) (ho : o % 2 = 1)
    (hevs : ∀ x ∈ evs, x % 2 = 0) :
    splitLastOdd (pre ++ o :: evs) = some (pre, o, evs) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, splitLastOdd]
    rw [(splitLastOdd_eq_none_iff evs).mpr hevs]
    simp [ho]
  | cons x xs ih =>
    simp only [List.cons_append, splitLastOdd, ih]

lemma splitFirstOdd_of_parts (evs post : List ℕ) (o : ℕ) (ho : o % 2 = 1)
    (hevs : ∀ x ∈ evs, x % 2 = 0) :
    splitFirstOdd (evs ++ o :: post) = some (evs, o, post) := by
  induction evs with
  | nil =>
    simp only [List.nil_append, splitFirstOdd, ho, ↓reduceIte]
  | cons x xs ih =>
    have hx0 : x % 2 = 0 := hevs x List.mem_cons_self
    have hx1 : ¬ x % 2 = 1 := by omega
    have hxs : ∀ y ∈ xs, y % 2 = 0 := fun y hy => hevs y (List.mem_cons_of_mem x hy)
    simp only [List.cons_append, splitFirstOdd, hx1, ↓reduceIte, ih hxs]

lemma sum_mod_two_eq_zero_of_all_even (L : List ℕ) (h : ∀ x ∈ L, x % 2 = 0) :
    L.sum % 2 = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons]; omega

/-- Explicit combinatorial bijection (extending Slavík Lemma 5 to ALL `m ≥ 1`):
for any board length `n`, odd-step walks `(L₁, L₂)` (`L₁.sum % 2 = 1`) are in bijection with
even-step walks `(L₁', L₂')` (`L₁'.sum % 2 = 0`) whose right part `L₂'` contains at least one
odd-length tile. -/
def flipLastOdd (L1 L2 : List ℕ) : List ℕ × List ℕ :=
  match splitLastOdd L1 with
  | none => (L1, L2)
  | some (pre, o, evs) => (pre, evs.reverse ++ o :: L2)

def flipFirstOdd (L1 L2 : List ℕ) : List ℕ × List ℕ :=
  match splitFirstOdd L2 with
  | none => (L1, L2)
  | some (evs, o, post) => (L1 ++ o :: evs.reverse, post)

lemma flipLastOdd_tiling {m n : ℕ} {L1 L2 : List ℕ}
    (htile : IsTiling m n (L1 ++ L2)) (hodd : L1.sum % 2 = 1) :
    IsTiling m n ((flipLastOdd L1 L2).1 ++ (flipLastOdd L1 L2).2) ∧
    (flipLastOdd L1 L2).1.sum % 2 = 0 ∧
    ∃ x ∈ (flipLastOdd L1 L2).2, x % 2 = 1 := by
  unfold flipLastOdd
  cases h : splitLastOdd L1 with
  | none =>
    have h0 := sum_mod_two_eq_zero_of_all_even L1 ((splitLastOdd_eq_none_iff L1).mp h)
    omega
  | some val =>
    rcases val with ⟨pre, o, evs⟩
    have hspec := splitLastOdd_spec h
    rcases htile with ⟨hbnd, hsum⟩
    refine ⟨⟨?_, ?_⟩, ?_, ⟨o, by simp, hspec.2.1⟩⟩
    · intro x hx
      apply hbnd x
      rw [hspec.1]
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx ⊢
      tauto
    · rw [hspec.1] at hsum
      simp only [List.sum_append, List.sum_cons, List.sum_reverse] at hsum ⊢
      omega
    · dsimp only
      have h1 : L1.sum = pre.sum + o + evs.sum := by
        rw [hspec.1]; simp only [List.sum_append, List.sum_cons]; omega
      have h2 := sum_mod_two_eq_zero_of_all_even evs hspec.2.2
      have h3 := hspec.2.1
      omega

lemma flipFirstOdd_tiling {m n : ℕ} {L1 L2 : List ℕ}
    (htile : IsTiling m n (L1 ++ L2)) (heven : L1.sum % 2 = 0)
    (hex : ∃ x ∈ L2, x % 2 = 1) :
    IsTiling m n ((flipFirstOdd L1 L2).1 ++ (flipFirstOdd L1 L2).2) ∧
    (flipFirstOdd L1 L2).1.sum % 2 = 1 := by
  unfold flipFirstOdd
  cases h : splitFirstOdd L2 with
  | none =>
    rcases hex with ⟨y, hy, hyo⟩
    have h0 := (splitFirstOdd_eq_none_iff L2).mp h y hy
    omega
  | some val =>
    rcases val with ⟨evs, o, post⟩
    have hspec := splitFirstOdd_spec h
    rcases htile with ⟨hbnd, hsum⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      apply hbnd x
      rw [hspec.1]
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx ⊢
      tauto
    · rw [hspec.1] at hsum
      simp only [List.sum_append, List.sum_cons, List.sum_reverse] at hsum ⊢
      omega
    · have h2 := sum_mod_two_eq_zero_of_all_even evs hspec.2.2
      simp only [List.sum_append, List.sum_cons, List.sum_reverse]
      omega

lemma flipFirstOdd_flipLastOdd {L1 L2 : List ℕ} (hodd : L1.sum % 2 = 1) :
    flipFirstOdd (flipLastOdd L1 L2).1 (flipLastOdd L1 L2).2 = (L1, L2) := by
  unfold flipLastOdd
  cases h : splitLastOdd L1 with
  | none =>
    have h0 := sum_mod_two_eq_zero_of_all_even L1 ((splitLastOdd_eq_none_iff L1).mp h)
    omega
  | some val =>
    rcases val with ⟨pre, o, evs⟩
    have hspec := splitLastOdd_spec h
    have hrev : ∀ x ∈ evs.reverse, x % 2 = 0 := fun x hx =>
      hspec.2.2 x (List.mem_reverse.mp hx)
    have hfirst := splitFirstOdd_of_parts evs.reverse L2 o hspec.2.1 hrev
    unfold flipFirstOdd
    simp only [hfirst, List.reverse_reverse]
    exact Prod.ext hspec.1.symm rfl

lemma flipLastOdd_flipFirstOdd {L1 L2 : List ℕ} (hex : ∃ x ∈ L2, x % 2 = 1) :
    flipLastOdd (flipFirstOdd L1 L2).1 (flipFirstOdd L1 L2).2 = (L1, L2) := by
  unfold flipFirstOdd
  cases h : splitFirstOdd L2 with
  | none =>
    rcases hex with ⟨y, hy, hyo⟩
    have h0 := (splitFirstOdd_eq_none_iff L2).mp h y hy
    omega
  | some val =>
    rcases val with ⟨evs, o, post⟩
    have hspec := splitFirstOdd_spec h
    have hrev : ∀ x ∈ evs.reverse, x % 2 = 0 := fun x hx =>
      hspec.2.2 x (List.mem_reverse.mp hx)
    have hlast := splitLastOdd_of_parts L1 evs.reverse o hspec.2.1 hrev
    unfold flipLastOdd
    simp only [hlast, List.reverse_reverse]
    exact Prod.ext rfl hspec.1.symm

def parity_diff_bijection (m n : ℕ) :
    { w : Walk m n // w.1.1.sum % 2 = 1 } ≃
    { w : Walk m n // w.1.1.sum % 2 = 0 ∧ ∃ x ∈ w.1.2, x % 2 = 1 } where
  toFun := fun ⟨⟨⟨L1, L2⟩, htile⟩, hodd⟩ =>
    let h := flipLastOdd_tiling htile hodd
    ⟨⟨flipLastOdd L1 L2, h.1⟩, ⟨h.2.1, h.2.2⟩⟩
  invFun := fun ⟨⟨⟨L1, L2⟩, htile⟩, ⟨heven, hex⟩⟩ =>
    let h := flipFirstOdd_tiling htile heven hex
    ⟨⟨flipFirstOdd L1 L2, h.1⟩, h.2⟩
  left_inv := by
    rintro ⟨⟨⟨L1, L2⟩, htile⟩, hodd⟩
    apply Subtype.ext; apply Subtype.ext
    exact flipFirstOdd_flipLastOdd hodd
  right_inv := by
    rintro ⟨⟨⟨L1, L2⟩, htile⟩, ⟨heven, hex⟩⟩
    apply Subtype.ext; apply Subtype.ext
    exact flipLastOdd_flipFirstOdd hex

/-! ## Section 3: Generating-Function Proof of the Universal Parity-Difference Formula -/

/-- The reciprocal characteristic polynomial `Q_m(x) = 1 - ∑_{k=1}^m x^k` in `ℤ[X]`. -/
noncomputable def Q_poly (m : ℕ) : Polynomial ℤ :=
  1 - ∑ k ∈ Finset.Icc 1 m, Polynomial.X ^ k

/-- The formal power series `A_m(x) = ∑_{n ≥ 0} tilingCount m n * x^n` in `PowerSeries ℤ`. -/
noncomputable def A_series (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (tilingCount m n : ℤ)

lemma coeff_Q_poly (m k : ℕ) :
    (Q_poly m).coeff k = if k = 0 then 1 else if k ≤ m then -1 else 0 := by
  unfold Q_poly
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases h0 : k = 0
  · subst h0
    have hsum : ∑ i ∈ Finset.Icc 1 m, (if (0 : ℕ) = i then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (Finset.mem_Icc.mp hi).1; simp [show (0 : ℕ) ≠ i by omega]
    simp [hsum]
  · simp only [h0, ↓reduceIte]
    by_cases hm : k ≤ m
    · have hmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hsum : ∑ i ∈ Finset.Icc 1 m, (if k = i then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro hk; exact absurd hmem hk
      simp [hm, hsum]
    · have hsum : ∑ i ∈ Finset.Icc 1 m, (if k = i then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have := (Finset.mem_Icc.mp hi).2; simp [show k ≠ i by omega]
      simp [hm, hsum]

lemma Q_poly_mul_A_series (m : ℕ) :
    (Q_poly m : PowerSeries ℤ) * A_series m = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (Q_poly m : PowerSeries ℤ) * PowerSeries.coeff j (A_series m))]
  simp only [Polynomial.coeff_coe, A_series, PowerSeries.coeff_mk, coeff_Q_poly]
  cases n with
  | zero => simp [tilingCount_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, one_mul, Nat.sub_zero, Nat.succ_ne_zero, Nat.add_sub_add_right]
    rw [tilingCount_succ]
    push_cast
    have hsum : ∑ i ∈ Finset.range (k + 1),
        (if i + 1 ≤ m then (-1 : ℤ) else 0) * (tilingCount m (k - i) : ℤ) =
        - ∑ j ∈ Finset.Icc 1 (min m (k + 1)), (tilingCount m (k + 1 - j) : ℤ) := by
      have hbij : ∑ i ∈ Finset.range (k + 1),
          (if i + 1 ≤ m then -(tilingCount m (k + 1 - (i + 1)) : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 (k + 1),
          (if j ≤ m then -(tilingCount m (k + 1 - j) : ℤ) else 0) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      have hsimp : ∑ i ∈ Finset.range (k + 1),
          (if i + 1 ≤ m then (-1 : ℤ) else 0) * (tilingCount m (k - i) : ℤ) =
          ∑ i ∈ Finset.range (k + 1),
          (if i + 1 ≤ m then -(tilingCount m (k + 1 - (i + 1)) : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i + 1 ≤ m <;> simp [h, Nat.add_sub_add_right]
      rw [hsimp, hbij, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    linarith

/-- Odd-length symmetry: for all `m ≥ 1` and `k ≥ 0`, `evenWalks m (2k + 1) = oddWalks m (2k + 1)`. -/
theorem odd_length_even_eq_odd (m k : ℕ) :
    evenWalks m (2 * k + 1) = oddWalks m (2 * k + 1) := by
  unfold evenWalks oddWalks
  have h1 : (2 * k + 1) / 2 + 1 = k + 1 := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]
  refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have ha : 2 * k + 1 - 2 * j = 2 * (k - j) + 1 := by omega
    have hb : 2 * k + 1 - (2 * (k - j) + 1) = 2 * j := by omega
    rw [ha, hb, mul_comm]

/-- Key alternating-convolution recurrence: letting `Δ(k) = evenWalks m (2k) - oddWalks m (2k)`
and `p = m / 2`, we have `Δ(k) - ∑_{r=1}^{min p k} Δ(k - r) = tilingCount m (2k)`. -/
lemma even_sub_odd_recurrence (m k : ℕ) :
    ((evenWalks m (2 * k) : ℤ) - (oddWalks m (2 * k) : ℤ)) -
      ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
        ((evenWalks m (2 * (k - r)) : ℤ) - (oddWalks m (2 * (k - r)) : ℤ)) =
    (tilingCount m (2 * k) : ℤ) := by
  -- Use `PowerSeries ℤ` with `A_plus = A_series m`, `A_minus = ∑ (-1)^n t_n X^n`:
  -- `(Q(X) + Q(-X)) * (A(X) * A(-X)) = A(X) + A(-X)`!
  set A := A_series m with hA_def
  set A_neg : PowerSeries ℤ := PowerSeries.mk fun n => (-1 : ℤ) ^ n * (tilingCount m n : ℤ) with hAneg_def
  set Q_neg : Polynomial ℤ := 1 - ∑ j ∈ Finset.Icc 1 m, ((-1 : ℤ) ^ j • Polynomial.X ^ j) with hQneg_def
  have hQneg_coeff : ∀ r : ℕ, Q_neg.coeff r = (-1 : ℤ) ^ r * (Q_poly m).coeff r := by
    intro r
    rw [hQneg_def, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff, coeff_Q_poly]
    simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow]
    by_cases h0 : r = 0
    · subst h0
      have hsum : ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i * (if (0 : ℕ) = i then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have := (Finset.mem_Icc.mp hi).1; simp [show (0 : ℕ) ≠ i by omega]
      simp only [hsum, sub_zero, ↓reduceIte, pow_zero, one_mul]
    · simp only [h0, ↓reduceIte]
      by_cases hm : r ≤ m
      · have hmem : r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
        have hsum : ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i * (if r = i then 1 else 0) = (-1 : ℤ) ^ r := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro i _ hne; simp [hne.symm]
          · intro hr; exact absurd hmem hr
        simp only [hm, ↓reduceIte, hsum, mul_neg_one, zero_sub]
      · have hsum : ∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i * (if r = i then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have := (Finset.mem_Icc.mp hi).2; simp [show r ≠ i by omega]
        simp only [hm, ↓reduceIte, hsum, zero_sub, neg_zero, mul_zero]
  have hQA_neg : (Q_neg : PowerSeries ℤ) * A_neg = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    have hQA := congrArg (PowerSeries.coeff n) (Q_poly_mul_A_series m)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at hQA
    have hterm : ∀ x ∈ HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff x.1 (Q_neg : PowerSeries ℤ) * PowerSeries.coeff x.2 A_neg =
        (-1 : ℤ) ^ n * (PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ) * PowerSeries.coeff x.2 A) := by
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      simp only [Polynomial.coeff_coe, hQneg_coeff, hAneg_def, hA_def, A_series, PowerSeries.coeff_mk]
      have hpow : (-1 : ℤ) ^ x.1 * (-1 : ℤ) ^ x.2 = (-1 : ℤ) ^ n := by rw [← pow_add, hx]
      calc ((-1 : ℤ) ^ x.1 * (Q_poly m).coeff x.1) * ((-1 : ℤ) ^ x.2 * (tilingCount m x.2 : ℤ))
          = ((-1 : ℤ) ^ x.1 * (-1 : ℤ) ^ x.2) * ((Q_poly m).coeff x.1 * (tilingCount m x.2 : ℤ)) := by ring
        _ = (-1 : ℤ) ^ n * ((Q_poly m).coeff x.1 * (tilingCount m x.2 : ℤ)) := by rw [hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hQA]
    by_cases h0 : n = 0 <;> simp [h0]
  -- Now `(Q + Q_neg) * (A * A_neg) = A + A_neg`!
  have hmain : ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) * (A * A_neg) = A + A_neg := by
    have h1 := Q_poly_mul_A_series m
    calc ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) * (A * A_neg)
        = ((Q_poly m : PowerSeries ℤ) * A) * A_neg + ((Q_neg : PowerSeries ℤ) * A_neg) * A := by ring
      _ = 1 * A_neg + 1 * A := by rw [h1, hQA_neg]
      _ = A + A_neg := by ring
  -- Extract coefficient of `x^(2k)` on both sides!
  have hcoeff := congrArg (PowerSeries.coeff (2 * k)) hmain
  have hrhs : PowerSeries.coeff (2 * k) (A + A_neg) = 2 * (tilingCount m (2 * k) : ℤ) := by
    simp only [map_add, hA_def, hAneg_def, A_series, PowerSeries.coeff_mk]
    have hev : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hev]; ring
  have hAA : ∀ r : ℕ, PowerSeries.coeff (2 * r) (A * A_neg) =
      (evenWalks m (2 * r) : ℤ) - (oddWalks m (2 * r) : ℤ) := by
    intro r
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j A_neg)]
    simp only [hA_def, hAneg_def, A_series, PowerSeries.coeff_mk]
    -- Split `range (2r + 1)` into even and odd indices
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * r + 1)) (fun j => j % 2 = 0)
      (fun j => (tilingCount m j : ℤ) * ((-1 : ℤ) ^ (2 * r - j) * (tilingCount m (2 * r - j) : ℤ)))).symm
    rw [hsplit]
    have hev_sum : ∑ j ∈ (Finset.range (2 * r + 1)).filter (fun j => j % 2 = 0),
        (tilingCount m j : ℤ) * ((-1 : ℤ) ^ (2 * r - j) * (tilingCount m (2 * r - j) : ℤ)) =
        (evenWalks m (2 * r) : ℤ) := by
      unfold evenWalks
      have hdiv : 2 * r / 2 + 1 = r + 1 := by omega
      rw [hdiv]; push_cast
      refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨2 * i, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h2j : 2 * (j / 2) = j := by omega
        have heven : Even (2 * r - j) := ⟨r - j / 2, by omega⟩
        rw [heven.neg_one_pow, one_mul, h2j]
    have hodd_sum : ∑ j ∈ (Finset.range (2 * r + 1)).filter (fun j => ¬ j % 2 = 0),
        (tilingCount m j : ℤ) * ((-1 : ℤ) ^ (2 * r - j) * (tilingCount m (2 * r - j) : ℤ)) =
        -(oddWalks m (2 * r) : ℤ) := by
      unfold oddWalks
      have hdiv : (2 * r + 1) / 2 = r := by omega
      rw [hdiv]; push_cast; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨2 * i + 1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have h2j : 2 * (j / 2) + 1 = j := by omega
        have hodd : Odd (2 * r - j) := ⟨r - j / 2 - 1, by omega⟩
        rw [hodd.neg_one_pow, h2j]; ring
    rw [hev_sum, hodd_sum]; ring
  have hQQ_coeff : ∀ i : ℕ, PowerSeries.coeff i ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) =
      if i = 0 then 2 else if i % 2 = 0 ∧ i ≤ m then -2 else 0 := by
    intro i
    simp only [map_add, Polynomial.coeff_coe, hQneg_coeff, coeff_Q_poly]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      by_cases hm : i ≤ m
      · by_cases hev : i % 2 = 0
        · have he : Even i := ⟨i / 2, by omega⟩
          simp [hm, hev, he.neg_one_pow]
        · have ho : Odd i := ⟨i / 2, by omega⟩
          simp [hm, hev, ho.neg_one_pow]
      · simp [hm]
  rw [hrhs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) * PowerSeries.coeff j (A * A_neg))] at hcoeff
  -- On the LHS, only even `i ∈ [0, 2k]` with `i ≤ m` contribute!
  have hlhs : ∑ i ∈ Finset.range (2 * k + 1),
      PowerSeries.coeff i ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) *
        PowerSeries.coeff (2 * k - i) (A * A_neg) =
      2 * ((evenWalks m (2 * k) : ℤ) - (oddWalks m (2 * k) : ℤ)) -
      2 * ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
        ((evenWalks m (2 * (k - r)) : ℤ) - (oddWalks m (2 * (k - r)) : ℤ)) := by
    rw [Finset.sum_range_succ']
    have h0 := hQQ_coeff 0
    simp only [↓reduceIte] at h0
    rw [h0, Nat.sub_zero, hAA k]
    have hrest : ∑ i ∈ Finset.range (2 * k),
        PowerSeries.coeff (i + 1) ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) *
          PowerSeries.coeff (2 * k - (i + 1)) (A * A_neg) =
        -2 * ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
          ((evenWalks m (2 * (k - r)) : ℤ) - (oddWalks m (2 * (k - r)) : ℤ)) := by
      have hsimp : ∑ i ∈ Finset.range (2 * k),
          PowerSeries.coeff (i + 1) ((Q_poly m : PowerSeries ℤ) + (Q_neg : PowerSeries ℤ)) *
            PowerSeries.coeff (2 * k - (i + 1)) (A * A_neg) =
          ∑ i ∈ (Finset.range (2 * k)).filter (fun i => (i + 1) % 2 = 0 ∧ i + 1 ≤ m),
            (-2 : ℤ) * PowerSeries.coeff (2 * k - (i + 1)) (A * A_neg) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hQQ_coeff (i + 1)]
        have hne : i + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        split_ifs <;> ring
      rw [hsimp, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        refine ⟨2 * r - 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have hsub : 2 * k - (i + 1) = 2 * (k - (i + 1) / 2) := by omega
        rw [hsub, hAA]
    linarith
  linarith

/-- Universal Parity-Difference Theorem (resolving Slavík 2026 Section 7, Bullet 3 for ALL `m ≥ 2`):
for every `m ≥ 2` and `k ≥ 0`, with `p = m / 2`,
`evenWalks m (2k) - oddWalks m (2k) = ∑_{j=0}^k tilingCount p (k - j) * tilingCount m (2j)`. -/
theorem even_sub_odd_formula (m k : ℕ) :
    (evenWalks m (2 * k) : ℤ) - (oddWalks m (2 * k) : ℤ) =
    ∑ j ∈ Finset.range (k + 1), (tilingCount (m / 2) (k - j) : ℤ) * (tilingCount m (2 * j) : ℤ) := by
  -- Both sides satisfy the EXACT same recurrence `X(k) - ∑_{r=1}^{min (m/2) k} X(k-r) = t_m(2k)`!
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hrec := even_sub_odd_recurrence m k
    have hrhs_rec :
        (∑ j ∈ Finset.range (k + 1), (tilingCount (m / 2) (k - j) : ℤ) * (tilingCount m (2 * j) : ℤ)) -
        ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
          (∑ j ∈ Finset.range (k - r + 1), (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ)) =
        (tilingCount m (2 * k) : ℤ) := by
      -- Peel off `j = k` from the first sum, where `tilingCount (m/2) 0 = 1`.
      rw [Finset.sum_range_succ, Nat.sub_self, tilingCount_zero]
      simp only [Nat.cast_one, one_mul]
      suffices hcancel :
          ∑ j ∈ Finset.range k, (tilingCount (m / 2) (k - j) : ℤ) * (tilingCount m (2 * j) : ℤ) =
          ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
            ∑ j ∈ Finset.range (k - r + 1), (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) by
        linarith
      -- Expand `tilingCount (m/2) (k - j)` via `tilingCount_succ` and swap sums!
      have hexp : ∀ j ∈ Finset.range k,
          (tilingCount (m / 2) (k - j) : ℤ) * (tilingCount m (2 * j) : ℤ) =
          ∑ r ∈ Finset.Icc 1 (min (m / 2) (k - j)),
            (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hkj : k - j = (k - j - 1) + 1 := by omega
        conv_lhs => rw [hkj, tilingCount_succ]
        rw [← hkj]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by
          have : k - j - r = k - r - j := by omega
          rw [this]
      rw [Finset.sum_congr rfl hexp]
      -- Both double sums are over the exact same pairs `(r, j)` with `1 ≤ r ≤ m/2`, `j + r ≤ k`!
      have hL : ∑ j ∈ Finset.range k, ∑ r ∈ Finset.Icc 1 (min (m / 2) (k - j)),
            (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) =
          ∑ j ∈ Finset.range k, ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
            if j + r ≤ k then (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [← Finset.sum_filter]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hR : ∑ r ∈ Finset.Icc 1 (min (m / 2) k), ∑ j ∈ Finset.range (k - r + 1),
            (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) =
          ∑ r ∈ Finset.Icc 1 (min (m / 2) k), ∑ j ∈ Finset.range k,
            if j + r ≤ k then (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hL, hR, Finset.sum_comm]
    have hih : ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
          ((evenWalks m (2 * (k - r)) : ℤ) - (oddWalks m (2 * (k - r)) : ℤ)) =
        ∑ r ∈ Finset.Icc 1 (min (m / 2) k),
          ∑ j ∈ Finset.range (k - r + 1), (tilingCount (m / 2) (k - r - j) : ℤ) * (tilingCount m (2 * j) : ℤ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      exact ih (k - r) (by omega)
    linarith

/-- Corollary (Slavík 2026 Section 7, Bullet 3 — Tribonacci case `m = 3`):
the difference between even and odd walks on a `1 × (2k)` board tiled by monominoes, dominoes,
and trominoes equals the sum of even-indexed Tribonacci tiling counts `∑_{j=0}^k t_3(2j)`. -/
theorem tribonacci_even_sub_odd (k : ℕ) :
    (evenWalks 3 (2 * k) : ℤ) - (oddWalks 3 (2 * k) : ℤ) =
    ∑ j ∈ Finset.range (k + 1), (tilingCount 3 (2 * j) : ℤ) := by
  rw [even_sub_odd_formula 3 k]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (3 : ℕ) / 2 = 1 := rfl
  rw [h1, tilingCount_one_eq_one]
  simp

/-! ## Section 4: Discriminant Bézout Identity & Self-Convolution Theorem (Slavík Section 7, Bullet 4) -/

/-- Exact integer discriminant magnitude `|Disc(x^m - x^(m-1) - ... - 1)|` (OEIS A106273),
defined division-free via the binomial expansion of `2^(m+1) m^m - (m+1)^(m+1)` around `m + 1`. -/
def discMag (m : ℕ) : ℤ :=
  ((m : ℤ) + 1) ^ (m - 1) +
  2 * ∑ r ∈ Finset.Icc 2 m, ((Nat.choose m r : ℤ) * ((m : ℤ) - 1) ^ (r - 2) * ((m : ℤ) + 1) ^ (m - r))

/-- Key identity: `(m - 1)^2 * discMag m = 2^(m + 1) * m^m - (m + 1)^(m + 1)` for all `m ≥ 2`. -/
theorem discMag_mul_sq (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℤ) - 1) ^ 2 * discMag m = 2 ^ (m + 1) * (m : ℤ) ^ m - ((m : ℤ) + 1) ^ (m + 1) := by
  unfold discMag
  set b : ℤ := (m : ℤ) + 1
  set d : ℤ := (m : ℤ) - 1
  have ha : 2 * (m : ℤ) = d + b := by omega
  have hbinom : (2 * (m : ℤ)) ^ m =
      b ^ m + (m : ℤ) * d * b ^ (m - 1) +
      d ^ 2 * ∑ r ∈ Finset.Icc 2 m, ((Nat.choose m r : ℤ) * d ^ (r - 2) * b ^ (m - r)) := by
    rw [ha, add_pow]
    have hsplit : Finset.range (m + 1) = {0, 1} ∪ Finset.Icc 2 m := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 m) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h01 : ∑ x ∈ ({0, 1} : Finset ℕ), d ^ x * b ^ (m - x) * (m.choose x : ℤ) =
        b ^ m + (m : ℤ) * d * b ^ (m - 1) := by
      have hne : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
      rw [Finset.sum_insert hne, Finset.sum_singleton]
      simp [Nat.choose_one_right]; ring
    rw [h01, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hpow : d ^ r = d ^ 2 * d ^ (r - 2) := by
      rw [← pow_add, show 2 + (r - 2) = r by omega]
    rw [hpow]; ring
  have h2pow : (2 : ℤ) ^ (m + 1) * (m : ℤ) ^ m = 2 * (2 * (m : ℤ)) ^ m := by
    rw [mul_pow, pow_succ]; ring
  have hbm : b ^ m = b * b ^ (m - 1) := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hbm1 : b ^ (m + 1) = b ^ 2 * b ^ (m - 1) := by
    rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
  rw [h2pow, hbinom, hbm, hbm1]
  -- Simplify `2*(b*b^{m-1} + m*d*b^{m-1}) - b^2*b^{m-1} = d^2 * b^{m-1}`
  have hcoef : 2 * (b + (m : ℤ) * d) - b ^ 2 = d ^ 2 := by
    dsimp [b, d]; ring
  calc d ^ 2 * (b ^ (m - 1) + 2 * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * d ^ (r - 2) * b ^ (m - r))
      = d ^ 2 * b ^ (m - 1) + 2 * (d ^ 2 * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * d ^ (r - 2) * b ^ (m - r)) := by ring
    _ = (2 * (b + (m : ℤ) * d) - b ^ 2) * b ^ (m - 1) +
        2 * (d ^ 2 * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * d ^ (r - 2) * b ^ (m - r)) := by rw [hcoef]
    _ = 2 * (b * b ^ (m - 1) + (m : ℤ) * d * b ^ (m - 1) +
        d ^ 2 * ∑ r ∈ Finset.Icc 2 m, (m.choose r : ℤ) * d ^ (r - 2) * b ^ (m - r)) - b ^ 2 * b ^ (m - 1) := by ring

/-- Auxiliary geometric-sum polynomial `S_m(x) = ∑_{j=0}^{m-1} (m+1)^(m-1-j) (2m)^j X^j`. -/
noncomputable def S_poly (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range m, Polynomial.C (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j

/-- Raw trinomial `R_m(x) = (1 - x) Q_m(x) = 1 - 2x + x^(m+1)`. -/
noncomputable def R_poly (m : ℕ) : Polynomial ℤ :=
  1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ (m + 1)

lemma one_sub_X_mul_Q_poly (m : ℕ) :
    (1 - Polynomial.X) * Q_poly m = R_poly m := by
  unfold Q_poly R_poly
  ext k
  simp only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_X]
  by_cases h0 : k = 0
  · subst h0
    have hsum : ∑ i ∈ Finset.Icc 1 m, (if (0 : ℕ) = i then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := (Finset.mem_Icc.mp hi).1; simp [show (0 : ℕ) ≠ i by omega]
    simp [hsum]
  · cases k with
    | zero => exact absurd rfl h0
    | succ r =>
      have hsum1 : ∑ i ∈ Finset.Icc 1 m, (if r + 1 = i then (1 : ℤ) else 0) =
          if r + 1 ≤ m then 1 else 0 := by
        by_cases hm : r + 1 ≤ m
        · rw [Finset.sum_eq_single (r + 1)]
          · simp [hm]
          · intro i _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hm⟩) hmem
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi => ?_
          have := (Finset.mem_Icc.mp hi).2; simp [show r + 1 ≠ i by omega]
      have hsum2 : ∑ i ∈ Finset.Icc 1 m, (if r = i then (1 : ℤ) else 0) =
          if 1 ≤ r ∧ r ≤ m then 1 else 0 := by
        by_cases hm : 1 ≤ r ∧ r ≤ m
        · rw [Finset.sum_eq_single r]
          · simp [hm]
          · intro i _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_Icc.mpr hm) hmem
        · simp only [hm, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          have hne : r ≠ i := by omega
          simp [hne]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow]
      rw [hsum1, hsum2]
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have h1m : 1 ≤ m := by omega
          have hne : (1 : ℕ) ≠ m + 1 := by omega
          simp [h1m, show m ≠ 0 by omega]
      · by_cases hrm : r + 1 ≤ m
        · have h1r : 1 ≤ r ∧ r ≤ m := ⟨by omega, by omega⟩
          have hne : r + 1 ≠ m + 1 := by omega
          simp [hr0, hrm, h1r, show r ≠ m by omega]
        · by_cases hreq : r = m
          · subst hreq; simp [hr0, show 1 ≤ r by omega]
          · have h1r : ¬ (1 ≤ r ∧ r ≤ m) := by omega
            have hne : r + 1 ≠ m + 1 := by omega
            simp [hr0, hrm, h1r, show r ≠ m by omega]

/-- Raw Bézout identity for `R_m` and `R_m'`:
`A_m(x) R_m(x) + B_m(x) R_m'(x) = (m + 1)^(m + 1) - 2^(m + 1) m^m`. -/
lemma raw_bezout_R (m : ℕ) :
    (Polynomial.C (((m : ℤ) + 1) ^ 2) * S_poly m) * R_poly m +
    (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) *
      Polynomial.derivative (R_poly m) =
    Polynomial.C (((m : ℤ) + 1) ^ (m + 1) - 2 ^ (m + 1) * (m : ℤ) ^ m) := by
  have hderiv : Polynomial.derivative (R_poly m) =
      -Polynomial.C 2 + Polynomial.C ((m : ℤ) + 1) * Polynomial.X ^ m := by
    unfold R_poly
    simp [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_pow]
  have hlin : Polynomial.C ((m : ℤ) + 1) * R_poly m - Polynomial.X * Polynomial.derivative (R_poly m) =
      Polynomial.C ((m : ℤ) + 1) - Polynomial.C (2 * (m : ℤ)) * Polynomial.X := by
    rw [hderiv]; unfold R_poly
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  have hgeom : (Polynomial.C ((m : ℤ) + 1) - Polynomial.C (2 * (m : ℤ)) * Polynomial.X) * S_poly m =
      Polynomial.C (((m : ℤ) + 1) ^ m) - Polynomial.C ((2 * (m : ℤ)) ^ m) * Polynomial.X ^ m := by
    unfold S_poly
    rw [Finset.mul_sum]
    have hsplit : ∀ j ∈ Finset.range m,
        (Polynomial.C ((m : ℤ) + 1) - Polynomial.C (2 * (m : ℤ)) * Polynomial.X) *
          (Polynomial.C (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j) =
        Polynomial.C (((m : ℤ) + 1) ^ (m - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j -
        Polynomial.C (((m : ℤ) + 1) ^ (m - (j + 1)) * (2 * (m : ℤ)) ^ (j + 1)) * Polynomial.X ^ (j + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hpow1 : ((m : ℤ) + 1) * ((m : ℤ) + 1) ^ (m - 1 - j) = ((m : ℤ) + 1) ^ (m - j) := by
        rw [← pow_succ', show m - 1 - j + 1 = m - j by omega]
      have hsub : m - 1 - j = m - (j + 1) := by omega
      rw [sub_mul, ← mul_assoc, ← map_mul, mul_assoc (Polynomial.C (2 * (m : ℤ))),
        mul_comm Polynomial.X (Polynomial.C (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j),
        ← mul_assoc (Polynomial.C (2 * (m : ℤ))), ← mul_assoc (Polynomial.C (2 * (m : ℤ))), ← map_mul]
      rw [show ((m : ℤ) + 1) * (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) =
          ((m : ℤ) + 1) ^ (m - j) * (2 * (m : ℤ)) ^ j by rw [← mul_assoc, hpow1]]
      rw [show (2 * (m : ℤ)) * (((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j) =
          ((m : ℤ) + 1) ^ (m - (j + 1)) * (2 * (m : ℤ)) ^ (j + 1) by
        rw [hsub, pow_succ]; ring]
      rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hsplit]
    -- Telescoping sum!
    set f : ℕ → Polynomial ℤ := fun j =>
      Polynomial.C (((m : ℤ) + 1) ^ (m - j) * (2 * (m : ℤ)) ^ j) * Polynomial.X ^ j
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have h := htele m
    dsimp only [f] at h
    rw [h]
    simp
  -- Combine `hlin`, `hgeom`, and `hderiv`!
  have h1 : (Polynomial.C (((m : ℤ) + 1) ^ 2) * S_poly m) * R_poly m +
      (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) *
        Polynomial.derivative (R_poly m) =
      Polynomial.C ((m : ℤ) + 1) *
        ((Polynomial.C ((m : ℤ) + 1) * R_poly m - Polynomial.X * Polynomial.derivative (R_poly m)) * S_poly m) +
      Polynomial.C ((2 * (m : ℤ)) ^ m) * Polynomial.derivative (R_poly m) := by
    simp only [sq, map_mul]; ring
  rw [h1, hlin, hgeom, hderiv]
  have h2pow : (2 : ℤ) ^ (m + 1) * (m : ℤ) ^ m = 2 * (2 * (m : ℤ)) ^ m := by
    rw [mul_pow, pow_succ]; ring
  have hmpow : ((m : ℤ) + 1) ^ (m + 1) = ((m : ℤ) + 1) * ((m : ℤ) + 1) ^ m := by
    rw [pow_succ']
  rw [h2pow, hmpow]
  simp only [map_sub, map_mul, map_ofNat]
  ring

/-- The degree-1 reduction quotient `q_m(x) = q_0 + q_1 x`. -/
noncomputable def q_poly (m : ℕ) : Polynomial ℤ :=
  Polynomial.C (((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 2) * (3 * (m : ℤ) - 1)) -
  Polynomial.C (((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 1)) * Polynomial.X

/-- Raw (unreduced by `(m - 1)^2`) Bézout polynomial `U_raw m` for `(Q_m, Q_m')`. -/
noncomputable def U_raw (m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X) * (Polynomial.C (((m : ℤ) + 1) ^ 2) * S_poly m) -
  (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) +
  q_poly m * Polynomial.derivative (Q_poly m)

/-- Raw (unreduced by `(m - 1)^2`) Bézout polynomial `V_raw m` for `(Q_m, Q_m')`. -/
noncomputable def V_raw (m : ℕ) : Polynomial ℤ :=
  (1 - Polynomial.X) *
    (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m) -
  q_poly m * Q_poly m

/-- Raw Bézout identity for `(Q_m, Q_m')` in `ℤ[X]`:
`U_raw m * Q_poly m + V_raw m * derivative (Q_poly m) = -C ((m - 1)^2 * discMag m)`. -/
lemma raw_bezout_Q (m : ℕ) (hm : 2 ≤ m) :
    U_raw m * Q_poly m + V_raw m * Polynomial.derivative (Q_poly m) =
    -Polynomial.C (((m : ℤ) - 1) ^ 2 * discMag m) := by
  have hRQ := one_sub_X_mul_Q_poly m
  have hR' : Polynomial.derivative (R_poly m) =
      (1 - Polynomial.X) * Polynomial.derivative (Q_poly m) - Q_poly m := by
    rw [← hRQ, Polynomial.derivative_mul]
    simp [Polynomial.derivative_sub]
    ring
  have hraw := raw_bezout_R m
  rw [hR', ← hRQ] at hraw
  have hdisc := discMag_mul_sq m hm
  have hneg : -Polynomial.C (((m : ℤ) - 1) ^ 2 * discMag m) =
      Polynomial.C (((m : ℤ) + 1) ^ (m + 1) - 2 ^ (m + 1) * (m : ℤ) ^ m) := by
    rw [hdisc, ← map_neg]; congr 1; ring
  rw [hneg, ← hraw]
  unfold U_raw V_raw
  ring

/-- Key congruence lemma: for any `b, d : ℤ` and `r : ℕ`,
`(b + d)^r ≡ b^r + r * d * b^(r - 1) [ZMOD d^2]` (for `r ≥ 1`). -/
lemma pow_add_modEq_sq (b d : ℤ) : ∀ r : ℕ, 1 ≤ r →
    (b + d) ^ r ≡ b ^ r + (r : ℤ) * d * b ^ (r - 1) [ZMOD d ^ 2] := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [Int.ModEq.refl]
    | succ j =>
      have h1 := ih (by omega)
      have hmul : (b + d) ^ (j + 1) * (b + d) ≡
          (b ^ (j + 1) + ((j + 1 : ℕ) : ℤ) * d * b ^ j) * (b + d) [ZMOD d ^ 2] :=
        h1.mul_right (b + d)
      rw [← pow_succ] at hmul
      refine hmul.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-((j + 1 : ℕ) : ℤ) * b ^ j, ?_⟩
      push_cast; rw [pow_succ]; ring

lemma coeff_S_poly (m j : ℕ) :
    (S_poly m).coeff j = if j < m then ((m : ℤ) + 1) ^ (m - 1 - j) * (2 * (m : ℤ)) ^ j else 0 := by
  unfold S_poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < m
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro i _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_range.mpr hj) hmem
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [show j ≠ i by omega]

lemma coeff_q_poly (m j : ℕ) :
    (q_poly m).coeff j =
      if j = 0 then ((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 2) * (3 * (m : ℤ) - 1)
      else if j = 1 then -(((m : ℤ) + 1) * (2 * (m : ℤ)) ^ (m - 1))
      else 0 := by
  unfold q_poly
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  by_cases h0 : j = 0
  · subst h0; simp
  · by_cases h1 : j = 1
    · subst h1; simp
    · simp [h0, h1, Ne.symm h1]

lemma coeff_q_mul_Q (m k : ℕ) :
    (q_poly m * Q_poly m).coeff k =
      (q_poly m).coeff 0 * (Q_poly m).coeff k +
      if k = 0 then 0 else (q_poly m).coeff 1 * (Q_poly m).coeff (k - 1) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (q_poly m).coeff i * (Q_poly m).coeff j)]
  cases k with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range r, (q_poly m).coeff (x + 1 + 1) * (Q_poly m).coeff (r - (x + 1)) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [coeff_q_poly]; simp
    simp [hrest]; ring

lemma coeff_B_poly (m k : ℕ) :
    (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m).coeff k =
      if k = 0 then (2 * (m : ℤ)) ^ m
      else if k ≤ m then -(((m : ℤ) + 1) ^ (m + 1 - k) * (2 * (m : ℤ)) ^ (k - 1))
      else 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, mul_assoc, Polynomial.coeff_C_mul]
  cases k with
  | zero => simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, coeff_S_poly]
    by_cases hr : r < m
    · have hle : r + 1 ≤ m := by omega
      have hpow : ((m : ℤ) + 1) * (((m : ℤ) + 1) ^ (m - 1 - r) * (2 * (m : ℤ)) ^ r) =
          ((m : ℤ) + 1) ^ (m + 1 - (r + 1)) * (2 * (m : ℤ)) ^ (r + 1 - 1) := by
        rw [← mul_assoc, ← pow_succ', show m - 1 - r + 1 = m + 1 - (r + 1) by omega, Nat.add_sub_cancel]
      simp only [Nat.succ_ne_zero, ↓reduceIte, hr, hle, zero_sub, hpow]
    · have hle : ¬ (r + 1 ≤ m) := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hr, hle, mul_zero, sub_zero]

lemma coeff_V_raw (m k : ℕ) :
    (V_raw m).coeff k =
      ((Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m).coeff k -
       (if k = 0 then 0 else
        (Polynomial.C ((2 * (m : ℤ)) ^ m) - Polynomial.C ((m : ℤ) + 1) * Polynomial.X * S_poly m).coeff (k - 1))) -
      (q_poly m * Q_poly m).coeff k := by
  unfold V_raw
  rw [Polynomial.coeff_sub, sub_mul, one_mul, Polynomial.coeff_sub]
  cases k with
  | zero => simp
  | succ r => simp [Polynomial.coeff_X_mul]

/-- Exact formula for `(V_raw m).coeff 0`. -/
lemma coeff_V_raw_zero (m : ℕ) (hm : 2 ≤ m) :
    (V_raw m).coeff 0 = ((m : ℤ) - 1) ^ 2 * (2 * (m : ℤ)) ^ (m - 2) := by
  rw [coeff_V_raw, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_Q_poly]
  simp only [↓reduceIte, sub_zero, add_zero, mul_one]
  have hpow : (2 * (m : ℤ)) ^ m = (2 * (m : ℤ)) ^ (m - 2) * (2 * (m : ℤ)) ^ 2 := by
    rw [← pow_add, show m - 2 + 2 = m by omega]
  rw [hpow]; ring

/-- `(V_raw m).coeff k = 0` for all `k ≥ m` (when `m ≥ 2`). -/
lemma coeff_V_raw_eq_zero_of_ge (m k : ℕ) (hm : 2 ≤ m) (hk : m ≤ k) :
    (V_raw m).coeff k = 0 := by
  rw [coeff_V_raw, coeff_B_poly, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_q_poly,
    coeff_Q_poly, coeff_Q_poly]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  by_cases hkeq : k = m
  · rw [hkeq] at hk0 hk1 ⊢
    simp only [hk0, hk1, le_refl, show m - 1 ≤ m by omega, ↓reduceIte, Nat.one_ne_zero]
    have hpow1 : ((m : ℤ) + 1) ^ (m + 1 - m) = (m : ℤ) + 1 := by
      rw [show m + 1 - m = 1 by omega, pow_one]
    have hpow2 : ((m : ℤ) + 1) ^ (m + 1 - (m - 1)) = ((m : ℤ) + 1) ^ 2 := by
      rw [show m + 1 - (m - 1) = 2 by omega]
    have ha : (2 * (m : ℤ)) ^ (m - 1) = (2 * (m : ℤ)) * (2 * (m : ℤ)) ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hpow1, hpow2, hsub, ha]; ring
  · by_cases hkm1 : k = m + 1
    · subst hkm1
      simp only [Nat.succ_ne_zero, show ¬ (m + 1 ≤ m) by omega, Nat.add_sub_cancel,
        show m ≠ 0 by omega, le_refl, ↓reduceIte]
      have hpow1 : ((m : ℤ) + 1) ^ (m + 1 - m) = (m : ℤ) + 1 := by
        rw [show m + 1 - m = 1 by omega, pow_one]
      rw [hpow1]; ring
    · have hgt : ¬ (k ≤ m) := by omega
      have hgt1 : ¬ (k - 1 ≤ m) := by omega
      simp only [hk0, hk1, hgt, hgt1, ↓reduceIte, Nat.one_ne_zero]
      ring

/-- Divisibility of every coefficient of `V_raw m` by `(m - 1)^2` for all `m ≥ 2`. -/
lemma coeff_V_raw_divisible (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ((m : ℤ) - 1) ^ 2 ∣ (V_raw m).coeff k := by
  set b : ℤ := (m : ℤ) + 1
  set d : ℤ := (m : ℤ) - 1
  set a : ℤ := 2 * (m : ℤ)
  have hab : a = b + d := by dsimp [a, b, d]; ring
  by_cases hk0 : k = 0
  · subst hk0; rw [coeff_V_raw_zero m hm]; exact ⟨a ^ (m - 2), rfl⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [coeff_V_raw, coeff_B_poly, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_q_poly,
      coeff_Q_poly, coeff_Q_poly]
    have hm1 : 1 ≤ m := by omega
    simp only [Nat.one_ne_zero, hm1, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.add_sub_cancel]
    rw [← Int.modEq_zero_iff_dvd]
    have ha_m : a ^ m ≡ b ^ m + (m : ℤ) * d * b ^ (m - 1) [ZMOD d ^ 2] := by
      rw [hab]; exact pow_add_modEq_sq b d m (by omega)
    have ha_m1 : a ^ (m - 1) ≡ b ^ (m - 1) + ((m - 1 : ℕ) : ℤ) * d * b ^ (m - 2) [ZMOD d ^ 2] := by
      rw [hab]; exact pow_add_modEq_sq b d (m - 1) (by omega)
    have hq1_mod : -(b * a ^ (m - 1)) ≡ -b ^ m [ZMOD d ^ 2] := by
      have h1 := ha_m1.mul_left (-b)
      have h2 : -b * a ^ (m - 1) = -(b * a ^ (m - 1)) := by ring
      rw [h2] at h1
      refine h1.trans ?_
      rw [Int.modEq_iff_dvd]
      have hcast : ((m - 1 : ℕ) : ℤ) = d := by omega
      have hbm : b ^ m = b * b ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
      rw [hcast, hbm]
      exact ⟨b * b ^ (m - 2), by ring⟩
    have hq0_mod : b * a ^ (m - 2) * (3 * (m : ℤ) - 1) ≡ b ^ m + d * b ^ (m - 1) [ZMOD d ^ 2] := by
      by_cases hm2 : m = 2
      · subst hm2; norm_num [a, b, d, Int.ModEq]
      · have ha_m2 : a ^ (m - 2) ≡ b ^ (m - 2) + ((m - 2 : ℕ) : ℤ) * d * b ^ (m - 3) [ZMOD d ^ 2] := by
          rw [hab]; exact pow_add_modEq_sq b d (m - 2) (by omega)
        have h1 := (ha_m2.mul_left b).mul_right (3 * (m : ℤ) - 1)
        refine h1.trans ?_
        rw [Int.modEq_iff_dvd]
        have hcast : ((m - 2 : ℕ) : ℤ) = d - 1 := by omega
        have h3m : 3 * (m : ℤ) - 1 = b + 2 * d := by dsimp [b, d]; ring
        have hbm : b ^ m = b ^ 2 * b ^ (m - 2) := by rw [← pow_add, show 2 + (m - 2) = m by omega]
        have hbm1 : b ^ (m - 1) = b * b ^ (m - 2) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
        have hbm2 : b ^ (m - 2) = b * b ^ (m - 3) := by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
        rw [hcast, h3m, hbm, hbm1]
        refine ⟨-2 * (d - 1) * b * b ^ (m - 3) - b * b ^ (m - 2), ?_⟩
        rw [hbm2]; ring
    have ha_m' : a ^ m ≡ b ^ m + d * b ^ (m - 1) [ZMOD d ^ 2] := by
      refine ha_m.trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-b ^ (m - 1), ?_⟩
      have : (m : ℤ) = d + 1 := by dsimp [d]; ring
      rw [this]; ring
    have hcomb := (((Int.ModEq.refl (-b ^ m)).sub ha_m').sub
      ((hq0_mod.mul_right (-1)).add hq1_mod))
    refine hcomb.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨0, by ring⟩
  by_cases hkm : k < m
  · -- `2 ≤ k < m`
    rw [coeff_V_raw, coeff_B_poly, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_q_poly,
      coeff_Q_poly, coeff_Q_poly]
    have hle1 : k ≤ m := by omega
    have hle2 : k - 1 ≤ m := by omega
    have hk1_ne : k - 1 ≠ 0 := by omega
    simp only [hk0, hk1_ne, hle1, hle2, ↓reduceIte, Nat.one_ne_zero]
    have hb1 : b ^ (m + 1 - (k - 1)) = b ^ 2 * b ^ (m - k) := by
      rw [← pow_add, show 2 + (m - k) = m + 1 - (k - 1) by omega]
    have hb2 : b ^ (m + 1 - k) = b * b ^ (m - k) := by
      rw [← pow_succ', show m - k + 1 = m + 1 - k by omega]
    have ha1 : a ^ (k - 1) = a * a ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have ha2 : a ^ (m - 1) = a * a ^ (m - 2) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    have hsub : k - 1 - 1 = k - 2 := by omega
    have hpow_a : a ^ (m - 2) = a ^ (k - 2) * a ^ (m - k) := by
      rw [← pow_add, show k - 2 + (m - k) = m - 2 by omega]
    have hdvd_sub : d ∣ a ^ (m - k) - b ^ (m - k) := by
      rw [← Int.modEq_iff_dvd]
      have h1 : a ≡ b [ZMOD d] := by rw [Int.modEq_iff_dvd]; exact ⟨-1, by dsimp [a, b, d]; ring⟩
      exact h1.symm.pow (m - k)
    obtain ⟨w, hw⟩ := hdvd_sub
    refine ⟨b * a ^ (k - 2) * w, ?_⟩
    have halg : -(b ^ (m + 1 - k) * a ^ (k - 1)) - -(b ^ (m + 1 - (k - 1)) * a ^ (k - 1 - 1)) -
        (b * a ^ (m - 2) * (3 * (m : ℤ) - 1) * -1 + -(b * a ^ (m - 1)) * -1) =
        d * b * a ^ (k - 2) * (a ^ (m - k) - b ^ (m - k)) := by
      rw [hb1, hb2, ha1, ha2, hsub, hpow_a]
      dsimp [a, b, d]; ring
    rw [halg, hw]; ring
  · rw [coeff_V_raw_eq_zero_of_ge m k hm (by omega)]
    exact dvd_zero _

/-- Divisibility of every coefficient of `U_raw m` by `(m - 1)^2` — deduced directly from
`raw_bezout_Q` and `coeff_V_raw_divisible` because `Q_poly m` has constant term `1`. -/
lemma coeff_U_raw_divisible (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ((m : ℤ) - 1) ^ 2 ∣ (U_raw m).coeff k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hbez := congrArg (fun p : Polynomial ℤ => p.coeff k) (raw_bezout_Q m hm)
    simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C] at hbez
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (U_raw m).coeff i * (Q_poly m).coeff j),
      Finset.sum_range_succ, Nat.sub_self, coeff_Q_poly] at hbez
    simp only [↓reduceIte, mul_one] at hbez
    have hsum_dvd : ((m : ℤ) - 1) ^ 2 ∣
        ∑ i ∈ Finset.range k, (U_raw m).coeff i * (Q_poly m).coeff (k - i) :=
      Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (ih i (Finset.mem_range.mp hi)) _
    have hV_dvd : ((m : ℤ) - 1) ^ 2 ∣ (V_raw m * Polynomial.derivative (Q_poly m)).coeff k := by
      rw [Polynomial.coeff_mul]
      exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (coeff_V_raw_divisible m hm x.1) _
    have hrhs_dvd : ((m : ℤ) - 1) ^ 2 ∣ -(if k = 0 then ((m : ℤ) - 1) ^ 2 * discMag m else 0) := by
      by_cases h0 : k = 0 <;> simp [h0]
    have hEq : (U_raw m).coeff k =
        -(if k = 0 then ((m : ℤ) - 1) ^ 2 * discMag m else 0) -
        (∑ i ∈ Finset.range k, (U_raw m).coeff i * (Q_poly m).coeff (k - i)) -
        (V_raw m * Polynomial.derivative (Q_poly m)).coeff k := by linarith
    rw [hEq]
    exact dvd_sub (dvd_sub hrhs_dvd hsum_dvd) hV_dvd

/-- Explicit integer Bézout polynomial `U_poly m = U_raw m / (m - 1)^2` in `ℤ[X]`. -/
noncomputable def U_poly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ (U_raw m).support, Polynomial.C ((U_raw m).coeff k / ((m : ℤ) - 1) ^ 2) * Polynomial.X ^ k

/-- Explicit integer Bézout polynomial `V_poly m = V_raw m / (m - 1)^2` in `ℤ[X]`. -/
noncomputable def V_poly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ (V_raw m).support, Polynomial.C ((V_raw m).coeff k / ((m : ℤ) - 1) ^ 2) * Polynomial.X ^ k

lemma coeff_U_poly (m k : ℕ) :
    (U_poly m).coeff k = (U_raw m).coeff k / ((m : ℤ) - 1) ^ 2 := by
  unfold U_poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ (U_raw m).support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, Int.zero_ediv]
    · intro i hi; simp [show k ≠ i by rintro rfl; exact hk hi]

lemma coeff_V_poly (m k : ℕ) :
    (V_poly m).coeff k = (V_raw m).coeff k / ((m : ℤ) - 1) ^ 2 := by
  unfold V_poly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ (V_raw m).support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, Int.zero_ediv]
    · intro i hi; simp [show k ≠ i by rintro rfl; exact hk hi]

lemma C_sq_mul_U_poly (m : ℕ) (hm : 2 ≤ m) :
    Polynomial.C (((m : ℤ) - 1) ^ 2) * U_poly m = U_raw m := by
  ext k
  rw [Polynomial.coeff_C_mul, coeff_U_poly]
  exact Int.mul_ediv_cancel' (coeff_U_raw_divisible m hm k)

lemma C_sq_mul_V_poly (m : ℕ) (hm : 2 ≤ m) :
    Polynomial.C (((m : ℤ) - 1) ^ 2) * V_poly m = V_raw m := by
  ext k
  rw [Polynomial.coeff_C_mul, coeff_V_poly]
  exact Int.mul_ediv_cancel' (coeff_V_raw_divisible m hm k)

/-- Main Theorem (Explicit Discriminant Bézout Identity for ALL `m ≥ 2`):
in `ℤ[X]`, `U_poly m * Q_poly m + V_poly m * derivative (Q_poly m) = -C (discMag m)`. -/
theorem bezout_identity_Q (m : ℕ) (hm : 2 ≤ m) :
    U_poly m * Q_poly m + V_poly m * Polynomial.derivative (Q_poly m) = -Polynomial.C (discMag m) := by
  have hne : Polynomial.C (((m : ℤ) - 1) ^ 2) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h0
    nlinarith
  apply mul_left_cancel₀ hne
  have h1 : Polynomial.C (((m : ℤ) - 1) ^ 2) *
      (U_poly m * Q_poly m + V_poly m * Polynomial.derivative (Q_poly m)) =
      U_raw m * Q_poly m + V_raw m * Polynomial.derivative (Q_poly m) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, C_sq_mul_U_poly m hm, C_sq_mul_V_poly m hm]
  rw [h1, raw_bezout_Q m hm]
  simp [map_mul]

lemma V_poly_coeff_zero (m : ℕ) (hm : 2 ≤ m) :
    (V_poly m).coeff 0 = (2 * (m : ℤ)) ^ (m - 2) := by
  have h1 := congrArg (fun p : Polynomial ℤ => p.coeff 0) (C_sq_mul_V_poly m hm)
  simp only [Polynomial.coeff_C_mul] at h1
  rw [coeff_V_raw_zero m hm] at h1
  exact mul_left_cancel₀ (by nlinarith : ((m : ℤ) - 1) ^ 2 ≠ 0) h1

lemma V_poly_natDegree_lt (m : ℕ) (hm : 2 ≤ m) :
    ∀ k, m ≤ k → (V_poly m).coeff k = 0 := by
  intro k hk
  have h1 := congrArg (fun p : Polynomial ℤ => p.coeff k) (C_sq_mul_V_poly m hm)
  simp only [Polynomial.coeff_C_mul] at h1
  rw [coeff_V_raw_eq_zero_of_ge m k hm hk] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by nlinarith)

lemma U_poly_natDegree_lt (m : ℕ) (hm : 2 ≤ m) :
    ∀ k, m - 1 ≤ k → (U_poly m).coeff k = 0 := by
  intro k hk
  by_contra hne
  have hU_ne : U_poly m ≠ 0 := fun h => hne (by simp [h])
  have hQ_ne : Q_poly m ≠ 0 := fun h => by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    rw [coeff_Q_poly] at this; simp at this
  have hd_ge : m - 1 ≤ (U_poly m).natDegree :=
    le_trans hk (Polynomial.le_natDegree_of_ne_zero hne)
  have hQ_deg : (Q_poly m).natDegree = m := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro r hr; rw [coeff_Q_poly]; simp [show r ≠ 0 by omega, show ¬ (r ≤ m) by omega]
    · rw [coeff_Q_poly]; simp [show m ≠ 0 by omega]
  have hUQ_deg : (U_poly m * Q_poly m).natDegree = (U_poly m).natDegree + m := by
    rw [Polynomial.natDegree_mul hU_ne hQ_ne, hQ_deg]
  have hbez := bezout_identity_Q m hm
  have hUQ_eq : U_poly m * Q_poly m = -Polynomial.C (discMag m) - V_poly m * Polynomial.derivative (Q_poly m) := by
    linear_combination hbez
  have hrhs_coeff : (U_poly m * Q_poly m).coeff ((U_poly m).natDegree + m) = 0 := by
    rw [hUQ_eq, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C]
    have hne0 : (U_poly m).natDegree + m ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, neg_zero, zero_sub, neg_eq_zero]
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx1 : m ≤ x.1
    · rw [V_poly_natDegree_lt m hm x.1 hx1, zero_mul]
    · have hQd : (Polynomial.derivative (Q_poly m)).coeff x.2 = 0 := by
        rw [Polynomial.coeff_derivative, coeff_Q_poly]
        simp [show ¬ (x.2 + 1 ≤ m) by omega]
      rw [hQd, mul_zero]
  have hlc : (U_poly m * Q_poly m).coeff ((U_poly m).natDegree + m) ≠ 0 := by
    rw [← hUQ_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hU_ne hQ_ne)
  exact hlc hrhs_coeff

/-- Main Theorem (Universal Discriminant-Scaled Self-Convolution Identity for ALL `m ≥ 2`, ALL `n ≥ 0`,
resolving Slavík 2026 Section 7, Bullet 4):
multiplying the `m`-bonacci self-convolution by `discMag m` (OEIS A106273) yields an explicit
integer-coefficient linear combination of `t_m(n - k)` and `(n + 1 - k) * t_m(n + 1 - k)`. -/
theorem self_convolution_discriminant_identity (m n : ℕ) (hm : 2 ≤ m) :
    discMag m * (∑ i ∈ Finset.range (n + 1), (tilingCount m i : ℤ) * (tilingCount m (n - i) : ℤ)) =
    ∑ k ∈ Finset.range m, (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) -
    ∑ k ∈ Finset.range (m - 1), (U_poly m).coeff k * tInt m ((n : ℤ) - k) := by
  -- Work in `PowerSeries ℤ`!
  set A := A_series m with hA_def
  set dA : PowerSeries ℤ := PowerSeries.mk fun r => ((r + 1 : ℕ) : ℤ) * (tilingCount m (r + 1) : ℤ) with hdA_def
  -- Differentiate `(Q_poly m : PowerSeries ℤ) * A = 1`:
  -- `(derivative (Q_poly m) : PowerSeries ℤ) * A + (Q_poly m : PowerSeries ℤ) * dA = 0`!
  have hQ'A : (Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * A +
      (Q_poly m : PowerSeries ℤ) * dA = 0 := by
    ext r
    have hQA := congrArg (PowerSeries.coeff (r + 1)) (Q_poly_mul_A_series m)
    rw [PowerSeries.coeff_one] at hQA
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hQA
    -- Multiply `coeff (r + 1) (Q * A) = 0` by `r + 1` and split `r + 1 = x.1 + x.2`!
    rw [PowerSeries.coeff_mul] at hQA
    have hmul0 : ((r + 1 : ℕ) : ℤ) * ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
        PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ) * PowerSeries.coeff x.2 A = 0 := by
      rw [hQA, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hsplit : ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
        ((r + 1 : ℕ) : ℤ) * (PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ) * PowerSeries.coeff x.2 A) =
        ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
          ((x.1 : ℤ) * PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ)) * PowerSeries.coeff x.2 A +
        ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
          PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ) * ((x.2 : ℤ) * PowerSeries.coeff x.2 A) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have hcast : ((r + 1 : ℕ) : ℤ) = (x.1 : ℤ) + (x.2 : ℤ) := by exact_mod_cast hx.symm
      rw [hcast]; ring
    rw [hsplit] at hmul0
    have h1 : ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
        ((x.1 : ℤ) * PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ)) * PowerSeries.coeff x.2 A =
        PowerSeries.coeff r ((Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * A) := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i : ℤ) * PowerSeries.coeff i (Q_poly m : PowerSeries ℤ)) * PowerSeries.coeff j A),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * PowerSeries.coeff j A),
        Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Polynomial.coeff_coe, Polynomial.coeff_derivative]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 : ∑ x ∈ HasAntidiagonal.antidiagonal (r + 1),
        PowerSeries.coeff x.1 (Q_poly m : PowerSeries ℤ) * ((x.2 : ℤ) * PowerSeries.coeff x.2 A) =
        PowerSeries.coeff r ((Q_poly m : PowerSeries ℤ) * dA) := by
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Q_poly m : PowerSeries ℤ) * ((j : ℤ) * PowerSeries.coeff j A)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (Q_poly m : PowerSeries ℤ) * PowerSeries.coeff j dA),
        Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, hdA_def, hA_def,
        A_series, PowerSeries.coeff_mk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hsub : r + 1 - i = (r - i) + 1 := by omega
      rw [hsub]
    rw [h1, h2] at hmul0
    simpa [map_add] using hmul0
  -- Multiply `hQ'A` by `A`: `Q' * A^2 = - dA`!
  have hQ'A2 : (Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * (A * A) = -dA := by
    have h := congrArg (· * A) hQ'A
    have hQA := Q_poly_mul_A_series m
    have h1 : ((Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * A +
        (Q_poly m : PowerSeries ℤ) * dA) * A =
        (Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * (A * A) +
        ((Q_poly m : PowerSeries ℤ) * A) * dA := by ring
    rw [h1, hQA, one_mul, zero_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Lift `bezout_identity_Q` to `PowerSeries ℤ` and multiply by `A * A`!
  have hbez_ps : (U_poly m : PowerSeries ℤ) * (Q_poly m : PowerSeries ℤ) +
      (V_poly m : PowerSeries ℤ) * (Polynomial.derivative (Q_poly m) : PowerSeries ℤ) =
      -PowerSeries.C (discMag m) := by
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (bezout_identity_Q m hm)
    simpa [map_add, map_mul, map_neg, Polynomial.coe_C] using h
  have hkey : PowerSeries.C (discMag m) * (A * A) =
      (V_poly m : PowerSeries ℤ) * dA - (U_poly m : PowerSeries ℤ) * A := by
    have h := congrArg (· * (A * A)) hbez_ps
    have hQA := Q_poly_mul_A_series m
    have h1 : ((U_poly m : PowerSeries ℤ) * (Q_poly m : PowerSeries ℤ) +
        (V_poly m : PowerSeries ℤ) * (Polynomial.derivative (Q_poly m) : PowerSeries ℤ)) * (A * A) =
        (U_poly m : PowerSeries ℤ) * ((Q_poly m : PowerSeries ℤ) * A) * A +
        (V_poly m : PowerSeries ℤ) * ((Polynomial.derivative (Q_poly m) : PowerSeries ℤ) * (A * A)) := by
      ring
    rw [h1, hQA, mul_one, hQ'A2] at h
    linear_combination h
  -- Extract coefficient `n`!
  have hcoeff := congrArg (PowerSeries.coeff n) hkey
  have hlhs : PowerSeries.coeff n (PowerSeries.C (discMag m) * (A * A)) =
      discMag m * ∑ i ∈ Finset.range (n + 1), (tilingCount m i : ℤ) * (tilingCount m (n - i) : ℤ) := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j A)]
    simp [hA_def, A_series]
  have hVdA : PowerSeries.coeff n ((V_poly m : PowerSeries ℤ) * dA) =
      ∑ k ∈ Finset.range m, (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (V_poly m : PowerSeries ℤ) * PowerSeries.coeff j dA)]
    have h1 : ∑ k ∈ Finset.range (n + 1),
        (V_poly m).coeff k * PowerSeries.coeff (n - k) dA =
        ∑ k ∈ Finset.range (max (n + 1) m),
          if k ≤ n then (V_poly m).coeff k * PowerSeries.coeff (n - k) dA else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : ∑ k ∈ Finset.range m,
        (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) =
        ∑ k ∈ Finset.range (max (n + 1) m),
          if k < m then (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [Polynomial.coeff_coe]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkn : k ≤ n
    · by_cases hkm : k < m
      · simp only [hkn, hkm, ↓reduceIte, hdA_def, PowerSeries.coeff_mk]
        have hpos : (n : ℤ) + 1 - k = ((n - k + 1 : ℕ) : ℤ) := by omega
        rw [hpos, tInt_ofNat]; ring
      · simp only [hkn, hkm, ↓reduceIte, V_poly_natDegree_lt m hm k (by omega), zero_mul]
    · by_cases hkm : k < m
      · simp only [hkn, hkm, ↓reduceIte]
        by_cases hkeq : k = n + 1
        · subst hkeq; simp
        · have hneg : (n : ℤ) + 1 - k < 0 := by omega
          rw [tInt_neg m hneg, mul_zero]
      · simp [hkn, hkm]
  have hUA : PowerSeries.coeff n ((U_poly m : PowerSeries ℤ) * A) =
      ∑ k ∈ Finset.range (m - 1), (U_poly m).coeff k * tInt m ((n : ℤ) - k) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (U_poly m : PowerSeries ℤ) * PowerSeries.coeff j A)]
    have h1 : ∑ k ∈ Finset.range (n + 1),
        (U_poly m).coeff k * PowerSeries.coeff (n - k) A =
        ∑ k ∈ Finset.range (max (n + 1) (m - 1)),
          if k ≤ n then (U_poly m).coeff k * PowerSeries.coeff (n - k) A else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : ∑ k ∈ Finset.range (m - 1),
        (U_poly m).coeff k * tInt m ((n : ℤ) - k) =
        ∑ k ∈ Finset.range (max (n + 1) (m - 1)),
          if k < m - 1 then (U_poly m).coeff k * tInt m ((n : ℤ) - k) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    simp only [Polynomial.coeff_coe]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkn : k ≤ n
    · by_cases hkm : k < m - 1
      · simp only [hkn, hkm, ↓reduceIte, hA_def, A_series, PowerSeries.coeff_mk]
        have hpos : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by omega
        rw [hpos, tInt_ofNat]
      · simp only [hkn, hkm, ↓reduceIte, U_poly_natDegree_lt m hm k (by omega), zero_mul]
    · by_cases hkm : k < m - 1
      · simp only [hkn, hkm, ↓reduceIte]
        have hneg : (n : ℤ) - k < 0 := by omega
        rw [tInt_neg m hneg, mul_zero]
      · simp [hkn, hkm]
  rw [hlhs, map_sub, hVdA, hUA] at hcoeff
  exact hcoeff

/-! ## Section 5: Odd-Order `2^(m - 2)` Cancellation and Exact Minimal Denominator -/

/-- For odd `m ≥ 3`, `2^(m - 2)` divides `discMag m`! -/
theorem two_pow_dvd_discMag_odd (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) :
    (2 : ℤ) ^ (m - 2) ∣ discMag m := by
  obtain ⟨r, rfl⟩ := hodd
  have hr : 1 ≤ r := by omega
  have hmul := discMag_mul_sq (2 * r + 1) (by omega)
  -- `((2r)^2) * discMag (2r+1) = 2^(2r+2) * (2r+1)^(2r+1) - (2r+2)^(2r+2) = 2^(2r+2) * ((2r+1)^(2r+1) - (r+1)^(2r+2))`
  have hrhs : (2 : ℤ) ^ (2 * r + 1 + 1) * ((2 * r + 1 : ℕ) : ℤ) ^ (2 * r + 1) -
      (((2 * r + 1 : ℕ) : ℤ) + 1) ^ (2 * r + 1 + 1) =
      (2 : ℤ) ^ (2 * r + 2) * (((2 * r + 1 : ℕ) : ℤ) ^ (2 * r + 1) - ((r : ℤ) + 1) ^ (2 * r + 2)) := by
    have h2 : (((2 * r + 1 : ℕ) : ℤ) + 1) = 2 * ((r : ℤ) + 1) := by push_cast; ring
    rw [h2, mul_pow]; ring
  have hlhs : (((2 * r + 1 : ℕ) : ℤ) - 1) ^ 2 = 4 * (r : ℤ) ^ 2 := by push_cast; ring
  rw [hlhs, hrhs] at hmul
  have h4 : (2 : ℤ) ^ (2 * r + 2) = 4 * (2 : ℤ) ^ (2 * r) := by
    rw [show 2 * r + 2 = 2 * r + 1 + 1 by omega, pow_succ, pow_succ]; ring
  rw [h4] at hmul
  have hcancel : (r : ℤ) ^ 2 * discMag (2 * r + 1) =
      (2 : ℤ) ^ (2 * r) * (((2 * r + 1 : ℕ) : ℤ) ^ (2 * r + 1) - ((r : ℤ) + 1) ^ (2 * r + 2)) := by
    linarith
  -- Wait: `r` may be even! So use the exact binomial expansion of `((2r+1)^(2r+1) - (r+1)^(2r+2))` mod `r^2`!
  -- `2r + 1 = (r + 1) + r`, so `(2r + 1)^(2r + 1) = (r+1)^(2r+1) + (2r+1)*r*(r+1)^(2r) + r^2 * (...)`!
  -- Subtract `(r+1)^(2r+2) = (r+1)*(r+1)^(2r+1)`:
  -- `(r+1)^(2r+1) + (2r+1)*r*(r+1)^(2r) - (r+1)^(2r+2) = r*(r+1)^(2r) * (-(r+1) + (2r+1)) = r^2 * (r+1)^(2r)`!!
  have hr2_dvd : (r : ℤ) ^ 2 ∣ (((2 * r + 1 : ℕ) : ℤ) ^ (2 * r + 1) - ((r : ℤ) + 1) ^ (2 * r + 2)) := by
    have h1 : (((2 * r + 1 : ℕ) : ℤ)) = ((r : ℤ) + 1) + (r : ℤ) := by push_cast; ring
    rw [h1]
    have hmod := pow_add_modEq_sq ((r : ℤ) + 1) (r : ℤ) (2 * r + 1) (by omega)
    rw [← Int.modEq_zero_iff_dvd]
    refine (hmod.sub_right (((r : ℤ) + 1) ^ (2 * r + 2))).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-((r : ℤ) + 1) ^ (2 * r), ?_⟩
    have hp1 : ((r : ℤ) + 1) ^ (2 * r + 1) = ((r : ℤ) + 1) * ((r : ℤ) + 1) ^ (2 * r) := by rw [pow_succ']
    have hp2 : ((r : ℤ) + 1) ^ (2 * r + 2) = ((r : ℤ) + 1) ^ 2 * ((r : ℤ) + 1) ^ (2 * r) := by
      rw [← pow_add, show 2 + 2 * r = 2 * r + 2 by omega]
    rw [hp1, hp2]; push_cast; ring
  obtain ⟨q, hq⟩ := hr2_dvd
  rw [hq] at hcancel
  have hr2_ne : (r : ℤ) ^ 2 ≠ 0 := by positivity
  have hdisc_eq : discMag (2 * r + 1) = (2 : ℤ) ^ (2 * r) * q := by
    apply mul_left_cancel₀ hr2_ne
    linarith
  have hsub : 2 * r + 1 - 2 = 2 * r - 1 := by omega
  rw [hsub, hdisc_eq]
  have hpow : (2 : ℤ) ^ (2 * r) = (2 : ℤ) ^ (2 * r - 1) * 2 := by
    rw [← pow_succ, show 2 * r - 1 + 1 = 2 * r by omega]
  rw [hpow]
  exact ⟨2 * q, by ring⟩

/-- For odd `m ≥ 3`, `2^(m - 2)` divides every coefficient of `V_poly m`.
Proof: every coefficient of `V_raw m` is homogeneous of degree `m` in `(2m, m + 1, m - 1) = (2m, 2(r + 1), 2r)`,
so `V_raw m = 2^m * W` where `r^2 ∣ W` by the exact same `pow_add_modEq_sq` argument, yielding
`((m - 1)^2 * 2^(m - 2)) = (4 r^2 * 2^(2r - 1)) = 2^(2r + 1) * r^2 ∣ V_raw m`. -/
theorem two_pow_dvd_V_poly_odd (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) (k : ℕ) :
    (2 : ℤ) ^ (m - 2) ∣ (V_poly m).coeff k := by
  obtain ⟨r, rfl⟩ := hodd
  have hr : 1 ≤ r := by omega
  have hm2 : 2 ≤ 2 * r + 1 := by omega
  -- Show `(2 : ℤ) ^ (2 * r + 1) * (r : ℤ) ^ 2 ∣ (V_raw (2 * r + 1)).coeff k`!
  -- Since `((2*r+1 : ℤ) - 1)^2 = 4 * r^2` and `4 * r^2 * 2^(2r - 1) = 2^(2r + 1) * r^2`,
  -- cancelling `4 * r^2` gives `2^(2r - 1) ∣ (V_poly (2r + 1)).coeff k`.
  suffices hraw : (2 : ℤ) ^ (2 * r + 1) * (r : ℤ) ^ 2 ∣ (V_raw (2 * r + 1)).coeff k by
    obtain ⟨c, hc⟩ := hraw
    have hmul : (((2 * r + 1 : ℕ) : ℤ) - 1) ^ 2 * (V_poly (2 * r + 1)).coeff k =
        (V_raw (2 * r + 1)).coeff k := by
      have h := congrArg (fun p : Polynomial ℤ => p.coeff k) (C_sq_mul_V_poly (2 * r + 1) hm2)
      rw [Polynomial.coeff_C_mul] at h; exact h
    have h4 : (((2 * r + 1 : ℕ) : ℤ) - 1) ^ 2 = 4 * (r : ℤ) ^ 2 := by push_cast; ring
    have hpow : (2 : ℤ) ^ (2 * r + 1) = 4 * (2 : ℤ) ^ (2 * r + 1 - 2) := by
      have h1 : 2 * r + 1 = (2 * r + 1 - 2) + 2 := by omega
      conv_lhs => rw [h1, pow_add]
      ring
    rw [h4] at hmul
    rw [hc, hpow] at hmul
    have hr2_ne : (4 : ℤ) * (r : ℤ) ^ 2 ≠ 0 := by positivity
    refine ⟨c, ?_⟩
    apply mul_left_cancel₀ hr2_ne
    linarith
  set b : ℤ := (r : ℤ) + 1
  set d : ℤ := (r : ℤ)
  set a : ℤ := ((2 * r + 1 : ℕ) : ℤ)
  have hab : a = b + d := by dsimp [a, b, d]; ring
  have h2b : (((2 * r + 1 : ℕ) : ℤ) + 1) = 2 * b := by dsimp [b]; ring
  have h2a : (2 * ((2 * r + 1 : ℕ) : ℤ)) = 2 * a := rfl
  have h2d : (3 * ((2 * r + 1 : ℕ) : ℤ) - 1) = 2 * (a + d) := by dsimp [a, d]; ring
  by_cases hk0 : k = 0
  · subst hk0
    rw [coeff_V_raw_zero (2 * r + 1) hm2]
    have h4 : (((2 * r + 1 : ℕ) : ℤ) - 1) ^ 2 = 4 * d ^ 2 := by dsimp [d]; ring
    have hpow : (2 * ((2 * r + 1 : ℕ) : ℤ)) ^ (2 * r + 1 - 2) =
        (2 : ℤ) ^ (2 * r + 1 - 2) * a ^ (2 * r + 1 - 2) := by rw [h2a, mul_pow]
    rw [h4, hpow]
    have hp2 : (2 : ℤ) ^ (2 * r + 1) = 4 * (2 : ℤ) ^ (2 * r + 1 - 2) := by
      have h1 : 2 * r + 1 = (2 * r + 1 - 2) + 2 := by omega
      conv_lhs => rw [h1, pow_add]
      ring
    refine ⟨a ^ (2 * r + 1 - 2), ?_⟩
    rw [hp2]; dsimp [d]; ring
  by_cases hk1 : k = 1
  · subst hk1
    rw [coeff_V_raw, coeff_B_poly, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_q_poly,
      coeff_Q_poly, coeff_Q_poly]
    simp only [Nat.one_ne_zero, show 1 ≤ 2 * r + 1 by omega, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, mul_neg_one]
    have hexp : 2 * r + 1 + 1 - 1 = 2 * r + 1 := by omega
    rw [hexp, h2b, h2a, h2d]
    have hfact : (-(2 * b) ^ (2 * r + 1) - (2 * a) ^ (2 * r + 1)) -
        (-((2 * b) * (2 * a) ^ (2 * r + 1 - 2) * (2 * (a + d))) +
          -((2 * b) * (2 * a) ^ (2 * r + 1 - 1))) =
        (2 : ℤ) ^ (2 * r + 1) * (-b ^ (2 * r + 1) - a ^ (2 * r + 1) +
          b * a ^ (2 * r - 1) * (a + d) + b * a ^ (2 * r)) := by
      have hp1 : (2 * a) ^ (2 * r + 1 - 2) = (2 : ℤ) ^ (2 * r - 1) * a ^ (2 * r - 1) := by
        rw [show 2 * r + 1 - 2 = 2 * r - 1 by omega, mul_pow]
      have hp2 : (2 * a) ^ (2 * r + 1 - 1) = (2 : ℤ) ^ (2 * r) * a ^ (2 * r) := by
        rw [show 2 * r + 1 - 1 = 2 * r by omega, mul_pow]
      have hp3 : (2 : ℤ) ^ (2 * r + 1) = 4 * (2 : ℤ) ^ (2 * r - 1) := by
        have h1 : 2 * r + 1 = (2 * r - 1) + 2 := by omega
        rw [h1, pow_add, mul_comm]; norm_num
      have hp4 : (2 : ℤ) ^ (2 * r + 1) = 2 * (2 : ℤ) ^ (2 * r) := by rw [pow_succ']
      rw [mul_pow, mul_pow, hp1, hp2]
      calc (-(2 ^ (2 * r + 1) * b ^ (2 * r + 1)) - 2 ^ (2 * r + 1) * a ^ (2 * r + 1)) -
            (-(2 * b * (2 ^ (2 * r - 1) * a ^ (2 * r - 1)) * (2 * (a + d))) +
              -(2 * b * (2 ^ (2 * r) * a ^ (2 * r))))
          = -2 ^ (2 * r + 1) * b ^ (2 * r + 1) - 2 ^ (2 * r + 1) * a ^ (2 * r + 1) +
            (4 * 2 ^ (2 * r - 1)) * (b * a ^ (2 * r - 1) * (a + d)) +
            (2 * 2 ^ (2 * r)) * (b * a ^ (2 * r)) := by ring
        _ = 2 ^ (2 * r + 1) * (-b ^ (2 * r + 1) - a ^ (2 * r + 1) +
            b * a ^ (2 * r - 1) * (a + d) + b * a ^ (2 * r)) := by rw [← hp3, ← hp4]; ring
    rw [hfact]
    refine mul_dvd_mul_left _ ?_
    rw [← Int.modEq_zero_iff_dvd]
    have h1 := pow_add_modEq_sq b d (2 * r + 1) (by omega)
    have h2 := pow_add_modEq_sq b d (2 * r) (by omega)
    have h3 := pow_add_modEq_sq b d (2 * r - 1) (by omega)
    rw [← hab] at h1 h2 h3
    have ha_pow1 : b ^ (2 * r + 1) = b ^ 2 * b ^ (2 * r - 1) := by
      rw [← pow_add, show 2 + (2 * r - 1) = 2 * r + 1 by omega]
    have ha_pow2 : b ^ (2 * r) = b * b ^ (2 * r - 1) := by
      rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
    have ha_pow3 : b ^ (2 * r - 1) = b * b ^ (2 * r - 2) := by
      rw [← pow_succ', show 2 * r - 2 + 1 = 2 * r - 1 by omega]
    have ha_pow4 : b ^ (2 * r) = b ^ 2 * b ^ (2 * r - 2) := by
      rw [← pow_add, show 2 + (2 * r - 2) = 2 * r by omega]
    have hterm1 : b * a ^ (2 * r - 1) * (a + d) ≡
        b * (b ^ (2 * r - 1) + ((2 * r - 1 : ℕ) : ℤ) * d * b ^ (2 * r - 2)) * (b + 2 * d) [ZMOD d ^ 2] := by
      have had : a + d = b + 2 * d := by rw [hab]; ring
      rw [had]; rw [show 2 * r - 1 - 1 = 2 * r - 2 by omega] at h3
      exact (h3.mul_left b).mul_right (b + 2 * d)
    have hterm2 : b * a ^ (2 * r) ≡
        b * (b ^ (2 * r) + ((2 * r : ℕ) : ℤ) * d * b ^ (2 * r - 1)) [ZMOD d ^ 2] :=
      h2.mul_left b
    have hcomb : -b ^ (2 * r + 1) - a ^ (2 * r + 1) + b * a ^ (2 * r - 1) * (a + d) + b * a ^ (2 * r) ≡
        -b ^ (2 * r + 1) - (b ^ (2 * r + 1) + ((2 * r + 1 : ℕ) : ℤ) * d * b ^ (2 * r)) +
        b * (b ^ (2 * r - 1) + ((2 * r - 1 : ℕ) : ℤ) * d * b ^ (2 * r - 2)) * (b + 2 * d) +
        b * (b ^ (2 * r) + ((2 * r : ℕ) : ℤ) * d * b ^ (2 * r - 1)) [ZMOD d ^ 2] := by
      rw [show 2 * r + 1 - 1 = 2 * r by omega] at h1
      exact ((Int.ModEq.sub (Int.ModEq.refl (-b ^ (2 * r + 1))) h1).add hterm1).add hterm2
    refine hcomb.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * b ^ (2 * r) + 2 * ((2 * r - 1 : ℕ) : ℤ) * b ^ (2 * r - 1)), ?_⟩
    rw [ha_pow1, ha_pow2, ha_pow3]
    have hcast1 : ((2 * r + 1 : ℕ) : ℤ) = 2 * d + 1 := by omega
    have hcast2 : ((2 * r : ℕ) : ℤ) = 2 * d := by omega
    have hcast3 : ((2 * r - 1 : ℕ) : ℤ) = 2 * d - 1 := by omega
    rw [hcast1, hcast2, hcast3]
    ring
  by_cases hkm : 2 * r + 1 ≤ k
  · rw [coeff_V_raw_eq_zero_of_ge (2 * r + 1) k hm2 hkm]; exact dvd_zero _
  · have hk2 : 2 ≤ k := by omega
    have hkle : k ≤ 2 * r + 1 := by omega
    have hk1le : k - 1 ≤ 2 * r + 1 := by omega
    have hk1ne : k - 1 ≠ 0 := by omega
    rw [coeff_V_raw, coeff_B_poly, coeff_B_poly, coeff_q_mul_Q, coeff_q_poly, coeff_q_poly,
      coeff_Q_poly, coeff_Q_poly]
    simp only [hk0, hk1ne, hkle, hk1le, ↓reduceIte, Nat.one_ne_zero]
    rw [h2b, h2a, h2d]
    -- Factor out `2^(2r + 1)` from every term!
    have hfact : (-((2 * b) ^ (2 * r + 1 + 1 - k) * (2 * a) ^ (k - 1)) -
        -((2 * b) ^ (2 * r + 1 + 1 - (k - 1)) * (2 * a) ^ (k - 1 - 1))) -
        ((2 * b) * (2 * a) ^ (2 * r + 1 - 2) * (2 * (a + d)) * -1 +
          -((2 * b) * (2 * a) ^ (2 * r + 1 - 1)) * -1) =
        (2 : ℤ) ^ (2 * r + 1) * (-b ^ (2 * r + 2 - k) * a ^ (k - 1) +
          b ^ (2 * r + 3 - k) * a ^ (k - 2) +
          b * a ^ (2 * r - 1) * (a + d) - b * a ^ (2 * r)) := by
      have hp1 : (2 * b) ^ (2 * r + 1 + 1 - k) * (2 * a) ^ (k - 1) =
          (2 : ℤ) ^ (2 * r + 1) * (b ^ (2 * r + 2 - k) * a ^ (k - 1)) := by
        rw [show 2 * r + 1 + 1 - k = 2 * r + 2 - k by omega, mul_pow, mul_pow]
        have he : 2 * r + 2 - k + (k - 1) = 2 * r + 1 := by omega
        calc 2 ^ (2 * r + 2 - k) * b ^ (2 * r + 2 - k) * (2 ^ (k - 1) * a ^ (k - 1))
            = (2 ^ (2 * r + 2 - k) * 2 ^ (k - 1)) * (b ^ (2 * r + 2 - k) * a ^ (k - 1)) := by ring
          _ = 2 ^ (2 * r + 1) * (b ^ (2 * r + 2 - k) * a ^ (k - 1)) := by rw [← pow_add, he]
      have hp2 : (2 * b) ^ (2 * r + 1 + 1 - (k - 1)) * (2 * a) ^ (k - 1 - 1) =
          (2 : ℤ) ^ (2 * r + 1) * (b ^ (2 * r + 3 - k) * a ^ (k - 2)) := by
        rw [show 2 * r + 1 + 1 - (k - 1) = 2 * r + 3 - k by omega, show k - 1 - 1 = k - 2 by omega,
          mul_pow, mul_pow]
        have he : 2 * r + 3 - k + (k - 2) = 2 * r + 1 := by omega
        calc 2 ^ (2 * r + 3 - k) * b ^ (2 * r + 3 - k) * (2 ^ (k - 2) * a ^ (k - 2))
            = (2 ^ (2 * r + 3 - k) * 2 ^ (k - 2)) * (b ^ (2 * r + 3 - k) * a ^ (k - 2)) := by ring
          _ = 2 ^ (2 * r + 1) * (b ^ (2 * r + 3 - k) * a ^ (k - 2)) := by rw [← pow_add, he]
      have hp3 : (2 * b) * (2 * a) ^ (2 * r + 1 - 2) * (2 * (a + d)) =
          (2 : ℤ) ^ (2 * r + 1) * (b * a ^ (2 * r - 1) * (a + d)) := by
        rw [show 2 * r + 1 - 2 = 2 * r - 1 by omega, mul_pow]
        have h1 : (2 : ℤ) ^ (2 * r + 1) = 4 * (2 : ℤ) ^ (2 * r - 1) := by
          have he : 2 * r + 1 = (2 * r - 1) + 2 := by omega
          rw [he, pow_add, mul_comm]; norm_num
        rw [h1]; ring
      have hp4 : (2 * b) * (2 * a) ^ (2 * r + 1 - 1) =
          (2 : ℤ) ^ (2 * r + 1) * (b * a ^ (2 * r)) := by
        rw [show 2 * r + 1 - 1 = 2 * r by omega, mul_pow, pow_succ']; ring
      rw [hp1, hp2, hp3, hp4]; ring
    rw [hfact]
    refine mul_dvd_mul_left _ ?_
    rw [← Int.modEq_zero_iff_dvd]
    -- `(-b^(2r+2-k) a^(k-1) + b^(2r+3-k) a^(k-2)) = -d * b^(2r+2-k) * a^(k-2)`
    -- and `b a^(2r-1)(a + d) - b a^(2r) = d * b * a^(2r-1)`!
    -- Their sum is `d * b * (a^(2r-1) - b^(2r+1-k) a^(k-2))`!
    -- Since `a ≡ b [ZMOD d]`, `a^(2r-1) ≡ b^(2r+1-k) a^(k-2) [ZMOD d]`, so `d^2` divides the product!
    have hsimp : -b ^ (2 * r + 2 - k) * a ^ (k - 1) +
        b ^ (2 * r + 3 - k) * a ^ (k - 2) +
        b * a ^ (2 * r - 1) * (a + d) - b * a ^ (2 * r) =
        d * (b * a ^ (2 * r - 1) - b ^ (2 * r + 2 - k) * a ^ (k - 2)) := by
      have ha1 : a ^ (k - 1) = a * a ^ (k - 2) := by
        rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hb1 : b ^ (2 * r + 3 - k) = b * b ^ (2 * r + 2 - k) := by
        rw [← pow_succ', show 2 * r + 2 - k + 1 = 2 * r + 3 - k by omega]
      have ha2 : a ^ (2 * r) = a * a ^ (2 * r - 1) := by
        rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
      rw [ha1, hb1, ha2, hab]; ring
    rw [hsimp, Int.modEq_zero_iff_dvd]
    have hdvd_inner : d ∣ (b * a ^ (2 * r - 1) - b ^ (2 * r + 2 - k) * a ^ (k - 2)) := by
      rw [← Int.modEq_zero_iff_dvd]
      have hab_mod : a ≡ b [ZMOD d] := by rw [Int.modEq_iff_dvd, hab]; exact ⟨-1, by ring⟩
      have h1 : b * a ^ (2 * r - 1) ≡ b * b ^ (2 * r - 1) [ZMOD d] :=
        (hab_mod.pow (2 * r - 1)).mul_left b
      have h2 : b ^ (2 * r + 2 - k) * a ^ (k - 2) ≡ b ^ (2 * r + 2 - k) * b ^ (k - 2) [ZMOD d] :=
        (hab_mod.pow (k - 2)).mul_left (b ^ (2 * r + 2 - k))
      have heq : b * b ^ (2 * r - 1) = b ^ (2 * r + 2 - k) * b ^ (k - 2) := by
        rw [← pow_succ', ← pow_add, show 2 * r - 1 + 1 = 2 * r by omega,
          show 2 * r + 2 - k + (k - 2) = 2 * r by omega]
      have hsub := h1.sub h2
      rw [heq, sub_self] at hsub
      exact hsub
    obtain ⟨c, hc⟩ := hdvd_inner
    refine ⟨c, ?_⟩
    rw [hc]; ring

/-- For odd `m ≥ 3`, `2^(m - 2)` also divides every coefficient of `U_poly m`. -/
theorem two_pow_dvd_U_poly_odd (m : ℕ) (hm : 3 ≤ m) (hodd : Odd m) (k : ℕ) :
    (2 : ℤ) ^ (m - 2) ∣ (U_poly m).coeff k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hm2 : 2 ≤ m := by omega
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff k) (bezout_identity_Q m hm2)
    rw [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (U_poly m).coeff i * (Q_poly m).coeff j),
      Finset.sum_range_succ, Nat.sub_self, coeff_Q_poly] at hcoeff
    simp only [↓reduceIte, mul_one] at hcoeff
    have hsum_dvd : (2 : ℤ) ^ (m - 2) ∣ ∑ i ∈ Finset.range k, (U_poly m).coeff i * (Q_poly m).coeff (k - i) :=
      Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (ih i (Finset.mem_range.mp hi)) _
    have hV_dvd : (2 : ℤ) ^ (m - 2) ∣ (V_poly m * Polynomial.derivative (Q_poly m)).coeff k := by
      rw [Polynomial.coeff_mul]
      exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (two_pow_dvd_V_poly_odd m hm hodd x.1) _
    have hrhs_dvd : (2 : ℤ) ^ (m - 2) ∣ -(if k = 0 then discMag m else 0) := by
      by_cases h0 : k = 0
      · simp only [h0, ↓reduceIte]; exact dvd_neg.mpr (two_pow_dvd_discMag_odd m hm hodd)
      · simp [h0]
    have hEq : (U_poly m).coeff k =
        -(if k = 0 then discMag m else 0) -
        (∑ i ∈ Finset.range k, (U_poly m).coeff i * (Q_poly m).coeff (k - i)) -
        (V_poly m * Polynomial.derivative (Q_poly m)).coeff k := by linarith
    rw [hEq]
    exact dvd_sub (dvd_sub hrhs_dvd hsum_dvd) hV_dvd

/-- Exact minimal positive denominator `D_min m`: `discMag m` for even `m`, and
`discMag m / 2^(m - 2)` for odd `m ≥ 3`. -/
def D_min (m : ℕ) : ℤ :=
  if m % 2 = 0 then discMag m else discMag m / (2 : ℤ) ^ (m - 2)

/-- Strict minimality (coprimality theorem): for ALL `m ≥ 2`, the reduced leading coefficient
`v_0_red = if Even m then (2m)^(m-2) else m^(m-2)` is coprime to `D_min m`, proving that no
further common factor can cancel from the reduced Bézout identity! -/
theorem minimal_denominator_coprime (m : ℕ) (hm : 2 ≤ m) :
    IsCoprime (if m % 2 = 0 then (2 * (m : ℤ)) ^ (m - 2) else (m : ℤ) ^ (m - 2)) (D_min m) := by
  -- It suffices to show `IsCoprime (2 * m) (discMag m)` for even `m`, and `IsCoprime m (D_min m)` for odd `m`!
  have hcop_m : IsCoprime (m : ℤ) (discMag m) := by
    -- From `(m - 1)^2 * discMag m = 2^(m+1) * m^m - (m+1)^(m+1)`:
    -- modulo `m`, `1 * discMag m ≡ -1 [ZMOD m]`, so `m ∣ (discMag m + 1)`? Wait:
    -- `(-1)^2 * discMag m ≡ 0 - 1 = -1 (mod m)`! So `discMag m ≡ -1 (mod m)`!
    -- Therefore `1 * (m * q) + (-1) * discMag m = 1`!
    have hmul := discMag_mul_sq m hm
    have hmod : ((m : ℤ) - 1) ^ 2 * discMag m ≡ -1 [ZMOD (m : ℤ)] := by
      rw [hmul]
      have h1 : (2 : ℤ) ^ (m + 1) * (m : ℤ) ^ m ≡ 0 [ZMOD (m : ℤ)] := by
        rw [Int.modEq_zero_iff_dvd]
        exact dvd_mul_of_dvd_right (dvd_pow_self (m : ℤ) (by omega)) _
      have h2 : ((m : ℤ) + 1) ^ (m + 1) ≡ 1 [ZMOD (m : ℤ)] := by
        have hb : (m : ℤ) + 1 ≡ 1 [ZMOD (m : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
        simpa using hb.pow (m + 1)
      simpa using h1.sub h2
    have hsq : ((m : ℤ) - 1) ^ 2 ≡ 1 [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨-(m : ℤ) + 2, by ring⟩
    have hdisc_mod : discMag m ≡ -1 [ZMOD (m : ℤ)] := by
      have h1 := (hsq.symm.mul_right (discMag m)).trans hmod
      simpa using h1
    rw [Int.modEq_iff_dvd] at hdisc_mod
    obtain ⟨q, hq⟩ := hdisc_mod
    exact ⟨-q, -1, by linarith⟩
  by_cases hev : m % 2 = 0
  · simp only [hev, ↓reduceIte, D_min]
    -- Also show `IsCoprime 2 (discMag m)` for even `m`!
    have hcop_2 : IsCoprime (2 : ℤ) (discMag m) := by
      have hmul := discMag_mul_sq m hm
      have hmod : ((m : ℤ) - 1) ^ 2 * discMag m ≡ -1 [ZMOD 2] := by
        rw [hmul]
        have h1 : (2 : ℤ) ^ (m + 1) * (m : ℤ) ^ m ≡ 0 [ZMOD 2] := by
          rw [Int.modEq_zero_iff_dvd]
          exact dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) _
        have h2 : ((m : ℤ) + 1) ^ (m + 1) ≡ 1 [ZMOD 2] := by
          have hb : (m : ℤ) + 1 ≡ 1 [ZMOD 2] := by
            rw [Int.modEq_iff_dvd]; exact ⟨-(m / 2 : ℕ), by omega⟩
          simpa using hb.pow (m + 1)
        simpa using h1.sub h2
      have hsq : ((m : ℤ) - 1) ^ 2 ≡ 1 [ZMOD 2] := by
        have hb : (m : ℤ) - 1 ≡ 1 [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]; exact ⟨1 - (m / 2 : ℕ), by omega⟩
        simpa using hb.pow 2
      have hdisc_mod : discMag m ≡ -1 [ZMOD 2] := by
        have h1 := (hsq.symm.mul_right (discMag m)).trans hmod
        simpa using h1
      rw [Int.modEq_iff_dvd] at hdisc_mod
      obtain ⟨q, hq⟩ := hdisc_mod
      exact ⟨-q, -1, by linarith⟩
    exact (hcop_2.mul_left hcop_m).pow_left
  · simp only [hev, ↓reduceIte, D_min]
    have hodd : Odd m := ⟨m / 2, by omega⟩
    have hm3 : 3 ≤ m := by omega
    have hdvd := two_pow_dvd_discMag_odd m hm3 hodd
    have hmul : (2 : ℤ) ^ (m - 2) * (discMag m / (2 : ℤ) ^ (m - 2)) = discMag m :=
      Int.mul_ediv_cancel' hdvd
    have hcop_div : IsCoprime (m : ℤ) (discMag m / (2 : ℤ) ^ (m - 2)) := by
      rw [← hmul] at hcop_m
      exact hcop_m.of_mul_right_right
    exact hcop_div.pow_left

/-- Exact values of `discMag m` (OEIS A106273) and `D_min m` for `m = 2, 3, 4, 5, 6`,
matching Slavík's (2026) denominators `5, 22, 563, 1198`! -/
theorem slavik_denominators :
    discMag 2 = 5 ∧ D_min 2 = 5 ∧
    discMag 3 = 44 ∧ D_min 3 = 22 ∧
    discMag 4 = 563 ∧ D_min 4 = 563 ∧
    discMag 5 = 9584 ∧ D_min 5 = 1198 ∧
    discMag 6 = 205937 ∧ D_min 6 = 205937 := by
  decide

/-- Reduced self-convolution identity with the exact minimal denominator `D_min m` for ALL `m ≥ 2`
and ALL `n ≥ 0`: dividing `self_convolution_discriminant_identity` by `2^(m - 2)` when `m` is odd
preserves integer coefficients for every `k`. -/
theorem self_convolution_minimal_denominator_identity (m n : ℕ) (hm : 2 ≤ m) :
    let g : ℤ := if m % 2 = 0 then 1 else (2 : ℤ) ^ (m - 2)
    D_min m * (∑ i ∈ Finset.range (n + 1), (tilingCount m i : ℤ) * (tilingCount m (n - i) : ℤ)) =
    ∑ k ∈ Finset.range m, ((V_poly m).coeff k / g) * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) -
    ∑ k ∈ Finset.range (m - 1), ((U_poly m).coeff k / g) * tInt m ((n : ℤ) - k) := by
  intro g
  by_cases hev : m % 2 = 0
  · have hg : g = 1 := by simp [g, hev]
    have hD : D_min m = discMag m := by simp [D_min, hev]
    rw [hg, hD]
    simpa [Int.ediv_one] using self_convolution_discriminant_identity m n hm
  · have hodd : Odd m := ⟨m / 2, by omega⟩
    have hm3 : 3 ≤ m := by omega
    have hg : g = (2 : ℤ) ^ (m - 2) := by simp [g, hev]
    have hg_ne : g ≠ 0 := by rw [hg]; positivity
    apply mul_left_cancel₀ hg_ne
    have hD : g * D_min m = discMag m := by
      rw [hg]; simp only [D_min, hev, ↓reduceIte]
      exact Int.mul_ediv_cancel' (two_pow_dvd_discMag_odd m hm3 hodd)
    have hV : g * ∑ k ∈ Finset.range m,
        ((V_poly m).coeff k / g) * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) =
        ∑ k ∈ Finset.range m, (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdvd : g ∣ (V_poly m).coeff k := by rw [hg]; exact two_pow_dvd_V_poly_odd m hm3 hodd k
      calc g * (((V_poly m).coeff k / g) * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k))
          = (g * ((V_poly m).coeff k / g)) * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) := by ring
        _ = (V_poly m).coeff k * ((n : ℤ) + 1 - k) * tInt m ((n : ℤ) + 1 - k) := by
            rw [Int.mul_ediv_cancel' hdvd]
    have hU : g * ∑ k ∈ Finset.range (m - 1), ((U_poly m).coeff k / g) * tInt m ((n : ℤ) - k) =
        ∑ k ∈ Finset.range (m - 1), (U_poly m).coeff k * tInt m ((n : ℤ) - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdvd : g ∣ (U_poly m).coeff k := by rw [hg]; exact two_pow_dvd_U_poly_odd m hm3 hodd k
      calc g * (((U_poly m).coeff k / g) * tInt m ((n : ℤ) - k))
          = (g * ((U_poly m).coeff k / g)) * tInt m ((n : ℤ) - k) := by ring
        _ = (U_poly m).coeff k * tInt m ((n : ℤ) - k) := by rw [Int.mul_ediv_cancel' hdvd]
    rw [← mul_assoc, hD, mul_sub, hV, hU]
    exact self_convolution_discriminant_identity m n hm

end HigherOrderFibConvolutions
