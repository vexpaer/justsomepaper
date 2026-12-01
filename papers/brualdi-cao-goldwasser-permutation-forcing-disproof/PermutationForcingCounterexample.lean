/-
# Disproof of Conjecture 3.1 of Brualdi, Cao, and Goldwasser (2026)

This file provides a complete, self-contained, zero-`sorry`, pure Lean 4 (v4.36.0)
formalization—with no Mathlib dependency—disproving Conjecture 3.1 of:

  Richard A. Brualdi, Lei Cao, and John L. Goldwasser,
  "Permutation forcing (0, 1)-matrices",
  Australasian Journal of Combinatorics, Vol. 95(2) (2026), pp. 201–213.
  (https://ajc.maths.uq.edu.au/v95.p201)

Conjecture 3.1 (Section 3, Coda, p. 212) asserts:
  "If 4 < k ≤ n and A is an n × n 12⋯k-permutation forcing (0, 1)-matrix with
   fewer than g(n, k) 0's, then A is partly decomposable."
where g(n, k) := n(k - 2) - ⌊(k² - 8) / 4⌋.

We refute Conjecture 3.1 for EVERY pair (n, k) with 5 ≤ k ≤ n - 2 by constructing
an explicit infinite family of n × n (0, 1)-matrices `counterexampleMatrix n k`
and proving:
  1. `disproof_brualdi_cao_goldwasser_conjecture_3_1`:
     For all n, k with 5 ≤ k and k + 2 ≤ n, `counterexampleMatrix n k` has
     nonzero permanent, is 12⋯k-permutation forcing, is fully indecomposable,
     and has exact zero count `g(n, k) - ⌊(k - 3) / 2⌋ < g(n, k)`.
  2. `counterexample_k5_attains_fBound`:
     For k = 5 and all n ≥ 7, `counterexampleMatrix n 5` is fully indecomposable,
     12345-permutation forcing, and attains the exact Conjecture 1.2 bound
     `f(n, 5) = 3n - 5 < 3n - 4 = g(n, 5)`.
-/

namespace PermutationForcingCounterexample

/-! ## Section 1: Basic Combinatorial Primitives & Counting -/

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

theorem Perm.toFun_inj {n : Nat} (π : Perm n) {x y : Fin n}
    (h : π.toFun x = π.toFun y) : x = y := by
  have := congrArg π.invFun h
  simpa [π.left_inv] using this

theorem Perm.invFun_inj {n : Nat} (π : Perm n) {x y : Fin n}
    (h : π.invFun x = π.invFun y) : x = y := by
  have := congrArg π.toFun h
  simpa [π.right_inv] using this

/-- Count of `i < m` such that `f i = true`. -/
def countUpTo (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countUpTo f m + if f m then 1 else 0

/-- Sum of `f i` for `i < m`. -/
def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumUpTo f m + f m

theorem countUpTo_le (f : Nat → Bool) (m : Nat) : countUpTo f m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp [countUpTo]
    cases f m <;> simp <;> omega

theorem countUpTo_congr {f g : Nat → Bool} {m : Nat}
    (h : ∀ i, i < m → f i = g i) : countUpTo f m = countUpTo g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [countUpTo]
    rw [ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem sumUpTo_congr {f g : Nat → Nat} {m : Nat}
    (h : ∀ i, i < m → f i = g i) : sumUpTo f m = sumUpTo g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [sumUpTo]
    rw [ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem countUpTo_add (f : Nat → Bool) (a b : Nat) :
    countUpTo f (a + b) = countUpTo f a + countUpTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [countUpTo]
  | succ b ih =>
    rw [Nat.add_succ]
    dsimp [countUpTo]
    rw [ih]
    omega

theorem countUpTo_split {f : Nat → Bool} {n a b : Nat} (h : n = a + b) :
    countUpTo f n = countUpTo f a + countUpTo (fun i => f (a + i)) b := by
  rw [h, countUpTo_add]

theorem sumUpTo_add (f : Nat → Nat) (a b : Nat) :
    sumUpTo f (a + b) = sumUpTo f a + sumUpTo (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [sumUpTo]
  | succ b ih =>
    rw [Nat.add_succ]
    dsimp [sumUpTo]
    rw [ih]
    omega

theorem sumUpTo_split {f : Nat → Nat} {n a b : Nat} (h : n = a + b) :
    sumUpTo f n = sumUpTo f a + sumUpTo (fun i => f (a + i)) b := by
  rw [h, sumUpTo_add]

theorem countUpTo_const_true (m : Nat) : countUpTo (fun _ => true) m = m := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [countUpTo]; omega

theorem countUpTo_const_false (m : Nat) : countUpTo (fun _ => false) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [countUpTo]; omega

theorem countUpTo_eq_m {f : Nat → Bool} {m : Nat} (h : ∀ i, i < m → f i = true) :
    countUpTo f m = m :=
  (countUpTo_congr h).trans (countUpTo_const_true m)

theorem countUpTo_eq_zero {f : Nat → Bool} {m : Nat} (h : ∀ i, i < m → f i = false) :
    countUpTo f m = 0 :=
  (countUpTo_congr h).trans (countUpTo_const_false m)

theorem sumUpTo_const (c m : Nat) : sumUpTo (fun _ => c) m = m * c := by
  induction m with
  | zero => simp [sumUpTo]
  | succ m ih =>
    dsimp [sumUpTo]
    rw [ih, Nat.succ_mul]

theorem sumUpTo_eq_mul {f : Nat → Nat} {c m : Nat} (h : ∀ i, i < m → f i = c) :
    sumUpTo f m = m * c :=
  (sumUpTo_congr h).trans (sumUpTo_const c m)

theorem countUpTo_mono {f g : Nat → Bool} {m : Nat}
    (h : ∀ i, i < m → f i = true → g i = true) : countUpTo f m ≤ countUpTo g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp [countUpTo]
    have hih := ih (fun i hi => h i (by omega))
    cases hfm : f m
    · cases g m <;> simp <;> omega
    · have hgm := h m (Nat.lt_succ_self m) hfm
      rw [hgm]
      simp; omega

theorem countUpTo_strict_inc {f g : Nat → Bool} {m : Nat}
    (h : ∀ i, i < m → f i = true → g i = true)
    (hstrict : ∃ j, j < m ∧ f j = false ∧ g j = true) :
    countUpTo f m + 1 ≤ countUpTo g m := by
  induction m with
  | zero =>
    rcases hstrict with ⟨j, hj, _⟩
    omega
  | succ m ih =>
    dsimp [countUpTo]
    rcases hstrict with ⟨j, hjm, hfj, hgj⟩
    by_cases hjm' : j < m
    · have hih := ih (fun i hi => h i (by omega)) ⟨j, hjm', hfj, hgj⟩
      cases hfm : f m
      · cases g m <;> simp <;> omega
      · have hgm := h m (Nat.lt_succ_self m) hfm
        rw [hgm]
        simp; omega
    · have hjeq : j = m := by omega
      subst hjeq
      have hle : countUpTo f j ≤ countUpTo g j := countUpTo_mono (fun i hi => h i (by omega))
      simp [hfj, hgj]; omega

theorem countUpTo_complement (f : Nat → Bool) (m : Nat) :
    countUpTo f m + countUpTo (fun i => !f i) m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [countUpTo]
    by_cases h : f m = true <;> simp [h] <;> omega

/-- If `f` is true at some index `< m`, there exists a largest such index. -/
theorem exists_max_true {f : Nat → Bool} {m : Nat} (h : ∃ i, i < m ∧ f i = true) :
    ∃ t, t < m ∧ f t = true ∧ ∀ j, t < j → j < m → f j = false := by
  induction m with
  | zero =>
    rcases h with ⟨i, hi, _⟩
    omega
  | succ m ih =>
    by_cases hfm : f m = true
    · exact ⟨m, Nat.lt_succ_self m, hfm, fun j hj1 hj2 => by omega⟩
    · have hex' : ∃ i, i < m ∧ f i = true := by
        rcases h with ⟨i, him, hfi⟩
        by_cases him' : i < m
        · exact ⟨i, him', hfi⟩
        · have : i = m := by omega
          subst this
          exact absurd hfi hfm
      rcases ih hex' with ⟨t, htm, hft, hmax⟩
      refine ⟨t, by omega, hft, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j < m
      · exact hmax j hj1 hjm
      · have hjeq : j = m := by omega
        rw [hjeq]
        cases hval : f m
        · rfl
        · exact absurd hval hfm

/-- Bidiagonal expansion lemma: if `S` is nonempty on `{0, ..., m - 1}`, then
`S ∪ (S + 1)` has cardinality at least `|S| + 1` in `{0, ..., m}`. -/
theorem countUpTo_bidiag_ge (S : Nat → Bool) (m : Nat)
    (hne : ∃ t, t < m ∧ S t = true) :
    countUpTo S m + 1 ≤
      countUpTo (fun j => (decide (j < m) && S j) || (decide (0 < j) && decide (j - 1 < m) && S (j - 1))) (m + 1) := by
  rcases exists_max_true hne with ⟨t₀, ht₀m, hSt₀, hmax⟩
  let f : Nat → Bool := fun j => decide (j < m) && S j
  let g : Nat → Bool := fun j => (decide (j < m) && S j) || (decide (0 < j) && decide (j - 1 < m) && S (j - 1))
  have hf_eq : countUpTo f (m + 1) = countUpTo S m := by
    dsimp [countUpTo, f]
    have hlt : ¬ (m < m) := Nat.lt_irrefl m
    simp only [decide_eq_false hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact countUpTo_congr (fun i hi => by simp [hi])
  rw [← hf_eq]
  apply countUpTo_strict_inc
  · intro i _ hfi
    dsimp [g, f] at hfi ⊢
    rw [hfi]
    rfl
  · refine ⟨t₀ + 1, by omega, ?_, ?_⟩
    · dsimp [f]
      by_cases hlt : t₀ + 1 < m
      · simp [hlt, hmax (t₀ + 1) (by omega) hlt]
      · simp [hlt]
    · dsimp [g]
      have h1 : 0 < t₀ + 1 := by omega
      simp [h1, ht₀m, hSt₀]

/-- Pigeonhole principle on `Fin`: no injection from `Fin (m + 1)` to `Fin m`. -/
theorem pigeonhole_fin : ∀ {m : Nat} (f : Fin (m + 1) → Fin m),
    ∃ i j : Fin (m + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    by_cases hhit : ∃ k : Fin (m + 2), (f k).val = m
    · rcases hhit with ⟨k₀, hk₀⟩
      by_cases hhit2 : ∃ k₁ : Fin (m + 2), k₁ ≠ k₀ ∧ (f k₁).val = m
      · rcases hhit2 with ⟨k₁, hne, hk₁⟩
        exact ⟨k₁, k₀, hne, Fin.ext (by omega)⟩
      · let skip : Fin (m + 1) → Fin (m + 2) := fun i =>
          if i.val < k₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hskip_val : ∀ i : Fin (m + 1),
            (skip i).val = if i.val < k₀.val then i.val else i.val + 1 := by
          intro i; dsimp [skip]; split <;> rfl
        have hskip_ne : ∀ i : Fin (m + 1), skip i ≠ k₀ := by
          intro i heq
          have hv := congrArg Fin.val heq
          rw [hskip_val] at hv
          split at hv <;> omega
        have hskip_inj : ∀ i j : Fin (m + 1), skip i = skip j → i = j := by
          intro i j heq
          have hv := congrArg Fin.val heq
          rw [hskip_val, hskip_val] at hv
          split at hv <;> split at hv <;> (apply Fin.ext; omega)
        let g : Fin (m + 1) → Fin m := fun i =>
          ⟨(f (skip i)).val, by
            have hlt := (f (skip i)).isLt
            have hne : (f (skip i)).val ≠ m := fun heq => hhit2 ⟨skip i, hskip_ne i, heq⟩
            omega⟩
        rcases pigeonhole_fin g with ⟨i, j, hij, hfg⟩
        have hfgv : (g i).val = (g j).val := congrArg Fin.val hfg
        exact ⟨skip i, skip j, fun h => hij (hskip_inj i j h), Fin.ext hfgv⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        ⟨(f ⟨i.val, by omega⟩).val, by
          have hlt := (f ⟨i.val, by omega⟩).isLt
          have hne : (f ⟨i.val, by omega⟩).val ≠ m := fun heq => hhit ⟨⟨i.val, by omega⟩, heq⟩
          omega⟩
      rcases pigeonhole_fin g with ⟨i, j, hij, hfg⟩
      have hfgv : (g i).val = (g j).val := congrArg Fin.val hfg
      refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, Fin.ext hfgv⟩
      intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact hij (Fin.ext hv)

theorem no_inj_fin_gt {a b : Nat} (hgt : b < a) (f : Fin a → Fin b) :
    ∃ i j : Fin a, i ≠ j ∧ f i = f j := by
  let f' : Fin (b + 1) → Fin b := fun i => f ⟨i.val, by omega⟩
  rcases pigeonhole_fin f' with ⟨i, j, hij, hfeq⟩
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, ?_, hfeq⟩
  intro heq
  have hv := congrArg Fin.val heq
  dsimp at hv
  exact hij (Fin.ext hv)

/-! ## Section 2: `(0, 1)`-Matrices, Permutation Forcing, and Full Indecomposability -/

/-- An `n × n` `(0, 1)`-matrix (`true` represents `1`, `false` represents `0`). -/
def BoolMatrix (n : Nat) := Fin n → Fin n → Bool

/-- `A` has a nonzero permanent iff there exists a permutation matrix `P ≤ A`. -/
def HasNonzeroPermanent {n : Nat} (A : BoolMatrix n) : Prop :=
  ∃ π : Perm n, ∀ i : Fin n, A i (π.toFun i) = true

/-- A permutation `π ∈ S_n` contains a `12⋯k`-pattern (increasing subsequence of length `k`). -/
def HasIncreasingSubseq {n : Nat} (π : Perm n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ a b : Fin k, a.val < b.val → (f a).val < (f b).val) ∧
    (∀ a b : Fin k, a.val < b.val → (π.toFun (f a)).val < (π.toFun (f b)).val)

/-- `A` is `12⋯k`-permutation forcing (with nonzero permanent). -/
def IsPermForcing {n : Nat} (A : BoolMatrix n) (k : Nat) : Prop :=
  HasNonzeroPermanent A ∧
  ∀ π : Perm n, (∀ i : Fin n, A i (π.toFun i) = true) → HasIncreasingSubseq π k

/-- Number of `0` (`false`) entries in `A`. -/
def numZeros {n : Nat} (A : BoolMatrix n) : Nat :=
  sumUpTo (fun i =>
    if hi : i < n then
      countUpTo (fun j => if hj : j < n then !A ⟨i, hi⟩ ⟨j, hj⟩ else false) n
    else 0) n

/-- `A` is partly decomposable iff it contains an `r × (n - r)` zero submatrix
with `1 ≤ r ≤ n - 1` (represented by indicator predicates `R` and `C`). -/
def IsPartlyDecomposable {n : Nat} (A : BoolMatrix n) : Prop :=
  ∃ (R C : Fin n → Bool),
    (∃ i : Fin n, R i = true) ∧
    (∃ j : Fin n, C j = true) ∧
    countUpTo (fun i => if hi : i < n then R ⟨i, hi⟩ else false) n +
    countUpTo (fun j => if hj : j < n then C ⟨j, hj⟩ else false) n = n ∧
    ∀ (i j : Fin n), R i = true → C j = true → A i j = false

/-- `A` is fully indecomposable iff it is not partly decomposable. -/
def IsFullyIndecomposable {n : Nat} (A : BoolMatrix n) : Prop :=
  ¬ IsPartlyDecomposable A

/-- Conjecture 1.2 bound: `f(n, k) = n(k - 2) - k(k - 3)/2`. -/
def fBound (n k : Nat) : Nat :=
  n * (k - 2) - k * (k - 3) / 2

/-- Conjecture 3.1 bound: `g(n, k) = n(k - 2) - ⌊(k² - 8)/4⌋`. -/
def gBound (n k : Nat) : Nat :=
  n * (k - 2) - (k * k - 8) / 4

/-! ## Section 3: Explicit Infinite Family `counterexampleMatrix n k` -/

/-- Explicit `n × n` `(0, 1)`-matrix refuting Conjecture 3.1 for all `5 ≤ k ≤ n - 2`.
Parameters: `m = k / 2`, `b = (k - 1) / 2`, `c = n - k`. -/
def counterexampleMatrix (n k : Nat) : BoolMatrix n :=
  fun i j =>
    if i.val < 2 then
      decide (j.val < n - (k - 1) / 2)
    else if i.val < k / 2 + 2 then
      decide (j.val = n - k + (i.val - 2) ∨ j.val = n - k + (i.val - 2) + 1)
    else
      let u := i.val - (k / 2 + 2)
      if j.val < n - (k - 1) / 2 then
        true
      else if j.val = n - (k - 1) / 2 then
        decide (u ≤ n - k - 1)
      else
        let v := j.val - (n - (k - 1) / 2)
        decide (u = n - k - 1 + v - 1 ∨ u = n - k - 1 + v)

/-! ### Clean Evaluation Lemmas for `counterexampleMatrix` -/

theorem cm_top {n k : Nat} {i j : Fin n} (hi : i.val < 2) :
    counterexampleMatrix n k i j = decide (j.val < n - (k - 1) / 2) := by
  dsimp [counterexampleMatrix]
  simp [hi]

theorem cm_mid {n k : Nat} {i j : Fin n} (hi1 : 2 ≤ i.val) (hi2 : i.val < k / 2 + 2) :
    counterexampleMatrix n k i j =
      decide (j.val = n - k + (i.val - 2) ∨ j.val = n - k + (i.val - 2) + 1) := by
  dsimp [counterexampleMatrix]
  have h1 : ¬ (i.val < 2) := by omega
  simp [h1, hi2]

theorem cm_bot_left {n k : Nat} {i j : Fin n} (hi : k / 2 + 2 ≤ i.val)
    (hj : j.val < n - (k - 1) / 2) :
    counterexampleMatrix n k i j = true := by
  dsimp [counterexampleMatrix]
  have h1 : ¬ (i.val < 2) := by omega
  have h2 : ¬ (i.val < k / 2 + 2) := by omega
  simp [h1, h2, hj]

theorem cm_bot_col0 {n k : Nat} {i j : Fin n} (hi : k / 2 + 2 ≤ i.val)
    (hj : j.val = n - (k - 1) / 2) :
    counterexampleMatrix n k i j = decide (i.val - (k / 2 + 2) ≤ n - k - 1) := by
  dsimp [counterexampleMatrix]
  have h1 : ¬ (i.val < 2) := by omega
  have h2 : ¬ (i.val < k / 2 + 2) := by omega
  simp [h1, h2, hj]

theorem cm_bot_right {n k : Nat} {i j : Fin n} (hi : k / 2 + 2 ≤ i.val)
    (hj : n - (k - 1) / 2 < j.val) :
    counterexampleMatrix n k i j =
      decide (i.val - (k / 2 + 2) = n - k - 1 + (j.val - (n - (k - 1) / 2)) - 1 ∨
              i.val - (k / 2 + 2) = n - k - 1 + (j.val - (n - (k - 1) / 2))) := by
  dsimp [counterexampleMatrix]
  have h1 : ¬ (i.val < 2) := by omega
  have h2 : ¬ (i.val < k / 2 + 2) := by omega
  have h3 : ¬ (j.val < n - (k - 1) / 2) := by omega
  have h4 : ¬ (j.val = n - (k - 1) / 2) := by omega
  simp [h1, h2, h3, h4]

/-! ### Property 1: Nonzero Permanent -/

theorem counterexample_nonzero_permanent {n k : Nat} (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    HasNonzeroPermanent (counterexampleMatrix n k) := by
  let m := k / 2
  let b := (k - 1) / 2
  let c := n - k
  have hm_def : m = k / 2 := rfl
  have hb_def : b = (k - 1) / 2 := rfl
  have hc_def : c = n - k := rfl
  have hmb : m + b = k - 1 := by omega
  have hnb : n - b = c + m + 1 := by omega
  have hble : b ≤ n := by omega
  let toF : Fin n → Fin n := fun i =>
    if h1 : i.val < 2 then ⟨i.val, by omega⟩
    else if h2 : i.val < m + 2 then ⟨c + (i.val - 2), by omega⟩
    else if h3 : i.val < m + c then ⟨2 + (i.val - (m + 2)), by omega⟩
    else if h4 : i.val = m + c then ⟨c + m, by omega⟩
    else ⟨n - b + (i.val - (m + c + 1)), by rw [hnb]; omega⟩
  let invF : Fin n → Fin n := fun j =>
    if h1 : j.val < 2 then ⟨j.val, by omega⟩
    else if h2 : j.val < c then ⟨(m + 2) + (j.val - 2), by omega⟩
    else if h3 : j.val < c + m then ⟨2 + (j.val - c), by omega⟩
    else if h4 : j.val = c + m then ⟨m + c, by omega⟩
    else ⟨(m + c + 1) + (j.val - (n - b)), by rw [hnb]; omega⟩
  have hleft : ∀ x : Fin n, invF (toF x) = x := by
    intro x
    apply Fin.ext
    dsimp [toF, invF]
    by_cases h1 : x.val < 2
    · simp [h1]
    · by_cases h2 : x.val < m + 2
      · have ha : ¬ (c + (x.val - 2) < 2) := by omega
        have hb : ¬ (c + (x.val - 2) < c) := by omega
        have hc' : c + (x.val - 2) < c + m := by omega
        simp [h1, h2, ha, hb, hc']
        omega
      · by_cases h3 : x.val < m + c
        · have ha : ¬ (2 + (x.val - (m + 2)) < 2) := by omega
          have hb : 2 + (x.val - (m + 2)) < c := by omega
          simp [h1, h2, h3, ha, hb]
          omega
        · by_cases h4 : x.val = m + c
          · simp only [h1, h2, h3, ↓reduceDIte]
            simp only [h4, ↓reduceDIte]
            have ha : ¬ (c + m < 2) := by omega
            have hb : ¬ (c + m < c) := by omega
            have hc' : ¬ (c + m < c + m) := by omega
            simp only [ha, hb, hc', ↓reduceDIte]
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have ha : ¬ (n - b + (x.val - (m + c + 1)) < 2) := by omega
            have hb : ¬ (n - b + (x.val - (m + c + 1)) < c) := by omega
            have hc' : ¬ (n - b + (x.val - (m + c + 1)) < c + m) := by omega
            have hd : ¬ (n - b + (x.val - (m + c + 1)) = c + m) := by omega
            simp only [ha, hb, hc', hd, ↓reduceDIte]
            omega
  have hright : ∀ y : Fin n, toF (invF y) = y := by
    intro y
    apply Fin.ext
    dsimp [toF, invF]
    by_cases h1 : y.val < 2
    · simp [h1]
    · by_cases h2 : y.val < c
      · have ha : ¬ (m + 2 + (y.val - 2) < 2) := by omega
        have hb : ¬ (m + 2 + (y.val - 2) < m + 2) := by omega
        have hc' : m + 2 + (y.val - 2) < m + c := by omega
        simp [h1, h2, ha, hb, hc']
        omega
      · by_cases h3 : y.val < c + m
        · have ha : ¬ (2 + (y.val - c) < 2) := by omega
          have hb : 2 + (y.val - c) < m + 2 := by omega
          simp [h1, h2, h3, ha, hb]
          omega
        · by_cases h4 : y.val = c + m
          · simp only [h1, h2, h3, ↓reduceDIte]
            simp only [h4, ↓reduceDIte]
            have ha : ¬ (m + c < 2) := by omega
            have hb : ¬ (m + c < m + 2) := by omega
            have hc' : ¬ (m + c < m + c) := by omega
            simp only [ha, hb, hc', ↓reduceDIte]
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have ha : ¬ (m + c + 1 + (y.val - (n - b)) < 2) := by omega
            have hb : ¬ (m + c + 1 + (y.val - (n - b)) < m + 2) := by omega
            have hc' : ¬ (m + c + 1 + (y.val - (n - b)) < m + c) := by omega
            have hd : ¬ (m + c + 1 + (y.val - (n - b)) = m + c) := by omega
            simp only [ha, hb, hc', hd, ↓reduceDIte]
            omega
  refine ⟨⟨toF, invF, hleft, hright⟩, ?_⟩
  intro i
  by_cases h1 : i.val < 2
  · rw [cm_top h1]
    dsimp [toF]
    simp only [h1, ↓reduceDIte, decide_eq_true_eq]
    omega
  · by_cases h2 : i.val < m + 2
    · rw [cm_mid (by omega) h2]
      dsimp [toF]
      simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
      left; omega
    · by_cases h3 : i.val < m + c
      · apply cm_bot_left (by omega)
        dsimp [toF]
        simp only [h1, h2, h3, ↓reduceDIte]
        omega
      · by_cases h4 : i.val = m + c
        · apply cm_bot_left (by omega)
          dsimp [toF]
          simp only [h1, h2, h3, ↓reduceDIte]
          simp only [h4, ↓reduceDIte]
          omega
        · by_cases h5 : i.val = m + c + 1
          · rw [cm_bot_col0 (by omega)]
            · simp only [decide_eq_true_eq]; omega
            · dsimp [toF]; simp only [h1, h2, h3, h4, ↓reduceDIte]; omega
          · rw [cm_bot_right (by omega)]
            · dsimp [toF]; simp only [h1, h2, h3, h4, ↓reduceDIte, decide_eq_true_eq]
              right; omega
            · dsimp [toF]; simp only [h1, h2, h3, h4, ↓reduceDIte]; omega

/-! ### Property 2: `12⋯k`-Permutation Forcing -/

theorem counterexample_perm_forcing {n k : Nat} (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    IsPermForcing (counterexampleMatrix n k) k := by
  refine ⟨counterexample_nonzero_permanent hk hn, ?_⟩
  intro π hπ
  let m := k / 2
  let b := (k - 1) / 2
  let c := n - k
  have hm_def : m = k / 2 := rfl
  have hb_def : b = (k - 1) / 2 := rfl
  have hc_def : c = n - k := rfl
  have hmb : m + b = k - 1 := by omega
  have hnb : n - b = c + m + 1 := by omega
  -- 1. Middle band: for t < m, π(2 + t) ∈ {c + t, c + t + 1}, hence strictly increasing.
  have hmid_mem : ∀ (t : Nat) (ht : t < m),
      (π.toFun ⟨2 + t, by omega⟩).val = c + t ∨
      (π.toFun ⟨2 + t, by omega⟩).val = c + t + 1 := by
    intro t ht
    have h := hπ ⟨2 + t, by omega⟩
    rw [cm_mid (by dsimp; omega) (by dsimp; omega), decide_eq_true_eq] at h
    dsimp at h; omega
  have hmid_step : ∀ (t : Nat) (ht : t + 1 < m),
      (π.toFun ⟨2 + t, by omega⟩).val < (π.toFun ⟨2 + (t + 1), by omega⟩).val := by
    intro t ht
    have h1 := hmid_mem t (by omega)
    have h2 := hmid_mem (t + 1) ht
    have hne : (π.toFun ⟨2 + t, by omega⟩).val ≠ (π.toFun ⟨2 + (t + 1), by omega⟩).val := by
      intro heq
      have := π.toFun_inj (Fin.ext heq)
      have hv := congrArg Fin.val this
      dsimp at hv
      omega
    omega
  -- 2. Bottom-right b columns: q_v = π⁻¹(n - b + v) lies in bottom band and is strictly increasing.
  have hbot_row : ∀ (v : Nat) (hv : v < b),
      m + 2 ≤ (π.invFun ⟨n - b + v, by omega⟩).val := by
    intro v hv
    let row := π.invFun ⟨n - b + v, by omega⟩
    have h := hπ row
    rw [π.right_inv] at h
    by_cases h1 : row.val < 2
    · rw [cm_top h1, decide_eq_true_eq] at h; dsimp at h; omega
    · by_cases h2 : row.val < m + 2
      · rw [cm_mid (by omega) h2, decide_eq_true_eq] at h; dsimp at h; omega
      · omega
  have hbot_loc0 : (π.invFun ⟨n - b + 0, by omega⟩).val - (m + 2) ≤ c - 1 := by
    let row := π.invFun ⟨n - b + 0, by omega⟩
    have hge := hbot_row 0 (by omega)
    have h := hπ row
    rw [π.right_inv] at h
    rw [cm_bot_col0 hge rfl, decide_eq_true_eq] at h
    exact h
  have hbot_locv : ∀ (v : Nat) (hv1 : 1 ≤ v) (hv2 : v < b),
      (π.invFun ⟨n - b + v, by omega⟩).val - (m + 2) = c - 1 + v - 1 ∨
      (π.invFun ⟨n - b + v, by omega⟩).val - (m + 2) = c - 1 + v := by
    intro v hv1 hv2
    let row := π.invFun ⟨n - b + v, by omega⟩
    have hge := hbot_row v hv2
    have h := hπ row
    rw [π.right_inv] at h
    rw [cm_bot_right hge (by dsimp; omega), decide_eq_true_eq] at h
    dsimp at h; omega
  have hbot_step : ∀ (v : Nat) (hv : v + 1 < b),
      (π.invFun ⟨n - b + v, by omega⟩).val < (π.invFun ⟨n - b + (v + 1), by omega⟩).val := by
    intro v hv
    have hge1 := hbot_row v (by omega)
    have hge2 := hbot_row (v + 1) hv
    have hne : (π.invFun ⟨n - b + v, by omega⟩).val ≠ (π.invFun ⟨n - b + (v + 1), by omega⟩).val := by
      intro heq
      have := π.invFun_inj (Fin.ext heq)
      have hv' := congrArg Fin.val this
      dsimp at hv'
      omega
    have hnext := hbot_locv (v + 1) (by omega) hv
    cases v with
    | zero =>
      have h0 := hbot_loc0
      omega
    | succ v' =>
      have hcur := hbot_locv (v' + 1) (by omega) (by omega)
      omega
  -- 3. Top band forces at least one entry in columns {0, ..., c - 1}.
  have htop_ex : ∃ r₀ : Fin n, r₀.val < 2 ∧ (π.toFun r₀).val < c := by
    exact Classical.byContradiction fun hno => by
      have hcol_bot : ∀ (j : Nat) (hj : j < c), m + 2 ≤ (π.invFun ⟨j, by omega⟩).val := by
        intro j hj
        let row := π.invFun ⟨j, by omega⟩
        by_cases h1 : row.val < 2
        · exfalso
          apply hno
          refine ⟨row, h1, ?_⟩
          rw [π.right_inv]
          exact hj
        · by_cases h2 : row.val < m + 2
          · exfalso
            have h := hπ row
            rw [π.right_inv] at h
            rw [cm_mid (by omega) h2, decide_eq_true_eq] at h
            dsimp at h; omega
          · omega
      let injMap : Fin (c + b) → Fin (c + b - 1) := fun x =>
        if hx : x.val < c then
          ⟨(π.invFun ⟨x.val, by omega⟩).val - (m + 2), by
            have hge := hcol_bot x.val hx
            have hlt := (π.invFun ⟨x.val, by omega⟩).isLt
            omega⟩
        else
          ⟨(π.invFun ⟨n - b + (x.val - c), by omega⟩).val - (m + 2), by
            have hge := hbot_row (x.val - c) (by omega)
            have hlt := (π.invFun ⟨n - b + (x.val - c), by omega⟩).isLt
            omega⟩
      rcases no_inj_fin_gt (by omega : c + b - 1 < c + b) injMap with ⟨x, y, hxy, hfeq⟩
      have hval := congrArg Fin.val hfeq
      dsimp [injMap] at hval
      by_cases hx : x.val < c <;> by_cases hy : y.val < c
      · simp only [hx, hy, ↓reduceDIte] at hval
        have hge1 := hcol_bot x.val hx
        have hge2 := hcol_bot y.val hy
        have hEq := π.invFun_inj (Fin.ext (by omega : (π.invFun ⟨x.val, by omega⟩).val = (π.invFun ⟨y.val, by omega⟩).val))
        have hv := congrArg Fin.val hEq
        dsimp at hv
        exact hxy (Fin.ext hv)
      · simp only [hx, hy, ↓reduceDIte] at hval
        have hge1 := hcol_bot x.val hx
        have hge2 := hbot_row (y.val - c) (by omega)
        have hEq := π.invFun_inj (Fin.ext (by omega : (π.invFun ⟨x.val, by omega⟩).val = (π.invFun ⟨n - b + (y.val - c), by omega⟩).val))
        have hv := congrArg Fin.val hEq
        dsimp at hv
        omega
      · simp only [hx, hy, ↓reduceDIte] at hval
        have hge1 := hbot_row (x.val - c) (by omega)
        have hge2 := hcol_bot y.val hy
        have hEq := π.invFun_inj (Fin.ext (by omega : (π.invFun ⟨n - b + (x.val - c), by omega⟩).val = (π.invFun ⟨y.val, by omega⟩).val))
        have hv := congrArg Fin.val hEq
        dsimp at hv
        omega
      · simp only [hx, hy, ↓reduceDIte] at hval
        have hge1 := hbot_row (x.val - c) (by omega)
        have hge2 := hbot_row (y.val - c) (by omega)
        have hEq := π.invFun_inj (Fin.ext (by omega : (π.invFun ⟨n - b + (x.val - c), by omega⟩).val = (π.invFun ⟨n - b + (y.val - c), by omega⟩).val))
        have hv := congrArg Fin.val hEq
        dsimp at hv
        exact hxy (Fin.ext (by omega))
  -- 4. Concatenate r₀, middle band (length m), and bottom-right band (length b) into length k.
  rcases htop_ex with ⟨r₀, hr₀_row, hr₀_col⟩
  let f : Fin k → Fin n := fun idx =>
    if idx.val = 0 then r₀
    else if idx.val < m + 1 then ⟨2 + (idx.val - 1), by omega⟩
    else π.invFun ⟨n - b + (idx.val - (m + 1)), by omega⟩
  have hstep_row : ∀ (idx : Nat) (hidx : idx + 1 < k),
      (f ⟨idx, by omega⟩).val < (f ⟨idx + 1, by omega⟩).val := by
    intro idx hidx
    dsimp [f]
    by_cases h0 : idx = 0
    · subst h0
      have h2 : 1 < m + 1 := by omega
      simp [h2]
      omega
    · by_cases h1 : idx + 1 < m + 1
      · have h1' : idx < m + 1 := by omega
        simp [h0, h1, h1']
        omega
      · by_cases h2 : idx < m + 1
        · have heq : idx + 1 - (m + 1) = 0 := by omega
          simp only [h0, h1, h2, ↓reduceIte]
          have hfin : (⟨n - b + (idx + 1 - (m + 1)), by omega⟩ : Fin n) = ⟨n - b + 0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          have hge := hbot_row 0 (by omega)
          omega
        · simp only [h0, h1, h2, ↓reduceIte]
          have hfin : (⟨n - b + (idx + 1 - (m + 1)), by omega⟩ : Fin n) =
              ⟨n - b + ((idx - (m + 1)) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
          exact hbot_step (idx - (m + 1)) (by omega)
  have hstep_col : ∀ (idx : Nat) (hidx : idx + 1 < k),
      (π.toFun (f ⟨idx, by omega⟩)).val < (π.toFun (f ⟨idx + 1, by omega⟩)).val := by
    intro idx hidx
    dsimp [f]
    by_cases h0 : idx = 0
    · subst h0
      have h2 : 1 < m + 1 := by omega
      simp only [↓reduceIte, h2]
      have hm0 := hmid_mem 0 (by omega)
      omega
    · by_cases h1 : idx + 1 < m + 1
      · have h1' : idx < m + 1 := by omega
        simp only [h0, h1, h1', ↓reduceIte]
        have hfin : (⟨2 + idx, by omega⟩ : Fin n) = ⟨2 + ((idx - 1) + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        exact hmid_step (idx - 1) (by omega)
      · by_cases h2 : idx < m + 1
        · simp only [h0, h1, h2, ↓reduceIte]
          rw [π.right_inv]
          have hmm := hmid_mem (idx - 1) (by omega)
          dsimp
          omega
        · simp only [h0, h1, h2, ↓reduceIte]
          rw [π.right_inv, π.right_inv]
          dsimp
          omega
  have lift_mono : ∀ (g : Fin k → Nat),
      (∀ (idx : Nat) (hidx : idx + 1 < k), g ⟨idx, by omega⟩ < g ⟨idx + 1, by omega⟩) →
      ∀ (a b : Fin k), a.val < b.val → g a < g b := by
    intro g hstep a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
    induction d generalizing b with
    | zero =>
      have hfin : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact hstep a.val (by omega)
    | succ d ih =>
      have hmid_lt : a.val < a.val + d + 1 := by omega
      have h1 := ih ⟨a.val + d + 1, by omega⟩ hmid_lt rfl
      have h2 := hstep (a.val + d + 1) (by omega)
      have hfin : b = ⟨a.val + d + 1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hfin]
      exact Nat.lt_trans h1 h2
  refine ⟨f, lift_mono (fun x => (f x).val) hstep_row,
             lift_mono (fun x => (π.toFun (f x)).val) hstep_col⟩

/-! ### Property 3: Full Indecomposability -/

theorem counterexample_fully_indecomposable {n k : Nat} (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    IsFullyIndecomposable (counterexampleMatrix n k) := by
  let m := k / 2
  let b := (k - 1) / 2
  let c := n - k
  have hm_def : m = k / 2 := rfl
  have hb_def : b = (k - 1) / 2 := rfl
  have hc_def : c = n - k := rfl
  have hmb : m + b = k - 1 := by omega
  have hnb : n - b = c + m + 1 := by omega
  rintro ⟨R, C, hRne, hCne, hsum, hzero⟩
  let R' : Nat → Bool := fun i => if hi : i < n then R ⟨i, hi⟩ else false
  let C' : Nat → Bool := fun j => if hj : j < n then C ⟨j, hj⟩ else false
  change countUpTo R' n + countUpTo C' n = n at hsum
  by_cases hmid_only : ∀ i : Fin n, R i = true → 2 ≤ i.val ∧ i.val < m + 2
  · -- Case 2: R ⊆ Middle = [2, m + 1].
    let S : Nat → Bool := fun t => if ht : t < m then R ⟨2 + t, by omega⟩ else false
    have hSne : ∃ t, t < m ∧ S t = true := by
      rcases hRne with ⟨i, hi⟩
      have hbi := hmid_only i hi
      refine ⟨i.val - 2, by omega, ?_⟩
      dsimp [S]
      have hlt : i.val - 2 < m := by omega
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨2 + (i.val - 2), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hi
    have hR_eq_S : countUpTo R' n = countUpTo S m := by
      rw [countUpTo_split (a := 2) (b := m + (n - m - 2)) (by omega)]
      rw [countUpTo_add]
      have hz1 : countUpTo R' 2 = 0 := by
        apply countUpTo_eq_zero
        intro i hi
        dsimp [R']
        have hin : i < n := by omega
        simp only [hin, ↓reduceDIte]
        cases hval : R ⟨i, hin⟩
        · rfl
        · have h := hmid_only ⟨i, hin⟩ hval; dsimp at h; omega
      have hz3 : countUpTo (fun i => R' (2 + (m + i))) (n - m - 2) = 0 := by
        apply countUpTo_eq_zero
        intro i hi
        dsimp [R']
        have hin : 2 + (m + i) < n := by omega
        simp only [hin, ↓reduceDIte]
        cases hval : R ⟨2 + (m + i), hin⟩
        · rfl
        · have h := hmid_only ⟨2 + (m + i), hin⟩ hval; dsimp at h; omega
      have hmid_eq : countUpTo (fun i => R' (2 + i)) m = countUpTo S m := by
        apply countUpTo_congr
        intro t ht
        dsimp [R', S]
        have hlt : 2 + t < n := by omega
        simp [ht, hlt]
      rw [hz1, hz3, hmid_eq]; omega
    let supp : Nat → Bool := fun j =>
      (decide (j < m) && S j) || (decide (0 < j) && decide (j - 1 < m) && S (j - 1))
    have hC_disj : ∀ j, j < m + 1 → supp j = true → C' (c + j) = false := by
      intro j hj hsupp
      dsimp [C']
      have hlt : c + j < n := by omega
      simp only [hlt, ↓reduceDIte]
      cases hCv : C ⟨c + j, hlt⟩
      · rfl
      · exfalso
        dsimp [supp] at hsupp
        rw [Bool.or_eq_true] at hsupp
        rcases hsupp with h1 | h2
        · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
          rcases h1 with ⟨hjm, hSj⟩
          dsimp [S] at hSj
          simp only [hjm, ↓reduceDIte] at hSj
          have h0 := hzero ⟨2 + j, by omega⟩ ⟨c + j, hlt⟩ hSj hCv
          rw [cm_mid (by dsimp; omega) (by dsimp; omega), decide_eq_false_iff_not] at h0
          exact h0 (Or.inl (by dsimp; omega))
        · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
          rcases h2 with ⟨⟨hj0, hjm⟩, hSj⟩
          dsimp [S] at hSj
          simp only [hjm, ↓reduceDIte] at hSj
          have h0 := hzero ⟨2 + (j - 1), by omega⟩ ⟨c + j, hlt⟩ hSj hCv
          rw [cm_mid (by dsimp; omega) (by dsimp; omega), decide_eq_false_iff_not] at h0
          exact h0 (Or.inr (by dsimp; omega))
    have hnotC : countUpTo supp (m + 1) ≤ countUpTo (fun j => !C' j) n := by
      rw [countUpTo_split (f := fun j => !C' j) (a := c) (b := (m + 1) + (n - c - (m + 1))) (by dsimp [m, c]; omega)]
      rw [countUpTo_add (fun i => !C' (c + i))]
      have hle : countUpTo supp (m + 1) ≤ countUpTo (fun j => !C' (c + j)) (m + 1) := by
        apply countUpTo_mono
        intro j hj hsupp
        rw [hC_disj j hj hsupp]
        rfl
      omega
    have hbidiag : countUpTo S m + 1 ≤ countUpTo supp (m + 1) := countUpTo_bidiag_ge S m hSne
    have hcomp := countUpTo_complement C' n
    omega
  · -- Case 1: R contains some row i₀ outside Middle (i.e. Top or Bottom).
    have hex_tb : ∃ i₀ : Fin n, R i₀ = true ∧ (i₀.val < 2 ∨ m + 2 ≤ i₀.val) := by
      exact Classical.byContradiction fun hno => hmid_only fun i hi =>
        Classical.byContradiction fun hnot => hno ⟨i, hi, by omega⟩
    rcases hex_tb with ⟨i₀, hRi₀, hi₀_tb⟩
    have hC_last : ∀ j : Fin n, C j = true → n - b ≤ j.val := by
      intro j hCj
      exact Classical.byContradiction fun hlt => by
        have hlt' : j.val < n - b := by omega
        have h0 := hzero i₀ j hRi₀ hCj
        rcases hi₀_tb with htop | hbot
        · rw [cm_top htop, decide_eq_false_iff_not] at h0
          omega
        · rw [cm_bot_left hbot hlt'] at h0
          cases h0
    by_cases hC0 : C ⟨n - b, by omega⟩ = true
    · -- Subcase 1a: n - b ∈ C.
      have hC_count : countUpTo C' n = 1 + countUpTo (fun v => C' (n - b + 1 + v)) (b - 1) := by
        rw [countUpTo_split (a := n - b) (b := 1 + (b - 1)) (by omega)]
        rw [countUpTo_add]
        have hz1 : countUpTo C' (n - b) = 0 := by
          apply countUpTo_eq_zero
          intro j hj
          dsimp [C']
          have hjn : j < n := by omega
          simp only [hjn, ↓reduceDIte]
          cases hval : C ⟨j, hjn⟩
          · rfl
          · have h := hC_last ⟨j, hjn⟩ hval; dsimp at h; omega
        have h1val : countUpTo (fun i => C' (n - b + i)) 1 = 1 := by
          dsimp [countUpTo, C']
          have hlt : n - b < n := by omega
          simp [hlt, hC0]
        have htail : countUpTo (fun i => C' (n - b + (1 + i))) (b - 1) =
            countUpTo (fun v => C' (n - b + 1 + v)) (b - 1) := by
          apply countUpTo_congr; intro v _; congr 1; omega
        rw [hz1, h1val, htail]; omega
      have hR_bot0 : ∀ u, u < c → R' (m + 2 + u) = false := by
        intro u hu
        dsimp [R']
        have hlt : m + 2 + u < n := by omega
        simp only [hlt, ↓reduceDIte]
        cases hRv : R ⟨m + 2 + u, hlt⟩
        · rfl
        · exfalso
          have h0 := hzero ⟨m + 2 + u, hlt⟩ ⟨n - b, by omega⟩ hRv hC0
          rw [cm_bot_col0 (by dsimp; omega) rfl, decide_eq_false_iff_not] at h0
          dsimp at h0; omega
      have hR_botv : ∀ v, v < b - 1 → C' (n - b + 1 + v) = true → R' (m + 2 + c + v) = false := by
        intro v hv hCv
        dsimp [C'] at hCv
        have hclt : n - b + 1 + v < n := by omega
        simp only [hclt, ↓reduceDIte] at hCv
        dsimp [R']
        have hrlt : m + 2 + c + v < n := by omega
        simp only [hrlt, ↓reduceDIte]
        cases hRv : R ⟨m + 2 + c + v, hrlt⟩
        · rfl
        · exfalso
          have h0 := hzero ⟨m + 2 + c + v, hrlt⟩ ⟨n - b + 1 + v, hclt⟩ hRv hCv
          rw [cm_bot_right (by dsimp; omega) (by dsimp; omega), decide_eq_false_iff_not] at h0
          exact h0 (Or.inr (by dsimp; omega))
      have hnotR : c + countUpTo (fun v => C' (n - b + 1 + v)) (b - 1) ≤ countUpTo (fun i => !R' i) n := by
        rw [countUpTo_split (f := fun i => !R' i) (a := m + 2) (b := c + (b - 1)) (by dsimp [m, b, c]; omega)]
        rw [countUpTo_add (fun i => !R' (m + 2 + i))]
        have hp1 : countUpTo (fun u => !R' (m + 2 + u)) c = c := by
          apply countUpTo_eq_m
          intro u hu
          rw [hR_bot0 u hu]; rfl
        have hp2 : countUpTo (fun v => C' (n - b + 1 + v)) (b - 1) ≤
            countUpTo (fun v => !R' (m + 2 + (c + v))) (b - 1) := by
          apply countUpTo_mono
          intro v hv hCv
          have h := hR_botv v hv hCv
          have hadd : m + 2 + (c + v) = m + 2 + c + v := by omega
          rw [hadd, h]; rfl
        omega
      have hcomp := countUpTo_complement R' n
      omega
    · -- Subcase 1b: n - b ∉ C, so C is supported in {n - b + 1, ..., n - 1}.
      let S : Nat → Bool := fun v =>
        if hv : v < b - 1 then C ⟨n - b + 1 + v, by omega⟩ else false
      have hSne : ∃ v, v < b - 1 ∧ S v = true := by
        rcases hCne with ⟨j, hCj⟩
        have hge := hC_last j hCj
        have hne : j.val ≠ n - b := by
          intro heq
          have hfin : j = ⟨n - b, by omega⟩ := Fin.ext heq
          rw [hfin] at hCj
          exact hC0 hCj
        refine ⟨j.val - (n - b + 1), by omega, ?_⟩
        dsimp [S]
        have hlt : j.val - (n - b + 1) < b - 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨n - b + 1 + (j.val - (n - b + 1)), by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        rw [hfin]; exact hCj
      have hC_eq_S : countUpTo C' n = countUpTo S (b - 1) := by
        rw [countUpTo_split (a := n - b + 1) (b := b - 1) (by omega)]
        have hz1 : countUpTo C' (n - b + 1) = 0 := by
          apply countUpTo_eq_zero
          intro j hj
          dsimp [C']
          have hjn : j < n := by omega
          simp only [hjn, ↓reduceDIte]
          cases hval : C ⟨j, hjn⟩
          · rfl
          · have hge := hC_last ⟨j, hjn⟩ hval
            dsimp at hge
            have heq : j = n - b := by omega
            have hfin : (⟨j, hjn⟩ : Fin n) = ⟨n - b, by omega⟩ := Fin.ext heq
            rw [hfin] at hval
            exact absurd hval hC0
        have htail : countUpTo (fun v => C' (n - b + 1 + v)) (b - 1) = countUpTo S (b - 1) := by
          apply countUpTo_congr
          intro v hv
          dsimp [C', S]
          have hlt : n - b + 1 + v < n := by omega
          simp [hv, hlt]
        rw [hz1, htail]; omega
      let supp : Nat → Bool := fun j =>
        (decide (j < b - 1) && S j) || (decide (0 < j) && decide (j - 1 < b - 1) && S (j - 1))
      have hR_disj : ∀ w, w < b → supp w = true → R' (m + 2 + (c - 1) + w) = false := by
        intro w hw hsupp
        dsimp [R']
        have hrlt : m + 2 + (c - 1) + w < n := by omega
        simp only [hrlt, ↓reduceDIte]
        cases hRv : R ⟨m + 2 + (c - 1) + w, hrlt⟩
        · rfl
        · exfalso
          dsimp [supp] at hsupp
          rw [Bool.or_eq_true] at hsupp
          rcases hsupp with h1 | h2
          · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
            rcases h1 with ⟨hwb, hSw⟩
            dsimp [S] at hSw
            simp only [hwb, ↓reduceDIte] at hSw
            have h0 := hzero ⟨m + 2 + (c - 1) + w, hrlt⟩ ⟨n - b + 1 + w, by omega⟩ hRv hSw
            rw [cm_bot_right (by dsimp; omega) (by dsimp; omega), decide_eq_false_iff_not] at h0
            exact h0 (Or.inl (by dsimp; omega))
          · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
            rcases h2 with ⟨⟨hw0, hwb⟩, hSw⟩
            dsimp [S] at hSw
            simp only [hwb, ↓reduceDIte] at hSw
            have h0 := hzero ⟨m + 2 + (c - 1) + w, hrlt⟩ ⟨n - b + 1 + (w - 1), by omega⟩ hRv hSw
            rw [cm_bot_right (by dsimp; omega) (by dsimp; omega), decide_eq_false_iff_not] at h0
            exact h0 (Or.inr (by dsimp; omega))
      have hnotR : countUpTo supp b ≤ countUpTo (fun i => !R' i) n := by
        rw [countUpTo_split (f := fun i => !R' i) (a := m + 2 + (c - 1)) (b := b) (by dsimp [m, b, c]; omega)]
        have hle : countUpTo supp b ≤ countUpTo (fun w => !R' (m + 2 + (c - 1) + w)) b := by
          apply countUpTo_mono
          intro w hw hsupp
          rw [hR_disj w hw hsupp]; rfl
        omega
      have hbidiag : countUpTo S (b - 1) + 1 ≤ countUpTo supp b := by
        have h := countUpTo_bidiag_ge S (b - 1) hSne
        have hb_eq : (b - 1) + 1 = b := by omega
        rwa [hb_eq] at h
      have hcomp := countUpTo_complement R' n
      omega

/-! ### Property 4: Exact Zero Count & Comparison with `g(n, k)` and `f(n, k)` -/

theorem countUpTo_eq_two_adj (a n : Nat) (ha : a + 1 < n) :
    countUpTo (fun j => !decide (j = a ∨ j = a + 1)) n = n - 2 := by
  rw [countUpTo_split (a := a) (b := 2 + (n - a - 2)) (by omega)]
  rw [countUpTo_add]
  have hp1 : countUpTo (fun j => !decide (j = a ∨ j = a + 1)) a = a := by
    apply countUpTo_eq_m
    intro j hj
    have hne : ¬ (j = a ∨ j = a + 1) := by omega
    simp [hne]
  have hp2 : countUpTo (fun j => !decide (a + j = a ∨ a + j = a + 1)) 2 = 0 := by
    dsimp [countUpTo]
    simp
  have hp3 : countUpTo (fun j => !decide (a + (2 + j) = a ∨ a + (2 + j) = a + 1)) (n - a - 2) =
      n - a - 2 := by
    apply countUpTo_eq_m
    intro j _
    simp; omega
  rw [hp1, hp2, hp3]; omega

theorem counterexample_numZeros {n k : Nat} (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    numZeros (counterexampleMatrix n k) + (k - 3) / 2 = gBound n k := by
  let m := k / 2
  let b := (k - 1) / 2
  let c := n - k
  have hm_def : m = k / 2 := rfl
  have hb_def : b = (k - 1) / 2 := rfl
  have hc_def : c = n - k := rfl
  have hmb : m + b = k - 1 := by omega
  have hnb : n - b = c + m + 1 := by omega
  let rowZeros : Nat → Nat := fun i =>
    if hi : i < n then
      countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨i, hi⟩ ⟨j, hj⟩) else false) n
    else 0
  have hzeros_eq : numZeros (counterexampleMatrix n k) =
      2 * b + m * (n - 2) + (c - 1) * (b - 1) + (b - 1) * (b - 2) + (b - 1) := by
    change sumUpTo rowZeros n = _
    rw [sumUpTo_split (a := 2) (b := m + ((c - 1) + ((b - 1) + 1))) (by omega)]
    rw [sumUpTo_add, sumUpTo_add, sumUpTo_add]
    -- Part 1: Top 2 rows (each has b zeros)
    have hp1 : sumUpTo rowZeros 2 = 2 * b := by
      apply sumUpTo_eq_mul
      intro i hi
      dsimp [rowZeros]
      have hin : i < n := by omega
      simp only [hin, ↓reduceDIte]
      rw [countUpTo_split (a := n - b) (b := b) (by omega)]
      have ha : countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨i, hin⟩ ⟨j, hj⟩) else false) (n - b) = 0 := by
        apply countUpTo_eq_zero
        intro j hj
        have hjn : j < n := by omega
        simp only [hjn, ↓reduceDIte]
        rw [cm_top hi]; simp [show j < n - (k - 1) / 2 by omega]
      have hb' : countUpTo (fun j => if hj : n - b + j < n then !(counterexampleMatrix n k ⟨i, hin⟩ ⟨n - b + j, hj⟩) else false) b = b := by
        apply countUpTo_eq_m
        intro j hj
        have hjn : n - b + j < n := by omega
        simp only [hjn, ↓reduceDIte]
        rw [cm_top hi]
        simp [show ¬ (n - b + j < n - (k - 1) / 2) by omega]
      rw [ha, hb']; omega
    -- Part 2: Middle m rows (each has n - 2 zeros)
    have hp2 : sumUpTo (fun t => rowZeros (2 + t)) m = m * (n - 2) := by
      apply sumUpTo_eq_mul
      intro t ht
      dsimp [rowZeros]
      have hin : 2 + t < n := by omega
      simp only [hin, ↓reduceDIte]
      have hcongr : countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨2 + t, hin⟩ ⟨j, hj⟩) else false) n =
          countUpTo (fun j => !decide (j = c + t ∨ j = c + t + 1)) n := by
        apply countUpTo_congr
        intro j hj
        simp only [hj, ↓reduceDIte]
        rw [cm_mid (by dsimp; omega) (by dsimp; omega)]
        have hsub : 2 + t - 2 = t := by omega
        dsimp; rw [hsub]
      rw [hcongr]
      exact countUpTo_eq_two_adj (c + t) n (by omega)
    -- Part 3: Bottom rows u < c - 1 (each has b - 1 zeros)
    have hp3 : sumUpTo (fun u => rowZeros (2 + (m + u))) (c - 1) = (c - 1) * (b - 1) := by
      apply sumUpTo_eq_mul
      intro u hu
      dsimp [rowZeros]
      have hin : 2 + (m + u) < n := by omega
      simp only [hin, ↓reduceDIte]
      rw [countUpTo_split (a := n - b + 1) (b := b - 1) (by omega)]
      have ha : countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨2 + (m + u), hin⟩ ⟨j, hj⟩) else false) (n - b + 1) = 0 := by
        apply countUpTo_eq_zero
        intro j hj
        have hjn : j < n := by omega
        simp only [hjn, ↓reduceDIte]
        by_cases hjlt : j < n - b
        · rw [cm_bot_left (by dsimp; omega) hjlt]; rfl
        · rw [cm_bot_col0 (by dsimp; omega) (by dsimp; omega)]
          have hle : 2 + (m + u) - (k / 2 + 2) ≤ n - k - 1 := by omega
          dsimp; simp [hle]
      have hb' : countUpTo (fun v => if hj : n - b + 1 + v < n then !(counterexampleMatrix n k ⟨2 + (m + u), hin⟩ ⟨n - b + 1 + v, hj⟩) else false) (b - 1) = b - 1 := by
        apply countUpTo_eq_m
        intro v hv
        have hjn : n - b + 1 + v < n := by omega
        simp only [hjn, ↓reduceDIte]
        rw [cm_bot_right (by dsimp; omega) (by dsimp; omega)]
        have hne : ¬ (2 + (m + u) - (k / 2 + 2) = n - k - 1 + (n - b + 1 + v - (n - (k - 1) / 2)) - 1 ∨
                      2 + (m + u) - (k / 2 + 2) = n - k - 1 + (n - b + 1 + v - (n - (k - 1) / 2))) := by omega
        dsimp; simp [hne]
      rw [ha, hb']; omega
    -- Part 4: Bottom rows u = c - 1 + w for 0 ≤ w < b - 1 (each has b - 2 zeros)
    have hp4 : sumUpTo (fun w => rowZeros (2 + (m + (c - 1 + w)))) (b - 1) = (b - 1) * (b - 2) := by
      apply sumUpTo_eq_mul
      intro w hw
      dsimp [rowZeros]
      have hin : 2 + (m + (c - 1 + w)) < n := by omega
      simp only [hin, ↓reduceDIte]
      rw [countUpTo_split (a := n - b) (b := b) (by omega)]
      have ha : countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + w)), hin⟩ ⟨j, hj⟩) else false) (n - b) = 0 := by
        apply countUpTo_eq_zero
        intro j hj
        have hjn : j < n := by omega
        simp only [hjn, ↓reduceDIte]
        rw [cm_bot_left (by dsimp; omega) hj]; rfl
      have hb' : countUpTo (fun v => if hj : n - b + v < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + w)), hin⟩ ⟨n - b + v, hj⟩) else false) b = b - 2 := by
        have hcongr : countUpTo (fun v => if hj : n - b + v < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + w)), hin⟩ ⟨n - b + v, hj⟩) else false) b =
            countUpTo (fun v => !decide (v = w ∨ v = w + 1)) b := by
          apply countUpTo_congr
          intro v hv
          have hjn : n - b + v < n := by omega
          simp only [hjn, ↓reduceDIte]
          by_cases hv0 : v = 0
          · subst hv0
            rw [cm_bot_col0 (by dsimp; omega) rfl]
            dsimp
            by_cases hw0 : w = 0
            · subst hw0
              have hle : 2 + (m + (c - 1)) - (k / 2 + 2) ≤ n - k - 1 := by omega
              simp [hle]
            · have hgt : ¬ (2 + (m + (c - 1 + w)) - (k / 2 + 2) ≤ n - k - 1) := by omega
              have hne : 0 ≠ w := by omega
              simp [hgt, hne]
          · rw [cm_bot_right (by dsimp; omega) (by dsimp; omega)]
            dsimp
            have hiff : (2 + (m + (c - 1 + w)) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2)) - 1 ∨
                         2 + (m + (c - 1 + w)) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2))) ↔
                        (v = w ∨ v = w + 1) := by omega
            by_cases hvw : v = w ∨ v = w + 1
            · have hL := hiff.mpr hvw
              simp [hvw, hL]
            · have hL : ¬ (2 + (m + (c - 1 + w)) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2)) - 1 ∨
                           2 + (m + (c - 1 + w)) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2))) :=
                fun h => hvw (hiff.mp h)
              simp [hvw, hL]
        rw [hcongr]
        exact countUpTo_eq_two_adj w b (by omega)
      rw [ha, hb']; omega
    -- Part 5: Last row u = c + b - 2 (has b - 1 zeros)
    have hp5 : sumUpTo (fun z => rowZeros (2 + (m + (c - 1 + (b - 1 + z))))) 1 = b - 1 := by
      dsimp [sumUpTo, rowZeros]
      have hin : 2 + (m + (c - 1 + (b - 1))) < n := by omega
      simp only [hin, ↓reduceDIte, Nat.zero_add]
      rw [countUpTo_split (a := n - b) (b := (b - 1) + 1) (by omega)]
      rw [countUpTo_add]
      have ha : countUpTo (fun j => if hj : j < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + (b - 1))), hin⟩ ⟨j, hj⟩) else false) (n - b) = 0 := by
        apply countUpTo_eq_zero
        intro j hj
        have hjn : j < n := by omega
        simp only [hjn, ↓reduceDIte]
        rw [cm_bot_left (by dsimp; omega) hj]; rfl
      have hb' : countUpTo (fun v => if hj : n - b + v < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + (b - 1))), hin⟩ ⟨n - b + v, hj⟩) else false) (b - 1) = b - 1 := by
        apply countUpTo_eq_m
        intro v hv
        have hjn : n - b + v < n := by omega
        simp only [hjn, ↓reduceDIte]
        by_cases hv0 : v = 0
        · subst hv0
          rw [cm_bot_col0 (by dsimp; omega) rfl]
          have hgt : ¬ (2 + (m + (c - 1 + (b - 1))) - (k / 2 + 2) ≤ n - k - 1) := by omega
          dsimp; simp [hgt]
        · rw [cm_bot_right (by dsimp; omega) (by dsimp; omega)]
          have hne : ¬ (2 + (m + (c - 1 + (b - 1))) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2)) - 1 ∨
                        2 + (m + (c - 1 + (b - 1))) - (k / 2 + 2) = n - k - 1 + (n - b + v - (n - (k - 1) / 2))) := by omega
          dsimp; simp [hne]
      have hc' : countUpTo (fun z => if hj : n - b + (b - 1 + z) < n then !(counterexampleMatrix n k ⟨2 + (m + (c - 1 + (b - 1))), hin⟩ ⟨n - b + (b - 1 + z), hj⟩) else false) 1 = 0 := by
        dsimp [countUpTo]
        have hjn : n - b + (b - 1) < n := by omega
        simp only [hjn, ↓reduceDIte, Nat.zero_add]
        rw [cm_bot_right (by dsimp; omega) (by dsimp; omega)]
        have hhit : 2 + (m + (c - 1 + (b - 1))) - (k / 2 + 2) = n - k - 1 + (n - b + (b - 1) - (n - (k - 1) / 2)) := by omega
        dsimp; simp [hhit]
      rw [ha, hb', hc']; omega
    rw [hp1, hp2, hp3, hp4, hp5]
    omega
  rw [hzeros_eq]
  dsimp [gBound]
  have hparity : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hparity with heven | hodd
  · let t := k / 2
    have ht : t ≥ 3 := by omega
    have hm_eq : m = t := rfl
    have hb_eq : b = t - 1 := by omega
    have hgap : (k - 3) / 2 = t - 2 := by omega
    have hg_div : (k * k - 8) / 4 = t * t - 2 := by
      have hk2 : k * k = 4 * (t * t) := by
        rw [heven]
        calc (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
          _ = 4 * (t * t) := rfl
      have htt : t * t ≥ 9 := Nat.mul_le_mul ht ht
      have hsub : 4 * (t * t) - 8 = 4 * (t * t - 2) := by omega
      rw [hk2, hsub, Nat.mul_div_cancel_left _ (by omega : 4 > 0)]
    rw [hm_eq, hb_eq, hgap, hg_div]
    have hge_rhs : t * t - 2 ≤ n * (k - 2) := by
      have h1 : t * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
      have h2 : n * t ≤ n * (k - 2) := Nat.mul_le_mul_left n (by omega)
      omega
    have hInt : (((2 * (t - 1) + t * (n - 2) + (c - 1) * (t - 1 - 1) +
        (t - 1 - 1) * (t - 1 - 2) + (t - 1 - 1) + (t - 2) : Nat) : Int)) =
        (((n * (k - 2) - (t * t - 2) : Nat) : Int)) := by
      have hsub1 : ((n * (k - 2) - (t * t - 2) : Nat) : Int) =
          (n : Int) * ((k - 2 : Nat) : Int) - ((t * t - 2 : Nat) : Int) := by
        rw [Int.natCast_sub hge_rhs, Int.natCast_mul]
      have htt : t * t ≥ 9 := Nat.mul_le_mul ht ht
      have hsub2 : ((t * t - 2 : Nat) : Int) = (t : Int) * (t : Int) - 2 := by
        rw [Int.natCast_sub (by omega : 2 ≤ t * t), Int.natCast_mul]; rfl
      have hk2_int : ((k - 2 : Nat) : Int) = 2 * (t : Int) - 2 := by omega
      have hL1 : ((t * (n - 2) : Nat) : Int) = (t : Int) * ((n : Int) - 2) := by
        rw [Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ n)]; rfl
      have hL2 : (((c - 1) * (t - 1 - 1) : Nat) : Int) =
          ((n : Int) - 2 * (t : Int) - 1) * ((t : Int) - 2) := by
        rw [Int.natCast_mul]
        have ha : ((c - 1 : Nat) : Int) = (n : Int) - 2 * (t : Int) - 1 := by omega
        have hb' : ((t - 1 - 1 : Nat) : Int) = (t : Int) - 2 := by omega
        rw [ha, hb']
      have hL3 : (((t - 1 - 1) * (t - 1 - 2) : Nat) : Int) = ((t : Int) - 2) * ((t : Int) - 3) := by
        rw [Int.natCast_mul]
        have ha : ((t - 1 - 1 : Nat) : Int) = (t : Int) - 2 := by omega
        have hb' : ((t - 1 - 2 : Nat) : Int) = (t : Int) - 3 := by omega
        rw [ha, hb']
      simp only [Int.natCast_add]
      rw [hsub1, hsub2, hk2_int, hL1, hL2, hL3]
      have h1 : ((2 * (t - 1) : Nat) : Int) = 2 * (t : Int) - 2 := by omega
      have h2 : ((t - 1 - 1 : Nat) : Int) = (t : Int) - 2 := by omega
      have h3 : ((t - 2 : Nat) : Int) = (t : Int) - 2 := by omega
      rw [h1, h2, h3]
      have e1 : (t : Int) * ((n : Int) - 2) = (t : Int) * (n : Int) - 2 * (t : Int) := by
        rw [Int.mul_sub]; omega
      have e2 : ((n : Int) - 2 * (t : Int) - 1) * ((t : Int) - 2) =
          (n : Int) * (t : Int) - 2 * (n : Int) - 2 * ((t : Int) * (t : Int)) + 3 * (t : Int) + 2 := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have : 2 * (t : Int) * (t : Int) = 2 * ((t : Int) * (t : Int)) := Int.mul_assoc _ _ _
        omega
      have e3 : ((t : Int) - 2) * ((t : Int) - 3) = (t : Int) * (t : Int) - 5 * (t : Int) + 6 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have e4 : (n : Int) * (2 * (t : Int) - 2) = 2 * ((n : Int) * (t : Int)) - 2 * (n : Int) := by
        rw [Int.mul_sub]
        have : (n : Int) * (2 * (t : Int)) = 2 * ((n : Int) * (t : Int)) := by rw [Int.mul_left_comm]
        omega
      have e5 : (t : Int) * (n : Int) = (n : Int) * (t : Int) := Int.mul_comm _ _
      rw [e1, e2, e3, e4, e5]
      omega
    exact Int.ofNat.inj hInt
  · let t := k / 2
    have ht : t ≥ 2 := by omega
    have hm_eq : m = t := rfl
    have hb_eq : b = t := by omega
    have hgap : (k - 3) / 2 = t - 1 := by omega
    have hg_div : (k * k - 8) / 4 = t * t + t - 2 := by
      have hk2 : k * k = 4 * (t * t) + 4 * t + 1 := by
        rw [hodd]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h4 : (2 * t) * (2 * t) = 4 * (t * t) := by
          calc (2 * t) * (2 * t) = (2 * 2) * (t * t) := by ac_rfl
            _ = 4 * (t * t) := rfl
        have h4' : (2 * (k / 2)) * (2 * (k / 2)) = 4 * (t * t) := h4
        rw [h4']
        omega
      have htt : t * t ≥ 4 := Nat.mul_le_mul ht ht
      have hsub : 4 * (t * t) + 4 * t + 1 - 8 = 4 * (t * t + t - 2) + 1 := by omega
      rw [hk2, hsub]
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega : 4 > 0)]
      omega
    rw [hm_eq, hb_eq, hgap, hg_div]
    have hge_rhs : t * t + t - 2 ≤ n * (k - 2) := by
      have h1 : t * t ≤ n * t := Nat.mul_le_mul_right t (by omega)
      have h2 : n * t + n ≤ n * (k - 2) := by
        have : t + 1 ≤ k - 2 := by omega
        calc n * t + n = n * (t + 1) := by rw [Nat.mul_succ]
          _ ≤ n * (k - 2) := Nat.mul_le_mul_left n this
      omega
    have hInt : (((2 * t + t * (n - 2) + (c - 1) * (t - 1) +
        (t - 1) * (t - 2) + (t - 1) + (t - 1) : Nat) : Int)) =
        (((n * (k - 2) - (t * t + t - 2) : Nat) : Int)) := by
      have hsub1 : ((n * (k - 2) - (t * t + t - 2) : Nat) : Int) =
          (n : Int) * ((k - 2 : Nat) : Int) - ((t * t + t - 2 : Nat) : Int) := by
        rw [Int.natCast_sub hge_rhs, Int.natCast_mul]
      have htt : t * t ≥ 4 := Nat.mul_le_mul ht ht
      have hsub2 : ((t * t + t - 2 : Nat) : Int) = (t : Int) * (t : Int) + (t : Int) - 2 := by
        rw [Int.natCast_sub (by omega : 2 ≤ t * t + t), Int.natCast_add, Int.natCast_mul]; rfl
      have hk2_int : ((k - 2 : Nat) : Int) = 2 * (t : Int) - 1 := by omega
      have hL1 : ((t * (n - 2) : Nat) : Int) = (t : Int) * ((n : Int) - 2) := by
        rw [Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ n)]; rfl
      have hL2 : (((c - 1) * (t - 1) : Nat) : Int) =
          ((n : Int) - 2 * (t : Int) - 2) * ((t : Int) - 1) := by
        rw [Int.natCast_mul]
        have ha : ((c - 1 : Nat) : Int) = (n : Int) - 2 * (t : Int) - 2 := by omega
        have hb' : ((t - 1 : Nat) : Int) = (t : Int) - 1 := by omega
        rw [ha, hb']
      have hL3 : (((t - 1) * (t - 2) : Nat) : Int) = ((t : Int) - 1) * ((t : Int) - 2) := by
        rw [Int.natCast_mul]
        have ha : ((t - 1 : Nat) : Int) = (t : Int) - 1 := by omega
        have hb' : ((t - 2 : Nat) : Int) = (t : Int) - 2 := by omega
        rw [ha, hb']
      simp only [Int.natCast_add]
      rw [hsub1, hsub2, hk2_int, hL1, hL2, hL3]
      have h1 : ((2 * t : Nat) : Int) = 2 * (t : Int) := by omega
      have h2 : ((t - 1 : Nat) : Int) = (t : Int) - 1 := by omega
      rw [h1, h2]
      have e1 : (t : Int) * ((n : Int) - 2) = (t : Int) * (n : Int) - 2 * (t : Int) := by
        rw [Int.mul_sub]; omega
      have e2 : ((n : Int) - 2 * (t : Int) - 2) * ((t : Int) - 1) =
          (n : Int) * (t : Int) - (n : Int) - 2 * ((t : Int) * (t : Int)) + 2 := by
        rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
        have : 2 * (t : Int) * (t : Int) = 2 * ((t : Int) * (t : Int)) := Int.mul_assoc _ _ _
        omega
      have e3 : ((t : Int) - 1) * ((t : Int) - 2) = (t : Int) * (t : Int) - 3 * (t : Int) + 2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have e4 : (n : Int) * (2 * (t : Int) - 1) = 2 * ((n : Int) * (t : Int)) - (n : Int) := by
        rw [Int.mul_sub]
        have : (n : Int) * (2 * (t : Int)) = 2 * ((n : Int) * (t : Int)) := by rw [Int.mul_left_comm]
        omega
      have e5 : (t : Int) * (n : Int) = (n : Int) * (t : Int) := Int.mul_comm _ _
      rw [e1, e2, e3, e4, e5]
      omega
    exact Int.ofNat.inj hInt

/-! ## Section 4: Main Disproof Theorems -/

/-- **Main Theorem (Disproof of Brualdi–Cao–Goldwasser Conjecture 3.1)**:
For EVERY pair of integers `(n, k)` with `5 ≤ k` and `k + 2 ≤ n`, there exists
an `n × n` `(0, 1)`-matrix `A` that is `12⋯k`-permutation forcing (with nonzero
permanent), **fully indecomposable**, and has strictly fewer than `g(n, k)` zeros,
beating `g(n, k)` by an exact margin of `⌊(k - 3) / 2⌋ ≥ 1`. -/
theorem disproof_brualdi_cao_goldwasser_conjecture_3_1 :
    ∀ (n k : Nat), 5 ≤ k → k + 2 ≤ n →
      ∃ A : BoolMatrix n,
        IsPermForcing A k ∧
        IsFullyIndecomposable A ∧
        numZeros A + (k - 3) / 2 = gBound n k ∧
        numZeros A < gBound n k := by
  intro n k hk hn
  refine ⟨counterexampleMatrix n k,
          counterexample_perm_forcing hk hn,
          counterexample_fully_indecomposable hk hn,
          counterexample_numZeros hk hn, ?_⟩
  have h := counterexample_numZeros hk hn
  have hgap : (k - 3) / 2 ≥ 1 := by omega
  omega

/-- **Corollary (`k = 5` attains Conjecture 1.2's bound `f(n, 5)` while fully indecomposable)**:
For every `n ≥ 7`, there exists a fully indecomposable `n × n` `12345`-permutation
forcing `(0, 1)`-matrix with exactly `f(n, 5) = 3n - 5 < 3n - 4 = g(n, 5)` zeros. -/
theorem counterexample_k5_attains_fBound :
    ∀ (n : Nat), 7 ≤ n →
      ∃ A : BoolMatrix n,
        IsPermForcing A 5 ∧
        IsFullyIndecomposable A ∧
        numZeros A = fBound n 5 ∧
        numZeros A < gBound n 5 := by
  intro n hn
  have h := counterexample_numZeros (n := n) (k := 5) (by omega) (by omega)
  refine ⟨counterexampleMatrix n 5,
          counterexample_perm_forcing (by omega) (by omega),
          counterexample_fully_indecomposable (by omega) (by omega), ?_, ?_⟩
  · dsimp [fBound, gBound] at h ⊢
    omega
  · omega

end PermutationForcingCounterexample
