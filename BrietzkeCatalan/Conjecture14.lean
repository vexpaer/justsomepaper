module
public import BrietzkeCatalan.Basic

/-!
# Complete Resolution of Conjecture 14 of Brietzke (JIS 2024, Art. 24.3.4, p. 18)

We prove:
1. The exact 5-case Fibonacci closed form for the mod-5 Pascal multisection differences
   `D5 N r = S5 N r - S5 N (r + 1)` for all `N : Nat` and `r : Nat`.
2. Exact resolution of Conjecture 14 under the signed binomial extension `dTilde`:
   - `aTilde (5*q)     =  F_{20q + 1}` (including `aTilde 0 = 1 = F_1`),
   - `aTilde (5*q + 1) =  F_{20q + 5}`,
   - `aTilde (5*q + 2) = -F_{20q + 7}`,
   - `aTilde (5*q + 3) = -2 * F_{20q + 12} = -(F_{20q + 13} + F_{20q + 10})`,
   - `aTilde (5*q + 4) = -F_{20q + 15}`,
   and the exact order-4 recurrence / rational generating function
   `∑ aTilde(n) x^n = (1 + x + 13x^2 + 5x^3) / (1 - 4x + 46x^2 + 11x^3 + x^4)`.
3. Exact match of the symmetric sum `aSym n = ∑_{j = -n}^n (dTilde(2n, n+5j+4) - dTilde(2n, n+5j+3))`
   with Brietzke's `a(0) = 0`, `aSym n = aTilde n` for all `n ≥ 1`, and
   `∑ aSym(n) x^n = -1 + (1 + x + 13x^2 + 5x^3) / (1 - 4x + 46x^2 + 11x^3 + x^4)`.
4. Counterexample showing that the `k < 0`-truncated Riordan sum `aTrunc` fails at `n = 2`
   (`aTrunc 2 = 6 ≠ -13 = -F_7`).
-/

@[expose] public section

namespace BrietzkeCatalan

/-! ## 1. Mod-5 Multisections of Pascal's Triangle and Their Differences -/

/-- `S5 N r = ∑_{m ≡ r (mod 5)} C(N, m)`. -/
def S5 (N : Nat) (r : Nat) : Int :=
  sumInt 0 (N + 1) (fun x => if x % 5 = ((r % 5 : Nat) : Int) then binom N x else 0)

/-- Adjacent difference `D5 N r = S5 N r - S5 N (r + 1)`. -/
def D5 (N : Nat) (r : Nat) : Int :=
  S5 N r - S5 N (r + 1)

theorem S5_zero (r : Nat) : S5 0 r = if r % 5 = 0 then 1 else 0 := by
  unfold S5
  simp only [sumInt, binom_zero]
  split <;> split <;> first | omega | (split <;> omega)

theorem S5_mod (N r : Nat) : S5 N (r % 5) = S5 N r := by
  unfold S5
  simp

theorem D5_mod (N r : Nat) : D5 N (r % 5) = D5 N r := by
  unfold D5
  have h1 : S5 N (r % 5) = S5 N r := S5_mod N r
  have h2 : S5 N (r % 5 + 1) = S5 N (r + 1) := by
    unfold S5
    have : (r % 5 + 1) % 5 = (r + 1) % 5 := by omega
    simp [this]
  rw [h1, h2]

/-- Cyclic Pascal recurrence `S5 (N + 1) r = S5 N r + S5 N (r + 4)`. -/
theorem S5_succ (N r : Nat) : S5 (N + 1) r = S5 N r + S5 N (r + 4) := by
  unfold S5
  have h1 : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 5 = ((r % 5 : Nat) : Int) then binom (N + 1) x else 0) =
    sumInt 0 (N + 1 + 1) (fun x =>
      (if x % 5 = ((r % 5 : Nat) : Int) then binom N x else 0) +
      (if x % 5 = ((r % 5 : Nat) : Int) then binom N (x - 1) else 0)) := by
    apply sumInt_congr
    intro x _ _
    by_cases hmod : x % 5 = ((r % 5 : Nat) : Int)
    · simp only [hmod, ↓reduceIte, binom_succ]
    · simp only [hmod, ↓reduceIte, Int.add_zero]
  rw [h1, sumInt_add]
  have hA : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 5 = ((r % 5 : Nat) : Int) then binom N x else 0) =
    sumInt 0 (N + 1) (fun x => if x % 5 = ((r % 5 : Nat) : Int) then binom N x else 0) := by
    rw [sumInt_succ]
    have hz : binom N (0 + ((N + 1 : Nat) : Int)) = 0 := binom_gt N (by omega)
    simp only [hz, ite_self, Int.add_zero]
  have hB : sumInt 0 (N + 1 + 1) (fun x =>
      if x % 5 = ((r % 5 : Nat) : Int) then binom N (x - 1) else 0) =
    sumInt 0 (N + 1) (fun x => if x % 5 = (((r + 4) % 5 : Nat) : Int) then binom N x else 0) := by
    rw [sumInt_succ_left]
    have hz0 : binom N ((0 : Int) - 1) = 0 := binom_neg N (by omega)
    simp only [hz0, ite_self, Int.zero_add]
    have hsh := sumInt_shift 0 1 (N + 1)
      (fun x => if x % 5 = ((r % 5 : Nat) : Int) then binom N (x - 1) else 0)
    have h01 : (0 : Int) + 1 = 1 := by omega
    rw [h01] at hsh
    rw [← hsh]
    apply sumInt_congr
    intro x hx1 _
    have hsub : x + 1 - 1 = x := by omega
    rw [hsub]
    have hmod_iff : (x + 1) % 5 = ((r % 5 : Nat) : Int) ↔ x % 5 = (((r + 4) % 5 : Nat) : Int) := by
      omega
    by_cases hm : x % 5 = (((r + 4) % 5 : Nat) : Int)
    · have hm' : (x + 1) % 5 = ((r % 5 : Nat) : Int) := hmod_iff.mpr hm
      simp only [hm, hm', ↓reduceIte]
    · have hne : (x + 1) % 5 ≠ ((r % 5 : Nat) : Int) := fun h => hm (hmod_iff.mp h)
      simp only [hm, hne, ↓reduceIte]
  rw [hA, hB]

/-- Cyclic Pascal recurrence for adjacent differences: `D5 (N + 1) r = D5 N r + D5 N (r + 4)`. -/
theorem D5_succ (N r : Nat) : D5 (N + 1) r = D5 N r + D5 N (r + 4) := by
  unfold D5
  rw [S5_succ N r, S5_succ N (r + 1)]
  have h : r + 1 + 4 = r + 4 + 1 := by omega
  rw [h]
  omega

/-! ## 2. Master Lemma: Exact 5-Case Fibonacci Closed Form for `D5 N r` -/

/-- Alternating sign `(-1)^m`. -/
def altSign (m : Nat) : Int := if m % 2 = 0 then 1 else -1

/-- `F_{5m - 1}` for `m ≥ 1`, and `1` at `m = 0` (matching `F_{-1} = 1`). -/
def fibPred (k : Nat) : Int :=
  match k with
  | 0 => 1
  | k' + 1 => fib k'

theorem fibPred_add_fib (k : Nat) : fibPred k + fib k = fib (k + 1) := by
  cases k with
  | zero => rfl
  | succ k' =>
    simp only [fibPred, fib]
    omega

/-- Explicit 5-tuple formula for `(D5 N 0, D5 N 1, D5 N 2, D5 N 3, D5 N 4)`. -/
def D5Formula (N r : Nat) : Int :=
  let m := N / 5
  let s := altSign m
  match N % 5, r % 5 with
  | 0, 0 => s * fibPred (5 * m)
  | 0, 1 => s * fib (5 * m)
  | 0, 2 => 0
  | 0, 3 => -(s * fib (5 * m))
  | 0, _ => -(s * fibPred (5 * m))
  | 1, 0 => 0
  | 1, 1 => s * fib (5 * m + 1)
  | 1, 2 => s * fib (5 * m)
  | 1, 3 => -(s * fib (5 * m))
  | 1, _ => -(s * fib (5 * m + 1))
  | 2, 0 => -(s * fib (5 * m + 1))
  | 2, 1 => s * fib (5 * m + 1)
  | 2, 2 => s * fib (5 * m + 2)
  | 2, 3 => 0
  | 2, _ => -(s * fib (5 * m + 2))
  | 3, 0 => -(s * fib (5 * m + 3))
  | 3, 1 => 0
  | 3, 2 => s * fib (5 * m + 3)
  | 3, 3 => s * fib (5 * m + 2)
  | 3, _ => -(s * fib (5 * m + 2))
  | _, 0 => -(s * fib (5 * m + 4))
  | _, 1 => -(s * fib (5 * m + 3))
  | _, 2 => s * fib (5 * m + 3)
  | _, 3 => s * fib (5 * m + 4)
  | _, _ => 0

theorem D5Formula_succ_step (N r : Nat) :
    D5Formula (N + 1) r = D5Formula N r + D5Formula N (r + 4) := by
  have hmN : N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
  have hmr : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  have hdiv0 : N % 5 < 4 → (N + 1) / 5 = N / 5 := by omega
  have hdiv4 : N % 5 = 4 → (N + 1) / 5 = N / 5 + 1 := by omega
  have hsgn_flip : altSign (N / 5 + 1) = -altSign (N / 5) := by
    unfold altSign; by_cases h : (N / 5) % 2 = 0 <;> simp [h, (by omega : (N / 5 + 1) % 2 = 0 ↔ ¬((N / 5) % 2 = 0))]
  have hfib_p := fibPred_add_fib (5 * (N / 5))
  have hfib_2 : fib (5 * (N / 5) + 2) = fib (5 * (N / 5) + 1) + fib (5 * (N / 5)) := rfl
  have hfib_3 : fib (5 * (N / 5) + 3) = fib (5 * (N / 5) + 2) + fib (5 * (N / 5) + 1) := rfl
  have hfib_4 : fib (5 * (N / 5) + 4) = fib (5 * (N / 5) + 3) + fib (5 * (N / 5) + 2) := rfl
  have hfib_5 : fib (5 * (N / 5 + 1)) = fib (5 * (N / 5) + 4) + fib (5 * (N / 5) + 3) := by
    have : 5 * (N / 5 + 1) = (5 * (N / 5) + 3) + 2 := by omega
    rw [this]; rfl
  have hfib_pred5 : fibPred (5 * (N / 5 + 1)) = fib (5 * (N / 5) + 4) := by
    have : 5 * (N / 5 + 1) = (5 * (N / 5) + 4) + 1 := by omega
    rw [this]; rfl
  unfold D5Formula
  rcases hmN with hN | hN | hN | hN | hN
  · have hN1 : (N + 1) % 5 = 1 := by omega
    have hd := hdiv0 (by omega)
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr4 : (r + 4) % 5 = (r % 5 + 4) % 5 := by omega
      simp only [hN, hN1, hd, hr, hr4, Nat.zero_add, Nat.mod_self]
      first | omega | (rw [← Int.mul_add, hfib_p]) | (rw [← Int.neg_add, ← Int.mul_add, hfib_p]) |
        (have : altSign (N / 5) * fib (5 * (N / 5) + 1) = altSign (N / 5) * fib (5 * (N / 5)) + altSign (N / 5) * fibPred (5 * (N / 5)) := by
           rw [← Int.mul_add]; congr 1; omega
         omega)
  · have hN1 : (N + 1) % 5 = 2 := by omega
    have hd := hdiv0 (by omega)
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr4 : (r + 4) % 5 = (r % 5 + 4) % 5 := by omega
      simp only [hN, hN1, hd, hr, hr4]
      have : altSign (N / 5) * fib (5 * (N / 5) + 2) =
          altSign (N / 5) * fib (5 * (N / 5) + 1) + altSign (N / 5) * fib (5 * (N / 5)) := by
        rw [hfib_2, Int.mul_add]
      omega
  · have hN1 : (N + 1) % 5 = 3 := by omega
    have hd := hdiv0 (by omega)
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr4 : (r + 4) % 5 = (r % 5 + 4) % 5 := by omega
      simp only [hN, hN1, hd, hr, hr4]
      have : altSign (N / 5) * fib (5 * (N / 5) + 3) =
          altSign (N / 5) * fib (5 * (N / 5) + 2) + altSign (N / 5) * fib (5 * (N / 5) + 1) := by
        rw [hfib_3, Int.mul_add]
      omega
  · have hN1 : (N + 1) % 5 = 4 := by omega
    have hd := hdiv0 (by omega)
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr4 : (r + 4) % 5 = (r % 5 + 4) % 5 := by omega
      simp only [hN, hN1, hd, hr, hr4]
      have : altSign (N / 5) * fib (5 * (N / 5) + 4) =
          altSign (N / 5) * fib (5 * (N / 5) + 3) + altSign (N / 5) * fib (5 * (N / 5) + 2) := by
        rw [hfib_4, Int.mul_add]
      omega
  · have hN1 : (N + 1) % 5 = 0 := by omega
    have hd := hdiv4 hN
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr4 : (r + 4) % 5 = (r % 5 + 4) % 5 := by omega
      simp only [hN, hN1, hd, hr, hr4, hsgn_flip, hfib_pred5, Int.neg_mul]
      have : altSign (N / 5) * fib (5 * (N / 5 + 1)) =
          altSign (N / 5) * fib (5 * (N / 5) + 4) + altSign (N / 5) * fib (5 * (N / 5) + 3) := by
        rw [hfib_5, Int.mul_add]
      omega

/-- **Master Lemma**: For every `N : Nat` and `r : Nat`, `D5 N r = D5Formula N r`. -/
theorem D5_eq_formula (N r : Nat) : D5 N r = D5Formula N r := by
  induction N generalizing r with
  | zero =>
    unfold D5 D5Formula
    have hmr : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
    rcases hmr with hr | hr | hr | hr | hr <;>
    · have hr1 : (r + 1) % 5 = (r % 5 + 1) % 5 := by omega
      simp [S5_zero, hr, hr1, altSign, fibPred, fib]
  | succ N ih =>
    rw [D5_succ, ih r, ih (r + 4), ← D5Formula_succ_step]

/-! ## 3. Brietzke's Sequence `a(n)` Under All Three Conventions -/

/--
Full signed binomial extension sum:
`aTilde n = ∑_{j ∈ ℤ} (dTilde (2n) (n + 5j + 4) - dTilde (2n) (n + 5j + 3))`.
Since `dTilde (2n) k = 0` outside `-(2n + 2) ≤ k ≤ 2n`, summing over `j ∈ [-n - 1, n + 1]`
captures all nonzero terms for every `n : Nat`.
-/
def aTilde (n : Nat) : Int :=
  sumInt (-(n : Int) - 1) (2 * n + 3)
    (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) - dTilde (2 * n) ((n : Int) + 5 * j + 3))

/-- Symmetric finite sum `aSym n = ∑_{j = -n}^n (dTilde (2n) (n + 5j + 4) - dTilde (2n) (n + 5j + 3))`. -/
def aSym (n : Nat) : Int :=
  sumInt (-(n : Int)) (2 * n + 1)
    (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) - dTilde (2 * n) ((n : Int) + 5 * j + 3))

/-- Truncated Riordan-array sum (`d(2n, k) = 0` for `k < 0`). -/
def aTrunc (n : Nat) : Int :=
  sumInt (-(n : Int) - 1) (2 * n + 3)
    (fun j => dTrunc (2 * n) ((n : Int) + 5 * j + 4) - dTrunc (2 * n) ((n : Int) + 5 * j + 3))

/-- Range-independence of `aTilde n`: any interval `[a, a + len)` containing `[-n - 1, n + 1]` gives the same sum. -/
theorem aTilde_eq_any_range (n : Nat) (a : Int) (len : Nat)
    (ha : a ≤ -(n : Int) - 1) (hb : (n : Int) + 2 ≤ a + (len : Int)) :
    sumInt a len (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) -
        dTilde (2 * n) ((n : Int) + 5 * j + 3)) = aTilde n := by
  unfold aTilde
  apply sumInt_extend ha (by omega)
  intro j hj
  rcases hj with hlt | hge
  · rw [dTilde_eq_zero_of_lt (2 * n) (by omega), dTilde_eq_zero_of_lt (2 * n) (by omega)]; omega
  · rw [dTilde_eq_zero_of_gt (2 * n) (by omega), dTilde_eq_zero_of_gt (2 * n) (by omega)]; omega

theorem aSym_zero : aSym 0 = 0 := by
  unfold aSym
  simp [sumInt, dTilde, binom]

/-- For every `n ≥ 1`, `aSym n = aTilde n`. -/
theorem aSym_eq_aTilde_of_pos (n : Nat) (hn : 1 ≤ n) : aSym n = aTilde n := by
  unfold aSym aTilde
  symm
  apply sumInt_extend (by omega) (by omega)
  intro j hj
  rcases hj with hlt | hge
  · have hj1 : j ≤ -(n : Int) - 1 := by omega
    have h1 : (n : Int) + 5 * j + 4 < -((2 * n : Nat) + 2 : Int) := by omega
    have h2 : (n : Int) + 5 * j + 3 < -((2 * n : Nat) + 2 : Int) := by omega
    rw [dTilde_eq_zero_of_lt (2 * n) h1, dTilde_eq_zero_of_lt (2 * n) h2]; omega
  · have hj2 : (n : Int) + 1 ≤ j := by omega
    have h1 : ((2 * n : Nat) : Int) < (n : Int) + 5 * j + 4 := by omega
    have h2 : ((2 * n : Nat) : Int) < (n : Int) + 5 * j + 3 := by omega
    rw [dTilde_eq_zero_of_gt (2 * n) h1, dTilde_eq_zero_of_gt (2 * n) h2]; omega

/-- Exact reduction of `aTilde n` to `D5 (4n + 1) (n + 1) - D5 (4n + 1) n`. -/
theorem aTilde_eq_D5_diff (n : Nat) :
    aTilde n = D5 (4 * n + 1) (n + 1) - D5 (4 * n + 1) n := by
  unfold aTilde
  have hrew : sumInt (-(n : Int) - 1) (2 * n + 3)
      (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) - dTilde (2 * n) ((n : Int) + 5 * j + 3)) =
    sumInt (-(n : Int) - 1) (2 * n + 3) (fun j => binom (4 * n + 1) ((n : Int) - 4 + (-5) * j)) -
    sumInt (-(n : Int) - 1) (2 * n + 3) (fun j => binom (4 * n + 1) ((n : Int) - 5 + (-5) * j)) -
    sumInt (-(n : Int) - 1) (2 * n + 3) (fun j => binom (4 * n + 1) ((n : Int) - 3 + (-5) * j)) +
    sumInt (-(n : Int) - 1) (2 * n + 3) (fun j => binom (4 * n + 1) ((n : Int) - 4 + (-5) * j)) := by
    rw [← sumInt_sub, ← sumInt_sub, ← sumInt_add]
    apply sumInt_congr
    intro j _ _
    unfold dTilde
    have hN : 2 * (2 * n) + 1 = 4 * n + 1 := by omega
    rw [hN]
    have e1 : ((2 * n : Nat) : Int) - ((n : Int) + 5 * j + 4) = (n : Int) - 4 + (-5) * j := by omega
    have e2 : ((2 * n : Nat) : Int) - ((n : Int) + 5 * j + 4) - 1 = (n : Int) - 5 + (-5) * j := by omega
    have e3 : ((2 * n : Nat) : Int) - ((n : Int) + 5 * j + 3) = (n : Int) - 3 + (-5) * j := by omega
    have e4 : ((2 * n : Nat) : Int) - ((n : Int) + 5 * j + 3) - 1 = (n : Int) - 4 + (-5) * j := by omega
    rw [e2, e4, e1, e3]
    omega
  rw [hrew]
  have hfilt : ∀ (off : Int) (r : Nat), r < 5 → ((n : Int) - off) % 5 = (r : Int) →
      3 ≤ off → off ≤ 5 →
      sumInt (-(n : Int) - 1) (2 * n + 3)
        (fun j => binom (4 * n + 1) ((n : Int) - off + (-5) * j)) = S5 (4 * n + 1) r := by
    intro off r hr hmod ho1 ho2
    unfold S5
    have hrm : r % 5 = r := Nat.mod_eq_of_lt hr
    rw [hrm]
    exact sumInt_filter_affine (4 * n + 1) 5 (by omega) r hr (-(n : Int) - 1) (2 * n + 3)
      ((n : Int) - off) (-5) (Or.inr rfl) hmod (binom (4 * n + 1))
      (fun x hx => by rcases hx with hlt | hgt; exact binom_neg _ hlt; exact binom_gt _ hgt)
      (fun x hx1 hx2 hxmod => by
        refine ⟨((n : Int) - off - x) / 5, ?_, ?_, ?_⟩ <;> omega)
  have hS4 := hfilt 4 ((n + 1) % 5) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  have hS5 := hfilt 5 (n % 5) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  have hS3 := hfilt 3 ((n + 2) % 5) (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega)
  rw [hS4, hS5, hS3, S5_mod, S5_mod, S5_mod]
  unfold D5
  have h2 : n + 1 + 1 = n + 2 := by omega
  rw [h2]
  omega

/-! ## 4. Headline Theorem: Exact Period-5 Fibonacci Formulas (Conjecture 14, Part 1) -/

theorem aTilde_mod5_0 (q : Nat) : aTilde (5 * q) = fib (20 * q + 1) := by
  rw [aTilde_eq_D5_diff, D5_eq_formula, D5_eq_formula]
  unfold D5Formula altSign
  have hNmod : (4 * (5 * q) + 1) % 5 = 1 := by omega
  have hNdiv : (4 * (5 * q) + 1) / 5 = 4 * q := by omega
  have hev : (4 * q) % 2 = 0 := by omega
  have hr0 : (5 * q) % 5 = 0 := by omega
  have hr1 : (5 * q + 1) % 5 = 1 := by omega
  have h20 : 5 * (4 * q) + 1 = 20 * q + 1 := by omega
  simp [hNmod, hNdiv, hev, hr0, hr1, h20]

theorem aTilde_mod5_1 (q : Nat) : aTilde (5 * q + 1) = fib (20 * q + 5) := by
  rw [aTilde_eq_D5_diff, D5_eq_formula, D5_eq_formula]
  unfold D5Formula altSign
  have hNmod : (4 * (5 * q + 1) + 1) % 5 = 0 := by omega
  have hNdiv : (4 * (5 * q + 1) + 1) / 5 = 4 * q + 1 := by omega
  have hodd : (4 * q + 1) % 2 ≠ 0 := by omega
  have hr1 : (5 * q + 1) % 5 = 1 := by omega
  have hr2 : (5 * q + 1 + 1) % 5 = 2 := by omega
  have h20 : 5 * (4 * q + 1) = 20 * q + 5 := by omega
  simp [hNmod, hNdiv, hodd, hr1, hr2, h20]

theorem aTilde_mod5_2 (q : Nat) : aTilde (5 * q + 2) = -fib (20 * q + 7) := by
  rw [aTilde_eq_D5_diff, D5_eq_formula, D5_eq_formula]
  unfold D5Formula altSign
  have hNmod : (4 * (5 * q + 2) + 1) % 5 = 4 := by omega
  have hNdiv : (4 * (5 * q + 2) + 1) / 5 = 4 * q + 1 := by omega
  have hodd : (4 * q + 1) % 2 ≠ 0 := by omega
  have hr2 : (5 * q + 2) % 5 = 2 := by omega
  have hr3 : (5 * q + 2 + 1) % 5 = 3 := by omega
  have h8 : 5 * (4 * q + 1) + 3 = 20 * q + 8 := by omega
  have h9 : 5 * (4 * q + 1) + 4 = 20 * q + 9 := by omega
  simp only [hNmod, hNdiv, hodd, hr2, hr3, h8, h9, ↓reduceIte]
  have hf : fib (20 * q + 9) = fib (20 * q + 8) + fib (20 * q + 7) := rfl
  omega

theorem aTilde_mod5_3 (q : Nat) :
    aTilde (5 * q + 3) = -2 * fib (20 * q + 12) ∧
    aTilde (5 * q + 3) = -(fib (20 * q + 13) + fib (20 * q + 10)) := by
  have hmain : aTilde (5 * q + 3) = -2 * fib (20 * q + 12) := by
    rw [aTilde_eq_D5_diff, D5_eq_formula, D5_eq_formula]
    unfold D5Formula altSign
    have hNmod : (4 * (5 * q + 3) + 1) % 5 = 3 := by omega
    have hNdiv : (4 * (5 * q + 3) + 1) / 5 = 4 * q + 2 := by omega
    have hev : (4 * q + 2) % 2 = 0 := by omega
    have hr3 : (5 * q + 3) % 5 = 3 := by omega
    have hr4 : (5 * q + 3 + 1) % 5 = 4 := by omega
    have h12 : 5 * (4 * q + 2) + 2 = 20 * q + 12 := by omega
    simp only [hNmod, hNdiv, hev, hr3, hr4, h12, ↓reduceIte]
    omega
  refine ⟨hmain, ?_⟩
  rw [hmain]
  have h13 : fib (20 * q + 13) = fib (20 * q + 12) + fib (20 * q + 11) := rfl
  have h12 : fib (20 * q + 12) = fib (20 * q + 11) + fib (20 * q + 10) := rfl
  omega

theorem aTilde_mod5_4 (q : Nat) : aTilde (5 * q + 4) = -fib (20 * q + 15) := by
  rw [aTilde_eq_D5_diff, D5_eq_formula, D5_eq_formula]
  unfold D5Formula altSign
  have hNmod : (4 * (5 * q + 4) + 1) % 5 = 2 := by omega
  have hNdiv : (4 * (5 * q + 4) + 1) / 5 = 4 * q + 3 := by omega
  have hodd : (4 * q + 3) % 2 ≠ 0 := by omega
  have hr4 : (5 * q + 4) % 5 = 4 := by omega
  have hr0 : (5 * q + 4 + 1) % 5 = 0 := by omega
  have h16 : 5 * (4 * q + 3) + 1 = 20 * q + 16 := by omega
  have h17 : 5 * (4 * q + 3) + 2 = 20 * q + 17 := by omega
  simp only [hNmod, hNdiv, hodd, hr4, hr0, h16, h17, ↓reduceIte]
  have hf : fib (20 * q + 17) = fib (20 * q + 16) + fib (20 * q + 15) := rfl
  omega

/--
**Headline Theorem (Conjecture 14, Part 1 — Exact Period-5 Fibonacci Formulas)**:
Holds unconditionally for all `q : Nat` for `aTilde`, and for `aSym` with `aSym 0 = 0`
and all `n ≥ 1` matching verbatim.
-/
theorem conjecture_14_fibonacci (q : Nat) :
    aTilde (5 * q) = fib (20 * q + 1) ∧
    aTilde (5 * q + 1) = fib (20 * q + 5) ∧
    aTilde (5 * q + 2) = -fib (20 * q + 7) ∧
    aTilde (5 * q + 3) = -(fib (20 * q + 13) + fib (20 * q + 10)) ∧
    aTilde (5 * q + 4) = -fib (20 * q + 15) :=
  ⟨aTilde_mod5_0 q, aTilde_mod5_1 q, aTilde_mod5_2 q, (aTilde_mod5_3 q).2, aTilde_mod5_4 q⟩

/-! ## 5. Headline Theorem: Exact Order-4 Recurrence & Rational Generating Function (Conjecture 14, Part 2) -/

/-- Exact initial values of `aTilde`. -/
theorem aTilde_init :
    aTilde 0 = 1 ∧ aTilde 1 = 5 ∧ aTilde 2 = -13 ∧ aTilde 3 = -288 := by
  have h0 := aTilde_mod5_0 0
  have h1 := aTilde_mod5_1 0
  have h2 := aTilde_mod5_2 0
  have h3 := (aTilde_mod5_3 0).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [fib] using h0
  · simpa [fib] using h1
  · simpa [fib] using h2
  · simpa [fib] using h3

/-- General Fibonacci addition identity: `fib (k + d + 1) = fib (d + 1) * fib (k + 1) + fib d * fib k`. -/
theorem fib_add_pair (k d : Nat) :
    fib (k + d + 1) = fib (d + 1) * fib (k + 1) + fib d * fib k ∧
    fib (k + d + 2) = fib (d + 2) * fib (k + 1) + fib (d + 1) * fib k := by
  induction d with
  | zero =>
    have h2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    simp only [Nat.add_zero, fib]
    omega
  | succ d ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : fib (k + (d + 1) + 2) = fib (k + d + 2) + fib (k + d + 1) := rfl
    have hf1 : fib (d + 1 + 2) = fib (d + 2) + fib (d + 1) := rfl
    have hf2 : fib (d + 1 + 1) = fib (d + 1) + fib d := rfl
    rw [hstep, ih.1, ih.2, hf1, Int.add_mul, hf2, Int.add_mul]; have := Int.add_mul (fib (d + 1)) (fib d) (fib k)
    omega

theorem fib_add (k d : Nat) :
    fib (k + d + 1) = fib (d + 1) * fib (k + 1) + fib d * fib k :=
  (fib_add_pair k d).1

/-- Exact order-4 homogeneous linear recurrence for `aTilde`:
`aTilde (n + 4) - 4 * aTilde (n + 3) + 46 * aTilde (n + 2) + 11 * aTilde (n + 1) + aTilde n = 0`. -/
theorem aTilde_recurrence (n : Nat) :
    aTilde (n + 4) - 4 * aTilde (n + 3) + 46 * aTilde (n + 2) + 11 * aTilde (n + 1) + aTilde n = 0 := by
  let q := n / 5
  have hrem : n = 5 * q ∨ n = 5 * q + 1 ∨ n = 5 * q + 2 ∨ n = 5 * q + 3 ∨ n = 5 * q + 4 := by omega
  rcases hrem with h | h | h | h | h
  · rw [h, aTilde_mod5_0 q, aTilde_mod5_1 q, aTilde_mod5_2 q, (aTilde_mod5_3 q).1, aTilde_mod5_4 q]
    have h5 : fib (20 * q + 5) = 5 * fib (20 * q + 1) + 3 * fib (20 * q) := by
      have := fib_add (20 * q) 4; simpa [fib] using this
    have h7 : fib (20 * q + 7) = 13 * fib (20 * q + 1) + 8 * fib (20 * q) := by
      have := fib_add (20 * q) 6; simpa [fib] using this
    have h12 : fib (20 * q + 12) = 144 * fib (20 * q + 1) + 89 * fib (20 * q) := by
      have := fib_add (20 * q) 11; simpa [fib] using this
    have h15 : fib (20 * q + 15) = 610 * fib (20 * q + 1) + 377 * fib (20 * q) := by
      have := fib_add (20 * q) 14; simpa [fib] using this
    omega
  · rw [h]
    have e1 : 5 * q + 1 + 1 = 5 * q + 2 := by omega
    have e2 : 5 * q + 1 + 2 = 5 * q + 3 := by omega
    have e3 : 5 * q + 1 + 3 = 5 * q + 4 := by omega
    have e4 : 5 * q + 1 + 4 = 5 * (q + 1) := by omega
    rw [e1, e2, e3, e4, aTilde_mod5_1 q, aTilde_mod5_2 q, (aTilde_mod5_3 q).1, aTilde_mod5_4 q, aTilde_mod5_0 (q + 1)]
    have h5 : fib (20 * q + 5) = 5 * fib (20 * q + 1) + 3 * fib (20 * q) := by
      have := fib_add (20 * q) 4; simpa [fib] using this
    have h7 : fib (20 * q + 7) = 13 * fib (20 * q + 1) + 8 * fib (20 * q) := by
      have := fib_add (20 * q) 6; simpa [fib] using this
    have h12 : fib (20 * q + 12) = 144 * fib (20 * q + 1) + 89 * fib (20 * q) := by
      have := fib_add (20 * q) 11; simpa [fib] using this
    have h15 : fib (20 * q + 15) = 610 * fib (20 * q + 1) + 377 * fib (20 * q) := by
      have := fib_add (20 * q) 14; simpa [fib] using this
    have h21 : fib (20 * (q + 1) + 1) = 10946 * fib (20 * q + 1) + 6765 * fib (20 * q) := by
      have : 20 * (q + 1) + 1 = 20 * q + 20 + 1 := by omega
      rw [this]; have := fib_add (20 * q) 20; simpa [fib] using this
    omega
  · rw [h]
    have e1 : 5 * q + 2 + 1 = 5 * q + 3 := by omega
    have e2 : 5 * q + 2 + 2 = 5 * q + 4 := by omega
    have e3 : 5 * q + 2 + 3 = 5 * (q + 1) := by omega
    have e4 : 5 * q + 2 + 4 = 5 * (q + 1) + 1 := by omega
    rw [e1, e2, e3, e4, aTilde_mod5_2 q, (aTilde_mod5_3 q).1, aTilde_mod5_4 q, aTilde_mod5_0 (q + 1), aTilde_mod5_1 (q + 1)]
    have g1 : fib (20 * q + 7) = 1 * fib (20 * q + 5 + 1) + 1 * fib (20 * q + 5) := by
      have : 20 * q + 7 = (20 * q + 5) + 1 + 1 := by omega
      rw [this]; simp [fib]
    have g6 : fib (20 * q + 12) = 13 * fib (20 * q + 5 + 1) + 8 * fib (20 * q + 5) := by
      have : 20 * q + 12 = (20 * q + 5) + 6 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 5) 6; simpa [fib] using this
    have g9 : fib (20 * q + 15) = 55 * fib (20 * q + 5 + 1) + 34 * fib (20 * q + 5) := by
      have : 20 * q + 15 = (20 * q + 5) + 9 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 5) 9; simpa [fib] using this
    have g15 : fib (20 * (q + 1) + 1) = 987 * fib (20 * q + 5 + 1) + 610 * fib (20 * q + 5) := by
      have : 20 * (q + 1) + 1 = (20 * q + 5) + 15 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 5) 15; simpa [fib] using this
    have g19 : fib (20 * (q + 1) + 5) = 6765 * fib (20 * q + 5 + 1) + 4181 * fib (20 * q + 5) := by
      have : 20 * (q + 1) + 5 = (20 * q + 5) + 19 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 5) 19; simpa [fib] using this
    omega
  · rw [h]
    have e1 : 5 * q + 3 + 1 = 5 * q + 4 := by omega
    have e2 : 5 * q + 3 + 2 = 5 * (q + 1) := by omega
    have e3 : 5 * q + 3 + 3 = 5 * (q + 1) + 1 := by omega
    have e4 : 5 * q + 3 + 4 = 5 * (q + 1) + 2 := by omega
    rw [e1, e2, e3, e4, (aTilde_mod5_3 q).1, aTilde_mod5_4 q, aTilde_mod5_0 (q + 1), aTilde_mod5_1 (q + 1), aTilde_mod5_2 (q + 1)]
    have g1 : fib (20 * q + 12) = 1 * fib (20 * q + 10 + 1) + 1 * fib (20 * q + 10) := by
      have : 20 * q + 12 = (20 * q + 10) + 1 + 1 := by omega
      rw [this]; simp [fib]
    have g4 : fib (20 * q + 15) = 5 * fib (20 * q + 10 + 1) + 3 * fib (20 * q + 10) := by
      have : 20 * q + 15 = (20 * q + 10) + 4 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 10) 4; simpa [fib] using this
    have g10 : fib (20 * (q + 1) + 1) = 89 * fib (20 * q + 10 + 1) + 55 * fib (20 * q + 10) := by
      have : 20 * (q + 1) + 1 = (20 * q + 10) + 10 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 10) 10; simpa [fib] using this
    have g14 : fib (20 * (q + 1) + 5) = 610 * fib (20 * q + 10 + 1) + 377 * fib (20 * q + 10) := by
      have : 20 * (q + 1) + 5 = (20 * q + 10) + 14 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 10) 14; simpa [fib] using this
    have g16 : fib (20 * (q + 1) + 7) = 1597 * fib (20 * q + 10 + 1) + 987 * fib (20 * q + 10) := by
      have : 20 * (q + 1) + 7 = (20 * q + 10) + 16 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 10) 16; simpa [fib] using this
    omega
  · rw [h]
    have e1 : 5 * q + 4 + 1 = 5 * (q + 1) := by omega
    have e2 : 5 * q + 4 + 2 = 5 * (q + 1) + 1 := by omega
    have e3 : 5 * q + 4 + 3 = 5 * (q + 1) + 2 := by omega
    have e4 : 5 * q + 4 + 4 = 5 * (q + 1) + 3 := by omega
    rw [e1, e2, e3, e4, aTilde_mod5_4 q, aTilde_mod5_0 (q + 1), aTilde_mod5_1 (q + 1), aTilde_mod5_2 (q + 1), (aTilde_mod5_3 (q + 1)).1]
    have g5 : fib (20 * (q + 1) + 1) = 8 * fib (20 * q + 15 + 1) + 5 * fib (20 * q + 15) := by
      have : 20 * (q + 1) + 1 = (20 * q + 15) + 5 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 15) 5; simpa [fib] using this
    have g9 : fib (20 * (q + 1) + 5) = 55 * fib (20 * q + 15 + 1) + 34 * fib (20 * q + 15) := by
      have : 20 * (q + 1) + 5 = (20 * q + 15) + 9 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 15) 9; simpa [fib] using this
    have g11 : fib (20 * (q + 1) + 7) = 144 * fib (20 * q + 15 + 1) + 89 * fib (20 * q + 15) := by
      have : 20 * (q + 1) + 7 = (20 * q + 15) + 11 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 15) 11; simpa [fib] using this
    have g16 : fib (20 * (q + 1) + 12) = 1597 * fib (20 * q + 15 + 1) + 987 * fib (20 * q + 15) := by
      have : 20 * (q + 1) + 12 = (20 * q + 15) + 16 + 1 := by omega
      rw [this]; have := fib_add (20 * q + 15) 16; simpa [fib] using this
    omega

/-- Coefficient of `x^n` in `(1 - 4x + 46x^2 + 11x^3 + x^4) * ∑_{k ≥ 0} seq(k) x^k`. -/
def mulDenCoeff (seq : Nat → Int) : Nat → Int
  | 0 => seq 0
  | 1 => seq 1 - 4 * seq 0
  | 2 => seq 2 - 4 * seq 1 + 46 * seq 0
  | 3 => seq 3 - 4 * seq 2 + 46 * seq 1 + 11 * seq 0
  | n + 4 => seq (n + 4) - 4 * seq (n + 3) + 46 * seq (n + 2) + 11 * seq (n + 1) + seq n

/-- Coefficient of `x^n` in `1 + x + 13x^2 + 5x^3`. -/
def numCoeffTilde : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 13
  | 3 => 5
  | _ + 4 => 0

/-- Coefficient of `x^n` in `(1 + x + 13x^2 + 5x^3) - (1 - 4x + 46x^2 + 11x^3 + x^4) = 5x - 33x^2 - 6x^3 - x^4`. -/
def numCoeffSym : Nat → Int
  | 0 => 0
  | 1 => 5
  | 2 => -33
  | 3 => -6
  | 4 => -1
  | _ + 5 => 0

/--
**Headline Theorem (Conjecture 14, Part 2 — Exact Formal Power Series Identities)**:
1. `(1 - 4x + 46x^2 + 11x^3 + x^4) * ∑ aTilde(n) x^n = 1 + x + 13x^2 + 5x^3`.
2. `(1 - 4x + 46x^2 + 11x^3 + x^4) * ∑ aSym(n) x^n = (1 + x + 13x^2 + 5x^3) - (1 - 4x + 46x^2 + 11x^3 + x^4)`,
   i.e. `∑ aSym(n) x^n = -1 + (1 + x + 13x^2 + 5x^3) / (1 - 4x + 46x^2 + 11x^3 + x^4)`.
-/
theorem conjecture_14_generating_functions (n : Nat) :
    mulDenCoeff aTilde n = numCoeffTilde n ∧ mulDenCoeff aSym n = numCoeffSym n := by
  have hi := aTilde_init
  have h0s : aSym 0 = 0 := aSym_zero
  have h1s : aSym 1 = 5 := by rw [aSym_eq_aTilde_of_pos 1 (by omega)]; exact hi.2.1
  have h2s : aSym 2 = -13 := by rw [aSym_eq_aTilde_of_pos 2 (by omega)]; exact hi.2.2.1
  have h3s : aSym 3 = -288 := by rw [aSym_eq_aTilde_of_pos 3 (by omega)]; exact hi.2.2.2
  match n with
  | 0 =>
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym, hi.1, h0s]
    exact ⟨trivial, trivial⟩
  | 1 =>
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym, hi.1, hi.2.1, h0s, h1s]
    omega
  | 2 =>
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym, hi.1, hi.2.1, hi.2.2.1, h0s, h1s, h2s]
    omega
  | 3 =>
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, h0s, h1s, h2s, h3s]
    omega
  | 4 =>
    have hr := aTilde_recurrence 0
    simp only [Nat.zero_add] at hr
    have h4s : aSym 4 = aTilde 4 := aSym_eq_aTilde_of_pos 4 (by omega)
    have ht0 := hi.1
    have ht1 := hi.2.1
    have ht2 := hi.2.2.1
    have ht3 := hi.2.2.2
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym]
    rw [h4s, h3s, h2s, h1s, h0s]
    exact ⟨hr, by omega⟩
  | k + 5 =>
    have hr := aTilde_recurrence (k + 1)
    simp only [mulDenCoeff, numCoeffTilde, numCoeffSym]
    rw [aSym_eq_aTilde_of_pos (k + 5) (by omega),
        aSym_eq_aTilde_of_pos (k + 4) (by omega),
        aSym_eq_aTilde_of_pos (k + 3) (by omega),
        aSym_eq_aTilde_of_pos (k + 2) (by omega),
        aSym_eq_aTilde_of_pos (k + 1) (by omega)]
    exact ⟨hr, hr⟩

/-! ## 6. Domain Clarification: Truncated Riordan Sum Fails at `n = 2` -/

/-- Under the `k < 0`-truncated Riordan convention, `aTrunc 2 = 6 ≠ -13 = -F_7`. -/
theorem conjecture_14_truncated_counterexample :
    aTrunc 2 = 6 ∧ aTrunc 2 ≠ -fib 7 := by
  decide

end BrietzkeCatalan
