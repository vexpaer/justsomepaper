module
/-!
# Basic Definitions: Binomial Coefficients, Catalan's Triangle, Fibonacci Numbers, and Finite Sums

Pure Lean 4.36.0 foundation (zero Mathlib) for the complete resolution of
Conjectures 14 and 15 of Eduardo H. M. Brietzke, *Journal of Integer Sequences*,
Vol. 27 (2024), Article 24.3.4, p. 18.
-/

@[expose] public section

namespace BrietzkeCatalan

/-! ## 1. Standard Binomial Coefficients on `Nat × Int` -/

/-- Natural-number binomial coefficient `C(n, k)`. -/
def nchoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nchoose n k + nchoose n (k + 1)

theorem nchoose_zero_right (n : Nat) : nchoose n 0 = 1 := by
  cases n <;> rfl

theorem nchoose_one_right (n : Nat) : nchoose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nchoose, nchoose_zero_right, ih]
    omega

theorem nchoose_gt {n k : Nat} (h : n < k) : nchoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [nchoose]
      rw [ih (by omega), ih (by omega)]

theorem nchoose_self (n : Nat) : nchoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nchoose, ih, nchoose_gt (by omega : n < n + 1)]

theorem nchoose_symm {n k : Nat} (h : k ≤ n) : nchoose n (n - k) = nchoose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, nchoose_self, nchoose_zero_right]
    | succ k' =>
      by_cases hkn : k' = n
      · subst hkn
        simp only [Nat.sub_self, nchoose_zero_right, nchoose_self]
      · have h1 : k' ≤ n := by omega
        have h2 : k' + 1 ≤ n := by omega
        have hsub : n + 1 - (k' + 1) = (n - (k' + 1)) + 1 := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub]
        simp only [nchoose]
        rw [ih h2, ← hsub2, ih h1]
        omega

/-- Absorption identity: `(k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)`. -/
theorem nchoose_mul_succ (n k : Nat) :
    (k + 1) * nchoose (n + 1) (k + 1) = (n + 1) * nchoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [nchoose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [nchoose_zero_right, nchoose_one_right]
      omega
    | succ k' =>
      have hstep : nchoose (n + 1 + 1) (k' + 1 + 1) =
          nchoose (n + 1) (k' + 1) + nchoose (n + 1) (k' + 1 + 1) := rfl
      rw [hstep]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      have hmul : (k' + 1 + 1) * (nchoose (n + 1) (k' + 1) + nchoose (n + 1) (k' + 1 + 1)) =
          (k' + 1) * nchoose (n + 1) (k' + 1) + nchoose (n + 1) (k' + 1) +
          (k' + 1 + 1) * nchoose (n + 1) (k' + 1 + 1) := by
        have := Nat.mul_add (k' + 1 + 1) (nchoose (n + 1) (k' + 1)) (nchoose (n + 1) (k' + 1 + 1))
        have := Nat.add_mul (k' + 1) 1 (nchoose (n + 1) (k' + 1))
        omega
      rw [hmul, h1, h2]
      have h3 : (n + 1) * nchoose n k' + nchoose (n + 1) (k' + 1) + (n + 1) * nchoose n (k' + 1) =
          (n + 1) * (nchoose n k' + nchoose n (k' + 1)) + nchoose (n + 1) (k' + 1) := by
        have := Nat.mul_add (n + 1) (nchoose n k') (nchoose n (k' + 1))
        omega
      rw [h3]
      have h4 : nchoose n k' + nchoose n (k' + 1) = nchoose (n + 1) (k' + 1) := rfl
      rw [h4]
      have := Nat.add_mul (n + 1) 1 (nchoose (n + 1) (k' + 1))
      omega

/-- Integer-indexed binomial coefficient `binom N m`, equal to `0` outside `0 ≤ m ≤ N`. -/
def binom (N : Nat) (m : Int) : Int :=
  if 0 ≤ m then (nchoose N m.toNat : Int) else 0

theorem binom_ofNat (N m : Nat) : binom N (m : Int) = (nchoose N m : Int) := by
  simp [binom]

theorem binom_neg (N : Nat) {m : Int} (h : m < 0) : binom N m = 0 := by
  have hnot : ¬ (0 ≤ m) := by omega
  simp [binom, hnot]

theorem binom_gt (N : Nat) {m : Int} (h : (N : Int) < m) : binom N m = 0 := by
  have h0 : 0 ≤ m := by omega
  simp only [binom, h0, ↓reduceIte]
  have hlt : N < m.toNat := by omega
  rw [nchoose_gt hlt]
  rfl

theorem binom_zero (m : Int) : binom 0 m = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; rfl
  · by_cases h0 : 0 ≤ m
    · have hgt : (0 : Int) < m := by omega
      rw [binom_gt 0 hgt]
      simp [hm]
    · rw [binom_neg 0 (by omega)]
      simp [hm]

/-- Pascal's identity holds unconditionally for all `m : Int`. -/
theorem binom_succ (N : Nat) (m : Int) :
    binom (N + 1) m = binom N m + binom N (m - 1) := by
  by_cases hneg : m < 0
  · rw [binom_neg (N + 1) hneg, binom_neg N hneg, binom_neg N (by omega)]
    omega
  · by_cases hm0 : m = 0
    · subst hm0
      rw [binom_neg N (by decide : (0 : Int) - 1 < 0)]
      have h0 : (0 : Int) ≤ 0 := by decide
      simp only [binom, h0, ↓reduceIte, Int.toNat_zero, nchoose_zero_right]
      omega
    · have hpos : 0 ≤ m := by omega
      have hpos1 : 0 ≤ m - 1 := by omega
      simp only [binom, hpos, hpos1, ↓reduceIte]
      have hk : m.toNat = (m - 1).toNat + 1 := by omega
      rw [hk]
      simp only [nchoose]
      omega

/-- Symmetry `C(N, N - m) = C(N, m)` for all `m : Int`. -/
theorem binom_symm (N : Nat) (m : Int) : binom N ((N : Int) - m) = binom N m := by
  by_cases hlt : m < 0
  · rw [binom_neg N hlt, binom_gt N (by omega)]
  · by_cases hgt : (N : Int) < m
    · rw [binom_gt N hgt, binom_neg N (by omega)]
    · have h1 : 0 ≤ (N : Int) - m := by omega
      have h2 : 0 ≤ m := by omega
      simp only [binom, h1, h2, ↓reduceIte]
      have hsub : ((N : Int) - m).toNat = N - m.toNat := by omega
      rw [hsub, nchoose_symm (by omega)]

/-- Integer absorption identity: `m * C(N + 1, m) = (N + 1) * C(N, m - 1)` for all `m : Int`. -/
theorem binom_mul_abs (N : Nat) (m : Int) :
    m * binom (N + 1) m = ((N + 1 : Nat) : Int) * binom N (m - 1) := by
  by_cases hlt : m < 0
  · rw [binom_neg (N + 1) hlt, binom_neg N (by omega)]
    omega
  · by_cases hm0 : m = 0
    · subst hm0
      rw [binom_neg N (by omega)]
      omega
    · have h2 : m - 1 = ((m.toNat - 1 : Nat) : Int) := by omega
      have h1 : m = ((m.toNat - 1 + 1 : Nat) : Int) := by omega
      rw [h2, h1, binom_ofNat, binom_ofNat]
      have hnat := nchoose_mul_succ N (m.toNat - 1)
      have hint : (((m.toNat - 1 + 1) * nchoose (N + 1) (m.toNat - 1 + 1) : Nat) : Int) =
          (((N + 1) * nchoose N (m.toNat - 1) : Nat) : Int) :=
        congrArg (fun x : Nat => (x : Int)) hnat
      simpa [Int.natCast_mul] using hint

/-! ## 2. Catalan's Triangle (Signed Binomial Extension & Truncated Riordan Entry) -/

/--
Signed binomial extension of Catalan's triangle (OEIS A039598):
`dTilde n k = C(2n + 1, n - k) - C(2n + 1, n - k - 1)`.
By `dTilde_eq_catalan_formula`, this satisfies
`(n + 1) * dTilde n k = (k + 1) * C(2n + 2, n - k)` for all `k : Int`.
-/
def dTilde (n : Nat) (k : Int) : Int :=
  binom (2 * n + 1) ((n : Int) - k) - binom (2 * n + 1) ((n : Int) - k - 1)

/-- Truncated Riordan array entry `d(n, k)`, zero outside `0 ≤ k ≤ n`. -/
def dTrunc (n : Nat) (k : Int) : Int :=
  if 0 ≤ k ∧ k ≤ (n : Int) then dTilde n k else 0

/-- Exact equivalence with Brietzke's closed formula `d(n, k) = ((k + 1)/(n + 1)) * C(2n + 2, n - k)`. -/
theorem dTilde_eq_catalan_formula (n : Nat) (k : Int) :
    ((n + 1 : Nat) : Int) * dTilde n k = (k + 1) * binom (2 * n + 2) ((n : Int) - k) := by
  unfold dTilde
  have h1 := binom_mul_abs (2 * n + 1) ((n : Int) - k)
  have h2 := binom_succ (2 * n + 1) ((n : Int) - k)
  have hN : ((2 * n + 1 + 1 : Nat) : Int) = 2 * ((n + 1 : Nat) : Int) := by omega
  have hN2 : 2 * n + 2 = 2 * n + 1 + 1 := by omega
  rw [hN2]
  rw [hN] at h1
  have h3 : ((n + 1 : Nat) : Int) * binom (2 * n + 1 + 1) ((n : Int) - k) =
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k) +
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k - 1) := by
    rw [h2, Int.mul_add]
  have h4 : (k + 1) * binom (2 * n + 1 + 1) ((n : Int) - k) =
      ((n + 1 : Nat) : Int) * binom (2 * n + 1 + 1) ((n : Int) - k) -
      ((n : Int) - k) * binom (2 * n + 1 + 1) ((n : Int) - k) := by
    have : (k + 1 : Int) = ((n + 1 : Nat) : Int) - ((n : Int) - k) := by omega
    rw [this, Int.sub_mul]
  rw [h4, h3, h1]
  have hsub : ((n + 1 : Nat) : Int) * (binom (2 * n + 1) ((n : Int) - k) -
      binom (2 * n + 1) ((n : Int) - k - 1)) =
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k) -
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k - 1) := Int.mul_sub _ _ _
  rw [hsub]
  have h2mul : 2 * ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k - 1) =
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k - 1) +
      ((n + 1 : Nat) : Int) * binom (2 * n + 1) ((n : Int) - k - 1) := by
    have : 2 * ((n + 1 : Nat) : Int) = ((n + 1 : Nat) : Int) + ((n + 1 : Nat) : Int) := by omega
    rw [this, Int.add_mul]
  rw [h2mul]
  omega

/-- Antisymmetric reflection across `k = -1`: `dTilde n (-k - 2) = - dTilde n k`. -/
theorem dTilde_reflect (n : Nat) (k : Int) : dTilde n (-k - 2) = - dTilde n k := by
  unfold dTilde
  have h2 : (n : Int) - (-k - 2) - 1 = ((2 * n + 1 : Nat) : Int) - ((n : Int) - k) := by omega
  have h1 : (n : Int) - (-k - 2) = ((2 * n + 1 : Nat) : Int) - ((n : Int) - k - 1) := by omega
  rw [h2, h1, binom_symm, binom_symm]
  omega

theorem dTilde_neg_one (n : Nat) : dTilde n (-1) = 0 := by
  have h := dTilde_reflect n (-1)
  have heq : -(-1 : Int) - 2 = -1 := by omega
  rw [heq] at h
  omega

theorem dTilde_eq_zero_of_gt (n : Nat) {k : Int} (h : (n : Int) < k) : dTilde n k = 0 := by
  unfold dTilde
  rw [binom_neg (2 * n + 1) (by omega), binom_neg (2 * n + 1) (by omega)]
  omega

theorem dTilde_eq_zero_of_lt (n : Nat) {k : Int} (h : k < -((n : Int) + 2)) : dTilde n k = 0 := by
  have hgt : (n : Int) < -k - 2 := by omega
  have hr := dTilde_reflect n (-k - 2)
  have heq : -(-k - 2) - 2 = k := by omega
  rw [heq, dTilde_eq_zero_of_gt n hgt] at hr
  omega

theorem dTrunc_eq_dTilde_of_nonneg (n : Nat) {k : Int} (h : 0 ≤ k) :
    dTrunc n k = dTilde n k := by
  unfold dTrunc
  by_cases hle : k ≤ (n : Int)
  · simp [h, hle]
  · simp only [h, hle, and_false, ↓reduceIte]
    rw [dTilde_eq_zero_of_gt n (by omega)]

/-! ## 3. Fibonacci Numbers -/

/-- Standard Fibonacci sequence `F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n`. -/
def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_zero : fib 0 = 0 := rfl
theorem fib_one : fib 1 = 1 := rfl
theorem fib_succ_succ (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

/-! ## 4. Finite Integer Sums -/

/-- Sum `∑_{i = 0}^{len - 1} f(a + i)`. -/
def sumInt (a : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | len + 1, f => sumInt a len f + f (a + (len : Int))

theorem sumInt_zero (a : Int) (f : Int → Int) : sumInt a 0 f = 0 := rfl

theorem sumInt_succ (a : Int) (len : Nat) (f : Int → Int) :
    sumInt a (len + 1) f = sumInt a len f + f (a + (len : Int)) := rfl

theorem sumInt_succ_left (a : Int) (len : Nat) (f : Int → Int) :
    sumInt a (len + 1) f = f a + sumInt (a + 1) len f := by
  induction len with
  | zero => simp [sumInt]
  | succ len ih =>
    rw [sumInt_succ, ih, sumInt_succ]
    have h1 : a + ((len + 1 : Nat) : Int) = (a + 1) + (len : Int) := by omega
    rw [h1]
    omega

theorem sumInt_add (a : Int) (len : Nat) (f g : Int → Int) :
    sumInt a len (fun i => f i + g i) = sumInt a len f + sumInt a len g := by
  induction len with
  | zero => simp [sumInt]
  | succ len ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_sub (a : Int) (len : Nat) (f g : Int → Int) :
    sumInt a len (fun i => f i - g i) = sumInt a len f - sumInt a len g := by
  induction len with
  | zero => simp [sumInt]
  | succ len ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_neg (a : Int) (len : Nat) (f : Int → Int) :
    sumInt a len (fun i => -f i) = -sumInt a len f := by
  induction len with
  | zero => simp [sumInt]
  | succ len ih =>
    simp only [sumInt_succ, ih]
    omega

theorem sumInt_congr (a : Int) (len : Nat) {f g : Int → Int}
    (h : ∀ i : Int, a ≤ i → i < a + (len : Int) → f i = g i) :
    sumInt a len f = sumInt a len g := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)), h (a + (len : Int)) (by omega) (by omega)]

theorem sumInt_eq_zero (a : Int) (len : Nat) {f : Int → Int}
    (h : ∀ i : Int, a ≤ i → i < a + (len : Int) → f i = 0) :
    sumInt a len f = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)), h (a + (len : Int)) (by omega) (by omega)]
    omega

theorem sumInt_split (a : Int) (len1 len2 : Nat) (f : Int → Int) :
    sumInt a (len1 + len2) f = sumInt a len1 f + sumInt (a + (len1 : Int)) len2 f := by
  induction len2 with
  | zero => simp [sumInt]
  | succ len2 ih =>
    have h1 : len1 + (len2 + 1) = (len1 + len2) + 1 := by omega
    rw [h1, sumInt_succ, ih, sumInt_succ]
    have h2 : a + ((len1 + len2 : Nat) : Int) = a + (len1 : Int) + (len2 : Int) := by omega
    rw [h2]
    omega

theorem sumInt_shift (a d : Int) (len : Nat) (f : Int → Int) :
    sumInt a len (fun i => f (i + d)) = sumInt (a + d) len f := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [sumInt_succ, ih]
    have h1 : a + (len : Int) + d = a + d + (len : Int) := by omega
    rw [h1]

theorem sumInt_reverse (a : Int) (len : Nat) (f : Int → Int) :
    sumInt a len (fun i => f (2 * a + (len : Int) - 1 - i)) = sumInt a len f := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    rw [sumInt_succ_left, sumInt_succ]
    have hhead : 2 * a + ((len + 1 : Nat) : Int) - 1 - a = a + (len : Int) := by omega
    rw [hhead]
    have htail : sumInt (a + 1) len (fun i => f (2 * a + ((len + 1 : Nat) : Int) - 1 - i)) =
        sumInt a len (fun i => f (2 * a + (len : Int) - 1 - i)) := by
      have hsh := sumInt_shift a 1 len (fun i => f (2 * a + ((len + 1 : Nat) : Int) - 1 - i))
      rw [← hsh]
      apply sumInt_congr
      intro i _ _
      have : 2 * a + ((len + 1 : Nat) : Int) - 1 - (i + 1) = 2 * a + (len : Int) - 1 - i := by omega
      rw [this]
    rw [htail, ih a]
    omega

/-- Range-independence: if `f` vanishes outside `[a, a + len)`, then any larger interval `[a', a' + len')` gives the same sum. -/
theorem sumInt_extend {a a' : Int} {len len' : Nat} {f : Int → Int}
    (ha : a' ≤ a) (hb : a + (len : Int) ≤ a' + (len' : Int))
    (hzero : ∀ i : Int, (i < a ∨ a + (len : Int) ≤ i) → f i = 0) :
    sumInt a' len' f = sumInt a len f := by
  let left_len : Nat := (a - a').toNat
  let right_len : Nat := (a' + (len' : Int) - (a + (len : Int))).toNat
  have htot : len' = left_len + len + right_len := by omega
  have hsplit : sumInt a' len' f =
      sumInt a' left_len f + sumInt (a' + (left_len : Int)) len f +
      sumInt (a' + ((left_len + len : Nat) : Int)) right_len f := by
    rw [htot, sumInt_split, sumInt_split]
  rw [hsplit]
  have hz1 : sumInt a' left_len f = 0 := by
    apply sumInt_eq_zero
    intro i hi1 hi2
    exact hzero i (Or.inl (by omega))
  have hz2 : sumInt (a' + ((left_len + len : Nat) : Int)) right_len f = 0 := by
    apply sumInt_eq_zero
    intro i hi1 hi2
    exact hzero i (Or.inr (by omega))
  have hmid : a' + (left_len : Int) = a := by omega
  rw [hz1, hz2, hmid]
  omega

private theorem ite_pos {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · exact absurd h ‹_›

private theorem ite_neg {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · exact absurd ‹_› h
  · rfl

/-- Single-point indicator sum. -/
theorem sumInt_indicator (a : Int) (len : Nat) (x0 v : Int) :
    sumInt a len (fun j => if j = x0 then v else 0) =
    if a ≤ x0 ∧ x0 < a + (len : Int) then v else 0 := by
  induction len with
  | zero =>
    have hnot : ¬ (a ≤ x0 ∧ x0 < a + ((0 : Nat) : Int)) := by omega
    simp only [sumInt_zero, hnot, ↓reduceIte]
  | succ len ih =>
    rw [sumInt_succ, ih]
    by_cases h1 : a + (len : Int) = x0
    · have hnot : ¬ (a ≤ x0 ∧ x0 < a + (len : Int)) := by omega
      have hin : a ≤ x0 ∧ x0 < a + ((len + 1 : Nat) : Int) := by omega
      rw [ite_neg hnot, ite_pos h1, ite_pos hin]; omega
    · by_cases h2 : a ≤ x0 ∧ x0 < a + (len : Int)
      · have hin : a ≤ x0 ∧ x0 < a + ((len + 1 : Nat) : Int) := by omega
        rw [ite_pos h2, ite_neg h1, ite_pos hin]; omega
      · have hout : ¬ (a ≤ x0 ∧ x0 < a + ((len + 1 : Nat) : Int)) := by omega
        rw [ite_neg h2, ite_neg h1, ite_neg hout]; omega

/-- Helper for reindexing an affine progression `c + step * j` (with `step = ±m`) onto `[0, K)`. -/
theorem sumInt_filter_affine_aux (K : Nat) (m : Nat) (hm : 0 < m) (r : Nat) (_hr : r < m)
    (a : Int) (len : Nat) (c step : Int) (hstep : step = (m : Int) ∨ step = -(m : Int))
    (hc : c % (m : Int) = (r : Int))
    (f : Int → Int)
    (hcov : ∀ x : Int, 0 ≤ x → x < (K : Int) → x % (m : Int) = (r : Int) →
      ∃ j : Int, a ≤ j ∧ j < a + (len : Int) ∧ c + step * j = x) :
    sumInt a len (fun j => if 0 ≤ c + step * j ∧ c + step * j < (K : Int) then f (c + step * j) else 0) =
    sumInt 0 K (fun x => if x % (m : Int) = (r : Int) then f x else 0) := by
  induction K with
  | zero =>
    simp only [sumInt_zero]
    apply sumInt_eq_zero
    intro j _ _
    have hnot : ¬ (0 ≤ c + step * j ∧ c + step * j < ((0 : Nat) : Int)) := by omega
    simp only [hnot, ↓reduceIte]
  | succ K ih =>
    rw [sumInt_succ]
    have hsplit : sumInt a len (fun j =>
        if 0 ≤ c + step * j ∧ c + step * j < ((K + 1 : Nat) : Int) then f (c + step * j) else 0) =
      sumInt a len (fun j =>
        (if 0 ≤ c + step * j ∧ c + step * j < (K : Int) then f (c + step * j) else 0) +
        (if c + step * j = (K : Int) then f (K : Int) else 0)) := by
      apply sumInt_congr
      intro j _ _
      by_cases hlt : 0 ≤ c + step * j ∧ c + step * j < (K : Int)
      · have hne : c + step * j ≠ (K : Int) := by omega
        have hle : 0 ≤ c + step * j ∧ c + step * j < ((K + 1 : Nat) : Int) := by omega
        rw [ite_pos hle, ite_pos hlt, ite_neg hne]; omega
      · by_cases heq : c + step * j = (K : Int)
        · have hle : 0 ≤ c + step * j ∧ c + step * j < ((K + 1 : Nat) : Int) := by omega
          rw [ite_pos hle, ite_neg hlt, ite_pos heq, heq]; omega
        · have hout : ¬ (0 ≤ c + step * j ∧ c + step * j < ((K + 1 : Nat) : Int)) := by omega
          rw [ite_neg hout, ite_neg hlt, ite_neg heq]; omega
    rw [hsplit, sumInt_add, ih (fun x hx1 hx2 hmod => hcov x hx1 (by omega) hmod)]
    have h0K : (0 : Int) + (K : Int) = (K : Int) := by omega
    rw [h0K]
    congr 1
    by_cases hmod : ((K : Int)) % (m : Int) = (r : Int)
    · simp only [hmod, ↓reduceIte]
      obtain ⟨j0, hj0a, hj0b, hj0eq⟩ := hcov (K : Int) (by omega) (by omega) hmod
      have hcongr : sumInt a len (fun j => if c + step * j = (K : Int) then f (K : Int) else 0) =
          sumInt a len (fun j => if j = j0 then f (K : Int) else 0) := by
        apply sumInt_congr
        intro j _ _
        have hiff : c + step * j = (K : Int) ↔ j = j0 := by
          constructor
          · intro h
            have hdiff : step * (j - j0) = 0 := by
              rw [Int.mul_sub]; omega
            rcases hstep with rfl | rfl
            · have : (m : Int) ≠ 0 := by omega
              rcases Int.mul_eq_zero.mp hdiff with h1 | h2
              · exact absurd h1 this
              · omega
            · have : -(m : Int) ≠ 0 := by omega
              rcases Int.mul_eq_zero.mp hdiff with h1 | h2
              · exact absurd h1 this
              · omega
          · intro h; subst h; exact hj0eq
        by_cases hjj0 : j = j0
        · rw [ite_pos (hiff.mpr hjj0), ite_pos hjj0]
        · have hne : c + step * j ≠ (K : Int) := fun h => hjj0 (hiff.mp h)
          rw [ite_neg hne, ite_neg hjj0]
      rw [hcongr, sumInt_indicator]
      simp only [hj0a, hj0b, and_self, ↓reduceIte]
    · simp only [hmod, ↓reduceIte]
      apply sumInt_eq_zero
      intro j _ _
      have hne : c + step * j ≠ (K : Int) := by
        intro heq
        have hrem : (c + step * j) % (m : Int) = (r : Int) := by
          rcases hstep with rfl | rfl
          · rw [Int.add_mul_emod_self_left, hc]
          · have hrew : c + -(m : Int) * j = c + (m : Int) * (-j) := by
              rw [Int.neg_mul, Int.mul_neg]
            rw [hrew, Int.add_mul_emod_self_left, hc]
        rw [heq] at hrem
        exact hmod hrem
      simp only [hne, ↓reduceIte]

/-- Reindexing `∑_j f(c + step * j)` into the residue-filtered sum over `[0, N]`. -/
theorem sumInt_filter_affine (N : Nat) (m : Nat) (hm : 0 < m) (r : Nat) (_hr : r < m)
    (a : Int) (len : Nat) (c step : Int) (hstep : step = (m : Int) ∨ step = -(m : Int))
    (hc : c % (m : Int) = (r : Int))
    (f : Int → Int)
    (hsupp : ∀ x : Int, (x < 0 ∨ (N : Int) < x) → f x = 0)
    (hcov : ∀ x : Int, 0 ≤ x → x ≤ (N : Int) → x % (m : Int) = (r : Int) →
      ∃ j : Int, a ≤ j ∧ j < a + (len : Int) ∧ c + step * j = x) :
    sumInt a len (fun j => f (c + step * j)) =
    sumInt 0 (N + 1) (fun x => if x % (m : Int) = (r : Int) then f x else 0) := by
  have haux := sumInt_filter_affine_aux (N + 1) m hm r _hr a len c step hstep hc f
    (fun x hx1 hx2 hmod => hcov x hx1 (by omega) hmod)
  rw [← haux]
  apply sumInt_congr
  intro j _ _
  by_cases hin : 0 ≤ c + step * j ∧ c + step * j < ((N + 1 : Nat) : Int)
  · rw [ite_pos hin]
  · rw [ite_neg hin]
    exact hsupp (c + step * j) (by omega)

end BrietzkeCatalan
