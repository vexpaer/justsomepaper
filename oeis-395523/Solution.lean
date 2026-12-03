module

/-
Copyright 2026 Ximing Wang. All rights reserved.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section


/-!
# OEIS A395523: Complete Resolution of Jianing Song's Conjecture 2 via 5-adic Fibonacci Dynamics

This file formalizes and proves **Conjecture 2** of [OEIS A395523](https://oeis.org/A395523)
(Jianing Song, Apr 27, 2026): for every divisor `d ∣ 24` and every `e ≥ 1`, the eventual period
of the iterated Fibonacci functions `{F^(m) mod (d * 5^e)}` equals `4 * 5^(e - 1)`.
We prove the result both for `Nat.fib` on `ℕ` and for the bilateral Fibonacci sequence `fibZ` on `ℤ`,
and we also formalize the complete `e = 0` classification for all `d ∣ 24`.

## Proof Architecture
1. **Fibonacci 2×2 Matrices & 5-adic Lifting (`Mat2`, `Q_pow_M_lift`)**:
   Using `Q = [[1, 1], [1, 0]]`, we prove `Q ^ (24 * 5^e) = I + 5^e • B` with
   `B ≡ [[4, 3], [3, 1]] (mod 5)` for all `e ≥ 1` via binomial expansion of `(I + 5^e • B)^5`.
2. **Exact Affine Fiber Dynamics (`fib_add_M_mod_next`, `fib_add_M_linear_sq`)**:
   For `M e = 24 * 5^e` (`e ≥ 1`), `F(y + t * M e) ≡ F(y) + t * α(y) * M e (mod M (e + 1))`
   with `α(y) = 2` when `4 ∣ y` and `α(y) = 1` when `y ≡ 1 (mod 4)`.
   For `e ≥ 2`, `5^(e + 2) ∣ (5^e)^2` yields exact linearity modulo `5^(e + 2)`.
3. **Upper Bound (`fibIter_upper_bound`)**:
   After 4 steps, every iterate lies in `{0, 1, 5, 13, 17} (mod 24) ⊆ {0, 1} (mod 4)`.
   By induction on `e ≥ 1`, `F^(4 * 5^(e-1))` acts as a pure translation on each 5-element fiber,
   so `F^(4 * 5^e)(y) ≡ y (mod M (e + 1))`.
4. **Exact Lower Bound (`fibIter_24_exact_shift`, `period_dvd_of_5_pow`)**:
   Using exact linearity modulo `5^(e + 2)` and `∑_{r=0}^4 (1 + 5u)^r ≡ 5 (mod 25)`, the witness
   orbit `x = 24` satisfies `F^(4 * 5^(e-1))(24) ≡ 24 + 24 * 5^e (mod 5^(e + 1))` for all `e ≥ 1`,
   forcing `4 * 5^(e - 1) ∣ p` for every eventual period `p` modulo `5^e`.
5. **Main Theorems (`conjecture2_A395523`, `conjecture2_A395523_Z`, `period_div_24`)**:
   Complete characterization of eventual periods for all `d ∣ 24` and `e ≥ 0`.
-/

namespace OEIS395523

/-! ### Section 1: Lightweight 2×2 Integer Matrices -/

/-- Lightweight 2×2 integer matrix `[[a, b], [c, d]]`. -/
@[ext]
structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Mat2

def one : Mat2 := ⟨1, 0, 0, 1⟩

def mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def add (X Y : Mat2) : Mat2 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def smul (k : ℤ) (X : Mat2) : Mat2 :=
  ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩

def pow (X : Mat2) : ℕ → Mat2
  | 0 => one
  | n + 1 => mul (pow X n) X

/-- Entrywise congruence modulo `m`. -/
def ModEq (m : ℤ) (X Y : Mat2) : Prop :=
  X.a ≡ Y.a [ZMOD m] ∧ X.b ≡ Y.b [ZMOD m] ∧ X.c ≡ Y.c [ZMOD m] ∧ X.d ≡ Y.d [ZMOD m]

/-- Fast modular matrix multiplication modulo `m`. -/
def mulMod (m : ℤ) : Mat2 → Mat2 → Mat2
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ =>
    ⟨(a1 * a2 + b1 * c2) % m, (a1 * b2 + b1 * d2) % m,
     (c1 * a2 + d1 * c2) % m, (c1 * b2 + d1 * d2) % m⟩

def sqMod (m : ℤ) : Mat2 → Mat2
  | ⟨a, b, c, d⟩ =>
    ⟨(a * a + b * c) % m, (a * b + b * d) % m,
     (c * a + d * c) % m, (c * b + d * d) % m⟩

/-- Structurally recursive binary modular matrix exponentiation (reduces cleanly in `decide`). -/
def powModFuel (m : ℤ) (X : Mat2) : ℕ → ℕ → Mat2
  | 0, _ => ⟨1 % m, 0, 0, 1 % m⟩
  | fuel + 1, n =>
    if n = 0 then ⟨1 % m, 0, 0, 1 % m⟩
    else
      let sq := sqMod m (powModFuel m X fuel (n / 2))
      if n % 2 = 0 then sq else mulMod m sq X

lemma mul_assoc (X Y Z : Mat2) : mul (mul X Y) Z = mul X (mul Y Z) := by
  ext <;> simp [mul] <;> ring

lemma one_mul (X : Mat2) : mul one X = X := by
  ext <;> simp [one, mul]

lemma mul_one (X : Mat2) : mul X one = X := by
  ext <;> simp [one, mul]

lemma pow_add (X : Mat2) (m n : ℕ) : pow X (m + n) = mul (pow X m) (pow X n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, pow, ih, pow, mul_assoc]

lemma pow_mul (X : Mat2) (m n : ℕ) : pow X (m * n) = pow (pow X m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ih, pow]

lemma ModEq.refl (m : ℤ) (X : Mat2) : ModEq m X X :=
  ⟨Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _, Int.ModEq.refl _⟩

lemma ModEq.trans {m : ℤ} {X Y Z : Mat2} (h1 : ModEq m X Y) (h2 : ModEq m Y Z) : ModEq m X Z :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

lemma ModEq.of_dvd {m₁ m₂ : ℤ} {X Y : Mat2} (hd : m₁ ∣ m₂) (h : ModEq m₂ X Y) : ModEq m₁ X Y :=
  ⟨h.1.of_dvd hd, h.2.1.of_dvd hd, h.2.2.1.of_dvd hd, h.2.2.2.of_dvd hd⟩

lemma ModEq.mul {m : ℤ} {X₁ X₂ Y₁ Y₂ : Mat2} (hX : ModEq m X₁ X₂) (hY : ModEq m Y₁ Y₂) :
    ModEq m (mul X₁ Y₁) (mul X₂ Y₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Mat2.mul]
  · exact (hX.1.mul hY.1).add (hX.2.1.mul hY.2.2.1)
  · exact (hX.1.mul hY.2.1).add (hX.2.1.mul hY.2.2.2)
  · exact (hX.2.2.1.mul hY.1).add (hX.2.2.2.mul hY.2.2.1)
  · exact (hX.2.2.1.mul hY.2.1).add (hX.2.2.2.mul hY.2.2.2)

lemma ModEq.pow {m : ℤ} {X Y : Mat2} (h : ModEq m X Y) (n : ℕ) :
    ModEq m (pow X n) (pow Y n) := by
  induction n with
  | zero => exact ModEq.refl m one
  | succ n ih => exact ih.mul h

lemma modEq_mulMod (m : ℤ) (X Y : Mat2) : ModEq m (mul X Y) (mulMod m X Y) := by
  cases X; cases Y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul, mulMod, Int.ModEq]

lemma sqMod_eq (m : ℤ) (X : Mat2) : sqMod m X = mulMod m X X := by
  cases X; rfl

lemma pow_modEq_powModFuel (m : ℤ) (X : Mat2) (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    ModEq m (pow X n) (powModFuel m X fuel n) := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pow, powModFuel, one, Int.ModEq]
  | succ fuel ih =>
    rw [powModFuel]
    split_ifs with hn0 heven
    · subst hn0
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pow, one, Int.ModEq]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have hhalf := ih (n / 2) hlt
      have h2 : n / 2 + n / 2 = n := by omega
      have hpow : pow X n = mul (pow X (n / 2)) (pow X (n / 2)) := by
        rw [← pow_add, h2]
      rw [hpow, sqMod_eq]
      exact (hhalf.mul hhalf).trans (modEq_mulMod m _ _)
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have hhalf := ih (n / 2) hlt
      have h2 : n / 2 + n / 2 + 1 = n := by omega
      have hpow : pow X n = mul (mul (pow X (n / 2)) (pow X (n / 2))) X := by
        rw [← pow_add, ← pow]
        congr 1; omega
      rw [hpow]
      rw [sqMod_eq]
      have hsq : ModEq m (mul (pow X (n / 2)) (pow X (n / 2)))
          (mulMod m (powModFuel m X fuel (n / 2)) (powModFuel m X fuel (n / 2))) :=
        (hhalf.mul hhalf).trans (modEq_mulMod m _ _)
      exact (hsq.mul (ModEq.refl m X)).trans (modEq_mulMod m _ _)

lemma add_assoc (X Y Z : Mat2) : add (add X Y) Z = add X (add Y Z) := by
  ext <;> simp [add] <;> ring

lemma add_comm (X Y : Mat2) : add X Y = add Y X := by
  ext <;> simp [add] <;> ring

lemma mul_add (X Y Z : Mat2) : mul X (add Y Z) = add (mul X Y) (mul X Z) := by
  ext <;> simp [mul, add] <;> ring

lemma add_mul (X Y Z : Mat2) : mul (add X Y) Z = add (mul X Z) (mul Y Z) := by
  ext <;> simp [mul, add] <;> ring

lemma smul_add (k : ℤ) (X Y : Mat2) : smul k (add X Y) = add (smul k X) (smul k Y) := by
  ext <;> simp [smul, add] <;> ring

lemma add_smul (a b : ℤ) (X : Mat2) : add (smul a X) (smul b X) = smul (a + b) X := by
  ext <;> simp [smul, add] <;> ring

lemma smul_smul (a b : ℤ) (X : Mat2) : smul a (smul b X) = smul (a * b) X := by
  ext <;> simp [smul] <;> ring

lemma smul_mul (k : ℤ) (X Y : Mat2) : mul (smul k X) Y = smul k (mul X Y) := by
  ext <;> simp [smul, mul] <;> ring

lemma mul_smul (k : ℤ) (X Y : Mat2) : mul X (smul k Y) = smul k (mul X Y) := by
  ext <;> simp [smul, mul] <;> ring

lemma pow_succ_eq (X : Mat2) (n : ℕ) : mul (pow X n) X = pow X (n + 1) := rfl

/-- Binomial expansion `(I + k • B)^5 = I + 5k • B + 10k^2 • B^2 + 10k^3 • B^3 + 5k^4 • B^4 + k^5 • B^5`. -/
lemma pow_five_one_add_smul (k : ℤ) (B : Mat2) :
    pow (add one (smul k B)) 5 =
      add one
        (add (smul (5 * k) B)
          (add (smul (10 * k ^ 2) (pow B 2))
            (add (smul (10 * k ^ 3) (pow B 3))
              (add (smul (5 * k ^ 4) (pow B 4))
                (smul (k ^ 5) (pow B 5)))))) := by
  have h1 : pow (add one (smul k B)) 1 = add one (smul k B) := by simp [pow, one_mul]
  have hB2 : mul B B = pow B 2 := by simp [pow, one_mul]
  have hB3 : mul (pow B 2) B = pow B 3 := rfl
  have hB4 : mul (pow B 3) B = pow B 4 := rfl
  have hB5 : mul (pow B 4) B = pow B 5 := rfl
  have h2 : pow (add one (smul k B)) 2 =
      add one (add (smul (2 * k) B) (smul (k ^ 2) (pow B 2))) := by
    rw [pow, h1]
    simp only [mul_add, add_mul, smul_add, smul_mul, mul_smul, one_mul, mul_one, smul_smul, hB2]
    generalize pow B 2 = X2
    ext <;> simp only [add, smul] <;> ring
  have h3 : pow (add one (smul k B)) 3 =
      add one (add (smul (3 * k) B) (add (smul (3 * k ^ 2) (pow B 2)) (smul (k ^ 3) (pow B 3)))) := by
    rw [pow, h2]
    simp only [mul_add, add_mul, smul_add, smul_mul, mul_smul, one_mul, mul_one, smul_smul, hB2, hB3]
    generalize pow B 2 = X2; generalize pow B 3 = X3
    ext <;> simp only [add, smul] <;> ring
  have h4 : pow (add one (smul k B)) 4 =
      add one (add (smul (4 * k) B) (add (smul (6 * k ^ 2) (pow B 2))
        (add (smul (4 * k ^ 3) (pow B 3)) (smul (k ^ 4) (pow B 4))))) := by
    rw [pow, h3]
    simp only [mul_add, add_mul, smul_add, smul_mul, mul_smul, one_mul, mul_one, smul_smul, hB2, hB3, hB4]
    generalize pow B 2 = X2; generalize pow B 3 = X3; generalize pow B 4 = X4
    ext <;> simp only [add, smul] <;> ring
  rw [pow, h4]
  simp only [mul_add, add_mul, smul_add, smul_mul, mul_smul, one_mul, mul_one, smul_smul, hB2, hB3, hB4, hB5]
  generalize pow B 2 = X2; generalize pow B 3 = X3; generalize pow B 4 = X4; generalize pow B 5 = X5
  ext <;> simp only [add, smul] <;> ring

/-- Linear approximation modulo `k^2`: `(I + k • B)^t ≡ I + (t * k) • B (mod k^2)`. -/
lemma pow_one_add_smul_modEq (k : ℤ) (B : Mat2) (t : ℕ) :
    ModEq (k ^ 2) (pow (add one (smul k B)) t) (add one (smul ((t : ℤ) * k) B)) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pow, add, smul, one, Int.ModEq]
  | succ t ih =>
    rw [pow]
    have hstep := ih.mul (ModEq.refl (k ^ 2) (add one (smul k B)))
    refine hstep.trans ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [mul, add, smul, one, Int.modEq_iff_dvd] <;>
      push_cast
    · exact ⟨-(t * (B.a * B.a + B.b * B.c)), by ring⟩
    · exact ⟨-(t * (B.a * B.b + B.b * B.d)), by ring⟩
    · exact ⟨-(t * (B.c * B.a + B.d * B.c)), by ring⟩
    · exact ⟨-(t * (B.c * B.b + B.d * B.d)), by ring⟩

end Mat2

/-! ### Section 2: Fibonacci Matrix, 5-adic Lifting, and Periodicity -/

/-- The Fibonacci Q-matrix `[[1, 1], [1, 0]]`. -/
def Q : Mat2 := ⟨1, 1, 1, 0⟩

/-- The modulus `M e = 24 * 5 ^ e`. -/
def M (e : ℕ) : ℕ := 24 * 5 ^ e

/-- The residue matrix `A = [[4, 3], [3, 1]] (mod 5)` of `(Q^(24 * 5^e) - I) / 5^e`. -/
def A5 : Mat2 := ⟨4, 3, 3, 1⟩

lemma Q_pow_succ_eq (n : ℕ) :
    Q.pow (n + 1) = ⟨Nat.fib (n + 2), Nat.fib (n + 1), Nat.fib (n + 1), Nat.fib n⟩ := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    rw [Mat2.pow, ih]
    ext <;> simp only [Mat2.mul, Q, mul_one, mul_zero, add_zero]
    · show (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ) = (Nat.fib (n + 1 + 2) : ℤ)
      conv_rhs => rw [Nat.fib_add_two]
      push_cast; ring
    · show (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) = (Nat.fib (n + 2) : ℤ)
      conv_rhs => rw [Nat.fib_add_two]
      push_cast; ring

lemma Q_pow_a (n : ℕ) : (Q.pow n).a = (Nat.fib (n + 1) : ℤ) := by
  cases n with
  | zero => rfl
  | succ n => rw [Q_pow_succ_eq]

lemma Q_pow_b (n : ℕ) : (Q.pow n).b = (Nat.fib n : ℤ) := by
  cases n with
  | zero => rfl
  | succ n => rw [Q_pow_succ_eq]

lemma Q_pow_24_mod_24 : Mat2.ModEq 24 (Q.pow 24) Mat2.one := by
  refine (Mat2.pow_modEq_powModFuel 24 Q 5 24 (by decide)).trans ?_
  unfold Mat2.ModEq
  decide

lemma Q_pow_M_mod_24 (e : ℕ) : Mat2.ModEq 24 (Q.pow (M e)) Mat2.one := by
  rw [M, Mat2.pow_mul]
  have h := Q_pow_24_mod_24.pow (5 ^ e)
  have hone : Mat2.pow Mat2.one (5 ^ e) = Mat2.one := by
    induction (5 ^ e) with
    | zero => rfl
    | succ k ih => rw [Mat2.pow, ih, Mat2.mul_one]
  rwa [hone] at h

lemma Q_pow_120_mod_25 : Mat2.ModEq 25 (Q.pow 120) ⟨21, 15, 15, 6⟩ := by
  refine (Mat2.pow_modEq_powModFuel 25 Q 7 120 (by decide)).trans ?_
  unfold Mat2.ModEq
  decide

/-- 5-adic matrix lifting: for all `e ≥ 1`, `Q ^ (24 * 5^e) = I + 5^e • B` with `B ≡ A5 (mod 5)`. -/
lemma Q_pow_M_lift (e : ℕ) (he : 1 ≤ e) :
    ∃ B : Mat2, Q.pow (M e) = Mat2.add Mat2.one (Mat2.smul (5 ^ e : ℤ) B) ∧ Mat2.ModEq 5 B A5 := by
  induction e, he using Nat.le_induction with
  | base =>
    have h := Q_pow_120_mod_25
    rcases h with ⟨ha, hb, hc, hd⟩
    rw [Int.modEq_iff_dvd] at ha hb hc hd
    rcases ha with ⟨qa, hqa⟩
    rcases hb with ⟨qb, hqb⟩
    rcases hc with ⟨qc, hqc⟩
    rcases hd with ⟨qd, hqd⟩
    refine ⟨⟨4 - 5 * qa, 3 - 5 * qb, 3 - 5 * qc, 1 - 5 * qd⟩, ?_, ?_⟩
    · ext <;> simp only [M, pow_one, Mat2.add, Mat2.one, Mat2.smul] <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [A5, Int.modEq_iff_dvd]
      · exact ⟨qa, by ring⟩
      · exact ⟨qb, by ring⟩
      · exact ⟨qc, by ring⟩
      · exact ⟨qd, by ring⟩
  | succ e he ih =>
    rcases ih with ⟨B, hB, hB5⟩
    have hM : M (e + 1) = M e * 5 := by simp [M, pow_succ]; ring
    rw [hM, Mat2.pow_mul, hB, Mat2.pow_five_one_add_smul]
    set k : ℤ := 5 ^ e
    have hk_eq : k = 5 * (5 ^ (e - 1) : ℤ) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [show k = 5 ^ e from rfl, this, pow_succ]
      ring
    set B' : Mat2 :=
      Mat2.add B
        (Mat2.add (Mat2.smul (2 * k) (B.pow 2))
          (Mat2.add (Mat2.smul (2 * k ^ 2) (B.pow 3))
            (Mat2.add (Mat2.smul (k ^ 3) (B.pow 4))
              (Mat2.smul ((5 ^ (e - 1) : ℤ) * k ^ 3) (B.pow 5)))))
    refine ⟨B', ?_, ?_⟩
    · have h5k : (5 ^ (e + 1) : ℤ) = 5 * k := by simp [k, pow_succ]; ring
      have hk5 : k ^ 5 = (5 ^ (e + 1) : ℤ) * ((5 ^ (e - 1) : ℤ) * k ^ 3) := by
        rw [h5k]
        calc k ^ 5 = k * k * k ^ 3 := by ring
          _ = (5 * (5 ^ (e - 1) : ℤ)) * k * k ^ 3 := by rw [← hk_eq]
          _ = 5 * k * ((5 ^ (e - 1) : ℤ) * k ^ 3) := by ring
      ext <;> simp only [B', Mat2.add, Mat2.one, Mat2.smul] <;> rw [h5k] <;>
        (try rw [hk5, h5k]) <;> ring
    · have h5k : (5 : ℤ) ∣ k := ⟨5 ^ (e - 1), hk_eq⟩
      rcases h5k with ⟨m, hm⟩
      have hB'B : Mat2.ModEq 5 B' B := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp only [B', Mat2.add, Mat2.smul, Int.modEq_iff_dvd] <;>
          rw [hm]
        · exact ⟨-(2 * m * (B.pow 2).a + 2 * 5 * m ^ 2 * (B.pow 3).a +
            25 * m ^ 3 * (B.pow 4).a + 25 * (5 ^ (e - 1) : ℤ) * m ^ 3 * (B.pow 5).a), by ring⟩
        · exact ⟨-(2 * m * (B.pow 2).b + 2 * 5 * m ^ 2 * (B.pow 3).b +
            25 * m ^ 3 * (B.pow 4).b + 25 * (5 ^ (e - 1) : ℤ) * m ^ 3 * (B.pow 5).b), by ring⟩
        · exact ⟨-(2 * m * (B.pow 2).c + 2 * 5 * m ^ 2 * (B.pow 3).c +
            25 * m ^ 3 * (B.pow 4).c + 25 * (5 ^ (e - 1) : ℤ) * m ^ 3 * (B.pow 5).c), by ring⟩
        · exact ⟨-(2 * m * (B.pow 2).d + 2 * 5 * m ^ 2 * (B.pow 3).d +
            25 * m ^ 3 * (B.pow 4).d + 25 * (5 ^ (e - 1) : ℤ) * m ^ 3 * (B.pow 5).d), by ring⟩
      exact hB'B.trans hB5

lemma Q_pow_M_mod_5pow (e : ℕ) : Mat2.ModEq (5 ^ e : ℤ) (Q.pow (M e)) Mat2.one := by
  cases e with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Int.modEq_one]
  | succ e =>
    rcases Q_pow_M_lift (e + 1) (Nat.succ_pos e) with ⟨B, hB, _⟩
    rw [hB]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Mat2.add, Mat2.one, Mat2.smul, Int.modEq_iff_dvd]
    · exact ⟨-B.a, by ring⟩
    · exact ⟨-B.b, by ring⟩
    · exact ⟨-B.c, by ring⟩
    · exact ⟨-B.d, by ring⟩

lemma coprime_24_5pow (e : ℕ) : Nat.Coprime 24 (5 ^ e) :=
  (by decide : Nat.Coprime 24 5).pow_right e

lemma fib_add_M_modEq (e x : ℕ) : Nat.fib (x + M e) ≡ Nat.fib x [MOD M e] := by
  have hcop := coprime_24_5pow e
  show Nat.fib (x + M e) ≡ Nat.fib x [MOD 24 * 5 ^ e]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · rw [← Int.natCast_modEq_iff]
    have h := (Mat2.ModEq.refl 24 (Q.pow x)).mul (Q_pow_M_mod_24 e)
    rw [← Mat2.pow_add, Mat2.mul_one] at h
    have hb := h.2.1
    rwa [Q_pow_b, Q_pow_b] at hb
  · rw [← Int.natCast_modEq_iff]
    have h := (Mat2.ModEq.refl (5 ^ e : ℤ) (Q.pow x)).mul (Q_pow_M_mod_5pow e)
    rw [← Mat2.pow_add, Mat2.mul_one] at h
    have hb := h.2.1
    simpa [Q_pow_b] using hb

lemma fib_add_mul_M_modEq (e x t : ℕ) : Nat.fib (x + t * M e) ≡ Nat.fib x [MOD M e] := by
  induction t with
  | zero => simpa using Nat.ModEq.refl (Nat.fib x)
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (fib_add_M_modEq e (x + t * M e)).trans ih

lemma fib_mod_M_congr {e x y : ℕ} (h : x ≡ y [MOD M e]) : Nat.fib x ≡ Nat.fib y [MOD M e] := by
  have hx : Nat.fib x ≡ Nat.fib (x % M e) [MOD M e] := by
    have hdiv : x = x % M e + x / M e * M e := by
      have := (Nat.div_add_mod x (M e)).symm
      linarith [Nat.mul_comm (M e) (x / M e)]
    conv_lhs => rw [hdiv]
    exact fib_add_mul_M_modEq e (x % M e) (x / M e)
  have hy : Nat.fib y ≡ Nat.fib (y % M e) [MOD M e] := by
    have hdiv : y = y % M e + y / M e * M e := by
      have := (Nat.div_add_mod y (M e)).symm
      linarith [Nat.mul_comm (M e) (y / M e)]
    conv_lhs => rw [hdiv]
    exact fib_add_mul_M_modEq e (y % M e) (y / M e)
  have hrem : x % M e = y % M e := h
  rw [hrem] at hx
  exact hx.trans hy.symm

lemma fibIter_mod_M_congr {e x y : ℕ} (k : ℕ) (h : x ≡ y [MOD M e]) :
    Nat.fib^[k] x ≡ Nat.fib^[k] y [MOD M e] := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact fib_mod_M_congr ih

/-! ### Section 3: Fast Modular Fibonacci Evaluator & Affine Fiber Dynamics -/

/-- Lightweight 2×2 natural-number matrix for fast kernel reduction. -/
structure Mat2N where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Mat2N.toMat2 (X : Mat2N) : Mat2 := ⟨X.a, X.b, X.c, X.d⟩

def Mat2N.mulMod (m : ℕ) : Mat2N → Mat2N → Mat2N
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ =>
    ⟨(a1 * a2 + b1 * c2) % m, (a1 * b2 + b1 * d2) % m,
     (c1 * a2 + d1 * c2) % m, (c1 * b2 + d1 * d2) % m⟩

def Mat2N.sqMod (m : ℕ) : Mat2N → Mat2N
  | ⟨a, b, c, d⟩ =>
    ⟨(a * a + b * c) % m, (a * b + b * d) % m,
     (c * a + d * c) % m, (c * b + d * d) % m⟩

def Mat2N.powModFuel (m : ℕ) (X : Mat2N) : ℕ → ℕ → Mat2N
  | 0, _ => ⟨1 % m, 0, 0, 1 % m⟩
  | fuel + 1, n =>
    if n = 0 then ⟨1 % m, 0, 0, 1 % m⟩
    else
      let sq := sqMod m (powModFuel m X fuel (n / 2))
      if n % 2 = 0 then sq else mulMod m sq X

def QN : Mat2N := ⟨1, 1, 1, 0⟩

lemma Mat2N.modEq_mulMod (m : ℕ) (X Y : Mat2N) :
    Mat2.ModEq (m : ℤ) (Mat2.mul X.toMat2 Y.toMat2) (mulMod m X Y).toMat2 := by
  cases X; cases Y
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Mat2.mul, Mat2N.mulMod, Mat2N.toMat2] <;>
    (norm_cast; exact (Nat.mod_modEq _ _).symm)

lemma Mat2N.sqMod_eq (m : ℕ) (X : Mat2N) : sqMod m X = mulMod m X X := by
  cases X; rfl

lemma Mat2N.pow_modEq_powModFuel (m : ℕ) (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    Mat2.ModEq (m : ℤ) (Q.pow n) (Mat2N.powModFuel m QN fuel n).toMat2 := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Mat2.pow, Mat2.one, Mat2N.powModFuel, Mat2N.toMat2] <;>
      (norm_cast; try exact (Nat.mod_modEq _ _).symm)
  | succ fuel ih =>
    rw [Mat2N.powModFuel]
    split_ifs with hn0 heven
    · subst hn0
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Mat2.pow, Mat2.one, Mat2N.toMat2] <;>
        (norm_cast; try exact (Nat.mod_modEq _ _).symm)
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hhalf := ih (n / 2) hlt
      have hpow : Q.pow n = Mat2.mul (Q.pow (n / 2)) (Q.pow (n / 2)) := by
        rw [← Mat2.pow_add]; congr 1; omega
      rw [hpow, Mat2N.sqMod_eq]
      exact (hhalf.mul hhalf).trans (Mat2N.modEq_mulMod m _ _)
    · have hlt : n / 2 < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hhalf := ih (n / 2) hlt
      have hpow : Q.pow n = Mat2.mul (Mat2.mul (Q.pow (n / 2)) (Q.pow (n / 2))) Q := by
        rw [← Mat2.pow_add, ← Mat2.pow]; congr 1; omega
      rw [hpow]
      rw [Mat2N.sqMod_eq]
      have hsq := (hhalf.mul hhalf).trans (Mat2N.modEq_mulMod m _ _)
      have hQ : Q = QN.toMat2 := rfl
      rw [hQ]
      exact (hsq.mul (Mat2.ModEq.refl (m : ℤ) QN.toMat2)).trans (Mat2N.modEq_mulMod m _ _)

/-- Fast pure-`Nat` `O(log n)` evaluator for `Nat.fib n % m` (valid for `n < 2^12 = 4096`). -/
def fibMod (m n : ℕ) : ℕ :=
  (Mat2N.powModFuel m QN 12 n).b % m

lemma fib_modEq_fibMod {m : ℕ} (_hm : 0 < m) {n : ℕ} (hn : n < 2 ^ 12) :
    Nat.fib n ≡ fibMod m n [MOD m] := by
  rw [← Int.natCast_modEq_iff]
  have h := (Mat2N.pow_modEq_powModFuel m 12 n hn).2.1
  rw [Q_pow_b] at h
  refine h.trans ?_
  simp only [Mat2N.toMat2, fibMod]
  norm_cast
  exact (Nat.mod_modEq _ _).symm

lemma fibMod_lt {m : ℕ} (hm : 0 < m) (n : ℕ) : fibMod m n < m :=
  Nat.mod_lt _ hm

lemma M_pos (e : ℕ) : 0 < M e := by
  unfold M
  positivity

lemma fibIter_modEq_fibMod_iter {e : ℕ} (hM : M e ≤ 2 ^ 12) (k : ℕ) {x : ℕ} (hx : x < M e) :
    Nat.fib^[k] x ≡ (fibMod (M e))^[k] x [MOD M e] := by
  induction k with
  | zero => exact Nat.ModEq.refl x
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hlt : (fibMod (M e))^[k] x < M e := by
      cases k with
      | zero => exact hx
      | succ j =>
        simp only [Function.iterate_succ_apply']
        exact fibMod_lt (M_pos e) _
    exact (fib_mod_M_congr ih).trans (fib_modEq_fibMod (M_pos e) (by omega))

/-- Exact 4-periodicity of `3 * F(y + 1) + F(y) (mod 5)`. -/
lemma three_fib_succ_add_fib_step (y : ℕ) :
    3 * Nat.fib (y + 5) + Nat.fib (y + 4) ≡ 3 * Nat.fib (y + 1) + Nat.fib y [MOD 5] := by
  have h2 : Nat.fib (y + 2) = Nat.fib (y + 1) + Nat.fib y := by rw [Nat.fib_add_two]; ring
  have h3 : Nat.fib (y + 3) = Nat.fib (y + 2) + Nat.fib (y + 1) := by rw [Nat.fib_add_two]; ring
  have h4 : Nat.fib (y + 4) = Nat.fib (y + 3) + Nat.fib (y + 2) := by rw [Nat.fib_add_two]; ring
  have h5 : Nat.fib (y + 5) = Nat.fib (y + 4) + Nat.fib (y + 3) := by rw [Nat.fib_add_two]; ring
  rw [Nat.ModEq]
  omega

lemma three_fib_succ_add_fib_mod5_of_mod4_zero {y : ℕ} (hy : y % 4 = 0) :
    3 * Nat.fib (y + 1) + Nat.fib y ≡ 3 [MOD 5] := by
  have hq : y = 4 * (y / 4) := by omega
  rw [hq]
  generalize y / 4 = q
  induction q with
  | zero => decide
  | succ q ih =>
    have h1 : 4 * (q + 1) = 4 * q + 4 := by ring
    have h2 : 4 * (q + 1) + 1 = 4 * q + 5 := by ring
    rw [h2, h1]
    exact (three_fib_succ_add_fib_step (4 * q)).trans ih

lemma three_fib_succ_add_fib_mod5_of_mod4_one {y : ℕ} (hy : y % 4 = 1) :
    3 * Nat.fib (y + 1) + Nat.fib y ≡ 4 [MOD 5] := by
  have hq : y = 4 * (y / 4) + 1 := by omega
  rw [hq]
  generalize y / 4 = q
  induction q with
  | zero => decide
  | succ q ih =>
    have h1 : 4 * (q + 1) + 1 = (4 * q + 1) + 4 := by ring
    have h2 : 4 * (q + 1) + 1 + 1 = (4 * q + 1) + 5 := by ring
    rw [h2, h1]
    exact (three_fib_succ_add_fib_step (4 * q + 1)).trans ih

/-- Exact affine fiber step modulo `5^(e + 1)` when `e ≥ 1`. -/
lemma fib_add_M_mod_next_general {e : ℕ} (he : 1 ≤ e) (y t : ℕ) :
    (Nat.fib (y + t * M e) : ℤ) ≡
      (Nat.fib y : ℤ) + (t : ℤ) * (5 ^ e : ℤ) * (3 * (Nat.fib (y + 1) : ℤ) + (Nat.fib y : ℤ))
      [ZMOD (5 ^ (e + 1) : ℤ)] := by
  rcases Q_pow_M_lift e he with ⟨B, hB, hB5⟩
  have hdvd : (5 ^ (e + 1) : ℤ) ∣ (5 ^ e : ℤ) ^ 2 := by
    have : 2 * e = (e + 1) + (e - 1) := by omega
    refine ⟨5 ^ (e - 1), ?_⟩
    rw [← pow_mul, mul_comm e 2, this, pow_add]
  have hpow := (Mat2.pow_one_add_smul_modEq (5 ^ e : ℤ) B t).of_dvd hdvd
  rw [← hB, ← Mat2.pow_mul, mul_comm (M e) t] at hpow
  have hmul := (Mat2.ModEq.refl (5 ^ (e + 1) : ℤ) (Q.pow y)).mul hpow
  rw [← Mat2.pow_add] at hmul
  have hb := hmul.2.1
  simp only [Mat2.mul, Mat2.add, Mat2.one, Mat2.smul, Q_pow_a, Q_pow_b] at hb
  have hBb : B.b ≡ 3 [ZMOD 5] := hB5.2.1
  have hBd : B.d ≡ 1 [ZMOD 5] := hB5.2.2.2
  rw [Int.modEq_iff_dvd] at hBb hBd
  rcases hBb with ⟨qb, hqb⟩
  rcases hBd with ⟨qd, hqd⟩
  refine hb.trans ?_
  rw [Int.modEq_iff_dvd]
  have hpow_succ : (5 ^ (e + 1) : ℤ) = 5 * (5 ^ e : ℤ) := by rw [pow_succ]; ring
  rw [hpow_succ]
  refine ⟨(t : ℤ) * ((Nat.fib (y + 1) : ℤ) * qb + (Nat.fib y : ℤ) * qd), ?_⟩
  have hBb' : B.b = 3 - 5 * qb := by linarith
  have hBd' : B.d = 1 - 5 * qd := by linarith
  rw [hBb', hBd']
  ring

lemma add_mul_M_mod_24 (a k e : ℕ) : (a + k * M e) % 24 = a % 24 := by
  have h : a + k * M e = a + (k * 5 ^ e) * 24 := by simp [M]; ring
  rw [h, Nat.add_mul_mod_self_right]

lemma fib_add_M_mod_next_zero {e : ℕ} (he : 1 ≤ e) {y : ℕ} (hy : y % 4 = 0) (t : ℕ) :
    Nat.fib (y + t * M e) ≡ Nat.fib y + 2 * t * M e [MOD M (e + 1)] := by
  show Nat.fib (y + t * M e) ≡ Nat.fib y + 2 * t * M e [MOD 24 * 5 ^ (e + 1)]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow (e + 1))]
  constructor
  · have h24 : Nat.fib (y + t * M e) ≡ Nat.fib y [MOD 24] :=
      (fib_add_mul_M_modEq e y t).of_dvd ⟨5 ^ e, rfl⟩
    refine h24.trans ?_
    rw [Nat.ModEq, add_mul_M_mod_24]
  · rw [← Int.natCast_modEq_iff]
    have hgen := fib_add_M_mod_next_general he y t
    have h3 := three_fib_succ_add_fib_mod5_of_mod4_zero hy
    rw [← Int.natCast_modEq_iff] at h3
    rw [Int.modEq_iff_dvd] at h3
    rcases h3 with ⟨q, hq⟩
    refine hgen.trans ?_
    rw [Int.modEq_iff_dvd]
    have hpow_succ : (5 ^ (e + 1) : ℤ) = 5 * (5 ^ e : ℤ) := by rw [pow_succ]; ring
    push_cast [M]
    rw [hpow_succ]
    refine ⟨(t : ℤ) * (9 + q), ?_⟩
    have hval : 3 * (Nat.fib (y + 1) : ℤ) + (Nat.fib y : ℤ) = 3 - 5 * q := by
      push_cast at hq; linarith
    rw [hval]
    ring

lemma fib_add_M_mod_next_one {e : ℕ} (he : 1 ≤ e) {y : ℕ} (hy : y % 4 = 1) (t : ℕ) :
    Nat.fib (y + t * M e) ≡ Nat.fib y + t * M e [MOD M (e + 1)] := by
  show Nat.fib (y + t * M e) ≡ Nat.fib y + t * M e [MOD 24 * 5 ^ (e + 1)]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow (e + 1))]
  constructor
  · have h24 : Nat.fib (y + t * M e) ≡ Nat.fib y [MOD 24] :=
      (fib_add_mul_M_modEq e y t).of_dvd ⟨5 ^ e, rfl⟩
    refine h24.trans ?_
    rw [Nat.ModEq, add_mul_M_mod_24]
  · rw [← Int.natCast_modEq_iff]
    have hgen := fib_add_M_mod_next_general he y t
    have h4 := three_fib_succ_add_fib_mod5_of_mod4_one hy
    rw [← Int.natCast_modEq_iff] at h4
    rw [Int.modEq_iff_dvd] at h4
    rcases h4 with ⟨q, hq⟩
    refine hgen.trans ?_
    rw [Int.modEq_iff_dvd]
    have hpow_succ : (5 ^ (e + 1) : ℤ) = 5 * (5 ^ e : ℤ) := by rw [pow_succ]; ring
    push_cast [M]
    rw [hpow_succ]
    refine ⟨(t : ℤ) * (4 + q), ?_⟩
    have hval : 3 * (Nat.fib (y + 1) : ℤ) + (Nat.fib y : ℤ) = 4 - 5 * q := by
      push_cast at hq; linarith
    rw [hval]
    ring

/-! ### Section 4: Upper Bound via Fiber Translation -/

lemma fibIter_4_in_attractor_24 (x : ℕ) :
    Nat.fib^[4] x % 24 = 0 ∨ Nat.fib^[4] x % 24 = 1 ∨
    Nat.fib^[4] x % 24 = 5 ∨ Nat.fib^[4] x % 24 = 13 ∨ Nat.fib^[4] x % 24 = 17 := by
  have hlt : x % 24 < 24 := Nat.mod_lt x (by decide)
  have hred : Nat.fib^[4] x ≡ Nat.fib^[4] (x % 24) [MOD 24] :=
    fibIter_mod_M_congr (e := 0) 4 (Nat.mod_modEq x 24).symm
  have hmod : Nat.fib^[4] (x % 24) ≡ (fibMod (M 0))^[4] (x % 24) [MOD 24] :=
    fibIter_modEq_fibMod_iter (e := 0) (by decide) 4 hlt
  have hcomb : Nat.fib^[4] x % 24 = (fibMod (M 0))^[4] (x % 24) % 24 :=
    hred.trans hmod
  rw [hcomb]
  revert hlt
  generalize x % 24 = r
  have hdec : ∀ r < 24,
      (fibMod (M 0))^[4] r % 24 = 0 ∨ (fibMod (M 0))^[4] r % 24 = 1 ∨
      (fibMod (M 0))^[4] r % 24 = 5 ∨ (fibMod (M 0))^[4] r % 24 = 13 ∨
      (fibMod (M 0))^[4] r % 24 = 17 := by decide
  exact hdec r

lemma fib_zero_mod_24 {y : ℕ} (hy : y % 24 = 0) : Nat.fib y % 24 = 0 := by
  have h : Nat.fib y ≡ Nat.fib 0 [MOD 24] := fib_mod_M_congr (e := 0) hy
  exact h

lemma fib_attractor_one_mod_24 {y : ℕ}
    (hy : y % 24 = 1 ∨ y % 24 = 5 ∨ y % 24 = 13 ∨ y % 24 = 17) :
    Nat.fib y % 24 = 1 ∨ Nat.fib y % 24 = 5 ∨ Nat.fib y % 24 = 13 ∨ Nat.fib y % 24 = 17 := by
  rcases hy with h | h | h | h
  · left
    exact (fib_mod_M_congr (e := 0) (show y ≡ 1 [MOD M 0] from h)).trans
      (by decide : Nat.fib 1 ≡ 1 [MOD 24])
  · right; left
    exact (fib_mod_M_congr (e := 0) (show y ≡ 5 [MOD M 0] from h)).trans
      (by decide : Nat.fib 5 ≡ 5 [MOD 24])
  · right; right; right
    exact (fib_mod_M_congr (e := 0) (show y ≡ 13 [MOD M 0] from h)).trans
      (by decide : Nat.fib 13 ≡ 17 [MOD 24])
  · right; right; left
    exact (fib_mod_M_congr (e := 0) (show y ≡ 17 [MOD M 0] from h)).trans
      (by decide : Nat.fib 17 ≡ 13 [MOD 24])

lemma fibIter_zero_mod_24 {y : ℕ} (hy : y % 24 = 0) (k : ℕ) : (Nat.fib^[k] y) % 24 = 0 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact fib_zero_mod_24 ih

lemma fibIter_attractor_one_mod_24 {y : ℕ}
    (hy : y % 24 = 1 ∨ y % 24 = 5 ∨ y % 24 = 13 ∨ y % 24 = 17) (k : ℕ) :
    (Nat.fib^[k] y) % 24 = 1 ∨ (Nat.fib^[k] y) % 24 = 5 ∨
    (Nat.fib^[k] y) % 24 = 13 ∨ (Nat.fib^[k] y) % 24 = 17 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact fib_attractor_one_mod_24 ih

lemma fibIter_add_M_zero {e : ℕ} (he : 1 ≤ e) {y : ℕ} (hy : y % 24 = 0) (k t : ℕ) :
    Nat.fib^[k] (y + t * M e) ≡ Nat.fib^[k] y + 2 ^ k * t * M e [MOD M (e + 1)] := by
  induction k with
  | zero => simpa using Nat.ModEq.refl (y + t * M e)
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hstep1 : Nat.fib (Nat.fib^[k] (y + t * M e)) ≡
        Nat.fib (Nat.fib^[k] y + 2 ^ k * t * M e) [MOD M (e + 1)] :=
      fib_mod_M_congr ih
    have hyk : (Nat.fib^[k] y) % 4 = 0 := by
      have := fibIter_zero_mod_24 hy k; omega
    have hstep2 := fib_add_M_mod_next_zero he hyk (2 ^ k * t)
    have hpow : 2 * (2 ^ k * t) * M e = 2 ^ (k + 1) * t * M e := by rw [pow_succ]; ring
    rw [hpow] at hstep2
    exact hstep1.trans hstep2

lemma fibIter_add_M_one {e : ℕ} (he : 1 ≤ e) {y : ℕ}
    (hy : y % 24 = 1 ∨ y % 24 = 5 ∨ y % 24 = 13 ∨ y % 24 = 17) (k t : ℕ) :
    Nat.fib^[k] (y + t * M e) ≡ Nat.fib^[k] y + t * M e [MOD M (e + 1)] := by
  induction k with
  | zero => simpa using Nat.ModEq.refl (y + t * M e)
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hstep1 : Nat.fib (Nat.fib^[k] (y + t * M e)) ≡
        Nat.fib (Nat.fib^[k] y + t * M e) [MOD M (e + 1)] :=
      fib_mod_M_congr ih
    have hyk : (Nat.fib^[k] y) % 4 = 1 := by
      rcases fibIter_attractor_one_mod_24 hy k with h | h | h | h <;> omega
    exact hstep1.trans (fib_add_M_mod_next_one he hyk t)

lemma two_pow_four_mul_modEq_one (m : ℕ) : 2 ^ (4 * m) ≡ 1 [MOD 5] := by
  rw [pow_mul]
  have h16 : 2 ^ 4 ≡ 1 [MOD 5] := by decide
  simpa using h16.pow m

lemma fibIter_6_eq_4_mod_24 (x : ℕ) : Nat.fib^[6] x ≡ Nat.fib^[4] x [MOD 24] := by
  have hlt : x % 24 < 24 := Nat.mod_lt x (by decide)
  have h6 : Nat.fib^[6] x ≡ (fibMod (M 0))^[6] (x % 24) [MOD 24] :=
    (fibIter_mod_M_congr (e := 0) 6 (Nat.mod_modEq x 24).symm).trans
      (fibIter_modEq_fibMod_iter (e := 0) (by decide) 6 hlt)
  have h4 : Nat.fib^[4] x ≡ (fibMod (M 0))^[4] (x % 24) [MOD 24] :=
    (fibIter_mod_M_congr (e := 0) 4 (Nat.mod_modEq x 24).symm).trans
      (fibIter_modEq_fibMod_iter (e := 0) (by decide) 4 hlt)
  have hdec : ∀ r < 24, (fibMod (M 0))^[6] r ≡ (fibMod (M 0))^[4] r [MOD 24] := by decide
  exact h6.trans ((hdec (x % 24) hlt).trans h4.symm)

lemma fibIter_5_eq_4_mod_4 (x : ℕ) : Nat.fib^[5] x ≡ Nat.fib^[4] x [MOD 4] := by
  have hlt : x % 24 < 24 := Nat.mod_lt x (by decide)
  have h5 : Nat.fib^[5] x ≡ (fibMod (M 0))^[5] (x % 24) [MOD 24] :=
    (fibIter_mod_M_congr (e := 0) 5 (Nat.mod_modEq x 24).symm).trans
      (fibIter_modEq_fibMod_iter (e := 0) (by decide) 5 hlt)
  have h4 : Nat.fib^[4] x ≡ (fibMod (M 0))^[4] (x % 24) [MOD 24] :=
    (fibIter_mod_M_congr (e := 0) 4 (Nat.mod_modEq x 24).symm).trans
      (fibIter_modEq_fibMod_iter (e := 0) (by decide) 4 hlt)
  have hdec : ∀ r < 24, (fibMod (M 0))^[5] r ≡ (fibMod (M 0))^[4] r [MOD 4] := by decide
  exact (h5.of_dvd (by decide : 4 ∣ 24)).trans
    ((hdec (x % 24) hlt).trans (h4.of_dvd (by decide : 4 ∣ 24)).symm)

lemma fibIter_8_eq_4_mod_120 (x : ℕ) : Nat.fib^[8] x ≡ Nat.fib^[4] x [MOD M 1] := by
  set y := Nat.fib^[4] x
  have hsplit : Nat.fib^[8] x = Nat.fib^[4] y := by
    change Nat.fib^[4 + 4] x = Nat.fib^[4] (Nat.fib^[4] x)
    rw [Function.iterate_add_apply]
  rw [hsplit]
  have hlt : y % M 1 < M 1 := Nat.mod_lt y (M_pos 1)
  have hred : Nat.fib^[4] y ≡ (fibMod (M 1))^[4] (y % M 1) [MOD M 1] :=
    (fibIter_mod_M_congr (e := 1) 4 (Nat.mod_modEq y (M 1)).symm).trans
      (fibIter_modEq_fibMod_iter (e := 1) (by decide) 4 hlt)
  have hy24 : (y % M 1) % 24 = y % 24 := Nat.mod_mul_right_mod y 24 5
  have hattr : (y % M 1) % 24 = 0 ∨ (y % M 1) % 24 = 1 ∨ (y % M 1) % 24 = 5 ∨
      (y % M 1) % 24 = 13 ∨ (y % M 1) % 24 = 17 := by
    rw [hy24]; exact fibIter_4_in_attractor_24 x
  have hq_lt : (y % M 1) / 24 < 5 := by
    have : M 1 = 120 := rfl
    omega
  have hdecomp : y % M 1 = 24 * ((y % M 1) / 24) + (y % M 1) % 24 :=
    (Nat.div_add_mod (y % M 1) 24).symm
  have hcase : (fibMod (M 1))^[4] (y % M 1) ≡ y % M 1 [MOD M 1] := by
    rw [hdecomp]
    rcases hattr with h | h | h | h | h <;> rw [h]
    · exact (by decide : ∀ q < 5, (fibMod (M 1))^[4] (24 * q + 0) ≡ 24 * q + 0 [MOD M 1]) _ hq_lt
    · exact (by decide : ∀ q < 5, (fibMod (M 1))^[4] (24 * q + 1) ≡ 24 * q + 1 [MOD M 1]) _ hq_lt
    · exact (by decide : ∀ q < 5, (fibMod (M 1))^[4] (24 * q + 5) ≡ 24 * q + 5 [MOD M 1]) _ hq_lt
    · exact (by decide : ∀ q < 5, (fibMod (M 1))^[4] (24 * q + 13) ≡ 24 * q + 13 [MOD M 1]) _ hq_lt
    · exact (by decide : ∀ q < 5, (fibMod (M 1))^[4] (24 * q + 17) ≡ 24 * q + 17 [MOD M 1]) _ hq_lt
  exact hred.trans (hcase.trans (Nat.mod_modEq y (M 1)))

/-- Lifting congruence mod `M e` to a fiber shift `a ≡ b + c * M e [MOD M (e + 1)]`. -/
lemma exists_fiber_shift {e a b : ℕ} (h : a ≡ b [MOD M e]) :
    ∃ c : ℕ, a ≡ b + c * M e [MOD M (e + 1)] := by
  have hZ : (M e : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
    exact h.symm
  rcases hZ with ⟨q, hq⟩
  set c : ℕ := (q % 5).toNat
  have hc : (c : ℤ) = q % 5 := Int.toNat_of_nonneg (Int.emod_nonneg q (by decide))
  refine ⟨c, ?_⟩
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hM : (M (e + 1) : ℤ) = 5 * (M e : ℤ) := by push_cast [M, pow_succ]; ring
  have hd : (5 : ℤ) ∣ (q % 5 - q) := by
    rw [← Int.modEq_iff_dvd]; exact (Int.mod_modEq q 5).symm
  rcases hd with ⟨r, hr⟩
  rw [hM]
  push_cast
  rw [hc]
  refine ⟨r, ?_⟩
  have ha : (a : ℤ) = (b : ℤ) + (M e : ℤ) * q := by linarith
  have hq' : q % 5 = q + 5 * r := by linarith
  rw [ha, hq']
  ring

/-- Upper bound theorem: for all `e ≥ 1` and all `x : ℕ`,
    `F^(4 + 4 * 5^(e - 1))(x) ≡ F^(4)(x) [MOD 24 * 5^e]`. -/
theorem fibIter_upper_bound (e : ℕ) (he : 1 ≤ e) (x : ℕ) :
    Nat.fib^[4 + 4 * 5 ^ (e - 1)] x ≡ Nat.fib^[4] x [MOD M e] := by
  induction e, he using Nat.le_induction generalizing x with
  | base =>
    exact fibIter_8_eq_4_mod_120 x
  | succ e he ih =>
    set L := 4 * 5 ^ (e - 1)
    set y := Nat.fib^[4] x
    have h5L : 4 * 5 ^ e = 5 * L := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      simp [L]; ring
    rw [Nat.add_sub_cancel, h5L, Nat.add_comm 4 (5 * L), Function.iterate_add_apply]
    have hL_y : Nat.fib^[L] y ≡ y [MOD M e] := by
      have h := ih x
      rwa [Nat.add_comm 4 L, Function.iterate_add_apply] at h
    rcases exists_fiber_shift hL_y with ⟨c, hc⟩
    have htrans : ∀ t : ℕ, Nat.fib^[L] (y + t * M e) ≡ Nat.fib^[L] y + t * M e [MOD M (e + 1)] := by
      intro t
      rcases fibIter_4_in_attractor_24 x with hy0 | hy1
      · have h0 := fibIter_add_M_zero he hy0 L t
        have h2L : 2 ^ L ≡ 1 [MOD 5] := two_pow_four_mul_modEq_one (5 ^ (e - 1))
        have hM : M (e + 1) = 5 * M e := by simp [M, pow_succ]; ring
        have h2L' : 2 ^ L * t * M e ≡ t * M e [MOD M (e + 1)] := by
          rw [hM, Nat.ModEq]
          rw [Nat.ModEq] at h2L
          have h1 : (2 ^ L * t) % 5 = t % 5 := by
            simp [Nat.mul_mod, h2L]
          calc (2 ^ L * t * M e) % (5 * M e)
              = ((2 ^ L * t) % 5) * M e := Nat.mul_mod_mul_right (M e) (2 ^ L * t) 5
            _ = (t % 5) * M e := by rw [h1]
            _ = (t * M e) % (5 * M e) := (Nat.mul_mod_mul_right (M e) t 5).symm
        exact h0.trans (Nat.ModEq.add_left (Nat.fib^[L] y) h2L')
      · exact fibIter_add_M_one he hy1 L t
    have hiter : ∀ r : ℕ, Nat.fib^[r * L] y ≡ y + r * c * M e [MOD M (e + 1)] := by
      intro r
      induction r with
      | zero => simpa using Nat.ModEq.refl y
      | succ r ihr =>
        rw [Nat.succ_mul, Nat.add_comm (r * L) L, Function.iterate_add_apply]
        have h1 : Nat.fib^[L] (Nat.fib^[r * L] y) ≡ Nat.fib^[L] (y + r * c * M e) [MOD M (e + 1)] :=
          fibIter_mod_M_congr L ihr
        have h2 := htrans (r * c)
        have h3 : Nat.fib^[L] y + r * c * M e ≡ y + c * M e + r * c * M e [MOD M (e + 1)] :=
          hc.add_right (r * c * M e)
        have h4 : y + c * M e + r * c * M e = y + (r + 1) * c * M e := by ring
        rw [h4] at h3
        exact h1.trans (h2.trans h3)
    have h5 := hiter 5
    have hM : M (e + 1) = 5 * M e := by simp [M, pow_succ]; ring
    have h5c : y + 5 * c * M e ≡ y [MOD M (e + 1)] := by
      rw [Nat.ModEq]
      have : y + 5 * c * M e = y + c * M (e + 1) := by rw [hM]; ring
      rw [this, Nat.add_mul_mod_self_right]
    exact h5.trans h5c

/-! ### Section 5: Exact Lower Bound via 5-adic Translation Persistence -/

lemma fibIter_24_dvd_24 (k : ℕ) : (Nat.fib^[k] 24) % 24 = 0 :=
  fibIter_zero_mod_24 (by decide) k

/-- Exact linearity modulo `5^(e + 2)` when `e ≥ 2`:
    `F(y + t * M e) ≡ F(y) + t * μ(y) * M e [ZMOD 5^(e + 2)]` with `μ(y) ≡ 2 [ZMOD 5]` for `4 ∣ y`. -/
lemma fib_add_M_linear_sq {e : ℕ} (he : 2 ≤ e) {y : ℕ} (hy : y % 4 = 0) :
    ∃ μ : ℤ, μ ≡ 2 [ZMOD 5] ∧
      ∀ t : ℕ, (Nat.fib (y + t * M e) : ℤ) ≡ (Nat.fib y : ℤ) + (t : ℤ) * μ * (M e : ℤ)
        [ZMOD (5 ^ (e + 2) : ℤ)] := by
  rcases Q_pow_M_lift e (by omega) with ⟨B, hB, hB5⟩
  have hdvd : (5 ^ (e + 2) : ℤ) ∣ (5 ^ e : ℤ) ^ 2 := by
    have : 2 * e = (e + 2) + (e - 2) := by omega
    refine ⟨5 ^ (e - 2), ?_⟩
    rw [← pow_mul, mul_comm e 2, this, pow_add]
  set β : ℤ := (Nat.fib (y + 1) : ℤ) * B.b + (Nat.fib y : ℤ) * B.d
  set μ : ℤ := 24 * β
  refine ⟨μ, ?_, ?_⟩
  · have h3 := three_fib_succ_add_fib_mod5_of_mod4_zero hy
    rw [← Int.natCast_modEq_iff] at h3
    have hβ : β ≡ 3 [ZMOD 5] := by
      have h1 : (Nat.fib (y + 1) : ℤ) * B.b ≡ (Nat.fib (y + 1) : ℤ) * 3 [ZMOD 5] :=
        (Int.ModEq.refl _).mul hB5.2.1
      have h2 : (Nat.fib y : ℤ) * B.d ≡ (Nat.fib y : ℤ) * 1 [ZMOD 5] :=
        (Int.ModEq.refl _).mul hB5.2.2.2
      have hsum : β ≡ 3 * (Nat.fib (y + 1) : ℤ) + (Nat.fib y : ℤ) [ZMOD 5] := by
        simpa [β, mul_comm, mul_one] using h1.add h2
      exact hsum.trans (by simpa using h3)
    have h24 : (24 : ℤ) ≡ 4 [ZMOD 5] := by decide
    have hmul := h24.mul hβ
    exact hmul.trans (by decide : (4 : ℤ) * 3 ≡ 2 [ZMOD 5])
  · intro t
    have hpow := (Mat2.pow_one_add_smul_modEq (5 ^ e : ℤ) B t).of_dvd hdvd
    rw [← hB, ← Mat2.pow_mul, mul_comm (M e) t] at hpow
    have hmul := (Mat2.ModEq.refl (5 ^ (e + 2) : ℤ) (Q.pow y)).mul hpow
    rw [← Mat2.pow_add] at hmul
    have hb := hmul.2.1
    simp only [Mat2.mul, Mat2.add, Mat2.one, Mat2.smul, Q_pow_a, Q_pow_b] at hb
    refine hb.trans ?_
    rw [Int.modEq_iff_dvd]
    have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
    rw [hpow2]
    push_cast [M]
    refine ⟨23 * (t : ℤ) * β, ?_⟩
    simp only [μ, β]
    ring

/-- Iterated exact linearity modulo `5^(e + 2)` along the orbit of `24` for `e ≥ 2`. -/
lemma fibIter_24_linear_sq {e : ℕ} (he : 2 ≤ e) (k : ℕ) :
    ∃ μ : ℤ, μ ≡ 2 ^ k [ZMOD 5] ∧
      ∀ t : ℕ, (Nat.fib^[k] (24 + t * M e) : ℤ) ≡
        (Nat.fib^[k] 24 : ℤ) + (t : ℤ) * μ * (M e : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
  induction k with
  | zero =>
    refine ⟨1, by simp, fun t => ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨μ₁, hμ₁, hlin₁⟩
    have hyk4 : (Nat.fib^[k] 24) % 4 = 0 := by
      have := fibIter_24_dvd_24 k; omega
    rcases fib_add_M_linear_sq he hyk4 with ⟨μ₂, hμ₂, hlin₂⟩
    refine ⟨μ₁ * μ₂, ?_, ?_⟩
    · rw [pow_succ]
      exact hμ₁.mul hμ₂
    · intro t
      simp only [Function.iterate_succ_apply']
      set t' : ℕ := (((t : ℤ) * μ₁) % 25).toNat
      have ht'_eq : (t' : ℤ) = ((t : ℤ) * μ₁) % 25 :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
      have hmod_Me2 : Nat.fib^[k] (24 + t * M e) ≡ Nat.fib^[k] 24 + t' * M e [MOD M (e + 2)] := by
        show Nat.fib^[k] (24 + t * M e) ≡ Nat.fib^[k] 24 + t' * M e [MOD 24 * 5 ^ (e + 2)]
        rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow (e + 2))]
        constructor
        · have h0 : (24 + t * M e) % 24 = 0 := by
            rw [add_mul_M_mod_24]
          have h1 : (Nat.fib^[k] (24 + t * M e)) % 24 = 0 := fibIter_zero_mod_24 h0 k
          have h2 : (Nat.fib^[k] 24 + t' * M e) % 24 = 0 := by
            rw [add_mul_M_mod_24]; exact fibIter_24_dvd_24 k
          rw [Nat.ModEq, h1, h2]
        · rw [← Int.natCast_modEq_iff]
          have h1 := hlin₁ t
          push_cast
          refine h1.trans ?_
          rw [ht'_eq, Int.modEq_iff_dvd]
          have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
          have hmod_dvd : (25 : ℤ) ∣ ((t : ℤ) * μ₁ % 25 - (t : ℤ) * μ₁) := by
            rw [← Int.modEq_iff_dvd]
            exact (Int.mod_modEq _ _).symm
          rcases hmod_dvd with ⟨q, hq⟩
          rw [hpow2]
          push_cast [M]
          refine ⟨24 * q, ?_⟩
          have hsub : (t : ℤ) * μ₁ % 25 = (t : ℤ) * μ₁ + 25 * q := by linarith
          rw [hsub]
          ring
      have hstep1 : (Nat.fib (Nat.fib^[k] (24 + t * M e)) : ℤ) ≡
          (Nat.fib (Nat.fib^[k] 24 + t' * M e) : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
        have hcast : ((5 ^ (e + 2) : ℕ) : ℤ) = (5 ^ (e + 2) : ℤ) := by push_cast; rfl
        rw [← hcast, Int.natCast_modEq_iff]
        exact (fib_mod_M_congr hmod_Me2).of_dvd ⟨24, by simp [M, mul_comm]⟩
      have hstep2 := hlin₂ t'
      refine hstep1.trans (hstep2.trans ?_)
      rw [ht'_eq, Int.modEq_iff_dvd]
      have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
      have hmod_dvd : (25 : ℤ) ∣ ((t : ℤ) * μ₁ - (t : ℤ) * μ₁ % 25) := by
        rw [← Int.modEq_iff_dvd]
        exact Int.mod_modEq _ _
      rcases hmod_dvd with ⟨q, hq⟩
      rw [hpow2]
      push_cast [M]
      refine ⟨24 * q * μ₂, ?_⟩
      calc (Nat.fib (Nat.fib^[k] 24) : ℤ) + (t : ℤ) * (μ₁ * μ₂) * (24 * 5 ^ e) -
            ((Nat.fib (Nat.fib^[k] 24) : ℤ) + (t : ℤ) * μ₁ % 25 * μ₂ * (24 * 5 ^ e))
          = ((t : ℤ) * μ₁ - (t : ℤ) * μ₁ % 25) * μ₂ * (24 * 5 ^ e) := by ring
        _ = (25 * q) * μ₂ * (24 * 5 ^ e) := by rw [hq]
        _ = 25 * 5 ^ e * (24 * q * μ₂) := by ring

lemma geom_sum_five_mod_25 {μ : ℤ} (hμ : μ ≡ 1 [ZMOD 5]) :
    1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4 ≡ 5 [ZMOD 25] := by
  rw [Int.modEq_iff_dvd] at hμ ⊢
  rcases hμ with ⟨u, hu⟩
  have h : μ = 1 - 5 * u := by linarith
  rw [h]
  refine ⟨2 * u - 10 * u ^ 2 + 25 * u ^ 3 - 25 * u ^ 4, ?_⟩
  ring

lemma fibIter_24_exact_shift_base1 :
    Nat.fib^[4] 24 ≡ 24 + M 1 [MOD 5 ^ 2] := by
  have h1 := (fibIter_modEq_fibMod_iter (e := 2) (by decide) 4 (by decide : 24 < M 2)).of_dvd
    (by decide : 5 ^ 2 ∣ M 2)
  have h2 : (fibMod (M 2))^[4] 24 ≡ 24 + M 1 [MOD 5 ^ 2] := by decide
  exact h1.trans h2

lemma fibIter_24_exact_shift_base2 :
    Nat.fib^[20] 24 ≡ 24 + M 2 [MOD 5 ^ 3] := by
  have h1 := (fibIter_modEq_fibMod_iter (e := 3) (by decide) 20 (by decide : 24 < M 3)).of_dvd
    (by decide : 5 ^ 3 ∣ M 3)
  have hM3 : M 3 = 3000 := rfl
  rw [hM3] at h1
  have s0 : fibMod 3000 24 = 1368 := rfl
  have s1 : fibMod 3000 1368 = 2616 := rfl
  have s2 : fibMod 3000 2616 = 312 := rfl
  have s3 : fibMod 3000 312 = 744 := rfl
  have s4 : fibMod 3000 744 = 1008 := rfl
  have s5 : fibMod 3000 1008 = 1896 := rfl
  have s6 : fibMod 3000 1896 = 672 := rfl
  have s7 : fibMod 3000 672 = 1464 := rfl
  have s8 : fibMod 3000 1464 = 648 := rfl
  have s9 : fibMod 3000 648 = 1176 := rfl
  have s10 : fibMod 3000 1176 = 1032 := rfl
  have s11 : fibMod 3000 1032 = 2184 := rfl
  have s12 : fibMod 3000 2184 = 288 := rfl
  have s13 : fibMod 3000 288 = 456 := rfl
  have s14 : fibMod 3000 456 = 1392 := rfl
  have s15 : fibMod 3000 1392 = 2904 := rfl
  have s16 : fibMod 3000 2904 = 2928 := rfl
  have s17 : fibMod 3000 2928 = 2736 := rfl
  have s18 : fibMod 3000 2736 = 1752 := rfl
  have s19 : fibMod 3000 1752 = 624 := rfl
  have h20 : (fibMod 3000)^[20] 24 = 624 := by
    rw [Function.iterate_succ_apply (n := 19), s0]
    rw [Function.iterate_succ_apply (n := 18), s1]
    rw [Function.iterate_succ_apply (n := 17), s2]
    rw [Function.iterate_succ_apply (n := 16), s3]
    rw [Function.iterate_succ_apply (n := 15), s4]
    rw [Function.iterate_succ_apply (n := 14), s5]
    rw [Function.iterate_succ_apply (n := 13), s6]
    rw [Function.iterate_succ_apply (n := 12), s7]
    rw [Function.iterate_succ_apply (n := 11), s8]
    rw [Function.iterate_succ_apply (n := 10), s9]
    rw [Function.iterate_succ_apply (n := 9), s10]
    rw [Function.iterate_succ_apply (n := 8), s11]
    rw [Function.iterate_succ_apply (n := 7), s12]
    rw [Function.iterate_succ_apply (n := 6), s13]
    rw [Function.iterate_succ_apply (n := 5), s14]
    rw [Function.iterate_succ_apply (n := 4), s15]
    rw [Function.iterate_succ_apply (n := 3), s16]
    rw [Function.iterate_succ_apply (n := 2), s17]
    rw [Function.iterate_succ_apply (n := 1), s18]
    rw [Function.iterate_succ_apply (n := 0), s19]
    rfl
  rw [h20] at h1
  exact h1.trans (by decide : 624 ≡ 24 + M 2 [MOD 5 ^ 3])

/-- Exact 5-adic translation persistence along the orbit of `24`:
    for all `e ≥ 1`, `F^(4 * 5^(e - 1))(24) ≡ 24 + 24 * 5^e [MOD 5^(e + 1)]`. -/
theorem fibIter_24_exact_shift (e : ℕ) (he : 1 ≤ e) :
    Nat.fib^[4 * 5 ^ (e - 1)] 24 ≡ 24 + M e [MOD 5 ^ (e + 1)] := by
  rcases Nat.eq_or_lt_of_le he with rfl | hgt
  · exact fibIter_24_exact_shift_base1
  · have he2 : 2 ≤ e := hgt
    clear he hgt
    induction e, he2 using Nat.le_induction with
    | base =>
      exact fibIter_24_exact_shift_base2
    | succ e he2 ih =>
      set L := 4 * 5 ^ (e - 1)
      have h5L : 4 * 5 ^ (e + 1 - 1) = 5 * L := by
        have : e = (e - 1) + 1 := by omega
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [this, pow_succ]
        simp [L]; ring
      rw [h5L]
      rcases fibIter_24_linear_sq he2 L with ⟨μ, hμ_pow, hlin⟩
      have hμ1 : μ ≡ 1 [ZMOD 5] := by
        have h2L : (2 : ℤ) ^ L ≡ 1 [ZMOD 5] := by
          have := two_pow_four_mul_modEq_one (5 ^ (e - 1))
          rw [← Int.natCast_modEq_iff] at this
          simpa [L] using this
        exact hμ_pow.trans h2L
      -- From IH: F^[L](24) ≡ 24 + M e [MOD 5^(e + 1)] and ≡ 24 [MOD 24]
      have hFL_mod_Me : Nat.fib^[L] 24 ≡ 24 [MOD M e] := by
        show Nat.fib^[L] 24 ≡ 24 [MOD 24 * 5 ^ e]
        rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow e)]
        constructor
        · rw [Nat.ModEq, fibIter_24_dvd_24 L]
        · have h1 := ih.of_dvd ⟨5, by rw [pow_succ]⟩
          refine h1.trans ?_
          rw [Nat.ModEq, M]
          simp [Nat.add_mul_mod_self_right]
      have hFL_sub : (M e : ℤ) ∣ ((Nat.fib^[L] 24 : ℤ) - 24) := by
        rw [← Int.modEq_iff_dvd]
        change ((24 : ℕ) : ℤ) ≡ ((Nat.fib^[L] 24 : ℕ) : ℤ) [ZMOD ((M e : ℕ) : ℤ)]
        rw [Int.natCast_modEq_iff]
        exact hFL_mod_Me.symm
      rcases hFL_sub with ⟨c, hc⟩
      have hc_mod5 : c ≡ 1 [ZMOD 5] := by
        have hihZ : (Nat.fib^[L] 24 : ℤ) ≡ 24 + (M e : ℤ) [ZMOD (5 ^ (e + 1) : ℤ)] := by
          have hcast : ((5 ^ (e + 1) : ℕ) : ℤ) = (5 ^ (e + 1) : ℤ) := by push_cast; rfl
          rw [← hcast]
          have := Int.natCast_modEq_iff.mpr ih
          simpa using this
        rw [Int.modEq_iff_dvd] at hihZ
        rcases hihZ with ⟨q, hq⟩
        have hMe : (M e : ℤ) = 24 * 5 ^ e := by push_cast [M]; rfl
        have h1 : (5 ^ (e + 1) : ℤ) * q = (24 * 5 ^ e : ℤ) * (1 - c) := by
          rw [hMe] at hc hq
          linarith
        have hpow_succ : (5 ^ (e + 1) : ℤ) = 5 * (5 ^ e : ℤ) := by rw [pow_succ]; ring
        have h5ne : (5 ^ e : ℤ) ≠ 0 := by positivity
        have h2 : 5 * q = 24 * (1 - c) := by
          have : (5 ^ e : ℤ) * (5 * q) = (5 ^ e : ℤ) * (24 * (1 - c)) := by
            rw [hpow_succ] at h1; linarith
          exact mul_left_cancel₀ h5ne this
        rw [Int.modEq_iff_dvd]
        refine ⟨-q + 5 * (1 - c), ?_⟩
        linarith
      -- Iterate L five times modulo 5^(e + 2)
      have hstep : ∀ (x : ℕ) (s : ℤ),
          x % 24 = 0 →
          (x : ℤ) ≡ 24 + s * (M e : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] →
          (Nat.fib^[L] x : ℤ) ≡ 24 + (c + s * μ) * (M e : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
        intro x s hx24 hxs
        set t : ℕ := (s % 25).toNat
        have ht_eq : (t : ℤ) = s % 25 := Int.toNat_of_nonneg (Int.emod_nonneg s (by decide))
        have hx_mod : x ≡ 24 + t * M e [MOD M (e + 2)] := by
          show x ≡ 24 + t * M e [MOD 24 * 5 ^ (e + 2)]
          rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow (e + 2))]
          constructor
          · rw [Nat.ModEq, hx24, add_mul_M_mod_24]
          · rw [← Int.natCast_modEq_iff]
            push_cast
            refine hxs.trans ?_
            rw [ht_eq, Int.modEq_iff_dvd]
            have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
            have hd : (25 : ℤ) ∣ (s % 25 - s) := by
              rw [← Int.modEq_iff_dvd]; exact (Int.mod_modEq s 25).symm
            rcases hd with ⟨q, hq⟩
            rw [hpow2]; push_cast [M]
            refine ⟨24 * q, ?_⟩
            have hsub : s % 25 = s + 25 * q := by linarith
            rw [hsub]; ring
        have h1 : (Nat.fib^[L] x : ℤ) ≡ (Nat.fib^[L] (24 + t * M e) : ℤ)
            [ZMOD (5 ^ (e + 2) : ℤ)] := by
          have hcast : ((5 ^ (e + 2) : ℕ) : ℤ) = (5 ^ (e + 2) : ℤ) := by push_cast; rfl
          rw [← hcast, Int.natCast_modEq_iff]
          exact (fibIter_mod_M_congr L hx_mod).of_dvd ⟨24, by simp [M, mul_comm]⟩
        have h2 := hlin t
        refine h1.trans (h2.trans ?_)
        have hFL_eq : (Nat.fib^[L] 24 : ℤ) = 24 + (M e : ℤ) * c := by linarith
        rw [hFL_eq, ht_eq, Int.modEq_iff_dvd]
        have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
        have hd : (25 : ℤ) ∣ (s - s % 25) := by
          rw [← Int.modEq_iff_dvd]; exact Int.mod_modEq s 25
        rcases hd with ⟨q, hq⟩
        rw [hpow2]; push_cast [M]
        refine ⟨24 * q * μ, ?_⟩
        calc 24 + (c + s * μ) * (24 * 5 ^ e) -
              (24 + 24 * 5 ^ e * c + s % 25 * μ * (24 * 5 ^ e))
            = (s - s % 25) * μ * (24 * 5 ^ e) := by ring
          _ = (25 * q) * μ * (24 * 5 ^ e) := by rw [hq]
          _ = 25 * 5 ^ e * (24 * q * μ) := by ring
      have h0 : (Nat.fib^[0 * L] 24 : ℤ) ≡ 24 + 0 * (M e : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
        simp
      have h1 := hstep (Nat.fib^[0 * L] 24) 0 (fibIter_24_dvd_24 _) h0
      have h2 := hstep (Nat.fib^[1 * L] 24) (c + 0 * μ) (fibIter_24_dvd_24 _)
        (by simpa [one_mul] using h1)
      have h3 := hstep (Nat.fib^[2 * L] 24) (c + (c + 0 * μ) * μ) (fibIter_24_dvd_24 _)
        (by simpa [show 2 * L = L + L by ring, Function.iterate_add_apply] using h2)
      have h4 := hstep (Nat.fib^[3 * L] 24) (c + (c + (c + 0 * μ) * μ) * μ) (fibIter_24_dvd_24 _)
        (by simpa [show 3 * L = L + 2 * L by ring, Function.iterate_add_apply] using h3)
      have h5 := hstep (Nat.fib^[4 * L] 24) (c + (c + (c + (c + 0 * μ) * μ) * μ) * μ)
        (fibIter_24_dvd_24 _)
        (by simpa [show 4 * L = L + 3 * L by ring, Function.iterate_add_apply] using h4)
      have h5' : (Nat.fib^[5 * L] 24 : ℤ) ≡
          24 + c * (1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4) * (M e : ℤ) [ZMOD (5 ^ (e + 2) : ℤ)] := by
        have hiter5 : Nat.fib^[5 * L] 24 = Nat.fib^[L] (Nat.fib^[4 * L] 24) := by
          rw [show 5 * L = L + 4 * L by ring, Function.iterate_add_apply]
        rw [hiter5]
        have hpoly : c + (c + (c + (c + (c + 0 * μ) * μ) * μ) * μ) * μ =
            c * (1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4) := by ring
        rwa [hpoly] at h5
      rw [← Int.natCast_modEq_iff]
      push_cast
      refine h5'.trans ?_
      have hgeom := geom_sum_five_mod_25 hμ1
      rw [Int.modEq_iff_dvd] at hc_mod5 hgeom ⊢
      rcases hc_mod5 with ⟨qc, hqc⟩
      rcases hgeom with ⟨qg, hqg⟩
      have hpow2 : (5 ^ (e + 2) : ℤ) = 25 * (5 ^ e : ℤ) := by rw [pow_add]; ring
      have hpow1 : (5 ^ (e + 1) : ℤ) = 5 * (5 ^ e : ℤ) := by rw [pow_succ]; ring
      push_cast [M]
      rw [hpow2, hpow1]
      refine ⟨24 * (qc + c * qg), ?_⟩
      have hc' : c = 1 - 5 * qc := by linarith
      have hg' : 1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4 = 5 - 25 * qg := by linarith
      rw [hg']
      calc 24 + 24 * (5 * 5 ^ e) - (24 + c * (5 - 25 * qg) * (24 * 5 ^ e))
          = (5 - c * 5 + c * 25 * qg) * (24 * 5 ^ e) := by ring
        _ = (5 - (1 - 5 * qc) * 5 + c * 25 * qg) * (24 * 5 ^ e) := by
            conv_lhs => arg 1; arg 1; arg 2; rw [hc']
        _ = 25 * 5 ^ e * (24 * (qc + c * qg)) := by ring

lemma fibIter_24_periodic_M (e : ℕ) (he : 1 ≤ e) :
    Nat.fib^[4 * 5 ^ (e - 1)] 24 ≡ 24 [MOD M e] := by
  show Nat.fib^[4 * 5 ^ (e - 1)] 24 ≡ 24 [MOD 24 * 5 ^ e]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow e)]
  constructor
  · rw [Nat.ModEq, fibIter_24_dvd_24]
  · have h := (fibIter_24_exact_shift e he).of_dvd ⟨5, by rw [pow_succ]⟩
    refine h.trans ?_
    rw [Nat.ModEq, M]
    simp [Nat.add_mul_mod_self_right]

lemma fibIter_24_periodic_mul (e : ℕ) (he : 1 ≤ e) (k : ℕ) :
    Nat.fib^[k * (4 * 5 ^ (e - 1))] 24 ≡ 24 [MOD M e] := by
  induction k with
  | zero => simpa using Nat.ModEq.refl 24
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    exact (fibIter_mod_M_congr _ ih).trans (fibIter_24_periodic_M e he)

lemma fibIter_24_closed_add {e a b : ℕ}
    (ha : Nat.fib^[a] 24 ≡ 24 [MOD M e]) (hb : Nat.fib^[b] 24 ≡ 24 [MOD M e]) :
    Nat.fib^[a + b] 24 ≡ 24 [MOD M e] := by
  rw [Function.iterate_add_apply]
  exact (fibIter_mod_M_congr a hb).trans ha

lemma fibIter_24_closed_sub {e a b : ℕ} (hab : a ≤ b)
    (ha : Nat.fib^[a] 24 ≡ 24 [MOD M e]) (hb : Nat.fib^[b] 24 ≡ 24 [MOD M e]) :
    Nat.fib^[b - a] 24 ≡ 24 [MOD M e] := by
  have h1 : Nat.fib^[b - a] 24 ≡ Nat.fib^[b - a] (Nat.fib^[a] 24) [MOD M e] :=
    fibIter_mod_M_congr (b - a) ha.symm
  have h2 : Nat.fib^[b - a] (Nat.fib^[a] 24) = Nat.fib^[b] 24 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  rw [h2] at h1
  exact h1.trans hb

lemma fibIter_24_closed_gcd {e a b : ℕ}
    (ha : Nat.fib^[a] 24 ≡ 24 [MOD M e]) (hb : Nat.fib^[b] 24 ≡ 24 [MOD M e]) :
    Nat.fib^[Nat.gcd a b] 24 ≡ 24 [MOD M e] := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    cases b with
    | zero => simpa using ha
    | succ b =>
      rw [Nat.gcd_comm, Nat.gcd_rec]
      have hmod : Nat.fib^[a % (b + 1)] 24 ≡ 24 [MOD M e] := by
        have hmul : Nat.fib^[a / (b + 1) * (b + 1)] 24 ≡ 24 [MOD M e] := by
          generalize a / (b + 1) = q
          induction q with
          | zero => simpa using Nat.ModEq.refl 24
          | succ q ihq =>
            rw [Nat.succ_mul]
            exact fibIter_24_closed_add ihq hb
        have hle : a / (b + 1) * (b + 1) ≤ a := Nat.div_mul_le_self a (b + 1)
        have hsub : a - a / (b + 1) * (b + 1) = a % (b + 1) := by
          have := Nat.div_add_mod a (b + 1)
          rw [Nat.mul_comm] at this
          omega
        rw [← hsub]
        exact fibIter_24_closed_sub hle hmul ha
      rw [Nat.gcd_comm]
      exact ih (a % (b + 1)) (Nat.mod_lt a (Nat.succ_pos b)) hb hmod

lemma fibIter_24_closed_mul {e a : ℕ} (ha : Nat.fib^[a] 24 ≡ 24 [MOD M e]) (k : ℕ) :
    Nat.fib^[k * a] 24 ≡ 24 [MOD M e] := by
  induction k with
  | zero => simpa using Nat.ModEq.refl 24
  | succ k ih =>
    rw [Nat.succ_mul]
    exact fibIter_24_closed_add ih ha

/-- Eventual period definition for `{Nat.fib^[m] mod n}` on `ℕ`. -/
def isEventualPeriod (n p : ℕ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : ℕ, Nat.fib^[m + p] x ≡ Nat.fib^[m] x [MOD n]

/-- Exact lower bound: every eventual period `p` of `{F^(m) mod 5^e}` (`e ≥ 1`) is divisible by `4 * 5^(e - 1)`. -/
theorem period_dvd_of_5_pow {e p : ℕ} (he : 1 ≤ e) (hp : isEventualPeriod (5 ^ e) p) :
    4 * 5 ^ (e - 1) ∣ p := by
  set L := 4 * 5 ^ (e - 1)
  have hLpos : 0 < L := by positivity
  rcases hp with ⟨m₀, hm₀⟩
  have hm : m₀ ≤ m₀ * L := Nat.le_mul_of_pos_right m₀ hLpos
  have h1 := hm₀ (m₀ * L) hm 24
  have hper := fibIter_24_periodic_mul e he m₀
  have hFp_5 : Nat.fib^[p] 24 ≡ 24 [MOD 5 ^ e] := by
    have ha : Nat.fib^[p] 24 ≡ Nat.fib^[p] (Nat.fib^[m₀ * L] 24) [MOD M e] :=
      fibIter_mod_M_congr p hper.symm
    rw [← Function.iterate_add_apply, Nat.add_comm p (m₀ * L)] at ha
    have h5M : 5 ^ e ∣ M e := ⟨24, by simp [M]; ring⟩
    have ha5 := ha.of_dvd h5M
    exact ha5.trans (h1.trans (hper.of_dvd h5M))
  have hFp_M : Nat.fib^[p] 24 ≡ 24 [MOD M e] := by
    show Nat.fib^[p] 24 ≡ 24 [MOD 24 * 5 ^ e]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul (coprime_24_5pow e)]
    exact ⟨by rw [Nat.ModEq, fibIter_24_dvd_24 p], hFp_5⟩
  set g := Nat.gcd p L
  have hg_M : Nat.fib^[g] 24 ≡ 24 [MOD M e] :=
    fibIter_24_closed_gcd hFp_M (fibIter_24_periodic_M e he)
  by_contra hndvd
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right p L
  have hnotboth : ¬ (4 ∣ g) ∨ ¬ (5 ^ (e - 1) ∣ g) := by
    by_contra hboth
    push Not at hboth
    have hcop : Nat.Coprime 4 (5 ^ (e - 1)) := (by decide : Nat.Coprime 4 5).pow_right (e - 1)
    have hL_dvd_g : L ∣ g := hcop.mul_dvd_of_dvd_of_dvd hboth.1 hboth.2
    exact hndvd (hL_dvd_g.trans (Nat.gcd_dvd_left p L))
  rcases hnotboth with hno4 | hno5
  · have hg_dvd2 : g ∣ 2 * 5 ^ (e - 1) := by
      rcases hg_dvd_L with ⟨q, hq⟩
      have h2q : 2 ∣ q := by
        by_contra hodd
        have hcop4 : Nat.Coprime 4 q := by
          have h2 : Nat.Coprime 2 q := by
            rw [Nat.Coprime]
            have hd2 := Nat.gcd_dvd_left 2 q
            have hdq := Nat.gcd_dvd_right 2 q
            have hle : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by decide) hd2
            have hpos : 0 < Nat.gcd 2 q := Nat.gcd_pos_of_pos_left q (by decide)
            by_contra hne
            have h2eq : Nat.gcd 2 q = 2 := by omega
            rw [h2eq] at hdq
            exact hodd hdq
          simpa using h2.pow_left 2
        have h4g : 4 ∣ g := hcop4.dvd_of_dvd_mul_right ⟨5 ^ (e - 1), by simp only [L] at hq; linarith⟩
        exact hno4 h4g
      rcases h2q with ⟨q', rfl⟩
      exact ⟨q', by simp only [L] at hq; linarith⟩
    rcases hg_dvd2 with ⟨k, hk⟩
    have h2_M : Nat.fib^[2 * 5 ^ (e - 1)] 24 ≡ 24 [MOD M e] := by
      rw [hk, Nat.mul_comm]
      exact fibIter_24_closed_mul hg_M k
    have h2_120 : Nat.fib^[2 * 5 ^ (e - 1)] 24 ≡ 24 [MOD M 1] := by
      have hd : M 1 ∣ M e := by
        refine ⟨5 ^ (e - 1), ?_⟩
        simp only [M]
        have : e = 1 + (e - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
        ring
      exact h2_M.of_dvd hd
    have hodd5 : 5 ^ (e - 1) % 2 = 1 := by
      induction (e - 1) with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have hdecomp : 2 * 5 ^ (e - 1) = 2 + (5 ^ (e - 1) / 2) * 4 := by omega
    rw [hdecomp, Function.iterate_add_apply] at h2_120
    have hper1 := fibIter_24_periodic_mul 1 (le_refl 1) (5 ^ (e - 1) / 2)
    simp only [Nat.sub_self, pow_zero, mul_one] at hper1
    have hF2 : Nat.fib^[2] 24 ≡ 24 [MOD M 1] :=
      (fibIter_mod_M_congr 2 hper1.symm).trans h2_120
    have hF2_5 : Nat.fib^[2] 24 ≡ 24 [MOD 5] := hF2.of_dvd (by decide : 5 ∣ M 1)
    have hF2_val : Nat.fib^[2] 24 ≡ (fibMod (M 1))^[2] 24 [MOD 5] :=
      (fibIter_modEq_fibMod_iter (e := 1) (by decide) 2 (by decide : 24 < M 1)).of_dvd
        (by decide : 5 ∣ M 1)
    have hcontra : (fibMod (M 1))^[2] 24 ≡ 24 [MOD 5] := hF2_val.symm.trans hF2_5
    revert hcontra
    decide
  · have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      exact hno5 (by simp)
    have hg_dvd5 : g ∣ 4 * 5 ^ (e - 2) := by
      rcases hg_dvd_L with ⟨q, hq⟩
      have h5q : 5 ∣ q := by
        by_contra hnd5
        have hcop5 : Nat.Coprime (5 ^ (e - 1)) q := by
          have h5 : Nat.Coprime 5 q := by
            rw [Nat.Coprime]
            have hd5 := Nat.gcd_dvd_left 5 q
            have hdq := Nat.gcd_dvd_right 5 q
            have hle : Nat.gcd 5 q ≤ 5 := Nat.le_of_dvd (by decide) hd5
            have hmod : 5 % Nat.gcd 5 q = 0 := Nat.mod_eq_zero_of_dvd hd5
            have hpos : 0 < Nat.gcd 5 q := Nat.gcd_pos_of_pos_left q (by decide)
            by_contra hne
            have h5eq : Nat.gcd 5 q = 5 := by
              have hcases : Nat.gcd 5 q = 2 ∨ Nat.gcd 5 q = 3 ∨ Nat.gcd 5 q = 4 ∨ Nat.gcd 5 q = 5 := by omega
              rcases hcases with h | h | h | h
              · rw [h] at hmod; omega
              · rw [h] at hmod; omega
              · rw [h] at hmod; omega
              · exact h
            rw [h5eq] at hdq
            exact hnd5 hdq
          exact h5.pow_left (e - 1)
        have h5g : 5 ^ (e - 1) ∣ g := hcop5.dvd_of_dvd_mul_right ⟨4, by simp only [L] at hq; linarith⟩
        exact hno5 h5g
      rcases h5q with ⟨q', rfl⟩
      have hL5 : L = 5 * (4 * 5 ^ (e - 2)) := by
        have : e - 1 = (e - 2) + 1 := by omega
        simp only [L]
        rw [this, pow_succ]
        ring
      exact ⟨q', by linarith⟩
    rcases hg_dvd5 with ⟨k, hk⟩
    have hprev_M : Nat.fib^[4 * 5 ^ (e - 2)] 24 ≡ 24 [MOD M e] := by
      rw [hk, Nat.mul_comm]
      exact fibIter_24_closed_mul hg_M k
    have hprev_5e : Nat.fib^[4 * 5 ^ (e - 2)] 24 ≡ 24 [MOD 5 ^ e] :=
      hprev_M.of_dvd ⟨24, by simp [M, mul_comm]⟩
    have hshift := fibIter_24_exact_shift (e - 1) (by omega)
    have hsub1 : e - 1 - 1 = e - 2 := by omega
    have hadd1 : e - 1 + 1 = e := by omega
    rw [hsub1, hadd1] at hshift
    have hcomb : 24 + M (e - 1) ≡ 24 [MOD 5 ^ e] := hshift.symm.trans hprev_5e
    have hdvd_5e : 5 ^ e ∣ M (e - 1) := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hcomb
      have h1 : (5 ^ e : ℤ) ∣ (M (e - 1) : ℤ) := by
        rcases hcomb with ⟨q, hq⟩
        push_cast at hq
        exact ⟨-q, by linarith⟩
      exact_mod_cast h1
    have h5e_eq : 5 ^ e = 5 * 5 ^ (e - 1) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [h5e_eq, M] at hdvd_5e
    have h5_dvd_24 : 5 ∣ 24 := by
      rcases hdvd_5e with ⟨q, hq⟩
      have hne : 5 ^ (e - 1) ≠ 0 := by positivity
      have : 24 = 5 * q := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
        linarith
      exact ⟨q, this⟩
    omega

/-! ### Section 6: Main Theorems (OEIS A395523 Conjecture 2 & e = 0 Classification) -/

/-- **Main Theorem (Conjecture 2 of OEIS A395523, Jianing Song 2026)**:
    For every divisor `d ∣ 24` and every `e ≥ 1`, `p` is an eventual period of
    `{Nat.fib^[m] mod (d * 5^e)}` if and only if `4 * 5^(e - 1) ∣ p`.
    In particular, the minimal positive eventual period is `4 * 5^(e - 1)`. -/
theorem conjecture2_A395523 {d e p : ℕ} (hd : d ∣ 24) (he : 1 ≤ e) :
    isEventualPeriod (d * 5 ^ e) p ↔ 4 * 5 ^ (e - 1) ∣ p := by
  constructor
  · intro hp
    have hp5 : isEventualPeriod (5 ^ e) p := by
      rcases hp with ⟨m₀, hm₀⟩
      exact ⟨m₀, fun m hm x => (hm₀ m hm x).of_dvd ⟨d, mul_comm _ _⟩⟩
    exact period_dvd_of_5_pow he hp5
  · rintro ⟨k, rfl⟩
    refine ⟨4, fun m hm x => ?_⟩
    have hdM : d * 5 ^ e ∣ M e := by
      rcases hd with ⟨q, hq⟩
      exact ⟨q, by simp [M, hq]; ring⟩
    suffices h : Nat.fib^[m + 4 * 5 ^ (e - 1) * k] x ≡ Nat.fib^[m] x [MOD M e] from
      h.of_dvd hdM
    induction k with
    | zero => simpa using Nat.ModEq.refl (Nat.fib^[m] x)
    | succ k ih =>
      have hsplit : m + 4 * 5 ^ (e - 1) * (k + 1) =
          (4 + 4 * 5 ^ (e - 1)) + (m + 4 * 5 ^ (e - 1) * k - 4) := by
        rw [Nat.mul_succ]; omega
      have hsplit2 : m + 4 * 5 ^ (e - 1) * k = 4 + (m + 4 * 5 ^ (e - 1) * k - 4) := by omega
      have hstep : Nat.fib^[m + 4 * 5 ^ (e - 1) * (k + 1)] x ≡
          Nat.fib^[m + 4 * 5 ^ (e - 1) * k] x [MOD M e] := by
        conv_lhs => rw [hsplit, Function.iterate_add_apply]
        conv_rhs => rw [hsplit2, Function.iterate_add_apply]
        exact fibIter_upper_bound e he _
      exact hstep.trans ih

/-- Minimal positive eventual period corollary for `d ∣ 24` and `e ≥ 1`. -/
theorem conjecture2_A395523_minimal {d e : ℕ} (hd : d ∣ 24) (he : 1 ≤ e) :
    isEventualPeriod (d * 5 ^ e) (4 * 5 ^ (e - 1)) ∧
      ∀ p : ℕ, 0 < p → isEventualPeriod (d * 5 ^ e) p → 4 * 5 ^ (e - 1) ≤ p := by
  refine ⟨(conjecture2_A395523 hd he).mpr (dvd_refl _), fun p hp hper => ?_⟩
  exact Nat.le_of_dvd hp ((conjecture2_A395523 hd he).mp hper)

/-- Witness orbit `x = 13` alternates `13, 17, 13, 17 (mod 24)`. -/
lemma fibIter_13_mod_24 (k : ℕ) :
    Nat.fib^[2 * k] 13 ≡ 13 [MOD 24] ∧ Nat.fib^[2 * k + 1] 13 ≡ 17 [MOD 24] := by
  induction k with
  | zero =>
    exact ⟨Nat.ModEq.refl 13, by decide⟩
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    have h2 : Nat.fib^[2 * (k + 1)] 13 ≡ 13 [MOD 24] := by
      have : 2 * (k + 1) = 1 + (2 * k + 1) := by ring
      rw [this, Function.iterate_add_apply]
      exact (fib_mod_M_congr (e := 0) h1).trans (by decide : Nat.fib 17 ≡ 13 [MOD 24])
    have h3 : Nat.fib^[2 * (k + 1) + 1] 13 ≡ 17 [MOD 24] := by
      rw [show 2 * (k + 1) + 1 = 1 + 2 * (k + 1) by ring, Function.iterate_add_apply]
      exact (fib_mod_M_congr (e := 0) h2).trans (by decide : Nat.fib 13 ≡ 17 [MOD 24])
    exact ⟨h2, h3⟩

/-- Complete `e = 0` classification for all `d ∣ 24`:
    minimal period is `1` when `d ∣ 4` (`d ∈ {1, 2, 4}`) and `2` otherwise (`d ∈ {3, 6, 8, 12, 24}`). -/
theorem period_div_24 {d p : ℕ} (hd : d ∣ 24) :
    isEventualPeriod d p ↔ (d ∣ 4 ∨ 2 ∣ p) := by
  constructor
  · intro hp
    by_cases hd4 : d ∣ 4
    · exact Or.inl hd4
    · right
      rcases hp with ⟨m₀, hm₀⟩
      by_contra hodd
      have h1 := hm₀ (2 * m₀) (by omega) 13
      have h2m : Nat.fib^[2 * m₀] 13 ≡ 13 [MOD d] := (fibIter_13_mod_24 m₀).1.of_dvd hd
      have h2mp : 2 * m₀ + p = 2 * (m₀ + p / 2) + 1 := by omega
      rw [h2mp] at h1
      have h17 : Nat.fib^[2 * (m₀ + p / 2) + 1] 13 ≡ 17 [MOD d] :=
        (fibIter_13_mod_24 (m₀ + p / 2)).2.of_dvd hd
      have h17_13 : 17 ≡ 13 [MOD d] := h17.symm.trans (h1.trans h2m)
      have hd4' : d ∣ 4 := by
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at h17_13
        have : (d : ℤ) ∣ 4 := by
          rcases h17_13 with ⟨q, hq⟩
          push_cast at hq
          exact ⟨-q, by linarith⟩
        exact_mod_cast this
      exact hd4 hd4'
  · rintro (hd4 | ⟨k, rfl⟩)
    · refine ⟨4, fun m hm x => ?_⟩
      suffices h : Nat.fib^[m + p] x ≡ Nat.fib^[m] x [MOD 4] from h.of_dvd hd4
      induction p with
      | zero => simpa using Nat.ModEq.refl (Nat.fib^[m] x)
      | succ p ih =>
        have h1 : m + (p + 1) = 5 + (m + p - 4) := by omega
        have h2 : m + p = 4 + (m + p - 4) := by omega
        have hstep : Nat.fib^[m + (p + 1)] x ≡ Nat.fib^[m + p] x [MOD 4] := by
          conv_lhs => rw [h1, Function.iterate_add_apply]
          conv_rhs => rw [h2, Function.iterate_add_apply]
          exact fibIter_5_eq_4_mod_4 _
        exact hstep.trans ih
    · refine ⟨4, fun m hm x => ?_⟩
      suffices h : Nat.fib^[m + 2 * k] x ≡ Nat.fib^[m] x [MOD 24] from h.of_dvd hd
      induction k with
      | zero => simpa using Nat.ModEq.refl (Nat.fib^[m] x)
      | succ k ih =>
        have h1 : m + 2 * (k + 1) = 6 + (m + 2 * k - 4) := by omega
        have h2 : m + 2 * k = 4 + (m + 2 * k - 4) := by omega
        have hstep : Nat.fib^[m + 2 * (k + 1)] x ≡ Nat.fib^[m + 2 * k] x [MOD 24] := by
          conv_lhs => rw [h1, Function.iterate_add_apply]
          conv_rhs => rw [h2, Function.iterate_add_apply]
          exact fibIter_6_eq_4_mod_24 _
        exact hstep.trans ih

/-! ### Section 7: Bilateral Fibonacci Sequence `fibZ : ℤ → ℤ` -/

/-- Bilateral Fibonacci sequence on `ℤ`, satisfying `fibZ (k + 2) = fibZ (k + 1) + fibZ k`. -/
def fibZ : ℤ → ℤ
  | Int.ofNat n => (Nat.fib n : ℤ)
  | Int.negSucc n => if n % 2 = 0 then (Nat.fib (n + 1) : ℤ) else -(Nat.fib (n + 1) : ℤ)

lemma fibZ_ofNat (n : ℕ) : fibZ (n : ℤ) = (Nat.fib n : ℤ) := rfl

lemma fibZ_add_two (k : ℤ) : fibZ (k + 2) = fibZ (k + 1) + fibZ k := by
  cases k with
  | ofNat n =>
    change (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ)
    rw [Nat.fib_add_two]; push_cast; ring
  | negSucc n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        change fibZ (Int.negSucc n) = fibZ (Int.negSucc (n + 1)) + fibZ (Int.negSucc (n + 2))
        simp only [fibZ]
        have hfib : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 2) : ℤ) + (Nat.fib (n + 1) : ℤ) := by
          rw [show n + 3 = n + 1 + 2 from rfl, Nat.fib_add_two]; push_cast; ring
        by_cases he : n % 2 = 0
        · have h1 : (n + 1) % 2 ≠ 0 := by omega
          have h2 : (n + 2) % 2 = 0 := by omega
          simp only [he, h1, h2, ↓reduceIte]
          linarith
        · have h1 : (n + 1) % 2 = 0 := by omega
          have h2 : (n + 2) % 2 ≠ 0 := by omega
          simp only [he, h1, h2, ↓reduceIte]
          linarith

/-- Any two integer sequences satisfying the Fibonacci recurrence and agreeing mod `m` at `0, 1`
    agree mod `m` everywhere on `ℤ`. -/
lemma fib_rec_modEq_of_zero_one {m : ℤ} {f g : ℤ → ℤ}
    (hf : ∀ k, f (k + 2) = f (k + 1) + f k)
    (hg : ∀ k, g (k + 2) = g (k + 1) + g k)
    (h0 : f 0 ≡ g 0 [ZMOD m]) (h1 : f 1 ≡ g 1 [ZMOD m]) (k : ℤ) :
    f k ≡ g k [ZMOD m] := by
  cases k with
  | ofNat n =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | n + 2 =>
        have h1' := ih (n + 1) (by omega)
        have h0' := ih n (by omega)
        have hf' := hf (n : ℤ)
        have hg' := hg (n : ℤ)
        change f ((n : ℤ) + 2) ≡ g ((n : ℤ) + 2) [ZMOD m]
        rw [hf', hg']
        exact h1'.add h0'
  | negSucc n =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        have hf' : f 1 = f 0 + f (-1) := by simpa using hf (-1)
        have hg' : g 1 = g 0 + g (-1) := by simpa using hg (-1)
        have hf1 : f (-1) = f 1 - f 0 := by linarith
        have hg1 : g (-1) = g 1 - g 0 := by linarith
        change f (-1) ≡ g (-1) [ZMOD m]
        rw [hf1, hg1]
        exact h1.sub h0
      | 1 =>
        have hneg1 : f (-1) ≡ g (-1) [ZMOD m] := ih 0 (by omega)
        have hf' : f 0 = f (-1) + f (-2) := by simpa using hf (-2)
        have hg' : g 0 = g (-1) + g (-2) := by simpa using hg (-2)
        have hf2 : f (-2) = f 0 - f (-1) := by linarith
        have hg2 : g (-2) = g 0 - g (-1) := by linarith
        change f (-2) ≡ g (-2) [ZMOD m]
        rw [hf2, hg2]
        exact h0.sub hneg1
      | n + 2 =>
        have ha := ih n (by omega)
        have hb := ih (n + 1) (by omega)
        have hf' := hf (Int.negSucc (n + 2))
        have hg' := hg (Int.negSucc (n + 2))
        have hadd1 : Int.negSucc (n + 2) + 1 = Int.negSucc (n + 1) := by omega
        have hadd2 : Int.negSucc (n + 2) + 2 = Int.negSucc n := by omega
        rw [hadd1, hadd2] at hf' hg'
        have hf3 : f (Int.negSucc (n + 2)) = f (Int.negSucc n) - f (Int.negSucc (n + 1)) := by
          linarith
        have hg3 : g (Int.negSucc (n + 2)) = g (Int.negSucc n) - g (Int.negSucc (n + 1)) := by
          linarith
        rw [hf3, hg3]
        exact ha.sub hb

lemma fibZ_periodic_M (e : ℕ) (x : ℤ) : fibZ (x + (M e : ℤ)) ≡ fibZ x [ZMOD (M e : ℤ)] := by
  refine fib_rec_modEq_of_zero_one (f := fun k => fibZ (k + (M e : ℤ))) (g := fibZ)
    (fun k => by
      rw [show k + 2 + (M e : ℤ) = (k + (M e : ℤ)) + 2 by ring,
          show k + 1 + (M e : ℤ) = (k + (M e : ℤ)) + 1 by ring]
      exact fibZ_add_two _)
    fibZ_add_two ?_ ?_ x
  · have h := Int.natCast_modEq_iff.mpr (fib_add_M_modEq e 0)
    simpa only [zero_add, ← fibZ_ofNat, Nat.cast_zero] using h
  · have h := Int.natCast_modEq_iff.mpr (fib_add_M_modEq e 1)
    have h1 : ((1 + M e : ℕ) : ℤ) = 1 + (M e : ℤ) := by push_cast; rfl
    rw [← fibZ_ofNat, ← fibZ_ofNat, h1] at h
    simpa only [Nat.cast_one] using h

lemma fibZ_mod_M_congr {e : ℕ} {x y : ℤ} (h : x ≡ y [ZMOD (M e : ℤ)]) :
    fibZ x ≡ fibZ y [ZMOD (M e : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨q, hq⟩
  have hy : y = x + (M e : ℤ) * q := by linarith
  rw [hy]
  clear hq hy
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : fibZ (x + (M e : ℤ) * ((n : ℤ) + 1)) ≡ fibZ (x + (M e : ℤ) * n) [ZMOD (M e : ℤ)] := by
      rw [show x + (M e : ℤ) * ((n : ℤ) + 1) = (x + (M e : ℤ) * n) + (M e : ℤ) by ring]
      exact fibZ_periodic_M e _
    exact ih.trans hstep.symm
  | pred n ih =>
    have hstep : fibZ (x + (M e : ℤ) * (-(n : ℤ))) ≡
        fibZ (x + (M e : ℤ) * (-(n : ℤ) - 1)) [ZMOD (M e : ℤ)] := by
      rw [show x + (M e : ℤ) * (-(n : ℤ)) = (x + (M e : ℤ) * (-(n : ℤ) - 1)) + (M e : ℤ) by ring]
      exact fibZ_periodic_M e _
    exact ih.trans hstep

lemma fibZ_iter_ofNat (m x : ℕ) : fibZ^[m] (x : ℤ) = (Nat.fib^[m] x : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, fibZ_ofNat]

lemma fibZ_iter_modEq_nat (e m : ℕ) (x : ℤ) :
    fibZ^[m] x ≡ (Nat.fib^[m] ((x % (M e : ℤ)).toNat) : ℤ) [ZMOD (M e : ℤ)] := by
  rw [← fibZ_iter_ofNat]
  have hbase : x ≡ (((x % (M e : ℤ)).toNat : ℕ) : ℤ) [ZMOD (M e : ℤ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by have := M_pos e; omega))]
    exact (Int.mod_modEq x (M e : ℤ)).symm
  induction m with
  | zero => exact hbase
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact fibZ_mod_M_congr ih

/-- Eventual period definition for the bilateral Fibonacci sequence `{fibZ^[m] mod n}` on `ℤ`. -/
def isEventualPeriodZ (n p : ℕ) : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : ℤ, fibZ^[m + p] x ≡ fibZ^[m] x [ZMOD (n : ℤ)]

lemma isEventualPeriodZ_iff_of_dvd_M {d e p : ℕ} (hd : d ∣ M e) :
    isEventualPeriodZ d p ↔ isEventualPeriod d p := by
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm x => ?_⟩
    rw [← Int.natCast_modEq_iff, ← fibZ_iter_ofNat, ← fibZ_iter_ofNat]
    exact hm₀ m hm (x : ℤ)
  · rintro ⟨m₀, hm₀⟩
    refine ⟨m₀, fun m hm x => ?_⟩
    have hdZ : (d : ℤ) ∣ (M e : ℤ) := by exact_mod_cast hd
    have h1 := (fibZ_iter_modEq_nat e (m + p) x).of_dvd hdZ
    have h2 := (fibZ_iter_modEq_nat e m x).of_dvd hdZ
    have h3 : (Nat.fib^[m + p] ((x % (M e : ℤ)).toNat) : ℤ) ≡
        (Nat.fib^[m] ((x % (M e : ℤ)).toNat) : ℤ) [ZMOD (d : ℤ)] := by
      rw [Int.natCast_modEq_iff]
      exact hm₀ m hm _
    exact h1.trans (h3.trans h2.symm)

/-- **Bilateral Main Theorem (Conjecture 2 of OEIS A395523 on `ℤ`)**:
    For every divisor `d ∣ 24` and every `e ≥ 1`, `p` is an eventual period of
    `{fibZ^[m] mod (d * 5^e)}` as functions `ℤ → ℤ/(d * 5^e)ℤ` iff `4 * 5^(e - 1) ∣ p`. -/
theorem conjecture2_A395523_Z {d e p : ℕ} (hd : d ∣ 24) (he : 1 ≤ e) :
    isEventualPeriodZ (d * 5 ^ e) p ↔ 4 * 5 ^ (e - 1) ∣ p := by
  have hdM : d * 5 ^ e ∣ M e := by
    rcases hd with ⟨q, hq⟩
    exact ⟨q, by simp [M, hq]; ring⟩
  rw [isEventualPeriodZ_iff_of_dvd_M hdM]
  exact conjecture2_A395523 hd he

/-- Complete `e = 0` classification on `ℤ` for all `d ∣ 24`. -/
theorem period_div_24_Z {d p : ℕ} (hd : d ∣ 24) :
    isEventualPeriodZ d p ↔ (d ∣ 4 ∨ 2 ∣ p) := by
  have hdM : d ∣ M 0 := by simpa [M] using hd
  rw [isEventualPeriodZ_iff_of_dvd_M hdM]
  exact period_div_24 hd

end OEIS395523
