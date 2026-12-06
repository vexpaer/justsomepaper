module
@[expose] public section

namespace BrietzkeCatalan

def nchoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nchoose n k + nchoose n (k + 1)

def binom (N : Nat) (m : Int) : Int :=
  if 0 ≤ m then (nchoose N m.toNat : Int) else 0

def dTilde (n : Nat) (k : Int) : Int :=
  binom (2 * n + 1) ((n : Int) - k) - binom (2 * n + 1) ((n : Int) - k - 1)

def dTrunc (n : Nat) (k : Int) : Int :=
  if 0 ≤ k ∧ k ≤ (n : Int) then dTilde n k else 0

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def sumInt (a : Int) : Nat → (Int → Int) → Int
  | 0, _ => 0
  | len + 1, f => sumInt a len f + f (a + (len : Int))

def aTilde (n : Nat) : Int :=
  sumInt (-(n : Int) - 1) (2 * n + 3)
    (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) - dTilde (2 * n) ((n : Int) + 5 * j + 3))

def aSym (n : Nat) : Int :=
  sumInt (-(n : Int)) (2 * n + 1)
    (fun j => dTilde (2 * n) ((n : Int) + 5 * j + 4) - dTilde (2 * n) ((n : Int) + 5 * j + 3))

def aTrunc (n : Nat) : Int :=
  sumInt (-(n : Int) - 1) (2 * n + 3)
    (fun j => dTrunc (2 * n) ((n : Int) + 5 * j + 4) - dTrunc (2 * n) ((n : Int) + 5 * j + 3))

theorem aSym_zero : aSym 0 = 0 := by sorry

theorem aSym_eq_aTilde_of_pos (n : Nat) (hn : 1 ≤ n) : aSym n = aTilde n := by sorry

theorem conjecture_14_fibonacci (q : Nat) :
    aTilde (5 * q) = fib (20 * q + 1) ∧
    aTilde (5 * q + 1) = fib (20 * q + 5) ∧
    aTilde (5 * q + 2) = -fib (20 * q + 7) ∧
    aTilde (5 * q + 3) = -(fib (20 * q + 13) + fib (20 * q + 10)) ∧
    aTilde (5 * q + 4) = -fib (20 * q + 15) := by sorry

theorem aTilde_init :
    aTilde 0 = 1 ∧ aTilde 1 = 5 ∧ aTilde 2 = -13 ∧ aTilde 3 = -288 := by sorry

theorem aTilde_recurrence (n : Nat) :
    aTilde (n + 4) - 4 * aTilde (n + 3) + 46 * aTilde (n + 2) + 11 * aTilde (n + 1) + aTilde n = 0 := by sorry

def mulDenCoeff (seq : Nat → Int) : Nat → Int
  | 0 => seq 0
  | 1 => seq 1 - 4 * seq 0
  | 2 => seq 2 - 4 * seq 1 + 46 * seq 0
  | 3 => seq 3 - 4 * seq 2 + 46 * seq 1 + 11 * seq 0
  | n + 4 => seq (n + 4) - 4 * seq (n + 3) + 46 * seq (n + 2) + 11 * seq (n + 1) + seq n

def numCoeffTilde : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 13
  | 3 => 5
  | _ + 4 => 0

def numCoeffSym : Nat → Int
  | 0 => 0
  | 1 => 5
  | 2 => -33
  | 3 => -6
  | 4 => -1
  | _ + 5 => 0

theorem conjecture_14_generating_functions (n : Nat) :
    mulDenCoeff aTilde n = numCoeffTilde n ∧ mulDenCoeff aSym n = numCoeffSym n := by sorry

theorem conjecture_14_truncated_counterexample :
    aTrunc 2 = 6 ∧ aTrunc 2 ≠ -fib 7 := by sorry

def bSeq (n : Nat) : Int :=
  sumInt 0 (n + 1) (fun j => dTrunc n (4 * j) - dTrunc n (4 * j + 2))

theorem conjecture_15 (n : Nat) : bSeq n = (2 : Int) ^ n := by sorry

end BrietzkeCatalan
