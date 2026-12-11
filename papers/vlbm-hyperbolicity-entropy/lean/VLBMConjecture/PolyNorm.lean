/-
  VLBMConjecture/PolyNorm.lean
  Pure Init-only multivariate polynomial normalizer over any OrderedField K.
  Proves evalPoly (normPoly e) env = evalExpr env e so any polynomial identity
  with identical normal forms is proved by `rfl` + `evalExpr_eq_of_norm_eq`.
-/
import VLBMConjecture.FieldOps
namespace VLBMConjecture
section PolyNorm
variable {K : Type} [OrderedField K]
theorem intToF_zero : (intToF 0 : K) = fzero := rfl
theorem intToF_one : (intToF 1 : K) = fone := by
  show (fzero : K) +f fone = fone
  exact zero_add_f fone
theorem natToF_add (a b : Nat) : (natToF (a + b) : K) = natToF a +f natToF b := by
  induction b with
  | zero => simp [natToF, add_zero_f]
  | succ k ih =>
    show natToF (a + k + 1) = natToF a +f (natToF k +f fone)
    rw [natToF, ih, add_assoc_f]
theorem natToF_mul (a b : Nat) : (natToF (a * b) : K) = natToF a *f natToF b := by
  induction b with
  | zero => simp [natToF, mul_zero_f]
  | succ k ih =>
    rw [Nat.mul_succ, natToF_add, ih, natToF, left_distrib_f, mul_one_f]
theorem intToF_neg (a : Int) : (intToF (-a) : K) = -f (intToF a) := by
  match a with
  | Int.ofNat 0 => exact neg_zero_f.symm
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => exact (neg_neg_f (natToF (n + 1))).symm
theorem intToF_ofNat_sub (m n : Nat) :
    (intToF (Int.ofNat m - Int.ofNat n) : K) = natToF m -f natToF n := by
  by_cases h : n ≤ m
  · let d := m - n
    have hk : m = n + d := by omega
    have h1 : (Int.ofNat m : Int) - Int.ofNat n = Int.ofNat d := (Int.ofNat_sub h).symm
    rw [h1]
    show (natToF d : K) = natToF m -f natToF n
    have h2 : (natToF m : K) -f natToF n = natToF d := by
      rw [hk, natToF_add, sub_eq_add_neg_f, add_comm_f (natToF n), add_assoc_f, add_neg_cancel_f, add_zero_f]
    exact h2.symm
  · have hnm_lt : m ≤ n := by omega
    let d := n - m
    have hk : n = m + d := by omega
    have hnm : d = (d - 1) + 1 := by omega
    have h1 : (Int.ofNat m : Int) - Int.ofNat n = Int.negSucc (d - 1) := by
      have hd : (↑(d - 1) : Int) + 1 = Int.ofNat d := by
        show Int.ofNat ((d - 1) + 1) = Int.ofNat d
        rw [← hnm]
      rw [Int.negSucc_eq, hd]
      show (m : Int) - (n : Int) = -((n - m : Nat) : Int)
      omega
    rw [h1]
    show (-f natToF (d - 1 + 1) : K) = natToF m -f natToF n
    rw [← hnm]
    have h2 : (natToF m : K) -f natToF n = -f natToF d := by
      rw [hk, natToF_add, sub_eq_add_neg_f, neg_add_f, ← add_assoc_f, add_neg_cancel_f, zero_add_f]
    exact h2.symm
theorem intToF_add (a b : Int) : (intToF (a + b) : K) = intToF a +f intToF b := by
  match a, b with
  | Int.ofNat m, Int.ofNat n => exact natToF_add m n
  | Int.negSucc m, Int.negSucc n =>
    have h1 : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
    rw [h1]
    show (-f natToF (m + n + 2) : K) = (-f natToF (m + 1)) +f (-f natToF (n + 1))
    have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
    rw [h2, natToF_add, neg_add_f]
  | Int.ofNat m, Int.negSucc n =>
    have h1 : Int.ofNat m + Int.negSucc n = Int.ofNat m - Int.ofNat (n + 1) := by
      rw [Int.negSucc_eq]; rfl
    rw [h1, intToF_ofNat_sub]
    rfl
  | Int.negSucc m, Int.ofNat n =>
    have h1 : Int.negSucc m + Int.ofNat n = Int.ofNat n - Int.ofNat (m + 1) := by
      rw [Int.negSucc_eq, Int.add_comm]; rfl
    rw [h1, intToF_ofNat_sub, sub_eq_add_neg_f, add_comm_f]
    rfl
theorem intToF_mul (a b : Int) : (intToF (a * b) : K) = intToF a *f intToF b := by
  match a, b with
  | Int.ofNat m, Int.ofNat n => exact natToF_mul m n
  | Int.ofNat m, Int.negSucc n =>
    have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
      rw [Int.negSucc_eq, Int.mul_neg]; rfl
    rw [h, intToF_neg]
    show (-f natToF (m * (n + 1)) : K) = natToF m *f (-f natToF (n + 1))
    rw [mul_neg_f, natToF_mul]
  | Int.negSucc m, Int.ofNat n =>
    have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
      rw [Int.negSucc_eq, Int.neg_mul]; rfl
    rw [h, intToF_neg]
    show (-f natToF ((m + 1) * n) : K) = (-f natToF (m + 1)) *f natToF n
    rw [neg_mul_f, natToF_mul]
  | Int.negSucc m, Int.negSucc n =>
    have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
      rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg]; rfl
    rw [h]
    show (natToF ((m + 1) * (n + 1)) : K) = (-f natToF (m + 1)) *f (-f natToF (n + 1))
    rw [neg_mul_f, mul_neg_f, neg_neg_f, natToF_mul]
/-- Multivariate polynomial AST with integer coefficients. -/
inductive PolyExpr where
  | const : Int → PolyExpr
  | var : Nat → PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | sub : PolyExpr → PolyExpr → PolyExpr
  | neg : PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
def evalExpr (env : Nat → K) : PolyExpr → K
  | .const c => intToF c
  | .var i => env i
  | .add a b => evalExpr env a +f evalExpr env b
  | .sub a b => evalExpr env a -f evalExpr env b
  | .neg a => -f evalExpr env a
  | .mul a b => evalExpr env a *f evalExpr env b
abbrev Monom := List Nat
abbrev Poly := List (Int × Monom)
def evalMonom (env : Nat → K) : Monom → K
  | [] => fone
  | i :: rest => env i *f evalMonom env rest
def evalPoly (env : Nat → K) : Poly → K
  | [] => fzero
  | (c, m) :: rest => intToF c *f evalMonom env m +f evalPoly env rest
def insertVar (v : Nat) : Monom → Monom
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertVar v xs
def mulMonom : Monom → Monom → Monom
  | [], m2 => m2
  | x :: xs, m2 => insertVar x (mulMonom xs m2)
def cmpMonom : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if y < x then .gt else cmpMonom xs ys
def insertTerm (c : Int) (m : Monom) : Poly → Poly
  | [] => if c == 0 then [] else [(c, m)]
  | (c', m') :: rest =>
    match cmpMonom m m' with
    | .lt => if c == 0 then (c', m') :: rest else (c, m) :: (c', m') :: rest
    | .eq =>
      let s := c + c'
      if s == 0 then rest else (s, m') :: rest
    | .gt => (c', m') :: insertTerm c m rest
def addPoly : Poly → Poly → Poly
  | [], p2 => p2
  | (c, m) :: rest, p2 => insertTerm c m (addPoly rest p2)
def negPoly : Poly → Poly
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest
def mulTermPoly (c : Int) (m : Monom) : Poly → Poly
  | [] => []
  | (c', m') :: rest => insertTerm (c * c') (mulMonom m m') (mulTermPoly c m rest)
def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, p2 => addPoly (mulTermPoly c m p2) (mulPoly rest p2)
def normPoly : PolyExpr → Poly
  | .const c => if c == 0 then [] else [(c, [])]
  | .var i => [(1, [i])]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)
theorem evalMonom_insertVar (env : Nat → K) (v : Nat) (m : Monom) :
    evalMonom env (insertVar v m) = env v *f evalMonom env m := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertVar]
    split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc_f, mul_comm_f (env x) (env v), mul_assoc_f]
theorem evalMonom_mulMonom (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mulMonom m1 m2) = evalMonom env m1 *f evalMonom env m2 := by
  induction m1 with
  | nil => simp [mulMonom, evalMonom, one_mul_f]
  | cons x xs ih =>
    simp only [mulMonom, evalMonom]
    rw [evalMonom_insertVar, ih, mul_assoc_f]
theorem eq_of_cmpMonom_eq {m1 m2 : Monom} (h : cmpMonom m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [cmpMonom] at h
  | cons x xs ih =>
    cases m2 with
    | nil => simp [cmpMonom] at h
    | cons y ys =>
      simp only [cmpMonom] at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · have hxy : x = y := by omega
          rw [hxy, ih h]
theorem evalPoly_insertTerm (env : Nat → K) (c : Int) (m : Monom) (p : Poly) :
    evalPoly env (insertTerm c m p) = intToF c *f evalMonom env m +f evalPoly env p := by
  induction p with
  | nil =>
    simp only [insertTerm]
    by_cases hc : c == 0
    · have h0 : c = 0 := by simpa using hc
      simp only [hc, ↓reduceIte, evalPoly]
      rw [h0, intToF_zero, zero_mul_f, zero_add_f]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [insertTerm]
    cases hcmp : cmpMonom m m'
    · simp only
      by_cases hc : c == 0
      · have h0 : c = 0 := by simpa using hc
        simp only [hc, ↓reduceIte]
        rw [h0, intToF_zero, zero_mul_f, zero_add_f]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only
      have hm : m = m' := eq_of_cmpMonom_eq hcmp
      rw [hm]
      by_cases hs : c + c' == 0
      · have h0 : c + c' = 0 := by simpa using hs
        simp only [hs, ↓reduceIte]
        have hsum : intToF c *f evalMonom env m' +f (intToF c' *f evalMonom env m' +f evalPoly env rest) = evalPoly env rest := by
          rw [← add_assoc_f, ← right_distrib_f, ← intToF_add, h0, intToF_zero, zero_mul_f, zero_add_f]
        exact hsum.symm
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalPoly]
        rw [intToF_add, right_distrib_f, add_assoc_f]
    · simp only [evalPoly]
      rw [ih, ← add_assoc_f, add_comm_f (intToF c' *f evalMonom env m') (intToF c *f evalMonom env m), add_assoc_f]
theorem evalPoly_addPoly (env : Nat → K) (p1 p2 : Poly) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 +f evalPoly env p2 := by
  induction p1 with
  | nil => simp [addPoly, evalPoly, zero_add_f]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertTerm, ih, add_assoc_f]
theorem evalPoly_negPoly (env : Nat → K) (p : Poly) :
    evalPoly env (negPoly p) = -f evalPoly env p := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero_f]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [negPoly, evalPoly]
    rw [ih, intToF_neg, neg_mul_f, neg_add_f]
theorem evalPoly_mulTermPoly (env : Nat → K) (c : Int) (m : Monom) (p : Poly) :
    evalPoly env (mulTermPoly c m p) = (intToF c *f evalMonom env m) *f evalPoly env p := by
  induction p with
  | nil => simp [mulTermPoly, evalPoly, mul_zero_f]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [mulTermPoly, evalPoly]
    rw [evalPoly_insertTerm, ih, intToF_mul, evalMonom_mulMonom, left_distrib_f]
    have hterm : (intToF c *f intToF c') *f (evalMonom env m *f evalMonom env m') =
        (intToF c *f evalMonom env m) *f (intToF c' *f evalMonom env m') := by
      rw [mul_assoc_f, ← mul_assoc_f (intToF c') (evalMonom env m) (evalMonom env m'),
          mul_comm_f (intToF c') (evalMonom env m), mul_assoc_f (evalMonom env m),
          ← mul_assoc_f (intToF c)]
    rw [hterm]
theorem evalPoly_mulPoly (env : Nat → K) (p1 p2 : Poly) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 *f evalPoly env p2 := by
  induction p1 with
  | nil => simp [mulPoly, evalPoly, zero_mul_f]
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_mulTermPoly, ih, right_distrib_f]
theorem evalPoly_norm (env : Nat → K) (e : PolyExpr) :
    evalPoly env (normPoly e) = evalExpr env e := by
  induction e with
  | const c =>
    simp only [normPoly, evalExpr]
    by_cases hc : c == 0
    · have h0 : c = 0 := by simpa using hc
      simp only [hc, ↓reduceIte, evalPoly]
      rw [h0, intToF_zero]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly, evalMonom, mul_one_f, add_zero_f]
  | var i =>
    simp [normPoly, evalExpr, evalPoly, evalMonom, intToF_one, one_mul_f, mul_one_f, add_zero_f]
  | add a b iha ihb =>
    simp only [normPoly, evalExpr]
    rw [evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp only [normPoly, evalExpr, sub_eq_add_neg_f]
    rw [evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
  | neg a iha =>
    simp only [normPoly, evalExpr]
    rw [evalPoly_negPoly, iha]
  | mul a b iha ihb =>
    simp only [normPoly, evalExpr]
    rw [evalPoly_mulPoly, iha, ihb]
theorem evalExpr_eq_of_norm_eq {env : Nat → K} {e1 e2 : PolyExpr}
    (h : normPoly e1 = normPoly e2) : evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]
theorem intToF_sub (a b : Int) : (intToF a : K) -f intToF b = intToF (a - b) := by
  rw [sub_eq_add_neg_f, ← intToF_neg, ← intToF_add, Int.sub_eq_add_neg]
theorem mul_div_cancel_f (a : K) {b : K} (hb : b ≠ fzero) : (a *f b) /f b = a := by
  show (a *f b) *f finv b = a
  rw [mul_assoc_f, mul_inv_cancel_f hb, mul_one_f]
theorem mul_div_cancel_left_f {b : K} (hb : b ≠ fzero) (a : K) : (b *f a) /f b = a := by
  rw [mul_comm_f b a, mul_div_cancel_f a hb]
theorem zero_div_f (a : K) : fzero /f a = fzero := zero_mul_f (finv a)
end PolyNorm
end VLBMConjecture