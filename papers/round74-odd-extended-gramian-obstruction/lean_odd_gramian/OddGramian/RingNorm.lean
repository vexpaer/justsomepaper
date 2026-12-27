import OddGramian.Field

namespace OddGramian

namespace RingNorm

/-- Multivariate polynomial AST over Int for kernel-level ring normalization. -/
inductive RExpr : Type
  | const (z : Int)
  | var (n : Nat)
  | add (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)

def RExpr.sub (a b : RExpr) : RExpr := RExpr.add a (RExpr.neg b)

section Eval
variable {K : Type} [LinOrderedField K]

def evalR (env : Nat → K) : RExpr → K
  | .const z => intCast z
  | .var n => env n
  | .add a b => evalR env a + evalR env b
  | .neg a => -(evalR env a)
  | .mul a b => evalR env a * evalR env b

theorem evalR_sub (env : Nat → K) (a b : RExpr) :
    evalR env (RExpr.sub a b) = evalR env a - evalR env b := rfl

end Eval

-- Monomial: sorted list of variable indices (Nat), representing product of vars.
abbrev Mono := List Nat
-- Normal form: sorted list of (Mono, Int) with nonzero coefficients and distinct Monos.
abbrev PolyNF := List (Mono × Int)

def mergeMonoGo (x : Nat) (rest : Mono) (rec_xs : Mono → Mono) : Mono → Mono
  | [] => x :: rest
  | y :: ys =>
    if Nat.ble x y then x :: rec_xs (y :: ys)
    else y :: mergeMonoGo x rest rec_xs ys

def mergeMono : Mono → Mono → Mono
  | [], ys => ys
  | x :: xs, ys => mergeMonoGo x xs (mergeMono xs) ys

def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if x > y then .gt
    else cmpMono xs ys

def addNFGo (m1 : Mono) (c1 : Int) (p : PolyNF) (rec_p : PolyNF → PolyNF) : PolyNF → PolyNF
  | [] => (m1, c1) :: p
  | (m2, c2) :: q =>
    match cmpMono m1 m2 with
    | .lt => (m1, c1) :: rec_p ((m2, c2) :: q)
    | .gt => (m2, c2) :: addNFGo m1 c1 p rec_p q
    | .eq =>
      let c := c1 + c2
      if c == 0 then rec_p q else (m1, c) :: rec_p q

def addNF : PolyNF → PolyNF → PolyNF
  | [], q => q
  | (m1, c1) :: p, q => addNFGo m1 c1 p (addNF p) q

def negNF (p : PolyNF) : PolyNF :=
  p.map (fun (m, c) => (m, -c))

def mulTermNF (m : Mono) (c : Int) : PolyNF → PolyNF
  | [] => []
  | (m2, c2) :: q =>
    let prod := c * c2
    if prod == 0 then mulTermNF m c q
    else addNF [(mergeMono m m2, prod)] (mulTermNF m c q)

def mulNF : PolyNF → PolyNF → PolyNF
  | [], _ => []
  | (m1, c1) :: p, q => addNF (mulTermNF m1 c1 q) (mulNF p q)

def normR : RExpr → PolyNF
  | .const z => if z == 0 then [] else [([], z)]
  | .var n => [([n], 1)]
  | .add a b => addNF (normR a) (normR b)
  | .neg a => negNF (normR a)
  | .mul a b => mulNF (normR a) (normR b)

section Soundness
variable {K : Type} [LinOrderedField K]

theorem intCast_zero : (intCast 0 : K) = 0 := rfl
theorem intCast_one : (intCast 1 : K) = 1 := rfl
theorem intCast_neg (z : Int) : (intCast (-z) : K) = -(intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [intCast, natCast_zero, neg_zero]
    | succ k => rfl
  | negSucc n =>
    change (intCast (Int.ofNat (n + 1)) : K) = -(-(natCast (n + 1) : K))
    rw [neg_neg]; rfl

theorem intCast_ofNat (n : Nat) : (intCast (Int.ofNat n) : K) = natCast n := rfl

theorem intCast_add (a b : Int) : (intCast (a + b) : K) = intCast a + intCast b := by
  have aux : ∀ m n : Nat, (intCast ((m : Int) - (n : Int)) : K) = natCast m - natCast n := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have hi : ((k + n : Nat) : Int) - (n : Int) = (k : Int) := by omega
      rw [hi]
      change (natCast k : K) = natCast (k + n) - natCast n
      rw [natCast_add, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      have hi : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by
        rw [Int.negSucc_eq]; omega
      rw [hi]
      have hnm1 : n - m - 1 + 1 = n - m := by omega
      change -(natCast (n - m - 1 + 1) : K) = natCast m - natCast n
      rw [hnm1]
      have hnm : m + (n - m) = n := Nat.add_sub_cancel' (Nat.le_of_lt hlt)
      have h1 : (natCast m : K) + natCast (n - m) = natCast n := by
        rw [← natCast_add, hnm]
      apply add_left_cancel (a := (natCast n : K))
      rw [sub_eq_add_neg]
      calc (natCast n : K) + -(natCast (n - m) : K)
          = (natCast m + natCast (n - m)) + -(natCast (n - m) : K) := by rw [h1]
        _ = natCast m := by rw [add_assoc, add_neg_cancel, add_zero]
        _ = natCast n + (natCast m + -(natCast n : K)) := by
            rw [add_comm (natCast m) (-(natCast n)), ← add_assoc, add_neg_cancel, zero_add]
  cases a with
  | ofNat ma =>
    cases b with
    | ofNat mb =>
      change (natCast (ma + mb) : K) = natCast ma + natCast mb
      exact natCast_add ma mb
    | negSucc nb =>
      have hi : Int.ofNat ma + Int.negSucc nb = (ma : Int) - ((nb + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [hi, aux ma (nb + 1)]
      rfl
  | negSucc na =>
    cases b with
    | ofNat mb =>
      have hi : Int.negSucc na + Int.ofNat mb = (mb : Int) - ((na + 1 : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [hi, aux mb (na + 1), add_comm]
      rfl
    | negSucc nb =>
      have hi : Int.negSucc na + Int.negSucc nb = Int.negSucc (na + nb + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [hi]
      change -(natCast (na + nb + 2) : K) = -(natCast (na + 1) : K) + -(natCast (nb + 1) : K)
      rw [← neg_add, ← natCast_add]
      have hnat : na + nb + 2 = (na + 1) + (nb + 1) := by omega
      rw [hnat]

theorem intCast_mul (a b : Int) : (intCast (a * b) : K) = intCast a * intCast b := by
  cases a with
  | ofNat ma =>
    cases b with
    | ofNat mb =>
      change (natCast (ma * mb) : K) = natCast ma * natCast mb
      exact natCast_mul ma mb
    | negSucc nb =>
      have hi : Int.ofNat ma * Int.negSucc nb = -(Int.ofNat (ma * (nb + 1))) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.mul_neg,
            ← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul]
      rw [hi, intCast_neg]
      change -(natCast (ma * (nb + 1)) : K) = natCast ma * -(natCast (nb + 1) : K)
      rw [mul_neg, natCast_mul]
  | negSucc na =>
    cases b with
    | ofNat mb =>
      have hi : Int.negSucc na * Int.ofNat mb = -(Int.ofNat ((na + 1) * mb)) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul,
            ← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul]
      rw [hi, intCast_neg]
      change -(natCast ((na + 1) * mb) : K) = -(natCast (na + 1) : K) * natCast mb
      rw [neg_mul, natCast_mul]
    | negSucc nb =>
      have hi : Int.negSucc na * Int.negSucc nb = Int.ofNat ((na + 1) * (nb + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.ofNat_eq_natCast, Int.neg_mul_neg]
        exact (Int.natCast_mul (na + 1) (nb + 1)).symm
      rw [hi]
      change (natCast ((na + 1) * (nb + 1)) : K) = -(natCast (na + 1) : K) * -(natCast (nb + 1) : K)
      rw [neg_mul_neg, natCast_mul]

def evalMono (env : Nat → K) : Mono → K
  | [] => 1
  | x :: xs => env x * evalMono env xs

def evalNF (env : Nat → K) : PolyNF → K
  | [] => 0
  | (m, c) :: p => intCast c * evalMono env m + evalNF env p

theorem evalMono_merge (env : Nat → K) (m1 m2 : Mono) :
    evalMono env (mergeMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 generalizing m2 with
  | nil => simp [mergeMono, evalMono, one_mul]
  | cons x xs ih =>
    induction m2 with
    | nil => simp [mergeMono, mergeMonoGo, evalMono, mul_one]
    | cons y ys ihy =>
      change evalMono env (mergeMonoGo x xs (mergeMono xs) (y :: ys)) = _
      unfold mergeMonoGo
      split
      · simp only [evalMono]
        rw [ih (y :: ys)]
        simp only [evalMono, mul_assoc]
      · simp only [evalMono]
        change env y * evalMono env (mergeMono (x :: xs) ys) = _
        rw [ihy]
        simp only [evalMono]
        rw [← mul_assoc (env y) (env x * evalMono env xs) (evalMono env ys),
            mul_comm (env y) (env x * evalMono env xs), mul_assoc (env x * evalMono env xs) (env y) _]

theorem cmpMono_eq {m1 m2 : Mono} (h : cmpMono m1 m2 = .eq) : m1 = m2 := by
  match m1, m2 with
  | [], [] => rfl
  | [], _ :: _ => contradiction
  | _ :: _, [] => contradiction
  | x :: xs, y :: ys =>
    unfold cmpMono at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · have hxy : x = y := by omega
        subst hxy
        congr 1
        exact cmpMono_eq h

theorem evalNF_add (env : Nat → K) (p q : PolyNF) :
    evalNF env (addNF p q) = evalNF env p + evalNF env q := by
  induction p generalizing q with
  | nil => simp [addNF, evalNF, zero_add]
  | cons hd p ihp =>
    rcases hd with ⟨m1, c1⟩
    induction q with
    | nil => simp [addNF, addNFGo, evalNF, add_zero]
    | cons hd2 q ihq =>
      rcases hd2 with ⟨m2, c2⟩
      change evalNF env (addNFGo m1 c1 p (addNF p) ((m2, c2) :: q)) = _
      unfold addNFGo
      split
      · simp only [evalNF]
        rw [ihp ((m2, c2) :: q)]
        simp only [evalNF, add_assoc]
      · simp only [evalNF]
        change intCast c2 * evalMono env m2 + evalNF env (addNF ((m1, c1) :: p) q) = _
        rw [ihq]
        simp only [evalNF]
        rw [add_comm (intCast c2 * evalMono env m2) _, add_assoc]
        congr 1
        rw [add_comm _ (intCast c2 * evalMono env m2)]
      · rename_i heq
        have hm : m1 = m2 := cmpMono_eq heq
        subst hm
        dsimp
        split
        · rename_i hc
          have hc0 : c1 + c2 = 0 := beq_iff_eq.mp hc
          rw [ihp q]
          simp only [evalNF]
          have hsum : (intCast c1 : K) * evalMono env m1 + intCast c2 * evalMono env m1 = 0 := by
            rw [← right_distrib, ← intCast_add, hc0, intCast_zero, zero_mul]
          calc evalNF env p + evalNF env q
              = (intCast c1 * evalMono env m1 + intCast c2 * evalMono env m1) + (evalNF env p + evalNF env q) := by
                rw [hsum, zero_add]
            _ = intCast c1 * evalMono env m1 + evalNF env p + (intCast c2 * evalMono env m1 + evalNF env q) := by
                rw [add_assoc (intCast c1 * evalMono env m1) (intCast c2 * evalMono env m1) _,
                    ← add_assoc (intCast c2 * evalMono env m1) (evalNF env p) (evalNF env q),
                    add_comm (intCast c2 * evalMono env m1) (evalNF env p),
                    add_assoc (evalNF env p) (intCast c2 * evalMono env m1) (evalNF env q),
                    ← add_assoc]
        · simp only [evalNF]
          rw [ihp q, intCast_add, right_distrib]
          rw [add_assoc (intCast c1 * evalMono env m1) (intCast c2 * evalMono env m1) _,
              ← add_assoc (intCast c2 * evalMono env m1) (evalNF env p) (evalNF env q),
              add_comm (intCast c2 * evalMono env m1) (evalNF env p),
              add_assoc (evalNF env p) (intCast c2 * evalMono env m1) (evalNF env q),
              ← add_assoc]

theorem evalNF_neg (env : Nat → K) (p : PolyNF) :
    evalNF env (negNF p) = -(evalNF env p) := by
  induction p with
  | nil => simp [negNF, evalNF, neg_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [negNF, List.map_cons, evalNF]
    change intCast (-c) * evalMono env m + evalNF env (negNF tl) = _
    rw [ih, intCast_neg, neg_mul, neg_add]

theorem evalNF_mulTerm (env : Nat → K) (m : Mono) (c : Int) (q : PolyNF) :
    evalNF env (mulTermNF m c q) = (intCast c * evalMono env m) * evalNF env q := by
  induction q with
  | nil => simp [mulTermNF, evalNF, mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m2, c2⟩
    unfold mulTermNF
    dsimp
    split
    · rename_i hc
      have hc0 : c * c2 = 0 := beq_iff_eq.mp hc
      rw [ih]
      simp only [evalNF, left_distrib]
      have hz : (intCast c * evalMono env m) * (intCast c2 * evalMono env m2) = 0 := by
        calc (intCast c * evalMono env m) * (intCast c2 * evalMono env m2)
            = (intCast c * intCast c2) * (evalMono env m * evalMono env m2) := by
              rw [mul_assoc, ← mul_assoc (evalMono env m) (intCast c2) _,
                  mul_comm (evalMono env m) (intCast c2), mul_assoc (intCast c2) _ _, ← mul_assoc]
          _ = intCast (c * c2) * (evalMono env m * evalMono env m2) := by rw [← intCast_mul]
          _ = 0 := by rw [hc0, intCast_zero, zero_mul]
      rw [hz, zero_add]
    · rw [evalNF_add, ih]
      simp only [evalNF, add_zero, evalMono_merge, intCast_mul, left_distrib]
      congr 1
      rw [mul_assoc (intCast c) (intCast c2) (evalMono env m * evalMono env m2),
          mul_comm (intCast c2) (evalMono env m * evalMono env m2),
          mul_assoc (evalMono env m) (evalMono env m2) (intCast c2),
          mul_comm (evalMono env m2) (intCast c2),
          ← mul_assoc (intCast c) (evalMono env m) (intCast c2 * evalMono env m2)]

theorem evalNF_mul (env : Nat → K) (p q : PolyNF) :
    evalNF env (mulNF p q) = evalNF env p * evalNF env q := by
  induction p with
  | nil => simp [mulNF, evalNF, zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [mulNF, evalNF_add, evalNF_mulTerm, ih, evalNF, right_distrib]

theorem eval_normR (env : Nat → K) (e : RExpr) :
    evalR env e = evalNF env (normR e) := by
  induction e with
  | const z =>
    unfold normR evalR
    split
    · rename_i hz
      have hz0 : z = 0 := beq_iff_eq.mp hz
      rw [hz0, intCast_zero]; rfl
    · simp [evalNF, evalMono, mul_one, add_zero]
  | var n =>
    simp [normR, evalR, evalNF, evalMono, intCast_one, one_mul, mul_one, add_zero]
  | add a b iha ihb =>
    simp only [normR, evalR, evalNF_add, iha, ihb]
  | neg a iha =>
    simp only [normR, evalR, evalNF_neg, iha]
  | mul a b iha ihb =>
    simp only [normR, evalR, evalNF_mul, iha, ihb]

theorem eq_of_normR (env : Nat → K) (lhs rhs : RExpr) (h : normR lhs = normR rhs) :
    evalR env lhs = evalR env rhs := by
  rw [eval_normR, eval_normR, h]

end Soundness

end RingNorm

end OddGramian
