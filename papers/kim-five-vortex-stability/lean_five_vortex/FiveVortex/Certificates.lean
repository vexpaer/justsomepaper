/-
  Pomaro/Certificates.lean
  Zero-calculus, axiom-free algebraic certification theorems over any OrderedField F
  (and OrderedFieldSqrt5 F):
    1. Univariate polynomial arithmetic & evaluation soundness (over Z and Z[√5])
    2. Exact Horner Möbius transform & Möbius–Descartes zero-root and uniqueness theorems
       (proved purely algebraically via y₂^r Q(y₁) < y₁^r Q(y₂), zero calculus, zero division!)
    3. Dense bivariate polynomial arithmetic & exact Bézout elimination soundness
    4. Exact integer box-shift & centered-Taylor non-vanishing theorem
-/

import FiveVortex.OrderedField

namespace FiveVortex

-- ============================================================================
-- 1. Univariate integer polynomial operations & Möbius–Descartes over Z
-- ============================================================================

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def polyTrim : List Int → List Int
  | [] => []
  | a :: as =>
    let ts := polyTrim as
    if ts.isEmpty && a == 0 then [] else a :: ts

def mobiusPoly (pa qa pb qb : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: cs =>
    polyAdd (polyScale c (polyPow [qa * qb, qa * qb] cs.length))
            (polyMul [pa * qb, pb * qa] (mobiusPoly pa qa pb qb cs))

def checkAllNonnegPos (q : List Int) : Bool :=
  match q with
  | [] => false
  | c :: cs => (c > 0) && (c :: cs).all (fun v => v ≥ 0) && ((c :: cs).getLast (List.cons_ne_nil c cs) > 0)

def checkAllNonposNeg (q : List Int) : Bool :=
  match q with
  | [] => false
  | c :: cs => (c < 0) && (c :: cs).all (fun v => v ≤ 0) && ((c :: cs).getLast (List.cons_ne_nil c cs) < 0)

def checkOneVarNegToPos (q : List Int) (r : Nat) : Bool :=
  match q with
  | [] => false
  | c :: cs =>
    (c < 0) && (r < cs.length) &&
    ((c :: cs).getLast (List.cons_ne_nil c cs) > 0) &&
    ((c :: cs).take (r + 1)).all (fun v => v ≤ 0) &&
    ((c :: cs).drop (r + 1)).all (fun v => v ≥ 0)

def checkOneVarPosToNeg (q : List Int) (r : Nat) : Bool :=
  checkOneVarNegToPos (polyScale (-1) q) r

/-- Exact rational numerator of P(p/q) * q^(d): used to certify P(b) ≠ 0 by `decide`. -/
def evalPolyRatNum (p : List Int) (num den : Int) : Int :=
  match p with
  | [] => 0
  | [c] => c
  | c :: cs => c * den ^ cs.length + num * evalPolyRatNum cs num den

-- ============================================================================
-- 2. Univariate Z[√5] polynomial operations & Möbius–Descartes over Z[√5]
-- ============================================================================

def z5Add (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def z5Scale (c : Int) (a : Int × Int) : Int × Int := (c * a.1, c * a.2)

def poly5Add : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => z5Add a b :: poly5Add as bs

def poly5ScaleZ (c : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | a :: as => z5Scale c a :: poly5ScaleZ c as

def poly5ScaleZ5 (c : Int × Int) : List Int → List (Int × Int)
  | [] => []
  | a :: as => z5Scale a c :: poly5ScaleZ5 c as

def poly5MulZ (q : List Int) (p : List (Int × Int)) : List (Int × Int) :=
  match q with
  | [] => []
  | a :: as => poly5Add (poly5ScaleZ a p) ((0, 0) :: poly5MulZ as p)

def mobiusPoly5 (pa qa pb qb : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | [c] => [c]
  | c :: cs =>
    poly5Add (poly5ScaleZ5 c (polyPow [qa * qb, qa * qb] cs.length))
             (poly5MulZ [pa * qb, pb * qa] (mobiusPoly5 pa qa pb qb cs))

def evalPoly5RatNum (p : List (Int × Int)) (num den : Int) : Int × Int :=
  match p with
  | [] => (0, 0)
  | [c] => c
  | c :: cs => z5Add (z5Scale (den ^ cs.length) c) (z5Scale num (evalPoly5RatNum cs num den))

def check5AllNonnegPos (q : List (Int × Int)) : Bool :=
  match q with
  | [] => false
  | c :: cs =>
    (sgnZ5 c == 1) && (c :: cs).all (fun v => sgnZ5 v ≥ 0) &&
    (sgnZ5 ((c :: cs).getLast (List.cons_ne_nil c cs)) == 1)

def check5AllNonposNeg (q : List (Int × Int)) : Bool :=
  match q with
  | [] => false
  | c :: cs =>
    (sgnZ5 c == -1) && (c :: cs).all (fun v => sgnZ5 v ≤ 0) &&
    (sgnZ5 ((c :: cs).getLast (List.cons_ne_nil c cs)) == -1)

def check5OneVarNegToPos (q : List (Int × Int)) (r : Nat) : Bool :=
  match q with
  | [] => false
  | c :: cs =>
    (sgnZ5 c == -1) && (r < cs.length) &&
    (sgnZ5 ((c :: cs).getLast (List.cons_ne_nil c cs)) == 1) &&
    ((c :: cs).take (r + 1)).all (fun v => sgnZ5 v ≤ 0) &&
    ((c :: cs).drop (r + 1)).all (fun v => sgnZ5 v ≥ 0)

def check5OneVarPosToNeg (q : List (Int × Int)) (r : Nat) : Bool :=
  check5OneVarNegToPos (poly5ScaleZ (-1) q) r

-- ============================================================================
-- 3. Dense bivariate integer polynomials & box-shift
-- ============================================================================

abbrev Bivar := List (List Int)

def bivarAdd : Bivar → Bivar → Bivar
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => polyAdd a b :: bivarAdd as bs

def bivarScalePoly (c : List Int) : Bivar → Bivar
  | [] => []
  | a :: as => polyMul c a :: bivarScalePoly c as

def bivarMul : Bivar → Bivar → Bivar
  | [], _ => []
  | a :: as, q => bivarAdd (bivarScalePoly a q) ([] :: bivarMul as q)

def bivarTrim : Bivar → Bivar
  | [] => []
  | a :: as =>
    let ta := polyTrim a
    let ts := bivarTrim as
    if ts.isEmpty && ta.isEmpty then [] else ta :: ts

def evalBivarD {F : Type} [OrderedField F] (p : Bivar) (s t : F) : F :=
  match p with
  | [] => fzero
  | row :: rows => evalPoly row s +ᶠ t *ᶠ evalBivarD rows s t

def bivarScaleInt (c : Int) : Bivar → Bivar
  | [] => []
  | row :: rows => polyScale c row :: bivarScaleInt c rows

def shiftPolyAux (ps0 phs qs : Int) : Nat → List Int → List Int
  | _, [] => []
  | 0, c :: _ => [c]
  | d + 1, c :: cs =>
    polyAdd (polyScale (c * qs ^ (d + 1)) [1])
            (polyMul [ps0, phs] (shiftPolyAux ps0 phs qs d cs))

def bivarMaxDegS (p : Bivar) : Nat :=
  p.foldl (fun acc row => Nat.max acc (row.length - 1)) 0

def shiftBivarRows (ps0 phs qs : Int) (ds : Nat) : Bivar → Bivar
  | [] => []
  | row :: rows => shiftPolyAux ps0 phs qs ds row :: shiftBivarRows ps0 phs qs ds rows

def shiftBivarT (pt0 pht qt : Int) : Nat → Bivar → Bivar
  | _, [] => []
  | 0, row :: _ => [row]
  | d + 1, row :: rows =>
    bivarAdd (bivarScaleInt (qt ^ (d + 1)) [row])
             (bivarMul [[pt0], [pht]] (shiftBivarT pt0 pht qt d rows))

def shiftBivar (p : Bivar) (ps0 phs qs pt0 pht qt : Int) : Bivar :=
  shiftBivarT pt0 pht qt (p.length - 1) (shiftBivarRows ps0 phs qs (bivarMaxDegS p) p)

def sumAbsPoly : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + sumAbsPoly cs

def sumAbsBivar : Bivar → Nat
  | [] => 0
  | row :: rows => sumAbsPoly row + sumAbsBivar rows

def checkCenteredTaylor (q : Bivar) : Bool :=
  match q with
  | [] => false
  | [] :: _ => false
  | (c00 :: row0) :: rows =>
    c00.natAbs > sumAbsPoly row0 + sumAbsBivar rows

-- ============================================================================
-- 4. Soundness proofs over OrderedField F
-- ============================================================================

section SoundZ
variable {F : Type} [OrderedField F]

theorem ofInt_pow (a : Int) : ∀ n : Nat, (ofInt (a ^ n) : F) = fpow (ofInt a) n
  | 0 => by simp [fpow, ofInt, ofNat, OrderedField.zero_add]
  | n + 1 => by
    rw [Int.pow_succ, ofInt_mul, ofInt_pow a n, fpow, OrderedField.mul_comm]

theorem evalPoly_add (p q : List Int) (x : F) :
    evalPoly (polyAdd p q) x = evalPoly p x +ᶠ evalPoly q x := by
  induction p generalizing q with
  | nil => simp only [polyAdd, evalPoly, OrderedField.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp only [polyAdd, evalPoly, add_zero]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ofInt_add, ih bs, OrderedField.left_distrib]
      rw [OrderedField.add_assoc (ofInt a), ← OrderedField.add_assoc (ofInt b),
          OrderedField.add_comm (ofInt b) (x *ᶠ evalPoly as x),
          OrderedField.add_assoc (x *ᶠ evalPoly as x), ← OrderedField.add_assoc (ofInt a)]

theorem evalPoly_scale (c : Int) (p : List Int) (x : F) :
    evalPoly (polyScale c p) x = ofInt c *ᶠ evalPoly p x := by
  induction p with
  | nil => simp only [polyScale, evalPoly, mul_zero]
  | cons a as ih =>
    simp only [polyScale, evalPoly, ofInt_mul, ih, OrderedField.left_distrib]
    congr 1
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm x (ofInt c), OrderedField.mul_assoc]

theorem evalPoly_mul (p q : List Int) (x : F) :
    evalPoly (polyMul p q) x = evalPoly p x *ᶠ evalPoly q x := by
  induction p with
  | nil => simp only [polyMul, evalPoly, zero_mul]
  | cons a as ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih, right_distrib]
    rw [show (ofInt 0 : F) = fzero from rfl, OrderedField.zero_add, OrderedField.mul_assoc]

theorem evalPoly_pow (p : List Int) (n : Nat) (x : F) :
    evalPoly (polyPow p n) x = fpow (evalPoly p x) n := by
  induction n with
  | zero =>
    simp only [polyPow, evalPoly, fpow, mul_zero, add_zero]
    show (ofNat 1 : F) = fone
    simp only [ofNat, OrderedField.zero_add]
  | succ n ih =>
    simp only [polyPow, evalPoly_mul, ih, fpow]

theorem evalPoly_trim (p : List Int) (x : F) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    by_cases h : (polyTrim as).isEmpty && a == 0
    · simp only [h, ↓reduceIte]
      have h1 : (polyTrim as).isEmpty = true := (Bool.and_eq_true _ _).mp h |>.1
      have h2 : a = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h |>.2)
      have hnil : polyTrim as = [] := List.isEmpty_iff.mp h1
      rw [hnil] at ih
      simp only [evalPoly] at ih ⊢
      rw [← ih, h2, mul_zero, add_zero]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalPoly, ih]

theorem evalPoly_append (p q : List Int) (x : F) :
    evalPoly (p ++ q) x = evalPoly p x +ᶠ fpow x p.length *ᶠ evalPoly q x := by
  induction p with
  | nil => simp only [List.nil_append, evalPoly, List.length, fpow, OrderedField.one_mul, OrderedField.zero_add]
  | cons a as ih =>
    simp only [List.cons_append, evalPoly, ih, List.length, fpow,
               OrderedField.left_distrib, OrderedField.add_assoc, OrderedField.mul_assoc]

theorem evalPolyRatNum_sound (p : List Int) (num den : Int) (hden : den ≠ 0) :
    (ofInt (evalPolyRatNum p num den) : F) =
      fpow (ofInt den) (p.length - 1) *ᶠ evalPoly p (ofInt num /ᶠ ofInt den) := by
  have hdenF : (ofInt den : F) ≠ fzero := ofInt_ne_zero hden
  induction p with
  | nil => simp [evalPolyRatNum, evalPoly, mul_zero]; rfl
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalPolyRatNum, evalPoly, fpow, mul_zero, add_zero, OrderedField.one_mul]
    | cons c2 cs2 =>
      simp only [evalPolyRatNum, ofInt_add, ofInt_mul, ofInt_pow, ih]
      have h1 : (c2 :: cs2).length - 1 = cs2.length := by simp
      have h2 : (c :: c2 :: cs2).length - 1 = cs2.length + 1 := by simp
      have h3 : (c2 :: cs2).length = cs2.length + 1 := by simp
      rw [h1, h2, h3]
      change ofInt c *ᶠ fpow (ofInt den) (cs2.length + 1) +ᶠ
        ofInt num *ᶠ (fpow (ofInt den) cs2.length *ᶠ evalPoly (c2 :: cs2) (ofInt num /ᶠ ofInt den)) =
        fpow (ofInt den) (cs2.length + 1) *ᶠ (ofInt c +ᶠ (ofInt num /ᶠ ofInt den) *ᶠ evalPoly (c2 :: cs2) (ofInt num /ᶠ ofInt den))
      rw [OrderedField.left_distrib]
      congr 1
      · rw [OrderedField.mul_comm]
      · rw [fpow, fdiv, OrderedField.mul_assoc (ofInt den) (fpow (ofInt den) cs2.length),
            ← OrderedField.mul_assoc (fpow (ofInt den) cs2.length) (ofInt num *ᶠ finv (ofInt den)),
            OrderedField.mul_comm (fpow (ofInt den) cs2.length) (ofInt num *ᶠ finv (ofInt den)),
            OrderedField.mul_assoc (ofInt num *ᶠ finv (ofInt den)),
            ← OrderedField.mul_assoc (ofInt den) (ofInt num *ᶠ finv (ofInt den)),
            OrderedField.mul_comm (ofInt den) (ofInt num *ᶠ finv (ofInt den)),
            OrderedField.mul_assoc (ofInt num) (finv (ofInt den)) (ofInt den),
            inv_mul_cancel hdenF, mul_one]

theorem evalPoly_ne_zero_of_ratNum {p : List Int} {num den : Int}
    (hden : den ≠ 0) (hne : evalPolyRatNum p num den ≠ 0) :
    evalPoly p (ofInt num /ᶠ ofInt den : F) ≠ fzero := by
  intro hz
  have h := evalPolyRatNum_sound (F := F) p num den hden
  rw [hz, mul_zero] at h
  exact ofInt_ne_zero hne h

theorem ofInt_rat_lt {pa qa pb qb : Int} (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa) :
    (ofInt pa /ᶠ ofInt qa : F) <ᶠ ofInt pb /ᶠ ofInt qb := by
  have hqaF : (fzero : F) <ᶠ ofInt qa := ofInt_pos hqa
  have hqbF : (fzero : F) <ᶠ ofInt qb := ofInt_pos hqb
  rw [← sub_pos]
  have hdiff : (ofInt pb /ᶠ ofInt qb : F) -ᶠ ofInt pa /ᶠ ofInt qa =
      ofInt (pb * qa - pa * qb) *ᶠ (finv (ofInt qb) *ᶠ finv (ofInt qa)) := by
    simp only [fdiv, fsub]
    have h1 : (ofInt pb : F) *ᶠ finv (ofInt qb) =
        (ofInt pb *ᶠ ofInt qa) *ᶠ (finv (ofInt qb) *ᶠ finv (ofInt qa)) := by
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (ofInt qa),
          OrderedField.mul_comm (ofInt qa) (finv (ofInt qb)),
          OrderedField.mul_assoc (finv (ofInt qb)),
          OrderedField.mul_inv_cancel _ (ne_of_gt hqaF), mul_one]
    have h2 : (ofInt pa : F) *ᶠ finv (ofInt qa) =
        (ofInt pa *ᶠ ofInt qb) *ᶠ (finv (ofInt qb) *ᶠ finv (ofInt qa)) := by
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (ofInt qb),
          OrderedField.mul_inv_cancel _ (ne_of_gt hqbF), OrderedField.one_mul]
    rw [h1, h2, ← neg_mul, ← right_distrib, ← ofInt_mul, ← ofInt_mul, ← ofInt_neg, ← ofInt_add,
        ← Int.sub_eq_add_neg]
  rw [hdiff]
  exact OrderedField.mul_pos _ _ (ofInt_pos (by omega))
    (OrderedField.mul_pos _ _ (inv_pos hqbF) (inv_pos hqaF))

theorem evalPoly_mobius (pa qa pb qb : Int) (hqa : qa ≠ 0) (hqb : qb ≠ 0)
    (p : List Int) (y : F) (hy : fone +ᶠ y ≠ fzero) :
    evalPoly (mobiusPoly pa qa pb qb p) y =
      fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (p.length - 1) *ᶠ
        evalPoly p ((ofInt pa /ᶠ ofInt qa +ᶠ (ofInt pb /ᶠ ofInt qb) *ᶠ y) /ᶠ (fone +ᶠ y)) := by
  let x : F := (ofInt pa /ᶠ ofInt qa +ᶠ (ofInt pb /ᶠ ofInt qb) *ᶠ y) /ᶠ (fone +ᶠ y)
  have hqaF : (ofInt qa : F) ≠ fzero := ofInt_ne_zero hqa
  have hqbF : (ofInt qb : F) ≠ fzero := ofInt_ne_zero hqb
  have hlin : evalPoly [qa * qb, qa * qb] y = ofInt (qa * qb) *ᶠ (fone +ᶠ y) := by
    simp only [evalPoly, mul_zero, add_zero]
    rw [OrderedField.left_distrib, mul_one, OrderedField.mul_comm y (ofInt (qa * qb))]
  have hnum : evalPoly [pa * qb, pb * qa] y = ofInt (qa * qb) *ᶠ (fone +ᶠ y) *ᶠ x := by
    simp only [evalPoly, mul_zero, add_zero, x, fdiv]
    rw [OrderedField.mul_assoc (ofInt (qa * qb)) (fone +ᶠ y),
        OrderedField.mul_comm (fone +ᶠ y) ((ofInt pa *ᶠ finv (ofInt qa) +ᶠ ofInt pb *ᶠ finv (ofInt qb) *ᶠ y) *ᶠ finv (fone +ᶠ y)),
        OrderedField.mul_assoc _ (finv (fone +ᶠ y)) (fone +ᶠ y),
        inv_mul_cancel hy, mul_one, ofInt_mul, OrderedField.left_distrib]
    congr 1
    · rw [ofInt_mul, OrderedField.mul_assoc (ofInt qa) (ofInt qb),
          OrderedField.mul_comm (ofInt qb) (ofInt pa *ᶠ finv (ofInt qa)),
          ← OrderedField.mul_assoc (ofInt qa),
          OrderedField.mul_comm (ofInt qa) (ofInt pa *ᶠ finv (ofInt qa)),
          OrderedField.mul_assoc (ofInt pa) (finv (ofInt qa)) (ofInt qa),
          inv_mul_cancel hqaF, mul_one]
    · rw [ofInt_mul, ofInt_mul, OrderedField.mul_comm y (ofInt pb *ᶠ ofInt qa),
          OrderedField.mul_assoc (ofInt pb) (ofInt qa) y,
          OrderedField.mul_assoc (ofInt qa) (ofInt qb),
          ← OrderedField.mul_assoc (ofInt qb) (ofInt pb *ᶠ finv (ofInt qb)) y,
          OrderedField.mul_comm (ofInt qb) (ofInt pb *ᶠ finv (ofInt qb)),
          OrderedField.mul_assoc (ofInt pb) (finv (ofInt qb)) (ofInt qb),
          inv_mul_cancel hqbF, mul_one,
          ← OrderedField.mul_assoc (ofInt qa) (ofInt pb) y,
          OrderedField.mul_comm (ofInt qa) (ofInt pb), OrderedField.mul_assoc]
  induction p with
  | nil => simp only [mobiusPoly, evalPoly, mul_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [mobiusPoly, evalPoly, mul_zero, add_zero]; show ofInt c = fpow _ 0 *ᶠ ofInt c; rw [fpow, OrderedField.one_mul]
    | cons c2 cs2 =>
      simp only [mobiusPoly, evalPoly_add, evalPoly_scale, evalPoly_pow, evalPoly_mul,
                 hlin, hnum, ih]
      have h1 : (c2 :: cs2).length - 1 = cs2.length := by simp
      have h2 : (c :: c2 :: cs2).length - 1 = cs2.length + 1 := by simp
      have h3 : (c2 :: cs2).length = cs2.length + 1 := by simp
      rw [h1, h2, h3]
      change ofInt c *ᶠ fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1) +ᶠ
        (ofInt (qa * qb) *ᶠ (fone +ᶠ y) *ᶠ x) *ᶠ (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length *ᶠ evalPoly (c2 :: cs2) x) =
        fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1) *ᶠ (ofInt c +ᶠ x *ᶠ evalPoly (c2 :: cs2) x)
      rw [OrderedField.left_distrib (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1))]
      congr 1
      · rw [OrderedField.mul_comm]
      · rw [fpow, OrderedField.mul_assoc (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) x,
            OrderedField.mul_comm x (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length *ᶠ evalPoly (c2 :: cs2) x),
            OrderedField.mul_assoc (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length),
            OrderedField.mul_comm (evalPoly (c2 :: cs2) x) x,
            ← OrderedField.mul_assoc (ofInt (qa * qb) *ᶠ (fone +ᶠ y))]

theorem mobius_param_eq {a b x : F} (hab : a <ᶠ b) (hxb : x <ᶠ b) :
    let y := (x -ᶠ a) /ᶠ (b -ᶠ x)
    (fone +ᶠ y = (b -ᶠ a) /ᶠ (b -ᶠ x)) ∧
    ((a +ᶠ b *ᶠ y) /ᶠ (fone +ᶠ y) = x) := by
  intro y
  have hbx_pos : fzero <ᶠ b -ᶠ x := sub_pos.mpr hxb
  have hbx_ne : b -ᶠ x ≠ fzero := ne_of_gt hbx_pos
  have hba_pos : fzero <ᶠ b -ᶠ a := sub_pos.mpr hab
  have h1 : fone +ᶠ y = (b -ᶠ a) /ᶠ (b -ᶠ x) := by
    simp only [y, fdiv]
    rw [← OrderedField.mul_inv_cancel (b -ᶠ x) hbx_ne, ← right_distrib]
    congr 1; simp only [fsub]
    rw [OrderedField.add_assoc b (-ᶠx) (x +ᶠ -ᶠa),
        ← OrderedField.add_assoc (-ᶠx) x (-ᶠa),
        OrderedField.add_left_neg, OrderedField.zero_add]
  constructor
  · exact h1
  · have hnum : a +ᶠ b *ᶠ y = (x *ᶠ (b -ᶠ a)) /ᶠ (b -ᶠ x) := by
      simp only [y, fdiv]
      have ha_eq : a = (a *ᶠ (b -ᶠ x)) *ᶠ finv (b -ᶠ x) := by
        rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel (b -ᶠ x) hbx_ne, mul_one]
      have hstep : a +ᶠ b *ᶠ ((x -ᶠ a) *ᶠ finv (b -ᶠ x)) =
          (a *ᶠ (b -ᶠ x) +ᶠ b *ᶠ (x -ᶠ a)) *ᶠ finv (b -ᶠ x) := by
        rw [right_distrib, OrderedField.mul_assoc b (x -ᶠ a), ← ha_eq]
      rw [hstep]
      congr 1; simp only [fsub]
      rw [OrderedField.left_distrib a b (-ᶠx), OrderedField.left_distrib b x (-ᶠa),
          OrderedField.left_distrib x b (-ᶠa), mul_neg, mul_neg, mul_neg,
          OrderedField.mul_comm a b, OrderedField.mul_comm b x,
          OrderedField.add_assoc (b *ᶠ a) (-ᶠ(a *ᶠ x)),
          OrderedField.add_comm (x *ᶠ b) (-ᶠ(b *ᶠ a)),
          ← OrderedField.add_assoc (-ᶠ(a *ᶠ x)) (-ᶠ(b *ᶠ a)) (x *ᶠ b),
          OrderedField.add_comm (-ᶠ(a *ᶠ x)) (-ᶠ(b *ᶠ a)),
          OrderedField.add_assoc (-ᶠ(b *ᶠ a)) (-ᶠ(a *ᶠ x)) (x *ᶠ b),
          ← OrderedField.add_assoc (b *ᶠ a) (-ᶠ(b *ᶠ a)),
          add_right_neg, OrderedField.zero_add,
          OrderedField.add_comm (-ᶠ(a *ᶠ x)) (x *ᶠ b),
          OrderedField.mul_comm a x]
    rw [hnum, h1]
    have h1_pos : fzero <ᶠ (b -ᶠ a) /ᶠ (b -ᶠ x) :=
      OrderedField.mul_pos _ _ hba_pos (inv_pos hbx_pos)
    have h1_ne : (b -ᶠ a) /ᶠ (b -ᶠ x) ≠ fzero := ne_of_gt h1_pos
    simp only [fdiv] at h1_ne ⊢
    rw [OrderedField.mul_assoc x (b -ᶠ a) (finv (b -ᶠ x)),
        OrderedField.mul_assoc x ((b -ᶠ a) *ᶠ finv (b -ᶠ x)) (finv ((b -ᶠ a) *ᶠ finv (b -ᶠ x))),
        OrderedField.mul_inv_cancel _ h1_ne, mul_one]

theorem mobius_param_strict_mono {a b x₁ x₂ : F} (hab : a <ᶠ b)
    (hx12 : x₁ <ᶠ x₂) (hx2b : x₂ <ᶠ b) :
    (x₁ -ᶠ a) /ᶠ (b -ᶠ x₁) <ᶠ (x₂ -ᶠ a) /ᶠ (b -ᶠ x₂) := by
  have hx1b : x₁ <ᶠ b := OrderedField.lt_trans _ _ _ hx12 hx2b
  have hd1 : fzero <ᶠ b -ᶠ x₁ := sub_pos.mpr hx1b
  have hd2 : fzero <ᶠ b -ᶠ x₂ := sub_pos.mpr hx2b
  have hba : fzero <ᶠ b -ᶠ a := sub_pos.mpr hab
  have hdx : fzero <ᶠ x₂ -ᶠ x₁ := sub_pos.mpr hx12
  rw [← sub_pos]
  have hdiff : (x₂ -ᶠ a) /ᶠ (b -ᶠ x₂) -ᶠ (x₁ -ᶠ a) /ᶠ (b -ᶠ x₁) =
      ((x₂ -ᶠ x₁) *ᶠ (b -ᶠ a)) *ᶠ (finv (b -ᶠ x₂) *ᶠ finv (b -ᶠ x₁)) := by
    have h1 : (x₂ -ᶠ a) /ᶠ (b -ᶠ x₂) =
        ((x₂ -ᶠ a) *ᶠ (b -ᶠ x₁)) *ᶠ (finv (b -ᶠ x₂) *ᶠ finv (b -ᶠ x₁)) := by
      simp only [fdiv]
      rw [OrderedField.mul_assoc (x₂ -ᶠ a) (b -ᶠ x₁),
          ← OrderedField.mul_assoc (b -ᶠ x₁) (finv (b -ᶠ x₂)),
          OrderedField.mul_comm (b -ᶠ x₁) (finv (b -ᶠ x₂)),
          OrderedField.mul_assoc (finv (b -ᶠ x₂)) (b -ᶠ x₁),
          OrderedField.mul_inv_cancel _ (ne_of_gt hd1), mul_one]
    have h2 : (x₁ -ᶠ a) /ᶠ (b -ᶠ x₁) =
        ((x₁ -ᶠ a) *ᶠ (b -ᶠ x₂)) *ᶠ (finv (b -ᶠ x₂) *ᶠ finv (b -ᶠ x₁)) := by
      simp only [fdiv]
      rw [OrderedField.mul_assoc (x₁ -ᶠ a) (b -ᶠ x₂),
          ← OrderedField.mul_assoc (b -ᶠ x₂) (finv (b -ᶠ x₂)),
          OrderedField.mul_inv_cancel _ (ne_of_gt hd2), OrderedField.one_mul]
    rw [h1, h2, fsub, ← neg_mul, ← right_distrib]
    congr 1; simp only [fsub]
    rw [right_distrib x₂ (-ᶠa) (b +ᶠ -ᶠx₁), right_distrib x₁ (-ᶠa) (b +ᶠ -ᶠx₂),
        OrderedField.left_distrib x₂ b (-ᶠx₁), OrderedField.left_distrib (-ᶠa) b (-ᶠx₁),
        OrderedField.left_distrib x₁ b (-ᶠx₂), OrderedField.left_distrib (-ᶠa) b (-ᶠx₂),
        right_distrib x₂ (-ᶠx₁) (b +ᶠ -ᶠa), OrderedField.left_distrib x₂ b (-ᶠa),
        OrderedField.left_distrib (-ᶠx₁) b (-ᶠa),
        mul_neg, mul_neg, mul_neg, mul_neg, mul_neg, neg_mul, neg_mul, neg_mul, neg_mul,
        neg_mul_neg, neg_neg, neg_neg,
        neg_add, neg_add, neg_add, neg_neg, neg_neg,
        OrderedField.mul_comm x₁ x₂, OrderedField.mul_comm a x₁, OrderedField.mul_comm a x₂]
    have cancel : ∀ p q r s t : F,
        ((p +ᶠ -ᶠq) +ᶠ (-ᶠr +ᶠ s)) +ᶠ ((-ᶠt +ᶠ q) +ᶠ (r +ᶠ -ᶠ(a *ᶠ x₂))) =
          (p +ᶠ -ᶠ(a *ᶠ x₂)) +ᶠ (-ᶠt +ᶠ s) := by
      intro p q r s t
      have step1 : (p +ᶠ -ᶠq) +ᶠ (-ᶠr +ᶠ s) = (p +ᶠ s) +ᶠ (-ᶠq +ᶠ -ᶠr) := by
        rw [OrderedField.add_assoc p (-ᶠq), ← OrderedField.add_assoc (-ᶠq) (-ᶠr) s,
            OrderedField.add_comm (-ᶠq +ᶠ -ᶠr) s, ← OrderedField.add_assoc p s]
      have step2 : (-ᶠt +ᶠ q) +ᶠ (r +ᶠ -ᶠ(a *ᶠ x₂)) = (-ᶠt +ᶠ -ᶠ(a *ᶠ x₂)) +ᶠ (q +ᶠ r) := by
        rw [OrderedField.add_assoc (-ᶠt) q, OrderedField.add_comm r (-ᶠ(a *ᶠ x₂)),
            ← OrderedField.add_assoc q (-ᶠ(a *ᶠ x₂)) r,
            OrderedField.add_comm q (-ᶠ(a *ᶠ x₂)),
            OrderedField.add_assoc (-ᶠ(a *ᶠ x₂)) q r, ← OrderedField.add_assoc (-ᶠt)]
      rw [step1, step2, OrderedField.add_assoc (p +ᶠ s),
          ← OrderedField.add_assoc (-ᶠq +ᶠ -ᶠr) (-ᶠt +ᶠ -ᶠ(a *ᶠ x₂)) (q +ᶠ r),
          OrderedField.add_comm (-ᶠq +ᶠ -ᶠr) (-ᶠt +ᶠ -ᶠ(a *ᶠ x₂)),
          OrderedField.add_assoc (-ᶠt +ᶠ -ᶠ(a *ᶠ x₂)) (-ᶠq +ᶠ -ᶠr) (q +ᶠ r),
          ← neg_add q r, OrderedField.add_left_neg, add_zero,
          OrderedField.add_assoc p s, OrderedField.add_comm (-ᶠt) (-ᶠ(a *ᶠ x₂)),
          ← OrderedField.add_assoc s (-ᶠ(a *ᶠ x₂)) (-ᶠt),
          OrderedField.add_comm s (-ᶠ(a *ᶠ x₂)),
          OrderedField.add_assoc (-ᶠ(a *ᶠ x₂)) s (-ᶠt),
          ← OrderedField.add_assoc p (-ᶠ(a *ᶠ x₂)),
          OrderedField.add_comm s (-ᶠt)]
    have hcomm := cancel (x₂ *ᶠ b) (x₂ *ᶠ x₁) (a *ᶠ b) (a *ᶠ x₁) (x₁ *ᶠ b)
    rw [OrderedField.mul_comm x₂ a, OrderedField.mul_comm x₁ a]
    exact hcomm
  rw [hdiff]
  exact OrderedField.mul_pos _ _ (OrderedField.mul_pos _ _ hdx hba)
    (OrderedField.mul_pos _ _ (inv_pos hd2) (inv_pos hd1))

theorem evalPoly_nonneg_of_all_nonneg (q : List Int) (hq : q.all (fun v => v ≥ 0) = true)
    (y : F) (hy : fzero ≤ᶠ y) : fzero ≤ᶠ evalPoly q y := by
  induction q with
  | nil => exact le_refl fzero
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    simp only [evalPoly]
    have h1 : (fzero : F) ≤ᶠ ofInt a := ofInt_nonneg hq.1
    have h2 : (fzero : F) ≤ᶠ y *ᶠ evalPoly as y := mul_nonneg hy (ih hq.2)
    have h3 := add_le_add h1 h2
    rw [add_zero] at h3; exact h3

theorem evalPoly_pos_of_all_nonneg_pos (q : List Int) (hq : checkAllNonnegPos q = true)
    (y : F) (hy : fzero ≤ᶠ y) : fzero <ᶠ evalPoly q y := by
  cases q with
  | nil => simp [checkAllNonnegPos] at hq
  | cons a as =>
    simp only [checkAllNonnegPos, Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at hq
    simp only [evalPoly]
    have h1 : (fzero : F) <ᶠ ofInt a := ofInt_pos hq.1.1
    have h2 : (fzero : F) ≤ᶠ y *ᶠ evalPoly as y := mul_nonneg hy (evalPoly_nonneg_of_all_nonneg as hq.1.2.2 y hy)
    have hzero : (fzero : F) +ᶠ (y *ᶠ evalPoly as y) = y *ᶠ evalPoly as y := OrderedField.zero_add _
    exact lt_of_le_of_lt (hzero.symm ▸ h2) (add_lt_add_right h1 (y *ᶠ evalPoly as y))

theorem evalPoly_neg_of_all_nonpos_neg (q : List Int) (hq : checkAllNonposNeg q = true)
    (y : F) (hy : fzero ≤ᶠ y) : evalPoly q y <ᶠ fzero := by
  have hpos : checkAllNonnegPos (polyScale (-1) q) = true := by
    cases q with
    | nil => simp [checkAllNonposNeg] at hq
    | cons a as =>
      simp only [checkAllNonposNeg, Bool.and_eq_true, decide_eq_true_eq] at hq
      simp only [polyScale, checkAllNonnegPos, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have hall : ∀ l : List Int, l.all (fun v => decide (v ≤ 0)) = true →
            (polyScale (-1) l).all (fun v => decide (v ≥ 0)) = true := by
          intro l hl
          induction l with
          | nil => rfl
          | cons b bs ih =>
            simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
            simp only [polyScale, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, ih hl.2⟩
        exact hall (a :: as) hq.1.2
      · have hlast : ∀ (b : Int) (bs : List Int),
            (polyScale (-1) (b :: bs)).getLast (List.cons_ne_nil _ _) =
              (-1) * (b :: bs).getLast (List.cons_ne_nil _ _) := by
          intro b bs
          induction bs generalizing b with
          | nil => rfl
          | cons c cs ih => exact ih c
        have hlast' := hlast a as; simp only [polyScale] at hlast'; rw [hlast']; omega
  have h := evalPoly_pos_of_all_nonneg_pos (polyScale (-1) q) hpos y hy
  rw [evalPoly_scale, ofInt_neg,
      show (ofInt 1 : F) = fone from by simp [ofInt, ofNat, OrderedField.zero_add],
      neg_mul, OrderedField.one_mul] at h
  exact neg_pos.mp h

/-- Zero-root Möbius–Descartes theorem over any OrderedField F. -/
theorem mobius_no_roots (p : List Int) (pa qa pb qb : Int)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : checkAllNonnegPos (mobiusPoly pa qa pb qb p) = true ∨
             checkAllNonposNeg (mobiusPoly pa qa pb qb p) = true)
    (hb_ne : evalPolyRatNum p pb qb ≠ 0)
    (x : F) (hlo : ofInt pa /ᶠ ofInt qa ≤ᶠ x) (hhi : x ≤ᶠ ofInt pb /ᶠ ofInt qb) :
    evalPoly p x ≠ fzero := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  rcases hhi with hxb | rfl
  · have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
    let y : F := (x -ᶠ a) /ᶠ (b -ᶠ x)
    have hbx_pos : fzero <ᶠ b -ᶠ x := sub_pos.mpr hxb
    have hy_nonneg : fzero ≤ᶠ y := by
      rcases hlo with hax | rfl
      · exact Or.inl (OrderedField.mul_pos _ _ (sub_pos.mpr hax) (inv_pos hbx_pos))
      · rw [show y = fzero from by simp only [y, a, sub_self, fdiv, zero_mul]]
        exact le_refl fzero
    have h1y_pos : fzero <ᶠ fone +ᶠ y :=
      lt_of_lt_of_le (by rw [add_zero]; exact zero_lt_one) (add_le_add (le_refl fone) hy_nonneg)
    have hparam := mobius_param_eq habF hxb
    have hmob := evalPoly_mobius pa qa pb qb (by omega) (by omega) p y (ne_of_gt h1y_pos)
    rw [hparam.2] at hmob
    intro hzero
    rw [hzero, mul_zero] at hmob
    rcases hcert with hpos | hneg
    · have hgt := evalPoly_pos_of_all_nonneg_pos _ hpos y hy_nonneg
      rw [hmob] at hgt; exact OrderedField.lt_irrefl fzero hgt
    · have hlt := evalPoly_neg_of_all_nonpos_neg _ hneg y hy_nonneg
      rw [hmob] at hlt; exact OrderedField.lt_irrefl fzero hlt
  · exact evalPoly_ne_zero_of_ratNum (by omega) hb_ne

-- Zero-division cross-multiplication lemmas for 1 sign variation!
private theorem poly_nonpos_cross_le (l : List Int) (hl : l.all (fun v => v ≤ 0) = true)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    ∀ k : Nat, l.length ≤ k + 1 →
      fpow y₂ k *ᶠ evalPoly l y₁ ≤ᶠ fpow y₁ k *ᶠ evalPoly l y₂ := by
  induction l with
  | nil => intro k _; simp only [evalPoly, mul_zero]; exact le_refl fzero
  | cons a as ih =>
    intro k hk
    have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    cases k with
    | zero =>
      cases as with
      | nil => simp only [evalPoly, mul_zero, add_zero, fpow, OrderedField.one_mul]; exact le_refl _
      | cons _ _ => simp at hk
    | succ k' =>
      have hk' : as.length ≤ k' + 1 := by simp at hk; omega
      simp only [evalPoly, OrderedField.left_distrib]
      have h1 : fpow y₂ (k' + 1) *ᶠ ofInt a ≤ᶠ fpow y₁ (k' + 1) *ᶠ ofInt a := by
        have hpow := fpow_lt_fpow_of_lt hy1 hy12 (k' + 1) (Nat.succ_pos k')
        have hna : (fzero : F) ≤ᶠ -ᶠ(ofInt a : F) := by
          rw [← ofInt_neg]; exact ofInt_nonneg (by omega)
        have hle := mul_le_mul_of_nonneg_right (Or.inl hpow) hna
        rw [mul_neg, mul_neg] at hle
        have hle' := neg_le_neg hle
        rw [neg_neg, neg_neg] at hle'; exact hle'
      have h2 : fpow y₂ (k' + 1) *ᶠ (y₁ *ᶠ evalPoly as y₁) ≤ᶠ
                fpow y₁ (k' + 1) *ᶠ (y₂ *ᶠ evalPoly as y₂) := by
        have heq1 : fpow y₂ (k' + 1) *ᶠ (y₁ *ᶠ evalPoly as y₁) =
            (y₁ *ᶠ y₂) *ᶠ (fpow y₂ k' *ᶠ evalPoly as y₁) := by
          simp only [fpow]
          rw [OrderedField.mul_assoc y₂ (fpow y₂ k'),
              ← OrderedField.mul_assoc (fpow y₂ k') y₁,
              OrderedField.mul_comm (fpow y₂ k') y₁,
              OrderedField.mul_assoc y₁ (fpow y₂ k'),
              ← OrderedField.mul_assoc y₂ y₁, OrderedField.mul_comm y₂ y₁]
        have heq2 : fpow y₁ (k' + 1) *ᶠ (y₂ *ᶠ evalPoly as y₂) =
            (y₁ *ᶠ y₂) *ᶠ (fpow y₁ k' *ᶠ evalPoly as y₂) := by
          simp only [fpow]
          rw [OrderedField.mul_assoc y₁ (fpow y₁ k'),
              ← OrderedField.mul_assoc (fpow y₁ k') y₂,
              OrderedField.mul_comm (fpow y₁ k') y₂,
              OrderedField.mul_assoc y₂ (fpow y₁ k'),
              ← OrderedField.mul_assoc y₁ y₂]
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (ih hl.2 k' hk') (Or.inl (OrderedField.mul_pos _ _ hy1 hy2))
      exact add_le_add h1 h2

private theorem poly_nonneg_poslast_strict_lt (l : List Int) (hl : l.all (fun v => v ≥ 0) = true)
    (hne : l ≠ []) (hlast : l.getLast hne > 0)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    y₁ *ᶠ evalPoly l y₁ <ᶠ y₂ *ᶠ evalPoly l y₂ := by
  have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    cases as with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp only [evalPoly, mul_zero, add_zero]
      exact mul_lt_mul_of_pos_right hy12 (ofInt_pos hlast)
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hlast' : (b :: bs).getLast hne' > 0 := by simpa using hlast
      have ih_lt := ih hl.2 hne' hlast'
      change y₁ *ᶠ (ofInt a +ᶠ y₁ *ᶠ evalPoly (b :: bs) y₁) <ᶠ y₂ *ᶠ (ofInt a +ᶠ y₂ *ᶠ evalPoly (b :: bs) y₂)
      rw [OrderedField.left_distrib, OrderedField.left_distrib]
      have h1 : y₁ *ᶠ ofInt a ≤ᶠ y₂ *ᶠ ofInt a :=
        mul_le_mul_of_nonneg_right (Or.inl hy12) (ofInt_nonneg hl.1)
      have h2a := mul_le_mul_of_nonneg_right (Or.inl hy12)
        (mul_nonneg (Or.inl hy1) (evalPoly_nonneg_of_all_nonneg (b :: bs) hl.2 y₁ (Or.inl hy1)))
      have h2b := mul_lt_mul_of_pos_left ih_lt hy2
      have h2 : y₁ *ᶠ (y₁ *ᶠ evalPoly (b :: bs) y₁) <ᶠ y₂ *ᶠ (y₂ *ᶠ evalPoly (b :: bs) y₂) :=
        lt_of_le_of_lt h2a h2b
      exact lt_of_le_of_lt (add_le_add h1 (le_refl _)) (OrderedField.add_lt_add_left _ _ _ h2)

private theorem one_var_neg_to_pos_cross_lt (q : List Int) (r : Nat)
    (hq : checkOneVarNegToPos q r = true)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    fpow y₂ r *ᶠ evalPoly q y₁ <ᶠ fpow y₁ r *ᶠ evalPoly q y₂ := by
  cases q with
  | nil => simp [checkOneVarNegToPos] at hq
  | cons c cs =>
    simp only [checkOneVarNegToPos, Bool.and_eq_true, decide_eq_true_eq] at hq
    rcases hq with ⟨⟨⟨⟨hc, hr⟩, hlast⟩, htake⟩, hdrop⟩
    have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
    have hsplit : c :: cs = (c :: cs).take (r + 1) ++ (c :: cs).drop (r + 1) :=
      (List.take_append_drop (r + 1) (c :: cs)).symm
    have hlen_take : ((c :: cs).take (r + 1)).length = r + 1 := by
      rw [List.length_take]; simp; omega
    have hdrop_ne : (c :: cs).drop (r + 1) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_drop] at hlen; simp at hlen; omega
    have hdrop_last : ((c :: cs).drop (r + 1)).getLast hdrop_ne > 0 := by
      have hgl : ((c :: cs).take (r + 1) ++ (c :: cs).drop (r + 1)).getLast
          (by rw [← hsplit]; exact List.cons_ne_nil c cs) =
          ((c :: cs).drop (r + 1)).getLast hdrop_ne :=
        List.getLast_append_of_ne_nil _ hdrop_ne
      have hgl2 : (c :: cs).getLast (List.cons_ne_nil c cs) = ((c :: cs).drop (r + 1)).getLast hdrop_ne := by
        simpa [← hsplit] using hgl
      rw [← hgl2]; exact hlast
    rw [hsplit, evalPoly_append, evalPoly_append, hlen_take,
        OrderedField.left_distrib, OrderedField.left_distrib]
    have hA := poly_nonpos_cross_le ((c :: cs).take (r + 1)) htake y₁ y₂ hy1 hy12 r (by omega)
    have hB_lt := poly_nonneg_poslast_strict_lt ((c :: cs).drop (r + 1)) hdrop hdrop_ne hdrop_last y₁ y₂ hy1 hy12
    have hB : fpow y₂ r *ᶠ (fpow y₁ (r + 1) *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₁) <ᶠ
              fpow y₁ r *ᶠ (fpow y₂ (r + 1) *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₂) := by
      have heq1 : fpow y₂ r *ᶠ (fpow y₁ (r + 1) *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₁) =
          (fpow y₁ r *ᶠ fpow y₂ r) *ᶠ (y₁ *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₁) := by
        simp only [fpow]
        rw [OrderedField.mul_comm (fpow y₁ r) (fpow y₂ r),
            OrderedField.mul_assoc (fpow y₂ r) (fpow y₁ r),
            ← OrderedField.mul_assoc (fpow y₁ r) y₁, OrderedField.mul_comm (fpow y₁ r) y₁,
            OrderedField.mul_assoc y₁ (fpow y₁ r)]
      have heq2 : fpow y₁ r *ᶠ (fpow y₂ (r + 1) *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₂) =
          (fpow y₁ r *ᶠ fpow y₂ r) *ᶠ (y₂ *ᶠ evalPoly ((c :: cs).drop (r + 1)) y₂) := by
        simp only [fpow]
        rw [OrderedField.mul_assoc (fpow y₁ r) (fpow y₂ r),
            ← OrderedField.mul_assoc (fpow y₂ r) y₂, OrderedField.mul_comm (fpow y₂ r) y₂,
            OrderedField.mul_assoc y₂ (fpow y₂ r)]
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left hB_lt
        (OrderedField.mul_pos _ _ (fpow_pos hy1 r) (fpow_pos hy2 r))
    exact lt_of_le_of_lt (add_le_add hA (le_refl _)) (OrderedField.add_lt_add_left _ _ _ hB)

/-- At-most-one-root Möbius–Descartes uniqueness theorem over any OrderedField F! -/
theorem mobius_at_most_one_root (p : List Int) (pa qa pb qb : Int) (r : Nat)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : checkOneVarNegToPos (mobiusPoly pa qa pb qb p) r = true ∨
             checkOneVarPosToNeg (mobiusPoly pa qa pb qb p) r = true)
    (ha_ne : evalPolyRatNum p pa qa ≠ 0)
    (hb_ne : evalPolyRatNum p pb qb ≠ 0)
    (x₁ x₂ : F)
    (h1lo : ofInt pa /ᶠ ofInt qa ≤ᶠ x₁) (h1hi : x₁ ≤ᶠ ofInt pb /ᶠ ofInt qb)
    (h2lo : ofInt pa /ᶠ ofInt qa ≤ᶠ x₂) (h2hi : x₂ ≤ᶠ ofInt pb /ᶠ ofInt qb)
    (hz1 : evalPoly p x₁ = fzero) (hz2 : evalPoly p x₂ = fzero) :
    x₁ = x₂ := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  have h1a : a <ᶠ x₁ := h1lo.resolve_right (fun h => evalPoly_ne_zero_of_ratNum (by omega) ha_ne (h ▸ hz1))
  have h1b : x₁ <ᶠ b := h1hi.resolve_right (fun h => evalPoly_ne_zero_of_ratNum (by omega) hb_ne (h ▸ hz1))
  have h2a : a <ᶠ x₂ := h2lo.resolve_right (fun h => evalPoly_ne_zero_of_ratNum (by omega) ha_ne (h ▸ hz2))
  have h2b : x₂ <ᶠ b := h2hi.resolve_right (fun h => evalPoly_ne_zero_of_ratNum (by omega) hb_ne (h ▸ hz2))
  have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
  suffices hno : ∀ u v : F, a <ᶠ u → u <ᶠ v → v <ᶠ b → evalPoly p u = fzero → evalPoly p v = fzero → False by
    rcases OrderedField.lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · exact absurd (hno x₁ x₂ h1a hlt h2b hz1 hz2) id
    · exact heq
    · exact absurd (hno x₂ x₁ h2a hgt h1b hz2 hz1) id
  intro u v hau huv hvb hzu hzv
  have hub : u <ᶠ b := OrderedField.lt_trans _ _ _ huv hvb
  let y₁ : F := (u -ᶠ a) /ᶠ (b -ᶠ u)
  let y₂ : F := (v -ᶠ a) /ᶠ (b -ᶠ v)
  have hy1 : fzero <ᶠ y₁ := OrderedField.mul_pos _ _ (sub_pos.mpr hau) (inv_pos (sub_pos.mpr hub))
  have hy2 : fzero <ᶠ y₂ := OrderedField.mul_pos _ _ (sub_pos.mpr (OrderedField.lt_trans _ _ _ hau huv)) (inv_pos (sub_pos.mpr hvb))
  have hy12 : y₁ <ᶠ y₂ := mobius_param_strict_mono habF huv hvb
  have h1y1 : fzero <ᶠ fone +ᶠ y₁ := by
    have h := add_lt_add zero_lt_one hy1; rw [add_zero] at h; exact h
  have h1y2 : fzero <ᶠ fone +ᶠ y₂ := by
    have h := add_lt_add zero_lt_one hy2; rw [add_zero] at h; exact h
  have hq1 : evalPoly (mobiusPoly pa qa pb qb p) y₁ = fzero := by
    rw [evalPoly_mobius pa qa pb qb (by omega) (by omega) p y₁ (ne_of_gt h1y1),
        (mobius_param_eq habF hub).2, hzu, mul_zero]
  have hq2 : evalPoly (mobiusPoly pa qa pb qb p) y₂ = fzero := by
    rw [evalPoly_mobius pa qa pb qb (by omega) (by omega) p y₂ (ne_of_gt h1y2),
        (mobius_param_eq habF hvb).2, hzv, mul_zero]
  rcases hcert with hnp | hpn
  · have hlt := one_var_neg_to_pos_cross_lt _ r hnp y₁ y₂ hy1 hy12
    rw [hq1, hq2, mul_zero, mul_zero] at hlt
    exact OrderedField.lt_irrefl fzero hlt
  · have hlt := one_var_neg_to_pos_cross_lt _ r hpn y₁ y₂ hy1 hy12
    rw [evalPoly_scale, evalPoly_scale, hq1, hq2, mul_zero, mul_zero, mul_zero] at hlt
    exact OrderedField.lt_irrefl fzero hlt

-- ============================================================================
-- 5. Dense bivariate Bézout elimination & centered-Taylor box soundness
-- ============================================================================

theorem evalBivarD_add (p q : Bivar) (s t : F) :
    evalBivarD (bivarAdd p q) s t = evalBivarD p s t +ᶠ evalBivarD q s t := by
  induction p generalizing q with
  | nil => simp only [bivarAdd, evalBivarD, OrderedField.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp only [bivarAdd, evalBivarD, add_zero]
    | cons b bs =>
      simp only [bivarAdd, evalBivarD, evalPoly_add, ih bs, OrderedField.left_distrib]
      rw [OrderedField.add_assoc (evalPoly a s), ← OrderedField.add_assoc (evalPoly b s),
          OrderedField.add_comm (evalPoly b s) (t *ᶠ evalBivarD as s t),
          OrderedField.add_assoc (t *ᶠ evalBivarD as s t), ← OrderedField.add_assoc (evalPoly a s)]

theorem evalBivarD_scalePoly (c : List Int) (p : Bivar) (s t : F) :
    evalBivarD (bivarScalePoly c p) s t = evalPoly c s *ᶠ evalBivarD p s t := by
  induction p with
  | nil => simp only [bivarScalePoly, evalBivarD, mul_zero]
  | cons a as ih =>
    simp only [bivarScalePoly, evalBivarD, evalPoly_mul, ih, OrderedField.left_distrib]
    congr 1
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm t (evalPoly c s), OrderedField.mul_assoc]

theorem evalBivarD_mul (p q : Bivar) (s t : F) :
    evalBivarD (bivarMul p q) s t = evalBivarD p s t *ᶠ evalBivarD q s t := by
  induction p with
  | nil => simp only [bivarMul, evalBivarD, zero_mul]
  | cons a as ih =>
    simp only [bivarMul, evalBivarD_add, evalBivarD_scalePoly, evalBivarD, evalPoly,
               OrderedField.zero_add, ih, right_distrib, OrderedField.mul_assoc]

theorem evalBivarD_scaleInt (c : Int) (p : Bivar) (s t : F) :
    evalBivarD (bivarScaleInt c p) s t = ofInt c *ᶠ evalBivarD p s t := by
  induction p with
  | nil => simp only [bivarScaleInt, evalBivarD, mul_zero]
  | cons a as ih =>
    simp only [bivarScaleInt, evalBivarD, evalPoly_scale, ih, OrderedField.left_distrib]
    congr 1
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm t (ofInt c), OrderedField.mul_assoc]

theorem evalBivarD_trim (p : Bivar) (s t : F) :
    evalBivarD (bivarTrim p) s t = evalBivarD p s t := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [bivarTrim]
    by_cases h : (bivarTrim as).isEmpty && (polyTrim a).isEmpty
    · simp only [h, ↓reduceIte]
      have h1 : (bivarTrim as).isEmpty = true := (Bool.and_eq_true _ _).mp h |>.1
      have h2 : (polyTrim a).isEmpty = true := (Bool.and_eq_true _ _).mp h |>.2
      have hnil1 : bivarTrim as = [] := List.isEmpty_iff.mp h1
      have hnil2 : polyTrim a = [] := List.isEmpty_iff.mp h2
      rw [hnil1] at ih
      have ha0 : evalPoly a s = fzero := by rw [← evalPoly_trim a s, hnil2]; rfl
      simp only [evalBivarD] at ih ⊢
      rw [← ih, ha0, mul_zero, add_zero]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalBivarD, evalPoly_trim, ih]

/-- Exact Bézout elimination in s: if bivarTrim(A*G + B*H) = bivarTrim([D]),
    then G(s,t) = 0 ∧ H(s,t) = 0 → D(s) = 0! -/
theorem bivar_bezout_elim_s {A B G H : Bivar} {D : List Int}
    (hid : bivarTrim (bivarAdd (bivarMul A G) (bivarMul B H)) = bivarTrim [D])
    (s t : F) (hG : evalBivarD G s t = fzero) (hH : evalBivarD H s t = fzero) :
    evalPoly D s = fzero := by
  have h1 : evalBivarD (bivarAdd (bivarMul A G) (bivarMul B H)) s t = evalBivarD [D] s t := by
    rw [← evalBivarD_trim, hid, evalBivarD_trim]
  rw [evalBivarD_add, evalBivarD_mul, evalBivarD_mul, hG, hH, mul_zero, mul_zero, add_zero] at h1
  simp only [evalBivarD, mul_zero, add_zero] at h1
  exact h1.symm

/-- Exact Bézout elimination in t: if bivarTrim(A*G + B*H) = bivarTrim(D.map (fun c => [c])),
    then G(s,t) = 0 ∧ H(s,t) = 0 → D(t) = 0! -/
theorem evalBivarD_of_univar_t (D : List Int) (s t : F) :
    evalBivarD (D.map (fun c => [c])) s t = evalPoly D t := by
  induction D with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map, evalBivarD, evalPoly, mul_zero, add_zero, ih]

theorem bivar_bezout_elim_t {A B G H : Bivar} {D : List Int}
    (hid : bivarTrim (bivarAdd (bivarMul A G) (bivarMul B H)) = bivarTrim (D.map (fun c => [c])))
    (s t : F) (hG : evalBivarD G s t = fzero) (hH : evalBivarD H s t = fzero) :
    evalPoly D t = fzero := by
  have h1 : evalBivarD (bivarAdd (bivarMul A G) (bivarMul B H)) s t =
      evalBivarD (D.map (fun c => [c])) s t := by
    rw [← evalBivarD_trim, hid, evalBivarD_trim]
  rw [evalBivarD_add, evalBivarD_mul, evalBivarD_mul, hG, hH, mul_zero, mul_zero, add_zero,
      evalBivarD_of_univar_t] at h1
  exact h1.symm

-- Centered-Taylor box non-vanishing soundness!
theorem shiftPolyAux_sound (ps0 phs qs : Int) (hqs : qs ≠ 0) (u : F) :
    ∀ (d : Nat) (row : List Int), row.length - 1 ≤ d →
      evalPoly (shiftPolyAux ps0 phs qs d row) u =
        fpow (ofInt qs) d *ᶠ evalPoly row ((ofInt ps0 +ᶠ ofInt phs *ᶠ u) /ᶠ ofInt qs) := by
  intro d
  have hqsF : (ofInt qs : F) ≠ fzero := ofInt_ne_zero hqs
  induction d with
  | zero =>
    intro row hlen
    cases row with
    | nil => simp [shiftPolyAux, evalPoly, mul_zero]
    | cons c cs =>
      cases cs with
      | nil => simp [shiftPolyAux, evalPoly, fpow, mul_zero, add_zero, OrderedField.one_mul]
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro row hlen
    cases row with
    | nil => simp [shiftPolyAux, evalPoly, mul_zero]
    | cons c cs =>
      have hlen' : cs.length - 1 ≤ d := by simp at hlen; omega
      simp only [shiftPolyAux, evalPoly_add, evalPoly_scale, evalPoly_mul, ih cs hlen']
      have h1 : evalPoly [1] u = fone := by
        simp [evalPoly, mul_zero, add_zero, ofInt, ofNat, OrderedField.zero_add]
      have hlin : evalPoly [ps0, phs] u = ofInt qs *ᶠ ((ofInt ps0 +ᶠ ofInt phs *ᶠ u) /ᶠ ofInt qs) := by
        simp only [evalPoly, mul_zero, add_zero, fdiv]
        rw [OrderedField.mul_comm u (ofInt phs), OrderedField.mul_comm (ofInt qs),
            OrderedField.mul_assoc _ (finv (ofInt qs)) (ofInt qs), inv_mul_cancel hqsF, mul_one]
      rw [h1, mul_one, hlin, ofInt_mul, ofInt_pow]
      simp only [evalPoly, fpow, OrderedField.left_distrib]
      congr 1
      · rw [OrderedField.mul_comm (ofInt c)]
      · rw [OrderedField.mul_assoc (ofInt qs),
            OrderedField.mul_comm ((ofInt ps0 +ᶠ ofInt phs *ᶠ u) /ᶠ ofInt qs) (fpow (ofInt qs) d *ᶠ _),
            OrderedField.mul_assoc (fpow (ofInt qs) d),
            OrderedField.mul_comm (evalPoly cs ((ofInt ps0 +ᶠ ofInt phs *ᶠ u) /ᶠ ofInt qs)),
            ← OrderedField.mul_assoc (ofInt qs)]

private theorem bivarMaxDegS_ge : ∀ (p : Bivar) (acc : Nat),
    acc ≤ p.foldl (fun a row => Nat.max a (row.length - 1)) acc := by
  intro p
  induction p with
  | nil => intro acc; exact Nat.le_refl acc
  | cons row rows ih =>
    intro acc
    exact Nat.le_trans (Nat.le_max_left acc (row.length - 1)) (ih (Nat.max acc (row.length - 1)))

private theorem bivarMaxDegS_row (p : Bivar) (acc : Nat) :
    ∀ row ∈ p, row.length - 1 ≤ p.foldl (fun a r => Nat.max a (r.length - 1)) acc := by
  induction p generalizing acc with
  | nil => intro _ h; cases h
  | cons r rs ih =>
    intro row hmem
    cases hmem with
    | head =>
      exact Nat.le_trans (Nat.le_max_right acc (r.length - 1)) (bivarMaxDegS_ge rs _)
    | tail _ htl => exact ih (Nat.max acc (r.length - 1)) row htl

private theorem shiftBivarRows_sound (ps0 phs qs : Int) (hqs : qs ≠ 0) (ds : Nat)
    (p : Bivar) (hds : ∀ row ∈ p, row.length - 1 ≤ ds) (u t : F) :
    evalBivarD (shiftBivarRows ps0 phs qs ds p) u t =
      fpow (ofInt qs) ds *ᶠ evalBivarD p ((ofInt ps0 +ᶠ ofInt phs *ᶠ u) /ᶠ ofInt qs) t := by
  induction p with
  | nil => simp [shiftBivarRows, evalBivarD, mul_zero]
  | cons row rows ih =>
    have h1 : row.length - 1 ≤ ds := hds row (List.Mem.head rows)
    have h2 : ∀ r ∈ rows, r.length - 1 ≤ ds := fun r hr => hds r (List.Mem.tail row hr)
    simp only [shiftBivarRows, evalBivarD, shiftPolyAux_sound ps0 phs qs hqs u ds row h1,
               ih h2, OrderedField.left_distrib]
    congr 1
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm t (fpow (ofInt qs) ds), OrderedField.mul_assoc]

private theorem shiftBivarT_sound (pt0 pht qt : Int) (hqt : qt ≠ 0) (u v : F) :
    ∀ (d : Nat) (p : Bivar), p.length - 1 ≤ d →
      evalBivarD (shiftBivarT pt0 pht qt d p) u v =
        fpow (ofInt qt) d *ᶠ evalBivarD p u ((ofInt pt0 +ᶠ ofInt pht *ᶠ v) /ᶠ ofInt qt) := by
  intro d
  have hqtF : (ofInt qt : F) ≠ fzero := ofInt_ne_zero hqt
  induction d with
  | zero =>
    intro p hlen
    cases p with
    | nil => simp [shiftBivarT, evalBivarD, mul_zero]
    | cons row rows =>
      cases rows with
      | nil => simp [shiftBivarT, evalBivarD, fpow, mul_zero, add_zero, OrderedField.one_mul]
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro p hlen
    cases p with
    | nil => simp [shiftBivarT, evalBivarD, mul_zero]
    | cons row rows =>
      have hlen' : rows.length - 1 ≤ d := by simp at hlen; omega
      simp only [shiftBivarT, evalBivarD_add, evalBivarD_scaleInt, evalBivarD_mul, ih rows hlen']
      have hlin : evalBivarD [[pt0], [pht]] u v =
          ofInt qt *ᶠ ((ofInt pt0 +ᶠ ofInt pht *ᶠ v) /ᶠ ofInt qt) := by
        simp only [evalBivarD, evalPoly, mul_zero, add_zero, fdiv]
        rw [OrderedField.mul_comm v (ofInt pht), OrderedField.mul_comm (ofInt qt),
            OrderedField.mul_assoc _ (finv (ofInt qt)) (ofInt qt), inv_mul_cancel hqtF, mul_one]
      rw [hlin, ofInt_pow]
      simp only [evalBivarD, mul_zero, add_zero, fpow, OrderedField.left_distrib]
      congr 1
      rw [OrderedField.mul_assoc (ofInt qt),
          OrderedField.mul_comm ((ofInt pt0 +ᶠ ofInt pht *ᶠ v) /ᶠ ofInt qt) (fpow (ofInt qt) d *ᶠ _),
          OrderedField.mul_assoc (fpow (ofInt qt) d),
          OrderedField.mul_comm (evalBivarD rows u ((ofInt pt0 +ᶠ ofInt pht *ᶠ v) /ᶠ ofInt qt)),
          ← OrderedField.mul_assoc (ofInt qt)]

-- Boundedness on [-1, 1] × [-1, 1]: -ofNat(sumAbs) ≤ eval ≤ ofNat(sumAbs)
private theorem abs_bound_int (c : Int) :
    -ᶠ(ofNat c.natAbs : F) ≤ᶠ ofInt c ∧ (ofInt c : F) ≤ᶠ ofNat c.natAbs := by
  cases c with
  | ofNat n =>
    simp only [ofInt]
    refine ⟨?_, le_refl _⟩
    have hnn : (fzero : F) ≤ᶠ ofNat n := ofInt_nonneg (Int.natCast_nonneg n)
    have h1 := neg_le_neg hnn; rw [neg_zero] at h1
    exact le_trans h1 hnn
  | negSucc n =>
    simp only [Int.natAbs_negSucc, ofInt]
    refine ⟨le_refl _, ?_⟩
    have hnn : (fzero : F) ≤ᶠ ofNat (n + 1) := ofInt_nonneg (Int.natCast_nonneg (n + 1))
    have h1 := neg_le_neg hnn; rw [neg_zero] at h1
    exact le_trans h1 hnn

private theorem abs_mul_unit {x B u : F} (hB : fzero ≤ᶠ B)
    (hx1 : -ᶠB ≤ᶠ x) (hx2 : x ≤ᶠ B) (hu1 : -ᶠfone ≤ᶠ u) (hu2 : u ≤ᶠ fone) :
    -ᶠB ≤ᶠ u *ᶠ x ∧ u *ᶠ x ≤ᶠ B := by
  rcases OrderedField.lt_trichotomy fzero u with hu_pos | rfl | hu_neg
  · have h1 := mul_le_mul_of_nonneg_left hx1 (Or.inl hu_pos)
    have h2 := mul_le_mul_of_nonneg_left hx2 (Or.inl hu_pos)
    have h3 := mul_le_mul_of_nonneg_right hu2 hB; rw [OrderedField.one_mul] at h3
    have h4 := neg_le_neg h3; rw [← mul_neg] at h4
    exact ⟨le_trans h4 h1, le_trans h2 h3⟩
  · rw [zero_mul]
    have h1 := neg_le_neg hB; rw [neg_zero] at h1
    exact ⟨h1, hB⟩
  · have hnu_pos : fzero <ᶠ -ᶠu := neg_pos.mpr hu_neg
    have hnu_le1 : -ᶠu ≤ᶠ fone := by
      have h := neg_le_neg hu1; rw [neg_neg] at h; exact h
    have h1 := mul_le_mul_of_nonneg_left hx1 (Or.inl hnu_pos)
    have h2 := mul_le_mul_of_nonneg_left hx2 (Or.inl hnu_pos)
    have h3 := mul_le_mul_of_nonneg_right hnu_le1 hB; rw [OrderedField.one_mul] at h3
    have h3' := neg_le_neg h3
    have h2'' : -ᶠ((-ᶠu) *ᶠ B) ≤ᶠ u *ᶠ x := by
      rw [neg_mul] at h2
      have := neg_le_neg h2; rw [neg_neg] at this; exact this
    have h1'' : u *ᶠ x ≤ᶠ (-ᶠu) *ᶠ B := by
      rw [neg_mul_neg, neg_mul] at h1
      have := neg_le_neg h1; rw [neg_neg, ← neg_mul] at this; exact this
    exact ⟨le_trans h3' h2'', le_trans h1'' h3⟩

private theorem evalPoly_unit_bound (row : List Int) (u : F) (hu1 : -ᶠfone ≤ᶠ u) (hu2 : u ≤ᶠ fone) :
    -ᶠ(ofNat (sumAbsPoly row) : F) ≤ᶠ evalPoly row u ∧ evalPoly row u ≤ᶠ ofNat (sumAbsPoly row) := by
  induction row with
  | nil => simp only [sumAbsPoly, evalPoly, ofNat, neg_zero]; exact ⟨le_refl _, le_refl _⟩
  | cons c cs ih =>
    simp only [sumAbsPoly, evalPoly, ofNat_add, neg_add]
    have hc := abs_bound_int (F := F) c
    have hB : (fzero : F) ≤ᶠ ofNat (sumAbsPoly cs) := ofInt_nonneg (Int.natCast_nonneg _)
    have hcs := abs_mul_unit hB ih.1 ih.2 hu1 hu2
    exact ⟨add_le_add hc.1 hcs.1, add_le_add hc.2 hcs.2⟩

private theorem evalBivarD_unit_bound (p : Bivar) (u v : F)
    (hu1 : -ᶠfone ≤ᶠ u) (hu2 : u ≤ᶠ fone) (hv1 : -ᶠfone ≤ᶠ v) (hv2 : v ≤ᶠ fone) :
    -ᶠ(ofNat (sumAbsBivar p) : F) ≤ᶠ evalBivarD p u v ∧ evalBivarD p u v ≤ᶠ ofNat (sumAbsBivar p) := by
  induction p with
  | nil => simp only [sumAbsBivar, evalBivarD, ofNat, neg_zero]; exact ⟨le_refl _, le_refl _⟩
  | cons row rows ih =>
    simp only [sumAbsBivar, evalBivarD, ofNat_add, neg_add]
    have hr := evalPoly_unit_bound row u hu1 hu2
    have hB : (fzero : F) ≤ᶠ ofNat (sumAbsBivar rows) := ofInt_nonneg (Int.natCast_nonneg _)
    have hrs := abs_mul_unit hB ih.1 ih.2 hv1 hv2
    exact ⟨add_le_add hr.1 hrs.1, add_le_add hr.2 hrs.2⟩

private theorem evalBivarD_ne_zero_of_check {q : Bivar} (hchk : checkCenteredTaylor q = true)
    (u v : F) (hu1 : -ᶠfone ≤ᶠ u) (hu2 : u ≤ᶠ fone) (hv1 : -ᶠfone ≤ᶠ v) (hv2 : v ≤ᶠ fone) :
    evalBivarD q u v ≠ fzero := by
  cases q with
  | nil => simp [checkCenteredTaylor] at hchk
  | cons r0 rows =>
    cases r0 with
    | nil => simp [checkCenteredTaylor] at hchk
    | cons c00 row0 =>
      simp only [checkCenteredTaylor, decide_eq_true_eq] at hchk
      simp only [evalBivarD, evalPoly]
      have hrem1 := abs_mul_unit (ofInt_nonneg (Int.natCast_nonneg _))
        (evalPoly_unit_bound row0 u hu1 hu2).1 (evalPoly_unit_bound row0 u hu1 hu2).2 hu1 hu2
      have hrem2 := abs_mul_unit (ofInt_nonneg (Int.natCast_nonneg _))
        (evalBivarD_unit_bound rows u v hu1 hu2 hv1 hv2).1
        (evalBivarD_unit_bound rows u v hu1 hu2 hv1 hv2).2 hv1 hv2
      let R : F := u *ᶠ evalPoly row0 u +ᶠ v *ᶠ evalBivarD rows u v
      have hR_lo : -ᶠ(ofNat (sumAbsPoly row0 + sumAbsBivar rows) : F) ≤ᶠ R := by
        rw [ofNat_add, neg_add]; exact add_le_add hrem1.1 hrem2.1
      have hR_hi : R ≤ᶠ ofNat (sumAbsPoly row0 + sumAbsBivar rows) := by
        rw [ofNat_add]; exact add_le_add hrem1.2 hrem2.2
      have hlt_nat : (ofNat (sumAbsPoly row0 + sumAbsBivar rows) : F) <ᶠ ofNat c00.natAbs := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hchk
        have hk' : c00.natAbs = (sumAbsPoly row0 + sumAbsBivar rows) + (k + 1) := by omega
        rw [hk', ofNat_add (sumAbsPoly row0 + sumAbsBivar rows) (k + 1)]
        have hpos : (fzero : F) <ᶠ ofNat (k + 1) := ofNat_pos (k + 1) (Nat.succ_pos k)
        have h := OrderedField.add_lt_add_left _ _ (ofNat (sumAbsPoly row0 + sumAbsBivar rows)) hpos
        rw [add_zero] at h; exact h
      have htot_eq : ofInt c00 +ᶠ u *ᶠ evalPoly row0 u +ᶠ v *ᶠ evalBivarD rows u v = ofInt c00 +ᶠ R := by
        rw [OrderedField.add_assoc]
      rw [htot_eq]
      cases c00 with
      | ofNat n =>
        change (ofNat (sumAbsPoly row0 + sumAbsBivar rows) : F) <ᶠ ofNat n at hlt_nat
        have hpos : (fzero : F) <ᶠ ofInt (Int.ofNat n) +ᶠ R := by
          have h1 : -ᶠ(ofNat n : F) <ᶠ R := lt_of_lt_of_le (neg_lt_neg hlt_nat) hR_lo
          have h2 := OrderedField.add_lt_add_left _ _ (ofNat n) h1
          rw [add_right_neg] at h2; exact h2
        exact ne_of_gt hpos
      | negSucc n =>
        simp only [Int.natAbs_negSucc] at hlt_nat
        have hneg : ofInt (Int.negSucc n) +ᶠ R <ᶠ fzero := by
          have h1 : R <ᶠ ofNat (n + 1) := lt_of_le_of_lt hR_hi hlt_nat
          have h2 := OrderedField.add_lt_add_left _ _ (-ᶠ(ofNat (n + 1) : F)) h1
          rw [OrderedField.add_left_neg] at h2; exact h2
        exact lt_ne hneg

/-- Main Centered-Taylor Box Non-Vanishing Theorem over any OrderedField F! -/
theorem centered_taylor_ne_zero (p : Bivar) (ps0 phs qs pt0 pht qt : Int)
    (hqs : 0 < qs) (hphs : 0 < phs) (hqt : 0 < qt) (hpht : 0 < pht)
    (hchk : checkCenteredTaylor (shiftBivar p ps0 phs qs pt0 pht qt) = true)
    (s t : F)
    (hs1 : ofInt (ps0 - phs) /ᶠ ofInt qs ≤ᶠ s) (hs2 : s ≤ᶠ ofInt (ps0 + phs) /ᶠ ofInt qs)
    (ht1 : ofInt (pt0 - pht) /ᶠ ofInt qt ≤ᶠ t) (ht2 : t ≤ᶠ ofInt (pt0 + pht) /ᶠ ofInt qt) :
    evalBivarD p s t ≠ fzero := by
  have hqsF : (fzero : F) <ᶠ ofInt qs := ofInt_pos hqs
  have hphsF : (fzero : F) <ᶠ ofInt phs := ofInt_pos hphs
  have hqtF : (fzero : F) <ᶠ ofInt qt := ofInt_pos hqt
  have hphtF : (fzero : F) <ᶠ ofInt pht := ofInt_pos hpht
  -- Define u = (qs * s - ps0) / phs, v = (qt * t - pt0) / pht
  let u : F := (ofInt qs *ᶠ s -ᶠ ofInt ps0) /ᶠ ofInt phs
  let v : F := (ofInt qt *ᶠ t -ᶠ ofInt pt0) /ᶠ ofInt pht
  have mk_unit : ∀ (x : F) (p0 ph q : Int) (hq : (fzero : F) <ᶠ ofInt q) (hph : (fzero : F) <ᶠ ofInt ph),
      ofInt (p0 - ph) /ᶠ ofInt q ≤ᶠ x → x ≤ᶠ ofInt (p0 + ph) /ᶠ ofInt q →
      let w := (ofInt q *ᶠ x -ᶠ ofInt p0) /ᶠ ofInt ph
      (-ᶠfone ≤ᶠ w ∧ w ≤ᶠ fone) ∧ (ofInt p0 +ᶠ ofInt ph *ᶠ w) /ᶠ ofInt q = x := by
    intro x p0 ph q hq hph h1 h2 w
    have hq_ne := ne_of_gt hq
    have hph_ne := ne_of_gt hph
    have hqx1 : ofInt (p0 - ph) ≤ᶠ ofInt q *ᶠ x := by
      have h := mul_le_mul_of_nonneg_left h1 (Or.inl hq)
      simp only [fdiv] at h
      rw [OrderedField.mul_comm (ofInt q), OrderedField.mul_assoc,
          inv_mul_cancel hq_ne, mul_one] at h; exact h
    have hqx2 : ofInt q *ᶠ x ≤ᶠ ofInt (p0 + ph) := by
      have h := mul_le_mul_of_nonneg_left h2 (Or.inl hq)
      simp only [fdiv] at h
      rw [OrderedField.mul_comm (ofInt q) (ofInt (p0 + ph) *ᶠ finv (ofInt q)),
          OrderedField.mul_assoc, inv_mul_cancel hq_ne, mul_one] at h; exact h
    have hw1 : -ᶠfone ≤ᶠ w := by
      have h := add_le_add hqx1 (le_refl (-ᶠ(ofInt p0 : F)))
      rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, OrderedField.add_comm (ofInt p0),
          OrderedField.add_assoc, add_right_neg, add_zero] at h
      have h' := mul_le_mul_of_nonneg_right h (Or.inl (inv_pos hph))
      rw [neg_mul, OrderedField.mul_inv_cancel _ hph_ne] at h'
      exact h'
    have hw2 : w ≤ᶠ fone := by
      have h := add_le_add hqx2 (le_refl (-ᶠ(ofInt p0 : F)))
      rw [ofInt_add, OrderedField.add_comm (ofInt p0), OrderedField.add_assoc,
          add_right_neg, add_zero] at h
      have h' := mul_le_mul_of_nonneg_right h (Or.inl (inv_pos hph))
      rw [OrderedField.mul_inv_cancel _ hph_ne] at h'
      exact h'
    have hrec : (ofInt p0 +ᶠ ofInt ph *ᶠ w) /ᶠ ofInt q = x := by
      simp only [w, fdiv]
      rw [OrderedField.mul_comm (ofInt ph), OrderedField.mul_assoc,
          inv_mul_cancel hph_ne, mul_one, fsub,
          OrderedField.add_comm (ofInt q *ᶠ x), ← OrderedField.add_assoc,
          add_right_neg, OrderedField.zero_add,
          OrderedField.mul_comm (ofInt q), OrderedField.mul_assoc,
          OrderedField.mul_inv_cancel _ hq_ne, mul_one]
    exact ⟨⟨hw1, hw2⟩, hrec⟩
  have hu := mk_unit s ps0 phs qs hqsF hphsF hs1 hs2
  have hv := mk_unit t pt0 pht qt hqtF hphtF ht1 ht2
  have hne := evalBivarD_ne_zero_of_check hchk u v hu.1.1 hu.1.2 hv.1.1 hv.1.2
  intro hzero
  have heq : evalBivarD (shiftBivar p ps0 phs qs pt0 pht qt) u v =
      fpow (ofInt qt) (p.length - 1) *ᶠ (fpow (ofInt qs) (bivarMaxDegS p) *ᶠ evalBivarD p s t) := by
    unfold shiftBivar
    have hlen_rows : ∀ (ds : Nat) (l : Bivar), (shiftBivarRows ps0 phs qs ds l).length = l.length := by
      intro ds l; induction l with | nil => rfl | cons _ _ ih => simp [shiftBivarRows, ih]
    rw [shiftBivarT_sound pt0 pht qt (by omega) u v (p.length - 1) _ (by rw [hlen_rows]; exact Nat.le_refl _),
        hv.2, shiftBivarRows_sound ps0 phs qs (by omega) (bivarMaxDegS p) p
          (fun r hr => bivarMaxDegS_row p 0 r hr) u t, hu.2]
  rw [hzero, mul_zero, mul_zero] at heq
  exact hne heq

end SoundZ

-- ============================================================================
-- 6. Soundness proofs over OrderedFieldSqrt5 F (for Remark 5.1 & BoundaryEdges)
-- ============================================================================

section SoundZ5
variable {F : Type} [OrderedFieldSqrt5 F]

theorem ofZ5_add (a b : Int × Int) : (ofZ5 (z5Add a b) : F) = ofZ5 a +ᶠ ofZ5 b := by
  simp only [ofZ5, z5Add, ofInt_add, right_distrib]
  rw [OrderedField.add_assoc (ofInt a.1), ← OrderedField.add_assoc (ofInt b.1),
      OrderedField.add_comm (ofInt b.1) (ofInt a.2 *ᶠ OrderedFieldSqrt5.sq5),
      OrderedField.add_assoc (ofInt a.2 *ᶠ OrderedFieldSqrt5.sq5), ← OrderedField.add_assoc (ofInt a.1)]

theorem ofZ5_scale (c : Int) (a : Int × Int) : (ofZ5 (z5Scale c a) : F) = ofInt c *ᶠ ofZ5 a := by
  simp only [ofZ5, z5Scale, ofInt_mul, OrderedField.left_distrib, OrderedField.mul_assoc]

theorem sgnZ5_values (c : Int × Int) : sgnZ5 c = -1 ∨ sgnZ5 c = 0 ∨ sgnZ5 c = 1 := by
  rcases c with ⟨a, b⟩
  unfold sgnZ5 sgnZ5Aux
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inr (Or.inr rfl)
    · split
      · exact Or.inl rfl
      · split
        · split
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)

theorem ofZ5_nonneg_of_sgn {c : Int × Int} (h : sgnZ5 c ≥ 0) : (fzero : F) ≤ᶠ ofZ5 c := by
  rcases sgnZ5_values c with hm | h0 | h1
  · omega
  · rw [ofZ5_zero_of_sgn h0]; exact le_refl fzero
  · exact Or.inl (ofZ5_pos_of_sgn h1)

theorem ofZ5_nonpos_of_sgn {c : Int × Int} (h : sgnZ5 c ≤ 0) : (ofZ5 c : F) ≤ᶠ fzero := by
  rcases sgnZ5_values c with hm | h0 | h1
  · exact Or.inl (ofZ5_neg_of_sgn hm)
  · rw [ofZ5_zero_of_sgn h0]; exact le_refl fzero
  · omega

theorem evalPoly5_add (p q : List (Int × Int)) (x : F) :
    evalPoly5 (poly5Add p q) x = evalPoly5 p x +ᶠ evalPoly5 q x := by
  induction p generalizing q with
  | nil => simp only [poly5Add, evalPoly5, OrderedField.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp only [poly5Add, evalPoly5, add_zero]
    | cons b bs =>
      simp only [poly5Add, evalPoly5, ofZ5_add, ih bs, OrderedField.left_distrib]
      rw [OrderedField.add_assoc (ofZ5 a), ← OrderedField.add_assoc (ofZ5 b),
          OrderedField.add_comm (ofZ5 b) (x *ᶠ evalPoly5 as x),
          OrderedField.add_assoc (x *ᶠ evalPoly5 as x), ← OrderedField.add_assoc (ofZ5 a)]

theorem evalPoly5_scaleZ (c : Int) (p : List (Int × Int)) (x : F) :
    evalPoly5 (poly5ScaleZ c p) x = ofInt c *ᶠ evalPoly5 p x := by
  induction p with
  | nil => simp only [poly5ScaleZ, evalPoly5, mul_zero]
  | cons a as ih =>
    simp only [poly5ScaleZ, evalPoly5, ofZ5_scale, ih, OrderedField.left_distrib]
    congr 1
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm x (ofInt c), OrderedField.mul_assoc]

theorem evalPoly5_scaleZ5 (c : Int × Int) (p : List Int) (x : F) :
    evalPoly5 (poly5ScaleZ5 c p) x = ofZ5 c *ᶠ evalPoly p x := by
  induction p with
  | nil => simp only [poly5ScaleZ5, evalPoly5, evalPoly, mul_zero]
  | cons a as ih =>
    simp only [poly5ScaleZ5, evalPoly5, evalPoly, ofZ5_scale, ih, OrderedField.left_distrib]
    congr 1
    · rw [OrderedField.mul_comm]
    · rw [← OrderedField.mul_assoc, OrderedField.mul_comm x (ofZ5 c), OrderedField.mul_assoc]

theorem evalPoly5_mulZ (q : List Int) (p : List (Int × Int)) (x : F) :
    evalPoly5 (poly5MulZ q p) x = evalPoly q x *ᶠ evalPoly5 p x := by
  induction q with
  | nil => simp only [poly5MulZ, evalPoly5, evalPoly, zero_mul]
  | cons a as ih =>
    simp only [poly5MulZ, evalPoly5_add, evalPoly5_scaleZ, evalPoly5, evalPoly, ih, right_distrib]
    have h0 : (ofZ5 (0, 0) : F) = fzero := by
      simp [ofZ5, show (ofInt 0 : F) = fzero from rfl, zero_mul, add_zero]
    rw [h0, OrderedField.zero_add, OrderedField.mul_assoc]

theorem evalPoly5_append (p q : List (Int × Int)) (x : F) :
    evalPoly5 (p ++ q) x = evalPoly5 p x +ᶠ fpow x p.length *ᶠ evalPoly5 q x := by
  induction p with
  | nil => simp only [List.nil_append, evalPoly5, List.length, fpow, OrderedField.one_mul, OrderedField.zero_add]
  | cons a as ih =>
    simp only [List.cons_append, evalPoly5, ih, List.length, fpow,
               OrderedField.left_distrib, OrderedField.add_assoc, OrderedField.mul_assoc]

theorem evalPoly5RatNum_sound (p : List (Int × Int)) (num den : Int) (hden : den ≠ 0) :
    (ofZ5 (evalPoly5RatNum p num den) : F) =
      fpow (ofInt den) (p.length - 1) *ᶠ evalPoly5 p (ofInt num /ᶠ ofInt den) := by
  have hdenF : (ofInt den : F) ≠ fzero := ofInt_ne_zero hden
  induction p with
  | nil =>
    simp only [evalPoly5RatNum, evalPoly5, mul_zero]
    simp [ofZ5, show (ofInt 0 : F) = fzero from rfl, zero_mul, add_zero]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalPoly5RatNum, evalPoly5, fpow, mul_zero, add_zero, OrderedField.one_mul]
    | cons c2 cs2 =>
      simp only [evalPoly5RatNum, ofZ5_add, ofZ5_scale, ofInt_pow, ih]
      have h1 : (c2 :: cs2).length - 1 = cs2.length := by simp
      have h2 : (c :: c2 :: cs2).length - 1 = cs2.length + 1 := by simp
      have h3 : (c2 :: cs2).length = cs2.length + 1 := by simp
      rw [h1, h2, h3]
      change fpow (ofInt den) (cs2.length + 1) *ᶠ ofZ5 c +ᶠ
        ofInt num *ᶠ (fpow (ofInt den) cs2.length *ᶠ evalPoly5 (c2 :: cs2) (ofInt num /ᶠ ofInt den)) =
        fpow (ofInt den) (cs2.length + 1) *ᶠ (ofZ5 c +ᶠ (ofInt num /ᶠ ofInt den) *ᶠ evalPoly5 (c2 :: cs2) (ofInt num /ᶠ ofInt den))
      rw [OrderedField.left_distrib]
      congr 1
      rw [fpow, fdiv, OrderedField.mul_assoc (ofInt den) (fpow (ofInt den) cs2.length),
          ← OrderedField.mul_assoc (fpow (ofInt den) cs2.length) (ofInt num *ᶠ finv (ofInt den)),
          OrderedField.mul_comm (fpow (ofInt den) cs2.length) (ofInt num *ᶠ finv (ofInt den)),
          OrderedField.mul_assoc (ofInt num *ᶠ finv (ofInt den)),
          ← OrderedField.mul_assoc (ofInt den) (ofInt num *ᶠ finv (ofInt den)),
          OrderedField.mul_comm (ofInt den) (ofInt num *ᶠ finv (ofInt den)),
          OrderedField.mul_assoc (ofInt num) (finv (ofInt den)) (ofInt den),
          inv_mul_cancel hdenF, mul_one]

theorem evalPoly5_ne_zero_of_ratNum {p : List (Int × Int)} {num den : Int}
    (hden : den ≠ 0) (hne : sgnZ5 (evalPoly5RatNum p num den) ≠ 0) :
    evalPoly5 p (ofInt num /ᶠ ofInt den : F) ≠ fzero := by
  intro hz
  have h := evalPoly5RatNum_sound (F := F) p num den hden
  rw [hz, mul_zero] at h
  rcases sgnZ5_values (evalPoly5RatNum p num den) with hm1 | h0 | h1
  · exact lt_ne (ofZ5_neg_of_sgn (F := F) hm1) h
  · exact absurd h0 hne
  · exact ne_of_gt (ofZ5_pos_of_sgn (F := F) h1) h

theorem evalPoly5_mobius (pa qa pb qb : Int) (hqa : qa ≠ 0) (hqb : qb ≠ 0)
    (p : List (Int × Int)) (y : F) (hy : fone +ᶠ y ≠ fzero) :
    evalPoly5 (mobiusPoly5 pa qa pb qb p) y =
      fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (p.length - 1) *ᶠ
        evalPoly5 p ((ofInt pa /ᶠ ofInt qa +ᶠ (ofInt pb /ᶠ ofInt qb) *ᶠ y) /ᶠ (fone +ᶠ y)) := by
  let x : F := (ofInt pa /ᶠ ofInt qa +ᶠ (ofInt pb /ᶠ ofInt qb) *ᶠ y) /ᶠ (fone +ᶠ y)
  have hqaF : (ofInt qa : F) ≠ fzero := ofInt_ne_zero hqa
  have hqbF : (ofInt qb : F) ≠ fzero := ofInt_ne_zero hqb
  have hlin : evalPoly [qa * qb, qa * qb] y = ofInt (qa * qb) *ᶠ (fone +ᶠ y) := by
    simp only [evalPoly, mul_zero, add_zero]
    rw [OrderedField.left_distrib, mul_one, OrderedField.mul_comm y (ofInt (qa * qb))]
  have hnum : evalPoly [pa * qb, pb * qa] y = ofInt (qa * qb) *ᶠ (fone +ᶠ y) *ᶠ x := by
    simp only [evalPoly, mul_zero, add_zero, x, fdiv]
    rw [OrderedField.mul_assoc (ofInt (qa * qb)) (fone +ᶠ y),
        OrderedField.mul_comm (fone +ᶠ y) ((ofInt pa *ᶠ finv (ofInt qa) +ᶠ ofInt pb *ᶠ finv (ofInt qb) *ᶠ y) *ᶠ finv (fone +ᶠ y)),
        OrderedField.mul_assoc _ (finv (fone +ᶠ y)) (fone +ᶠ y),
        inv_mul_cancel hy, mul_one, ofInt_mul, OrderedField.left_distrib]
    congr 1
    · rw [ofInt_mul, OrderedField.mul_assoc (ofInt qa) (ofInt qb),
          OrderedField.mul_comm (ofInt qb) (ofInt pa *ᶠ finv (ofInt qa)),
          ← OrderedField.mul_assoc (ofInt qa),
          OrderedField.mul_comm (ofInt qa) (ofInt pa *ᶠ finv (ofInt qa)),
          OrderedField.mul_assoc (ofInt pa) (finv (ofInt qa)) (ofInt qa),
          inv_mul_cancel hqaF, mul_one]
    · rw [ofInt_mul, ofInt_mul, OrderedField.mul_comm y (ofInt pb *ᶠ ofInt qa),
          OrderedField.mul_assoc (ofInt pb) (ofInt qa) y,
          OrderedField.mul_assoc (ofInt qa) (ofInt qb),
          ← OrderedField.mul_assoc (ofInt qb) (ofInt pb *ᶠ finv (ofInt qb)) y,
          OrderedField.mul_comm (ofInt qb) (ofInt pb *ᶠ finv (ofInt qb)),
          OrderedField.mul_assoc (ofInt pb) (finv (ofInt qb)) (ofInt qb),
          inv_mul_cancel hqbF, mul_one,
          ← OrderedField.mul_assoc (ofInt qa) (ofInt pb) y,
          OrderedField.mul_comm (ofInt qa) (ofInt pb), OrderedField.mul_assoc]
  induction p with
  | nil => simp only [mobiusPoly5, evalPoly5, mul_zero]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [mobiusPoly5, evalPoly5, mul_zero, add_zero]; show ofZ5 c = fpow _ 0 *ᶠ ofZ5 c; rw [fpow, OrderedField.one_mul]
    | cons c2 cs2 =>
      simp only [mobiusPoly5, evalPoly5_add, evalPoly5_scaleZ5, evalPoly_pow, evalPoly5_mulZ,
                 hlin, hnum, ih]
      have h1 : (c2 :: cs2).length - 1 = cs2.length := by simp
      have h2 : (c :: c2 :: cs2).length - 1 = cs2.length + 1 := by simp
      have h3 : (c2 :: cs2).length = cs2.length + 1 := by simp
      rw [h1, h2, h3]
      change ofZ5 c *ᶠ fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1) +ᶠ
        (ofInt (qa * qb) *ᶠ (fone +ᶠ y) *ᶠ x) *ᶠ (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length *ᶠ evalPoly5 (c2 :: cs2) x) =
        fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1) *ᶠ (ofZ5 c +ᶠ x *ᶠ evalPoly5 (c2 :: cs2) x)
      rw [OrderedField.left_distrib (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) (cs2.length + 1))]
      congr 1
      · rw [OrderedField.mul_comm]
      · rw [fpow, OrderedField.mul_assoc (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) x,
            OrderedField.mul_comm x (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length *ᶠ evalPoly5 (c2 :: cs2) x),
            OrderedField.mul_assoc (fpow (ofInt (qa * qb) *ᶠ (fone +ᶠ y)) cs2.length),
            OrderedField.mul_comm (evalPoly5 (c2 :: cs2) x) x,
            ← OrderedField.mul_assoc (ofInt (qa * qb) *ᶠ (fone +ᶠ y))]

theorem evalPoly5_nonneg_of_all_nonneg (q : List (Int × Int))
    (hq : q.all (fun v => sgnZ5 v ≥ 0) = true) (y : F) (hy : fzero ≤ᶠ y) :
    fzero ≤ᶠ evalPoly5 q y := by
  induction q with
  | nil => exact le_refl fzero
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    simp only [evalPoly5]
    have h3 := add_le_add (ofZ5_nonneg_of_sgn hq.1) (mul_nonneg hy (ih hq.2))
    rw [add_zero] at h3; exact h3

theorem evalPoly5_pos_of_all_nonneg_pos (q : List (Int × Int))
    (hq : check5AllNonnegPos q = true) (y : F) (hy : fzero ≤ᶠ y) :
    fzero <ᶠ evalPoly5 q y := by
  cases q with
  | nil => simp [check5AllNonnegPos] at hq
  | cons a as =>
    simp only [check5AllNonnegPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_cons] at hq
    simp only [evalPoly5]
    have h1 : (fzero : F) <ᶠ ofZ5 a := ofZ5_pos_of_sgn hq.1.1
    have h2 : (fzero : F) ≤ᶠ y *ᶠ evalPoly5 as y := mul_nonneg hy (evalPoly5_nonneg_of_all_nonneg as hq.1.2.2 y hy)
    have hzero : (fzero : F) +ᶠ (y *ᶠ evalPoly5 as y) = y *ᶠ evalPoly5 as y := OrderedField.zero_add _
    exact lt_of_le_of_lt (hzero.symm ▸ h2) (add_lt_add_right h1 (y *ᶠ evalPoly5 as y))

private theorem evalPoly5_neg_of_all_nonpos_neg (q : List (Int × Int))
    (hq : check5AllNonposNeg q = true) (y : F) (hy : fzero ≤ᶠ y) :
    evalPoly5 q y <ᶠ fzero := by
  cases q with
  | nil => simp [check5AllNonposNeg] at hq
  | cons a as =>
    simp only [check5AllNonposNeg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_cons] at hq
    simp only [evalPoly5]
    have h1 : (ofZ5 a : F) <ᶠ fzero := ofZ5_neg_of_sgn hq.1.1
    have h2 : y *ᶠ evalPoly5 as y ≤ᶠ fzero := by
      have hall_nonpos : ∀ l : List (Int × Int), l.all (fun v => decide (sgnZ5 v ≤ 0)) = true →
          evalPoly5 l y ≤ᶠ fzero := by
        intro l hl
        induction l with
        | nil => exact le_refl fzero
        | cons b bs ih =>
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
          simp only [evalPoly5]
          have hb : (ofZ5 b : F) ≤ᶠ fzero := ofZ5_nonpos_of_sgn hl.1
          have hbs := mul_le_mul_of_nonneg_left (ih hl.2) hy
          rw [mul_zero] at hbs
          have hs := add_le_add hb hbs; rw [add_zero] at hs; exact hs
      have h := mul_le_mul_of_nonneg_left (hall_nonpos as hq.1.2.2) hy
      rw [mul_zero] at h; exact h
    have h3 := lt_of_lt_of_le (add_lt_add_right h1 (y *ᶠ evalPoly5 as y))
      (by rw [OrderedField.zero_add]; exact h2)
    exact h3

/-- Zero-root Möbius–Descartes theorem over any OrderedFieldSqrt5 F! -/
theorem mobius5_no_roots (p : List (Int × Int)) (pa qa pb qb : Int)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : check5AllNonnegPos (mobiusPoly5 pa qa pb qb p) = true ∨
             check5AllNonposNeg (mobiusPoly5 pa qa pb qb p) = true)
    (hb_ne : sgnZ5 (evalPoly5RatNum p pb qb) ≠ 0)
    (x : F) (hlo : ofInt pa /ᶠ ofInt qa ≤ᶠ x) (hhi : x ≤ᶠ ofInt pb /ᶠ ofInt qb) :
    evalPoly5 p x ≠ fzero := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  rcases hhi with hxb | rfl
  · have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
    let y : F := (x -ᶠ a) /ᶠ (b -ᶠ x)
    have hbx_pos : fzero <ᶠ b -ᶠ x := sub_pos.mpr hxb
    have hy_nonneg : fzero ≤ᶠ y := by
      rcases hlo with hax | rfl
      · exact Or.inl (OrderedField.mul_pos _ _ (sub_pos.mpr hax) (inv_pos hbx_pos))
      · rw [show y = fzero from by simp only [y, a, sub_self, fdiv, zero_mul]]
        exact le_refl fzero
    have h1y_pos : fzero <ᶠ fone +ᶠ y :=
      lt_of_lt_of_le (by rw [add_zero]; exact zero_lt_one) (add_le_add (le_refl fone) hy_nonneg)
    have hparam := mobius_param_eq habF hxb
    have hmob := evalPoly5_mobius pa qa pb qb (by omega) (by omega) p y (ne_of_gt h1y_pos)
    rw [hparam.2] at hmob
    intro hzero
    rw [hzero, mul_zero] at hmob
    rcases hcert with hpos | hneg
    · have hgt := evalPoly5_pos_of_all_nonneg_pos _ hpos y hy_nonneg
      rw [hmob] at hgt; exact OrderedField.lt_irrefl fzero hgt
    · have hlt := evalPoly5_neg_of_all_nonpos_neg _ hneg y hy_nonneg
      rw [hmob] at hlt; exact OrderedField.lt_irrefl fzero hlt
  · exact evalPoly5_ne_zero_of_ratNum (by omega) hb_ne

private theorem poly5_nonpos_cross_le (l : List (Int × Int))
    (hl : l.all (fun v => sgnZ5 v ≤ 0) = true)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    ∀ k : Nat, l.length ≤ k + 1 →
      fpow y₂ k *ᶠ evalPoly5 l y₁ ≤ᶠ fpow y₁ k *ᶠ evalPoly5 l y₂ := by
  induction l with
  | nil => intro k _; simp only [evalPoly5, mul_zero]; exact le_refl fzero
  | cons a as ih =>
    intro k hk
    have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    cases k with
    | zero =>
      cases as with
      | nil => simp only [evalPoly5, mul_zero, add_zero, fpow, OrderedField.one_mul]; exact le_refl _
      | cons _ _ => simp at hk
    | succ k' =>
      have hk' : as.length ≤ k' + 1 := by simp at hk; omega
      simp only [evalPoly5, OrderedField.left_distrib]
      have h1 : fpow y₂ (k' + 1) *ᶠ ofZ5 a ≤ᶠ fpow y₁ (k' + 1) *ᶠ ofZ5 a := by
        have hpow := fpow_lt_fpow_of_lt hy1 hy12 (k' + 1) (Nat.succ_pos k')
        have hna : (fzero : F) ≤ᶠ -ᶠ(ofZ5 a : F) := by
          have h := neg_le_neg (ofZ5_nonpos_of_sgn (F := F) hl.1); rw [neg_zero] at h; exact h
        have hle := mul_le_mul_of_nonneg_right (Or.inl hpow) hna
        rw [mul_neg, mul_neg] at hle
        have hle' := neg_le_neg hle
        rw [neg_neg, neg_neg] at hle'; exact hle'
      have h2 : fpow y₂ (k' + 1) *ᶠ (y₁ *ᶠ evalPoly5 as y₁) ≤ᶠ
                fpow y₁ (k' + 1) *ᶠ (y₂ *ᶠ evalPoly5 as y₂) := by
        have heq1 : fpow y₂ (k' + 1) *ᶠ (y₁ *ᶠ evalPoly5 as y₁) =
            (y₁ *ᶠ y₂) *ᶠ (fpow y₂ k' *ᶠ evalPoly5 as y₁) := by
          simp only [fpow]
          rw [OrderedField.mul_assoc y₂ (fpow y₂ k'),
              ← OrderedField.mul_assoc (fpow y₂ k') y₁,
              OrderedField.mul_comm (fpow y₂ k') y₁,
              OrderedField.mul_assoc y₁ (fpow y₂ k'),
              ← OrderedField.mul_assoc y₂ y₁, OrderedField.mul_comm y₂ y₁]
        have heq2 : fpow y₁ (k' + 1) *ᶠ (y₂ *ᶠ evalPoly5 as y₂) =
            (y₁ *ᶠ y₂) *ᶠ (fpow y₁ k' *ᶠ evalPoly5 as y₂) := by
          simp only [fpow]
          rw [OrderedField.mul_assoc y₁ (fpow y₁ k'),
              ← OrderedField.mul_assoc (fpow y₁ k') y₂,
              OrderedField.mul_comm (fpow y₁ k') y₂,
              OrderedField.mul_assoc y₂ (fpow y₁ k'),
              ← OrderedField.mul_assoc y₁ y₂]
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left (ih hl.2 k' hk') (Or.inl (OrderedField.mul_pos _ _ hy1 hy2))
      exact add_le_add h1 h2

private theorem poly5_nonneg_poslast_strict_lt (l : List (Int × Int))
    (hl : l.all (fun v => sgnZ5 v ≥ 0) = true)
    (hne : l ≠ []) (hlast : sgnZ5 (l.getLast hne) = 1)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    y₁ *ᶠ evalPoly5 l y₁ <ᶠ y₂ *ᶠ evalPoly5 l y₂ := by
  have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    cases as with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp only [evalPoly5, mul_zero, add_zero]
      exact mul_lt_mul_of_pos_right hy12 (ofZ5_pos_of_sgn hlast)
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hlast' : sgnZ5 ((b :: bs).getLast hne') = 1 := by simpa using hlast
      have ih_lt := ih hl.2 hne' hlast'
      change y₁ *ᶠ (ofZ5 a +ᶠ y₁ *ᶠ evalPoly5 (b :: bs) y₁) <ᶠ y₂ *ᶠ (ofZ5 a +ᶠ y₂ *ᶠ evalPoly5 (b :: bs) y₂)
      rw [OrderedField.left_distrib, OrderedField.left_distrib]
      have h1 : y₁ *ᶠ ofZ5 a ≤ᶠ y₂ *ᶠ ofZ5 a :=
        mul_le_mul_of_nonneg_right (Or.inl hy12) (ofZ5_nonneg_of_sgn hl.1)
      have h2a := mul_le_mul_of_nonneg_right (Or.inl hy12)
        (mul_nonneg (Or.inl hy1) (evalPoly5_nonneg_of_all_nonneg (b :: bs) hl.2 y₁ (Or.inl hy1)))
      have h2b := mul_lt_mul_of_pos_left ih_lt hy2
      exact lt_of_le_of_lt (add_le_add h1 (le_refl _))
        (OrderedField.add_lt_add_left _ _ _ (lt_of_le_of_lt h2a h2b))

private theorem one_var5_neg_to_pos_cross_lt (q : List (Int × Int)) (r : Nat)
    (hq : check5OneVarNegToPos q r = true)
    (y₁ y₂ : F) (hy1 : fzero <ᶠ y₁) (hy12 : y₁ <ᶠ y₂) :
    fpow y₂ r *ᶠ evalPoly5 q y₁ <ᶠ fpow y₁ r *ᶠ evalPoly5 q y₂ := by
  cases q with
  | nil => simp [check5OneVarNegToPos] at hq
  | cons c cs =>
    simp only [check5OneVarNegToPos, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rcases hq with ⟨⟨⟨⟨hc, hr⟩, hlast⟩, htake⟩, hdrop⟩
    have hy2 : fzero <ᶠ y₂ := OrderedField.lt_trans _ _ _ hy1 hy12
    have hsplit : c :: cs = (c :: cs).take (r + 1) ++ (c :: cs).drop (r + 1) :=
      (List.take_append_drop (r + 1) (c :: cs)).symm
    have hlen_take : ((c :: cs).take (r + 1)).length = r + 1 := by
      rw [List.length_take]; simp; omega
    have hdrop_ne : (c :: cs).drop (r + 1) ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_drop] at hlen; simp at hlen; omega
    have hdrop_last : sgnZ5 (((c :: cs).drop (r + 1)).getLast hdrop_ne) = 1 := by
      have hgl : ((c :: cs).take (r + 1) ++ (c :: cs).drop (r + 1)).getLast
          (by rw [← hsplit]; exact List.cons_ne_nil c cs) =
          ((c :: cs).drop (r + 1)).getLast hdrop_ne :=
        List.getLast_append_of_ne_nil _ hdrop_ne
      have hgl2 : (c :: cs).getLast (List.cons_ne_nil c cs) = ((c :: cs).drop (r + 1)).getLast hdrop_ne := by
        simpa [← hsplit] using hgl
      rw [← hgl2]; exact hlast
    rw [hsplit, evalPoly5_append, evalPoly5_append, hlen_take,
        OrderedField.left_distrib, OrderedField.left_distrib]
    have hA := poly5_nonpos_cross_le ((c :: cs).take (r + 1)) htake y₁ y₂ hy1 hy12 r (by omega)
    have hB_lt := poly5_nonneg_poslast_strict_lt ((c :: cs).drop (r + 1)) hdrop hdrop_ne hdrop_last y₁ y₂ hy1 hy12
    have hB : fpow y₂ r *ᶠ (fpow y₁ (r + 1) *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₁) <ᶠ
              fpow y₁ r *ᶠ (fpow y₂ (r + 1) *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₂) := by
      have heq1 : fpow y₂ r *ᶠ (fpow y₁ (r + 1) *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₁) =
          (fpow y₁ r *ᶠ fpow y₂ r) *ᶠ (y₁ *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₁) := by
        simp only [fpow]
        rw [OrderedField.mul_comm (fpow y₁ r) (fpow y₂ r),
            OrderedField.mul_assoc (fpow y₂ r) (fpow y₁ r),
            ← OrderedField.mul_assoc (fpow y₁ r) y₁, OrderedField.mul_comm (fpow y₁ r) y₁,
            OrderedField.mul_assoc y₁ (fpow y₁ r)]
      have heq2 : fpow y₁ r *ᶠ (fpow y₂ (r + 1) *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₂) =
          (fpow y₁ r *ᶠ fpow y₂ r) *ᶠ (y₂ *ᶠ evalPoly5 ((c :: cs).drop (r + 1)) y₂) := by
        simp only [fpow]
        rw [OrderedField.mul_assoc (fpow y₁ r) (fpow y₂ r),
            ← OrderedField.mul_assoc (fpow y₂ r) y₂, OrderedField.mul_comm (fpow y₂ r) y₂,
            OrderedField.mul_assoc y₂ (fpow y₂ r)]
      rw [heq1, heq2]
      exact mul_lt_mul_of_pos_left hB_lt
        (OrderedField.mul_pos _ _ (fpow_pos hy1 r) (fpow_pos hy2 r))
    exact lt_of_le_of_lt (add_le_add hA (le_refl _)) (OrderedField.add_lt_add_left _ _ _ hB)

/-- At-most-one-root Möbius–Descartes uniqueness theorem over any OrderedFieldSqrt5 F! -/
theorem mobius5_at_most_one_root (p : List (Int × Int)) (pa qa pb qb : Int) (r : Nat)
    (hqa : 0 < qa) (hqb : 0 < qb) (hab : pa * qb < pb * qa)
    (hcert : check5OneVarNegToPos (mobiusPoly5 pa qa pb qb p) r = true ∨
             check5OneVarPosToNeg (mobiusPoly5 pa qa pb qb p) r = true)
    (ha_ne : sgnZ5 (evalPoly5RatNum p pa qa) ≠ 0)
    (hb_ne : sgnZ5 (evalPoly5RatNum p pb qb) ≠ 0)
    (x₁ x₂ : F)
    (h1lo : ofInt pa /ᶠ ofInt qa ≤ᶠ x₁) (h1hi : x₁ ≤ᶠ ofInt pb /ᶠ ofInt qb)
    (h2lo : ofInt pa /ᶠ ofInt qa ≤ᶠ x₂) (h2hi : x₂ ≤ᶠ ofInt pb /ᶠ ofInt qb)
    (hz1 : evalPoly5 p x₁ = fzero) (hz2 : evalPoly5 p x₂ = fzero) :
    x₁ = x₂ := by
  let a : F := ofInt pa /ᶠ ofInt qa
  let b : F := ofInt pb /ᶠ ofInt qb
  have h1a : a <ᶠ x₁ := h1lo.resolve_right (fun h => evalPoly5_ne_zero_of_ratNum (by omega) ha_ne (h ▸ hz1))
  have h1b : x₁ <ᶠ b := h1hi.resolve_right (fun h => evalPoly5_ne_zero_of_ratNum (by omega) hb_ne (h ▸ hz1))
  have h2a : a <ᶠ x₂ := h2lo.resolve_right (fun h => evalPoly5_ne_zero_of_ratNum (by omega) ha_ne (h ▸ hz2))
  have h2b : x₂ <ᶠ b := h2hi.resolve_right (fun h => evalPoly5_ne_zero_of_ratNum (by omega) hb_ne (h ▸ hz2))
  have habF : a <ᶠ b := ofInt_rat_lt hqa hqb hab
  suffices hno : ∀ u v : F, a <ᶠ u → u <ᶠ v → v <ᶠ b → evalPoly5 p u = fzero → evalPoly5 p v = fzero → False by
    rcases OrderedField.lt_trichotomy x₁ x₂ with hlt | heq | hgt
    · exact absurd (hno x₁ x₂ h1a hlt h2b hz1 hz2) id
    · exact heq
    · exact absurd (hno x₂ x₁ h2a hgt h1b hz2 hz1) id
  intro u v hau huv hvb hzu hzv
  have hub : u <ᶠ b := OrderedField.lt_trans _ _ _ huv hvb
  let y₁ : F := (u -ᶠ a) /ᶠ (b -ᶠ u)
  let y₂ : F := (v -ᶠ a) /ᶠ (b -ᶠ v)
  have hy1 : fzero <ᶠ y₁ := OrderedField.mul_pos _ _ (sub_pos.mpr hau) (inv_pos (sub_pos.mpr hub))
  have hy2 : fzero <ᶠ y₂ := OrderedField.mul_pos _ _ (sub_pos.mpr (OrderedField.lt_trans _ _ _ hau huv)) (inv_pos (sub_pos.mpr hvb))
  have hy12 : y₁ <ᶠ y₂ := mobius_param_strict_mono habF huv hvb
  have h1y1 : fzero <ᶠ fone +ᶠ y₁ := by
    have h := add_lt_add zero_lt_one hy1; rw [add_zero] at h; exact h
  have h1y2 : fzero <ᶠ fone +ᶠ y₂ := by
    have h := add_lt_add zero_lt_one hy2; rw [add_zero] at h; exact h
  have hq1 : evalPoly5 (mobiusPoly5 pa qa pb qb p) y₁ = fzero := by
    rw [evalPoly5_mobius pa qa pb qb (by omega) (by omega) p y₁ (ne_of_gt h1y1),
        (mobius_param_eq habF hub).2, hzu, mul_zero]
  have hq2 : evalPoly5 (mobiusPoly5 pa qa pb qb p) y₂ = fzero := by
    rw [evalPoly5_mobius pa qa pb qb (by omega) (by omega) p y₂ (ne_of_gt h1y2),
        (mobius_param_eq habF hvb).2, hzv, mul_zero]
  rcases hcert with hnp | hpn
  · have hlt := one_var5_neg_to_pos_cross_lt _ r hnp y₁ y₂ hy1 hy12
    rw [hq1, hq2, mul_zero, mul_zero] at hlt
    exact OrderedField.lt_irrefl fzero hlt
  · have hlt := one_var5_neg_to_pos_cross_lt _ r hpn y₁ y₂ hy1 hy12
    rw [evalPoly5_scaleZ, evalPoly5_scaleZ, hq1, hq2, mul_zero, mul_zero, mul_zero] at hlt
    exact OrderedField.lt_irrefl fzero hlt

end SoundZ5
end FiveVortex
