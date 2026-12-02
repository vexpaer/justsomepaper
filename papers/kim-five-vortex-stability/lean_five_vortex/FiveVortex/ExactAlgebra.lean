/-
  FiveVortex/ExactAlgebra.lean
  Pure-kernel exact algebraic verification (zero Mathlib, zero axioms, zero `native_decide`)
  of all five planar relative equilibria of five identical point vortices:
    1. Centered Square in Q(i):           P3(tau) = (tau - 4/25)(tau - 16/5)^2
    2. Regular Pentagon in Q(zeta_5):     P3(tau) = tau * (tau - 1)^2
    3. Collinear Hermite H5 in Q(√10)[r]: P3(tau) = (tau - 16)(tau - 36)(tau - 64)
    4. Nonclassical E_- and E_+ in the 16-dimensional algebraic tower over Q[H]/(Q*(H)):
       exact equilibrium verification + exact traces tr(B), tr(B^2), tr(B^3) giving
       e1(H), e2(H), e3(H) of P3(tau) = tau^3 - e1(H)*tau^2 + e2(H)*tau - e3(H).
-/

namespace FiveVortex.ExactAlgebra

-- ============================================================================
-- 0. Normalized exact rational arithmetic QRat & fixed 5-vectors / 5x5 matrices
-- ============================================================================

structure QRat where
  num : Int
  den : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def qMk (n : Int) (d : Nat) : QRat :=
  if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

def q0 : QRat := ⟨0, 1⟩
def q1 : QRat := ⟨1, 1⟩
def qInt (n : Int) : QRat := ⟨n, 1⟩

def qNeg (a : QRat) : QRat := ⟨-a.num, a.den⟩

def qAdd (a b : QRat) : QRat :=
  if a.num == 0 then b
  else if b.num == 0 then a
  else qMk (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def qSub (a b : QRat) : QRat := qAdd a (qNeg b)

def qMul (a b : QRat) : QRat :=
  if a.num == 0 || b.num == 0 then q0
  else qMk (a.num * b.num) (a.den * b.den)

def qInv (a : QRat) : QRat :=
  if a.num > 0 then ⟨(a.den : Int), a.num.natAbs⟩
  else ⟨-(a.den : Int), a.num.natAbs⟩

structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

abbrev Mat5 (α : Type) := Vec5 (Vec5 α)

def Vec5.get {α : Type} (v : Vec5 α) : Nat → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | _ => v.v4

def Vec5.ofFn {α : Type} (f : Nat → α) : Vec5 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

def Mat5.ofFn {α : Type} (f : Nat → Nat → α) : Mat5 α :=
  Vec5.ofFn fun i => Vec5.ofFn fun j => f i j

def Mat5.get {α : Type} (M : Mat5 α) (i j : Nat) : α :=
  Vec5.get (Vec5.get M i) j

def sum5 {α : Type} (add : α → α → α) (f : Nat → α) : α :=
  add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)

def all5 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4

def matMul5 {α : Type} (add mul : α → α → α) (M1 M2 : Mat5 α) : Mat5 α :=
  Mat5.ofFn fun i j => sum5 add fun k => mul (M1.get i k) (M2.get k j)

def tr5 {α : Type} (add : α → α → α) (M : Mat5 α) : α :=
  sum5 add fun i => M.get i i

def trProd5 {α : Type} (add mul : α → α → α) (M1 M2 : Mat5 α) : α :=
  sum5 add fun i => sum5 add fun j => mul (M1.get i j) (M2.get j i)

-- ============================================================================
-- 1. Centered Square in Q(i)
-- ============================================================================

abbrev QI := QRat × QRat

def qi0 : QI := (q0, q0)
def qiAdd (a b : QI) : QI := (qAdd a.1 b.1, qAdd a.2 b.2)
def qiSub (a b : QI) : QI := (qSub a.1 b.1, qSub a.2 b.2)
def qiNeg (a : QI) : QI := (qNeg a.1, qNeg a.2)
def qiConj (a : QI) : QI := (a.1, qNeg a.2)
def qiMul (a b : QI) : QI :=
  (qSub (qMul a.1 b.1) (qMul a.2 b.2), qAdd (qMul a.1 b.2) (qMul a.2 b.1))
def qiInv (a : QI) : QI :=
  let d := qAdd (qMul a.1 a.1) (qMul a.2 a.2)
  let di := qInv d
  (qMul a.1 di, qMul (qNeg a.2) di)
def qiScale (c : QRat) (a : QI) : QI := (qMul c a.1, qMul c a.2)

def wSq : Vec5 QI :=
  ⟨(q0, q0), (q1, q0), (q0, q1), (qInt (-1), q0), (q0, qInt (-1))⟩

def checkCenteredSquareEq : Bool :=
  all5 fun j =>
    let lhs := sum5 qiAdd fun k => if j == k then qi0 else qiInv (qiSub (wSq.get j) (wSq.get k))
    lhs == qiScale (qMk 5 2) (qiConj (wSq.get j))

def ASq : Mat5 QI :=
  Mat5.ofFn fun j k =>
    if j != k then
      let dz := qiSub (wSq.get j) (wSq.get k)
      qiNeg (qiScale (qMk 4 5) (qiInv (qiMul dz dz)))
    else
      sum5 qiAdd fun m =>
        if j == m then qi0
        else
          let dz := qiSub (wSq.get j) (wSq.get m)
          qiScale (qMk 4 5) (qiInv (qiMul dz dz))

def BSq : Mat5 QI :=
  Mat5.ofFn fun i j => sum5 qiAdd fun k => qiMul (ASq.get i k) (qiConj (ASq.get k j))

def checkCenteredSquareP3 : Bool :=
  let t1 := tr5 qiAdd BSq
  let t2 := trProd5 qiAdd qiMul BSq BSq
  let B2 := matMul5 qiAdd qiMul BSq BSq
  let t3 := trProd5 qiAdd qiMul B2 BSq
  let p1 := qSub t1.1 (qInt 4)
  let p2 := qSub t2.1 (qInt 16)
  let p3 := qSub t3.1 (qInt 64)
  let e1 := p1
  let e2 := qMul (qMk 1 2) (qSub (qMul p1 p1) p2)
  let e3 := qMul (qMk 1 6) (qAdd (qSub (qMul (qMul p1 p1) p1) (qMul (qInt 3) (qMul p1 p2))) (qMul (qInt 2) p3))
  (t1.2 == q0) && (t2.2 == q0) && (t3.2 == q0) &&
  (e1 == qMk 164 25) && (e2 == qMk 1408 125) && (e3 == qMk 1024 625)

theorem centeredSquare_eq_verified : checkCenteredSquareEq = true := rfl
theorem centeredSquare_P3_verified : checkCenteredSquareP3 = true := rfl

-- ============================================================================
-- 2. Regular Pentagon in Q(zeta_5) = Q[w]/(w^4 + w^3 + w^2 + w + 1)
-- ============================================================================

abbrev QH := QRat × QRat × QRat × QRat

def qh0 : QH := (q0, q0, q0, q0)
def qh1 : QH := (q1, q0, q0, q0)

def qhAdd (a b : QH) : QH :=
  (qAdd a.1 b.1, qAdd a.2.1 b.2.1, qAdd a.2.2.1 b.2.2.1, qAdd a.2.2.2 b.2.2.2)

def qhSub (a b : QH) : QH :=
  (qSub a.1 b.1, qSub a.2.1 b.2.1, qSub a.2.2.1 b.2.2.1, qSub a.2.2.2 b.2.2.2)

def qhNeg (a : QH) : QH :=
  (qNeg a.1, qNeg a.2.1, qNeg a.2.2.1, qNeg a.2.2.2)

def qhScale (c : QRat) (a : QH) : QH :=
  if c.num == 0 then qh0
  else (qMul c a.1, qMul c a.2.1, qMul c a.2.2.1, qMul c a.2.2.2)

def cycMul (a b : QH) : QH :=
  if a == qh0 || b == qh0 then qh0
  else
    let (a0, a1, a2, a3) := a
    let (b0, b1, b2, b3) := b
    let c0 := qMul a0 b0
    let c1 := qAdd (qMul a0 b1) (qMul a1 b0)
    let c2 := qAdd (qAdd (qMul a0 b2) (qMul a1 b1)) (qMul a2 b0)
    let c3 := qAdd (qAdd (qMul a0 b3) (qMul a1 b2)) (qAdd (qMul a2 b1) (qMul a3 b0))
    let c4 := qAdd (qAdd (qMul a1 b3) (qMul a2 b2)) (qMul a3 b1)
    let c5 := qAdd (qMul a2 b3) (qMul a3 b2)
    let c6 := qMul a3 b3
    (qSub (qAdd c0 c5) c4,
     qSub (qAdd c1 c6) c4,
     qSub c2 c4,
     qSub c3 c4)

def cycConj (a : QH) : QH :=
  let (a0, a1, a2, a3) := a
  (qSub a0 a1, qNeg a1, qSub a3 a1, qSub a2 a1)

def zPent : Vec5 QH :=
  ⟨(q1, q0, q0, q0),
   (q0, q1, q0, q0),
   (q0, q0, q1, q0),
   (q0, q0, q0, q1),
   (qInt (-1), qInt (-1), qInt (-1), qInt (-1))⟩

def pentInv_0_1 : QH := (qMk (4) 5, qMk (3) 5, qMk (2) 5, qMk (1) 5)
def pentInv_0_2 : QH := (qMk (2) 5, qMk (-1) 5, qMk (1) 5, qMk (-2) 5)
def pentInv_0_3 : QH := (qMk (3) 5, qMk (1) 5, qMk (-1) 5, qMk (2) 5)
def pentInv_0_4 : QH := (qMk (1) 5, qMk (-3) 5, qMk (-2) 5, qMk (-1) 5)
def pentInv_1_2 : QH := (qMk (-1) 5, qMk (-2) 5, qMk (-3) 5, qMk (-4) 5)
def pentInv_1_3 : QH := (qMk (-3) 5, qMk (-1) 5, qMk (-4) 5, qMk (-2) 5)
def pentInv_1_4 : QH := (qMk (-2) 5, qMk (-4) 5, qMk (-1) 5, qMk (-3) 5)
def pentInv_2_3 : QH := (qMk (-1) 5, qMk (-2) 5, qMk (-3) 5, qMk (1) 5)
def pentInv_2_4 : QH := (qMk (2) 5, qMk (-1) 5, qMk (1) 5, qMk (3) 5)
def pentInv_3_4 : QH := (qMk (-1) 5, qMk (-2) 5, qMk (2) 5, qMk (1) 5)

def pentInvCore : Nat → Nat → QH
  | 0, 1 => pentInv_0_1 | 0, 2 => pentInv_0_2 | 0, 3 => pentInv_0_3 | 0, 4 => pentInv_0_4
  | 1, 2 => pentInv_1_2 | 1, 3 => pentInv_1_3 | 1, 4 => pentInv_1_4
  | 2, 3 => pentInv_2_3 | 2, 4 => pentInv_2_4
  | 3, 4 => pentInv_3_4
  | _, _ => qh0

def pentInv (j k : Nat) : QH :=
  if j < k then pentInvCore j k
  else if k < j then qhNeg (pentInvCore k j)
  else qh0

def checkPentagonInvs : Bool :=
  all5 fun j => all5 fun k =>
    if j < k then cycMul (qhSub (zPent.get j) (zPent.get k)) (pentInv j k) == qh1 else true

def checkPentagonEq : Bool :=
  all5 fun j =>
    let lhs := sum5 qhAdd fun k => if j == k then qh0 else pentInv j k
    lhs == qhScale (qInt 2) (cycConj (zPent.get j))

def APent : Mat5 QH :=
  Mat5.ofFn fun j k =>
    if j != k then
      let iv := pentInv j k
      qhNeg (cycMul iv iv)
    else
      sum5 qhAdd fun m => if j == m then qh0 else let iv := pentInv j m; cycMul iv iv

def BPent : Mat5 QH :=
  Mat5.ofFn fun i j => sum5 qhAdd fun k => cycMul (APent.get i k) (cycConj (APent.get k j))

def checkPentagonP3 : Bool :=
  let t1 := tr5 qhAdd BPent
  let t2 := trProd5 qhAdd cycMul BPent BPent
  let B2 := matMul5 qhAdd cycMul BPent BPent
  let t3 := trProd5 qhAdd cycMul B2 BPent
  let isRat (x : QH) := x.2.1 == q0 && x.2.2.1 == q0 && x.2.2.2 == q0
  let p1 := qSub t1.1 (qInt 4)
  let p2 := qSub t2.1 (qInt 16)
  let p3 := qSub t3.1 (qInt 64)
  let e1 := p1
  let e2 := qMul (qMk 1 2) (qSub (qMul p1 p1) p2)
  let e3 := qMul (qMk 1 6) (qAdd (qSub (qMul (qMul p1 p1) p1) (qMul (qInt 3) (qMul p1 p2))) (qMul (qInt 2) p3))
  isRat t1 && isRat t2 && isRat t3 &&
  (e1 == qInt 2) && (e2 == qInt 1) && (e3 == q0)

theorem pentagon_invs_verified : checkPentagonInvs = true := rfl
theorem pentagon_eq_verified : checkPentagonEq = true := rfl
theorem pentagon_P3_verified : checkPentagonP3 = true := rfl

-- ============================================================================
-- 3. Collinear Hermite H5 in Q(sqrt(10))[r1, r2]
-- ============================================================================

abbrev Q10 := QRat × QRat
def q10_0 : Q10 := (q0, q0)
def q10_1 : Q10 := (q1, q0)
def q10Add (a b : Q10) : Q10 := (qAdd a.1 b.1, qAdd a.2 b.2)
def q10Sub (a b : Q10) : Q10 := (qSub a.1 b.1, qSub a.2 b.2)
def q10Neg (a : Q10) : Q10 := (qNeg a.1, qNeg a.2)
def q10Scale (c : QRat) (a : Q10) : Q10 := (qMul c a.1, qMul c a.2)
def q10Mul (a b : Q10) : Q10 :=
  if a == q10_0 || b == q10_0 then q10_0
  else (qAdd (qMul a.1 b.1) (qMul (qInt 10) (qMul a.2 b.2)),
        qAdd (qMul a.1 b.2) (qMul a.2 b.1))

def R1sq : Q10 := (qMk 5 2, qMk 1 2)
def R2sq : Q10 := (qMk 5 2, qMk (-1) 2)
def R12sq : Q10 := (qMk 15 4, q0)

abbrev ColH5 := Q10 × Q10 × Q10 × Q10
def col0 : ColH5 := (q10_0, q10_0, q10_0, q10_0)
def col1 : ColH5 := (q10_1, q10_0, q10_0, q10_0)
def colAdd (a b : ColH5) : ColH5 :=
  (q10Add a.1 b.1, q10Add a.2.1 b.2.1, q10Add a.2.2.1 b.2.2.1, q10Add a.2.2.2 b.2.2.2)
def colSub (a b : ColH5) : ColH5 :=
  (q10Sub a.1 b.1, q10Sub a.2.1 b.2.1, q10Sub a.2.2.1 b.2.2.1, q10Sub a.2.2.2 b.2.2.2)
def colNeg (a : ColH5) : ColH5 :=
  (q10Neg a.1, q10Neg a.2.1, q10Neg a.2.2.1, q10Neg a.2.2.2)
def colScale (c : QRat) (a : ColH5) : ColH5 :=
  (q10Scale c a.1, q10Scale c a.2.1, q10Scale c a.2.2.1, q10Scale c a.2.2.2)
def colMul (a b : ColH5) : ColH5 :=
  if a == col0 || b == col0 then col0
  else
    let (a0, a1, a2, a3) := a
    let (b0, b1, b2, b3) := b
    let r0 := q10Add (q10Add (q10Mul a0 b0) (q10Mul R1sq (q10Mul a1 b1)))
                     (q10Add (q10Mul R2sq (q10Mul a2 b2)) (q10Mul R12sq (q10Mul a3 b3)))
    let r1 := q10Add (q10Add (q10Mul a0 b1) (q10Mul a1 b0))
                     (q10Mul R2sq (q10Add (q10Mul a2 b3) (q10Mul a3 b2)))
    let r2 := q10Add (q10Add (q10Mul a0 b2) (q10Mul a2 b0))
                     (q10Mul R1sq (q10Add (q10Mul a1 b3) (q10Mul a3 b1)))
    let r3 := q10Add (q10Add (q10Mul a0 b3) (q10Mul a3 b0))
                     (q10Add (q10Mul a1 b2) (q10Mul a2 b1))
    (r0, r1, r2, r3)

def zCol : Vec5 ColH5 :=
  ⟨col0,
   (q10_0, q10_1, q10_0, q10_0),
   (q10_0, q10Neg q10_1, q10_0, q10_0),
   (q10_0, q10_0, q10_1, q10_0),
   (q10_0, q10_0, q10Neg q10_1, q10_0)⟩

def colInv_0_1 : ColH5 := (q10_0, (qMk (-2) 3, qMk (2) 15), q10_0, q10_0)
def colInv_0_2 : ColH5 := (q10_0, (qMk (2) 3, qMk (-2) 15), q10_0, q10_0)
def colInv_0_3 : ColH5 := (q10_0, q10_0, (qMk (-2) 3, qMk (-2) 15), q10_0)
def colInv_0_4 : ColH5 := (q10_0, q10_0, (qMk (2) 3, qMk (2) 15), q10_0)
def colInv_1_2 : ColH5 := (q10_0, (qMk (1) 3, qMk (-1) 15), q10_0, q10_0)
def colInv_1_3 : ColH5 := (q10_0, (q0, qMk (1) 10), (q0, qMk (1) 10), q10_0)
def colInv_1_4 : ColH5 := (q10_0, (q0, qMk (1) 10), (q0, qMk (-1) 10), q10_0)
def colInv_2_3 : ColH5 := (q10_0, (q0, qMk (-1) 10), (q0, qMk (1) 10), q10_0)
def colInv_2_4 : ColH5 := (q10_0, (q0, qMk (-1) 10), (q0, qMk (-1) 10), q10_0)
def colInv_3_4 : ColH5 := (q10_0, q10_0, (qMk (1) 3, qMk (1) 15), q10_0)

def colInvCore : Nat → Nat → ColH5
  | 0, 1 => colInv_0_1 | 0, 2 => colInv_0_2 | 0, 3 => colInv_0_3 | 0, 4 => colInv_0_4
  | 1, 2 => colInv_1_2 | 1, 3 => colInv_1_3 | 1, 4 => colInv_1_4
  | 2, 3 => colInv_2_3 | 2, 4 => colInv_2_4
  | 3, 4 => colInv_3_4
  | _, _ => col0

def colInv (j k : Nat) : ColH5 :=
  if j < k then colInvCore j k
  else if k < j then colNeg (colInvCore k j)
  else col0

def checkCollinearInvs : Bool :=
  all5 fun j => all5 fun k =>
    if j < k then colMul (colSub (zCol.get j) (zCol.get k)) (colInv j k) == col1 else true

def checkCollinearEq : Bool :=
  all5 fun j =>
    let lhs := sum5 colAdd fun k => if j == k then col0 else colInv j k
    lhs == zCol.get j

def ACol : Mat5 ColH5 :=
  Mat5.ofFn fun j k =>
    if j != k then
      let iv := colInv j k
      colNeg (colScale (qInt 2) (colMul iv iv))
    else
      sum5 colAdd fun m => if j == m then col0 else let iv := colInv j m; colScale (qInt 2) (colMul iv iv)

def BCol : Mat5 ColH5 := matMul5 colAdd colMul ACol ACol

def checkCollinearP3 : Bool :=
  let t1 := tr5 colAdd BCol
  let t2 := trProd5 colAdd colMul BCol BCol
  let B2 := matMul5 colAdd colMul BCol BCol
  let t3 := trProd5 colAdd colMul B2 BCol
  let isRat (x : ColH5) := x.1.2 == q0 && x.2.1 == q10_0 && x.2.2.1 == q10_0 && x.2.2.2 == q10_0
  let p1 := qSub t1.1.1 (qInt 4)
  let p2 := qSub t2.1.1 (qInt 16)
  let p3 := qSub t3.1.1 (qInt 64)
  let e1 := p1
  let e2 := qMul (qMk 1 2) (qSub (qMul p1 p1) p2)
  let e3 := qMul (qMk 1 6) (qAdd (qSub (qMul (qMul p1 p1) p1) (qMul (qInt 3) (qMul p1 p2))) (qMul (qInt 2) p3))
  isRat t1 && isRat t2 && isRat t3 &&
  (e1 == qInt 116) && (e2 == qInt 3904) && (e3 == qInt 36864)

theorem collinear_invs_verified : checkCollinearInvs = true := rfl
theorem collinear_eq_verified : checkCollinearEq = true := rfl
theorem collinear_P3_verified : checkCollinearP3 = true := rfl

-- ============================================================================
-- 4. Nonclassical E_- and E_+ in the 16-dim tower over Q[H]/(Q*(H))
--    Q*(H) = 10 H^4 - 65 H^3 + 140 H^2 - 97 H + 6 = 0
--    H^4 = -3/5 + (97/10) H - 14 H^2 + (13/2) H^3
-- ============================================================================

def qhMulH (a : QH) : QH :=
  let (a0, a1, a2, a3) := a
  if a3.num == 0 then (q0, a0, a1, a2)
  else
    (qMul (qMk (-3) 5) a3,
     qAdd a0 (qMul (qMk 97 10) a3),
     qAdd a1 (qMul (qInt (-14)) a3),
     qAdd a2 (qMul (qMk 13 2) a3))

def qhMul (a b : QH) : QH :=
  if a == qh0 || b == qh0 then qh0
  else
    let (b0, b1, b2, b3) := b
    let t0 := qhScale b0 a
    let aH := qhMulH a
    let t1 := qhScale b1 aH
    let aH2 := qhMulH aH
    let t2 := qhScale b2 aH2
    let aH3 := qhMulH aH2
    let t3 := qhScale b3 aH3
    qhAdd (qhAdd t0 t1) (qhAdd t2 t3)

def JH : QH := (qMk 975 92, qMk (-2430) 92, qMk 1775 92, qMk (-350) 92)
def HJH : QH := qhMulH JH

abbrev K4 := QH × QH × QH × QH
def k0 : K4 := (qh0, qh0, qh0, qh0)
def k1 : K4 := (qh1, qh0, qh0, qh0)
def kh : K4 := (qh0, qh1, qh0, qh0)
def keta : K4 := (qh0, qh0, qh1, qh0)
def kheta : K4 := (qh0, qh0, qh0, qh1)

def kAdd (a b : K4) : K4 :=
  (qhAdd a.1 b.1, qhAdd a.2.1 b.2.1, qhAdd a.2.2.1 b.2.2.1, qhAdd a.2.2.2 b.2.2.2)
def kSub (a b : K4) : K4 :=
  (qhSub a.1 b.1, qhSub a.2.1 b.2.1, qhSub a.2.2.1 b.2.2.1, qhSub a.2.2.2 b.2.2.2)
def kNeg (a : K4) : K4 :=
  (qhNeg a.1, qhNeg a.2.1, qhNeg a.2.2.1, qhNeg a.2.2.2)
def kScaleQ (c : QRat) (a : K4) : K4 :=
  if c.num == 0 then k0
  else (qhScale c a.1, qhScale c a.2.1, qhScale c a.2.2.1, qhScale c a.2.2.2)
def kScale (c : QH) (a : K4) : K4 :=
  if c == qh0 || a == k0 then k0
  else (qhMul c a.1, qhMul c a.2.1, qhMul c a.2.2.1, qhMul c a.2.2.2)

def kMul (a b : K4) : K4 :=
  if a == k0 || b == k0 then k0
  else
    let (a0, a1, a2, a3) := a
    let (b0, b1, b2, b3) := b
    let c0 := qhAdd (qhAdd (qhMul a0 b0) (qhMulH (qhMul a1 b1)))
                    (qhAdd (qhMul JH (qhMul a2 b2)) (qhMul HJH (qhMul a3 b3)))
    let c1 := qhAdd (qhAdd (qhMul a0 b1) (qhMul a1 b0))
                    (qhMul JH (qhAdd (qhMul a2 b3) (qhMul a3 b2)))
    let c2 := qhAdd (qhAdd (qhMul a0 b2) (qhMul a2 b0))
                    (qhMulH (qhAdd (qhMul a1 b3) (qhMul a3 b1)))
    let c3 := qhAdd (qhAdd (qhMul a0 b3) (qhMul a3 b0))
                    (qhAdd (qhMul a1 b2) (qhMul a2 b1))
    (c0, c1, c2, c3)

def JInv : QH := (qMk (-346) 345, qMk (1181) 69, qMk (-824) 69, qMk (52) 23)
theorem JInv_verified : qhMul JH JInv = qh1 := rfl

def epsK : K4 := kScale (qhMul (qMk (-5) 2, qMk 5 2, q0, q0) JInv) kheta
def u1K : K4 := kScaleQ (qMk 1 2) (kAdd kh keta)
def u2K : K4 := kScaleQ (qMk 1 2) (kSub kh keta)
def v1K : K4 := kScaleQ (qMk 1 4) (kAdd ((qInt 5, qInt (-1), q0, q0), qh0, qh0, qh0) (kScaleQ (qInt 2) epsK))
def v2K : K4 := kScaleQ (qMk 1 4) (kSub ((qInt 5, qInt (-1), q0, q0), qh0, qh0, qh0) (kScaleQ (qInt 2) epsK))
def x1K : K4 := kScaleQ (qMk (-1) 2) u1K
def x2K : K4 := kScaleQ (qMk (-1) 2) u2K
def mY1 : K4 := kNeg (kSub v1K (kMul x1K x1K))
def mY2 : K4 := kNeg (kSub v2K (kMul x2K x2K))
def mY12 : K4 := kMul mY1 mY2

abbrev C16 := K4 × K4 × K4 × K4
def c0 : C16 := (k0, k0, k0, k0)
def c1 : C16 := (k1, k0, k0, k0)
def cAdd (a b : C16) : C16 :=
  (kAdd a.1 b.1, kAdd a.2.1 b.2.1, kAdd a.2.2.1 b.2.2.1, kAdd a.2.2.2 b.2.2.2)
def cSub (a b : C16) : C16 :=
  (kSub a.1 b.1, kSub a.2.1 b.2.1, kSub a.2.2.1 b.2.2.1, kSub a.2.2.2 b.2.2.2)
def cNeg (a : C16) : C16 :=
  (kNeg a.1, kNeg a.2.1, kNeg a.2.2.1, kNeg a.2.2.2)
def cConj (a : C16) : C16 :=
  (a.1, kNeg a.2.1, kNeg a.2.2.1, a.2.2.2)
def cScaleQ (s : QRat) (a : C16) : C16 :=
  (kScaleQ s a.1, kScaleQ s a.2.1, kScaleQ s a.2.2.1, kScaleQ s a.2.2.2)

def cMul (a b : C16) : C16 :=
  if a == c0 || b == c0 then c0
  else
    let (a0, a1, a2, a3) := a
    let (b0, b1, b2, b3) := b
    let r0 := kAdd (kAdd (kMul a0 b0) (kMul mY1 (kMul a1 b1)))
                   (kAdd (kMul mY2 (kMul a2 b2)) (kMul mY12 (kMul a3 b3)))
    let r1 := kAdd (kAdd (kMul a0 b1) (kMul a1 b0))
                   (kMul mY2 (kAdd (kMul a2 b3) (kMul a3 b2)))
    let r2 := kAdd (kAdd (kMul a0 b2) (kMul a2 b0))
                   (kMul mY1 (kAdd (kMul a1 b3) (kMul a3 b1)))
    let r3 := kAdd (kAdd (kMul a0 b3) (kMul a3 b0))
                   (kAdd (kMul a1 b2) (kMul a2 b1))
    (r0, r1, r2, r3)

def zNC : Vec5 C16 :=
  ⟨(kh, k0, k0, k0),
   (x1K, k1, k0, k0),
   (x1K, kNeg k1, k0, k0),
   (x2K, k0, k1, k0),
   (x2K, k0, kNeg k1, k0)⟩

def ncInv_0_1 : C16 :=
  ((qh0, (qMk (1) 2, q0, q0, q0), (qMk (6) 23, qMk (-175) 138, qMk (18) 23, qMk (-10) 69), qh0), ((qMk (58) 69, qMk (-175) 207, qMk (12) 23, qMk (-20) 207), qh0, qh0, (qMk (-196) 1035, qMk (-88) 207, qMk (71) 207, qMk (-14) 207)), k0, k0)
def ncInv_0_2 : C16 :=
  ((qh0, (qMk (1) 2, q0, q0, q0), (qMk (6) 23, qMk (-175) 138, qMk (18) 23, qMk (-10) 69), qh0), ((qMk (-58) 69, qMk (175) 207, qMk (-12) 23, qMk (20) 207), qh0, qh0, (qMk (196) 1035, qMk (88) 207, qMk (-71) 207, qMk (14) 207)), k0, k0)
def ncInv_0_3 : C16 :=
  ((qh0, (qMk (1) 2, q0, q0, q0), (qMk (-6) 23, qMk (175) 138, qMk (-18) 23, qMk (10) 69), qh0), k0, ((qMk (58) 69, qMk (-175) 207, qMk (12) 23, qMk (-20) 207), qh0, qh0, (qMk (196) 1035, qMk (88) 207, qMk (-71) 207, qMk (14) 207)), k0)
def ncInv_0_4 : C16 :=
  ((qh0, (qMk (1) 2, q0, q0, q0), (qMk (-6) 23, qMk (175) 138, qMk (-18) 23, qMk (10) 69), qh0), k0, ((qMk (-58) 69, qMk (175) 207, qMk (-12) 23, qMk (20) 207), qh0, qh0, (qMk (-196) 1035, qMk (-88) 207, qMk (71) 207, qMk (-14) 207)), k0)
def ncInv_1_2 : C16 :=
  (k0, ((qMk (-44) 69, qMk (-562) 207, qMk (48) 23, qMk (-80) 207), qh0, qh0, (qMk (-892) 1035, qMk (1754) 207, qMk (-1216) 207, qMk (232) 207)), k0, k0)
def ncInv_1_3 : C16 :=
  ((qh0, qh0, (qMk (-11) 92, qMk (-175) 276, qMk (9) 23, qMk (-5) 69), qh0), ((qMk (-6) 23, qMk (43) 46, qMk (-18) 23, qMk (10) 69), qh0, qh0, (qMk (116) 345, qMk (-307) 69, qMk (143) 46, qMk (-41) 69)), ((qMk (6) 23, qMk (-43) 46, qMk (18) 23, qMk (-10) 69), qh0, qh0, (qMk (116) 345, qMk (-307) 69, qMk (143) 46, qMk (-41) 69)), (qh0, qh0, (qMk (8) 345, qMk (1064) 1035, qMk (-142) 207, qMk (28) 207), qh0))
def ncInv_1_4 : C16 :=
  ((qh0, qh0, (qMk (-11) 92, qMk (-175) 276, qMk (9) 23, qMk (-5) 69), qh0), ((qMk (-6) 23, qMk (43) 46, qMk (-18) 23, qMk (10) 69), qh0, qh0, (qMk (116) 345, qMk (-307) 69, qMk (143) 46, qMk (-41) 69)), ((qMk (-6) 23, qMk (43) 46, qMk (-18) 23, qMk (10) 69), qh0, qh0, (qMk (-116) 345, qMk (307) 69, qMk (-143) 46, qMk (41) 69)), (qh0, qh0, (qMk (-8) 345, qMk (-1064) 1035, qMk (142) 207, qMk (-28) 207), qh0))
def ncInv_2_3 : C16 :=
  ((qh0, qh0, (qMk (-11) 92, qMk (-175) 276, qMk (9) 23, qMk (-5) 69), qh0), ((qMk (6) 23, qMk (-43) 46, qMk (18) 23, qMk (-10) 69), qh0, qh0, (qMk (-116) 345, qMk (307) 69, qMk (-143) 46, qMk (41) 69)), ((qMk (6) 23, qMk (-43) 46, qMk (18) 23, qMk (-10) 69), qh0, qh0, (qMk (116) 345, qMk (-307) 69, qMk (143) 46, qMk (-41) 69)), (qh0, qh0, (qMk (-8) 345, qMk (-1064) 1035, qMk (142) 207, qMk (-28) 207), qh0))
def ncInv_2_4 : C16 :=
  ((qh0, qh0, (qMk (-11) 92, qMk (-175) 276, qMk (9) 23, qMk (-5) 69), qh0), ((qMk (6) 23, qMk (-43) 46, qMk (18) 23, qMk (-10) 69), qh0, qh0, (qMk (-116) 345, qMk (307) 69, qMk (-143) 46, qMk (41) 69)), ((qMk (-6) 23, qMk (43) 46, qMk (-18) 23, qMk (10) 69), qh0, qh0, (qMk (-116) 345, qMk (307) 69, qMk (-143) 46, qMk (41) 69)), (qh0, qh0, (qMk (8) 345, qMk (1064) 1035, qMk (-142) 207, qMk (28) 207), qh0))
def ncInv_3_4 : C16 :=
  (k0, k0, ((qMk (-44) 69, qMk (-562) 207, qMk (48) 23, qMk (-80) 207), qh0, qh0, (qMk (892) 1035, qMk (-1754) 207, qMk (1216) 207, qMk (-232) 207)), k0)

def ncInvCore : Nat → Nat → C16
  | 0, 1 => ncInv_0_1 | 0, 2 => ncInv_0_2 | 0, 3 => ncInv_0_3 | 0, 4 => ncInv_0_4
  | 1, 2 => ncInv_1_2 | 1, 3 => ncInv_1_3 | 1, 4 => ncInv_1_4
  | 2, 3 => ncInv_2_3 | 2, 4 => ncInv_2_4
  | 3, 4 => ncInv_3_4
  | _, _ => c0

def ncInv (j k : Nat) : C16 :=
  if j < k then ncInvCore j k
  else if k < j then cNeg (ncInvCore k j)
  else c0

def checkNCInvs : Bool :=
  all5 fun j => all5 fun k =>
    if j < k then cMul (cSub (zNC.get j) (zNC.get k)) (ncInv j k) == c1 else true

def checkNCEq : Bool :=
  all5 fun j =>
    let lhs := sum5 cAdd fun k => if j == k then c0 else ncInv j k
    lhs == cScaleQ (qInt 2) (cConj (zNC.get j))

def ANC : Mat5 C16 :=
  Mat5.ofFn fun j k =>
    if j != k then
      let iv := ncInv j k
      cNeg (cMul iv iv)
    else
      sum5 cAdd fun m => if j == m then c0 else let iv := ncInv j m; cMul iv iv

def ANC_w_r0 : Vec5 C16 := ⟨
  (((qMk (-58) 69, qMk (244) 207, qMk (10) 69, qMk (20) 207), qh0, qh0, qh0), k0, k0, k0),
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (-32) 45, qMk (19) 9, qMk (-11) 9, qMk (2) 9)), (qh0, (qMk (-2) 23, qMk (-13) 69, qMk (-31) 207, qMk (10) 207), (qMk (-2) 5, qMk (31) 15, qMk (-11) 9, qMk (2) 9), qh0), k0, k0),
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (-32) 45, qMk (19) 9, qMk (-11) 9, qMk (2) 9)), (qh0, (qMk (2) 23, qMk (13) 69, qMk (31) 207, qMk (-10) 207), (qMk (2) 5, qMk (-31) 15, qMk (11) 9, qMk (-2) 9), qh0), k0, k0),
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (32) 45, qMk (-19) 9, qMk (11) 9, qMk (-2) 9)), k0, (qh0, (qMk (-2) 23, qMk (-13) 69, qMk (-31) 207, qMk (10) 207), (qMk (2) 5, qMk (-31) 15, qMk (11) 9, qMk (-2) 9), qh0), k0),
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (32) 45, qMk (-19) 9, qMk (11) 9, qMk (-2) 9)), k0, (qh0, (qMk (2) 23, qMk (13) 69, qMk (31) 207, qMk (-10) 207), (qMk (-2) 5, qMk (31) 15, qMk (-11) 9, qMk (2) 9), qh0), k0)
⟩
def ANC_w_r1 : Vec5 C16 := ⟨
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (-32) 45, qMk (19) 9, qMk (-11) 9, qMk (2) 9)), (qh0, (qMk (-2) 23, qMk (-13) 69, qMk (-31) 207, qMk (10) 207), (qMk (-2) 5, qMk (31) 15, qMk (-11) 9, qMk (2) 9), qh0), k0, k0),
  (((qMk (281) 552, qMk (-9109) 828, qMk (5305) 552, qMk (-1595) 828), qh0, qh0, (qMk (58) 207, qMk (440) 207, qMk (-355) 207, qMk (70) 207)), (qh0, (qMk (-50) 69, qMk (940) 207, qMk (-680) 207, qMk (160) 207), (qMk (50) 69, qMk (-1216) 207, qMk (96) 23, qMk (-160) 207), qh0), k0, k0),
  (((qMk (22) 69, qMk (281) 207, qMk (-24) 23, qMk (40) 207), qh0, qh0, (qMk (446) 1035, qMk (-877) 207, qMk (608) 207, qMk (-116) 207)), k0, k0, k0),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), ((qMk (16) 23, qMk (-1918) 345, qMk (938) 207, qMk (-172) 207), qh0, qh0, qh0)),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), ((qMk (-16) 23, qMk (1918) 345, qMk (-938) 207, qMk (172) 207), qh0, qh0, qh0))
⟩
def ANC_w_r2 : Vec5 C16 := ⟨
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (-32) 45, qMk (19) 9, qMk (-11) 9, qMk (2) 9)), (qh0, (qMk (2) 23, qMk (13) 69, qMk (31) 207, qMk (-10) 207), (qMk (2) 5, qMk (-31) 15, qMk (11) 9, qMk (-2) 9), qh0), k0, k0),
  (((qMk (22) 69, qMk (281) 207, qMk (-24) 23, qMk (40) 207), qh0, qh0, (qMk (446) 1035, qMk (-877) 207, qMk (608) 207, qMk (-116) 207)), k0, k0, k0),
  (((qMk (281) 552, qMk (-9109) 828, qMk (5305) 552, qMk (-1595) 828), qh0, qh0, (qMk (58) 207, qMk (440) 207, qMk (-355) 207, qMk (70) 207)), (qh0, (qMk (50) 69, qMk (-940) 207, qMk (680) 207, qMk (-160) 207), (qMk (-50) 69, qMk (1216) 207, qMk (-96) 23, qMk (160) 207), qh0), k0, k0),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), ((qMk (-16) 23, qMk (1918) 345, qMk (-938) 207, qMk (172) 207), qh0, qh0, qh0)),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), ((qMk (16) 23, qMk (-1918) 345, qMk (938) 207, qMk (-172) 207), qh0, qh0, qh0))
⟩
def ANC_w_r3 : Vec5 C16 := ⟨
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (32) 45, qMk (-19) 9, qMk (11) 9, qMk (-2) 9)), k0, (qh0, (qMk (-2) 23, qMk (-13) 69, qMk (-31) 207, qMk (10) 207), (qMk (2) 5, qMk (-31) 15, qMk (11) 9, qMk (-2) 9), qh0), k0),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), ((qMk (16) 23, qMk (-1918) 345, qMk (938) 207, qMk (-172) 207), qh0, qh0, qh0)),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), ((qMk (-16) 23, qMk (1918) 345, qMk (-938) 207, qMk (172) 207), qh0, qh0, qh0)),
  (((qMk (281) 552, qMk (-9109) 828, qMk (5305) 552, qMk (-1595) 828), qh0, qh0, (qMk (-58) 207, qMk (-440) 207, qMk (355) 207, qMk (-70) 207)), k0, (qh0, (qMk (-50) 69, qMk (940) 207, qMk (-680) 207, qMk (160) 207), (qMk (-50) 69, qMk (1216) 207, qMk (-96) 23, qMk (160) 207), qh0), k0),
  (((qMk (22) 69, qMk (281) 207, qMk (-24) 23, qMk (40) 207), qh0, qh0, (qMk (-446) 1035, qMk (877) 207, qMk (-608) 207, qMk (116) 207)), k0, k0, k0)
⟩
def ANC_w_r4 : Vec5 C16 := ⟨
  (((qMk (29) 138, qMk (-61) 207, qMk (-5) 138, qMk (-5) 207), qh0, qh0, (qMk (32) 45, qMk (-19) 9, qMk (11) 9, qMk (-2) 9)), k0, (qh0, (qMk (2) 23, qMk (13) 69, qMk (31) 207, qMk (-10) 207), (qMk (-2) 5, qMk (31) 15, qMk (-11) 9, qMk (2) 9), qh0), k0),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (28) 69, qMk (-901) 414, qMk (79) 46, qMk (-85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), ((qMk (-16) 23, qMk (1918) 345, qMk (-938) 207, qMk (172) 207), qh0, qh0, qh0)),
  (((qMk (-191) 368, qMk (2743) 552, qMk (-4709) 1104, qMk (485) 552), qh0, qh0, qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (56) 345, qMk (-3941) 2070, qMk (611) 414, qMk (-19) 69), qh0), (qh0, (qMk (-28) 69, qMk (901) 414, qMk (-79) 46, qMk (85) 207), (qMk (-56) 345, qMk (3941) 2070, qMk (-611) 414, qMk (19) 69), qh0), ((qMk (16) 23, qMk (-1918) 345, qMk (938) 207, qMk (-172) 207), qh0, qh0, qh0)),
  (((qMk (22) 69, qMk (281) 207, qMk (-24) 23, qMk (40) 207), qh0, qh0, (qMk (-446) 1035, qMk (877) 207, qMk (-608) 207, qMk (116) 207)), k0, k0, k0),
  (((qMk (281) 552, qMk (-9109) 828, qMk (5305) 552, qMk (-1595) 828), qh0, qh0, (qMk (-58) 207, qMk (-440) 207, qMk (355) 207, qMk (-70) 207)), k0, (qh0, (qMk (50) 69, qMk (-940) 207, qMk (680) 207, qMk (-160) 207), (qMk (50) 69, qMk (-1216) 207, qMk (96) 23, qMk (-160) 207), qh0), k0)
⟩
def ANC_w : Mat5 C16 := ⟨ANC_w_r0, ANC_w_r1, ANC_w_r2, ANC_w_r3, ANC_w_r4⟩

def BNC_w_r0 : Vec5 C16 := ⟨
  (((qMk (3292) 1035, qMk (-176) 3105, qMk (-932) 207, qMk (1816) 621), qh0, qh0, qh0), k0, k0, k0),
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (976) 1035, qMk (-16886) 3105, qMk (278) 69, qMk (-356) 621)), (qh0, (qMk (52) 69, qMk (658) 115, qMk (-2782) 621, qMk (292) 621), (qMk (116) 115, qMk (-20186) 1035, qMk (10334) 621, qMk (-2372) 621), qh0), k0, k0),
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (976) 1035, qMk (-16886) 3105, qMk (278) 69, qMk (-356) 621)), (qh0, (qMk (-52) 69, qMk (-658) 115, qMk (2782) 621, qMk (-292) 621), (qMk (-116) 115, qMk (20186) 1035, qMk (-10334) 621, qMk (2372) 621), qh0), k0, k0),
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (-976) 1035, qMk (16886) 3105, qMk (-278) 69, qMk (356) 621)), k0, (qh0, (qMk (52) 69, qMk (658) 115, qMk (-2782) 621, qMk (292) 621), (qMk (-116) 115, qMk (20186) 1035, qMk (-10334) 621, qMk (2372) 621), qh0), k0),
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (-976) 1035, qMk (16886) 3105, qMk (-278) 69, qMk (356) 621)), k0, (qh0, (qMk (-52) 69, qMk (-658) 115, qMk (2782) 621, qMk (-292) 621), (qMk (116) 115, qMk (-20186) 1035, qMk (10334) 621, qMk (-2372) 621), qh0), k0)
⟩
def BNC_w_r1 : Vec5 C16 := ⟨
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (976) 1035, qMk (-16886) 3105, qMk (278) 69, qMk (-356) 621)), (qh0, (qMk (-52) 69, qMk (-658) 115, qMk (2782) 621, qMk (-292) 621), (qMk (-116) 115, qMk (20186) 1035, qMk (-10334) 621, qMk (2372) 621), qh0), k0, k0),
  (((qMk (1586) 1035, qMk (3934) 621, qMk (-272) 207, qMk (560) 621), qh0, qh0, (qMk (-68) 1035, qMk (-37058) 3105, qMk (1514) 207, qMk (-836) 621)), k0, k0, k0),
  (((qMk (259) 2070, qMk (-18691) 3105, qMk (1195) 414, qMk (-1) 621), qh0, qh0, (qMk (-908) 1035, qMk (53944) 3105, qMk (-2348) 207, qMk (1192) 621)), (qh0, (qMk (164) 45, qMk (-538) 135, qMk (94) 27, qMk (-20) 27), (qMk (1844) 1035, qMk (-73114) 3105, qMk (5846) 345, qMk (-10372) 3105), qh0), k0, k0),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), ((qMk (-16) 15, qMk (736) 45, qMk (-1792) 135, qMk (512) 135), qh0, qh0, qh0)),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), ((qMk (16) 15, qMk (-736) 45, qMk (1792) 135, qMk (-512) 135), qh0, qh0, qh0))
⟩
def BNC_w_r2 : Vec5 C16 := ⟨
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (976) 1035, qMk (-16886) 3105, qMk (278) 69, qMk (-356) 621)), (qh0, (qMk (52) 69, qMk (658) 115, qMk (-2782) 621, qMk (292) 621), (qMk (116) 115, qMk (-20186) 1035, qMk (10334) 621, qMk (-2372) 621), qh0), k0, k0),
  (((qMk (259) 2070, qMk (-18691) 3105, qMk (1195) 414, qMk (-1) 621), qh0, qh0, (qMk (-908) 1035, qMk (53944) 3105, qMk (-2348) 207, qMk (1192) 621)), (qh0, (qMk (-164) 45, qMk (538) 135, qMk (-94) 27, qMk (20) 27), (qMk (-1844) 1035, qMk (73114) 3105, qMk (-5846) 345, qMk (10372) 3105), qh0), k0, k0),
  (((qMk (1586) 1035, qMk (3934) 621, qMk (-272) 207, qMk (560) 621), qh0, qh0, (qMk (-68) 1035, qMk (-37058) 3105, qMk (1514) 207, qMk (-836) 621)), k0, k0, k0),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), ((qMk (16) 15, qMk (-736) 45, qMk (1792) 135, qMk (-512) 135), qh0, qh0, qh0)),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), ((qMk (-16) 15, qMk (736) 45, qMk (-1792) 135, qMk (512) 135), qh0, qh0, qh0))
⟩
def BNC_w_r3 : Vec5 C16 := ⟨
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (-976) 1035, qMk (16886) 3105, qMk (-278) 69, qMk (356) 621)), k0, (qh0, (qMk (-52) 69, qMk (-658) 115, qMk (2782) 621, qMk (-292) 621), (qMk (116) 115, qMk (-20186) 1035, qMk (10334) 621, qMk (-2372) 621), qh0), k0),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), ((qMk (-16) 15, qMk (736) 45, qMk (-1792) 135, qMk (512) 135), qh0, qh0, qh0)),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), ((qMk (16) 15, qMk (-736) 45, qMk (1792) 135, qMk (-512) 135), qh0, qh0, qh0)),
  (((qMk (1586) 1035, qMk (3934) 621, qMk (-272) 207, qMk (560) 621), qh0, qh0, (qMk (68) 1035, qMk (37058) 3105, qMk (-1514) 207, qMk (836) 621)), k0, k0, k0),
  (((qMk (259) 2070, qMk (-18691) 3105, qMk (1195) 414, qMk (-1) 621), qh0, qh0, (qMk (908) 1035, qMk (-53944) 3105, qMk (2348) 207, qMk (-1192) 621)), k0, (qh0, (qMk (164) 45, qMk (-538) 135, qMk (94) 27, qMk (-20) 27), (qMk (-1844) 1035, qMk (73114) 3105, qMk (-5846) 345, qMk (10372) 3105), qh0), k0)
⟩
def BNC_w_r4 : Vec5 C16 := ⟨
  (((qMk (-823) 1035, qMk (44) 3105, qMk (233) 207, qMk (-454) 621), qh0, qh0, (qMk (-976) 1035, qMk (16886) 3105, qMk (-278) 69, qMk (356) 621)), k0, (qh0, (qMk (52) 69, qMk (658) 115, qMk (-2782) 621, qMk (292) 621), (qMk (-116) 115, qMk (20186) 1035, qMk (-10334) 621, qMk (2372) 621), qh0), k0),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (80) 207, qMk (-6278) 3105, qMk (472) 3105, qMk (248) 1035), qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), ((qMk (16) 15, qMk (-736) 45, qMk (1792) 135, qMk (-512) 135), qh0, qh0, qh0)),
  (((qMk (-119) 276, qMk (-341) 2070, qMk (-1117) 828, qMk (-35) 414), qh0, qh0, qh0), (qh0, (qMk (-1496) 1035, qMk (3014) 621, qMk (-824) 207, qMk (376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), (qh0, (qMk (1496) 1035, qMk (-3014) 621, qMk (824) 207, qMk (-376) 621), (qMk (-80) 207, qMk (6278) 3105, qMk (-472) 3105, qMk (-248) 1035), qh0), ((qMk (-16) 15, qMk (736) 45, qMk (-1792) 135, qMk (512) 135), qh0, qh0, qh0)),
  (((qMk (259) 2070, qMk (-18691) 3105, qMk (1195) 414, qMk (-1) 621), qh0, qh0, (qMk (908) 1035, qMk (-53944) 3105, qMk (2348) 207, qMk (-1192) 621)), k0, (qh0, (qMk (-164) 45, qMk (538) 135, qMk (-94) 27, qMk (20) 27), (qMk (1844) 1035, qMk (-73114) 3105, qMk (5846) 345, qMk (-10372) 3105), qh0), k0),
  (((qMk (1586) 1035, qMk (3934) 621, qMk (-272) 207, qMk (560) 621), qh0, qh0, (qMk (68) 1035, qMk (37058) 3105, qMk (-1514) 207, qMk (836) 621)), k0, k0, k0)
⟩
def BNC_w : Mat5 C16 := ⟨BNC_w_r0, BNC_w_r1, BNC_w_r2, BNC_w_r3, BNC_w_r4⟩

def B2NC_w_r0 : Vec5 C16 := ⟨
  (((qMk (-7474384) 46575, qMk (390730304) 139725, qMk (-31324048) 9315, qMk (5410528) 5589), qh0, qh0, qh0), k0, k0, k0),
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (-380848) 46575, qMk (27237176) 139725, qMk (-4198664) 15525, qMk (520816) 5589)), (qh0, (qMk (303728) 15525, qMk (-10615784) 46575, qMk (46637336) 139725, qMk (-3182224) 27945), (qMk (34384) 621, qMk (-13920808) 15525, qMk (24988744) 27945, qMk (-30460592) 139725), qh0), k0, k0),
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (-380848) 46575, qMk (27237176) 139725, qMk (-4198664) 15525, qMk (520816) 5589)), (qh0, (qMk (-303728) 15525, qMk (10615784) 46575, qMk (-46637336) 139725, qMk (3182224) 27945), (qMk (-34384) 621, qMk (13920808) 15525, qMk (-24988744) 27945, qMk (30460592) 139725), qh0), k0, k0),
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (380848) 46575, qMk (-27237176) 139725, qMk (4198664) 15525, qMk (-520816) 5589)), k0, (qh0, (qMk (303728) 15525, qMk (-10615784) 46575, qMk (46637336) 139725, qMk (-3182224) 27945), (qMk (-34384) 621, qMk (13920808) 15525, qMk (-24988744) 27945, qMk (30460592) 139725), qh0), k0),
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (380848) 46575, qMk (-27237176) 139725, qMk (4198664) 15525, qMk (-520816) 5589)), k0, (qh0, (qMk (-303728) 15525, qMk (10615784) 46575, qMk (-46637336) 139725, qMk (3182224) 27945), (qMk (34384) 621, qMk (-13920808) 15525, qMk (24988744) 27945, qMk (-30460592) 139725), qh0), k0)
⟩
def B2NC_w_r1 : Vec5 C16 := ⟨
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (-380848) 46575, qMk (27237176) 139725, qMk (-4198664) 15525, qMk (520816) 5589)), (qh0, (qMk (-303728) 15525, qMk (10615784) 46575, qMk (-46637336) 139725, qMk (3182224) 27945), (qMk (-34384) 621, qMk (13920808) 15525, qMk (-24988744) 27945, qMk (30460592) 139725), qh0), k0, k0),
  (((qMk (-2564504) 46575, qMk (139753816) 139725, qMk (-52913168) 46575, qMk (10321696) 27945), qh0, qh0, (qMk (1169072) 46575, qMk (-63020968) 139725, qMk (16278104) 46575, qMk (-2396272) 27945)), k0, k0, k0),
  (((qMk (-2232482) 46575, qMk (106968772) 139725, qMk (-10280546) 9315, qMk (2093660) 5589), qh0, qh0, (qMk (-788224) 46575, qMk (35783792) 139725, qMk (-3682112) 46575, qMk (-207808) 27945)), (qh0, (qMk (-307664) 9315, qMk (107962952) 139725, qMk (-118454584) 139725, qMk (6391696) 27945), (qMk (7226192) 232875, qMk (-325285672) 698625, qMk (1529896) 5175, qMk (-6402512) 139725), qh0), k0, k0),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), ((qMk (-3812992) 77625, qMk (59422304) 77625, qMk (-103157728) 139725, qMk (27189824) 139725), qh0, qh0, qh0)),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), ((qMk (3812992) 77625, qMk (-59422304) 77625, qMk (103157728) 139725, qMk (-27189824) 139725), qh0, qh0, qh0))
⟩
def B2NC_w_r2 : Vec5 C16 := ⟨
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (-380848) 46575, qMk (27237176) 139725, qMk (-4198664) 15525, qMk (520816) 5589)), (qh0, (qMk (303728) 15525, qMk (-10615784) 46575, qMk (46637336) 139725, qMk (-3182224) 27945), (qMk (34384) 621, qMk (-13920808) 15525, qMk (24988744) 27945, qMk (-30460592) 139725), qh0), k0, k0),
  (((qMk (-2232482) 46575, qMk (106968772) 139725, qMk (-10280546) 9315, qMk (2093660) 5589), qh0, qh0, (qMk (-788224) 46575, qMk (35783792) 139725, qMk (-3682112) 46575, qMk (-207808) 27945)), (qh0, (qMk (307664) 9315, qMk (-107962952) 139725, qMk (118454584) 139725, qMk (-6391696) 27945), (qMk (-7226192) 232875, qMk (325285672) 698625, qMk (-1529896) 5175, qMk (6402512) 139725), qh0), k0, k0),
  (((qMk (-2564504) 46575, qMk (139753816) 139725, qMk (-52913168) 46575, qMk (10321696) 27945), qh0, qh0, (qMk (1169072) 46575, qMk (-63020968) 139725, qMk (16278104) 46575, qMk (-2396272) 27945)), k0, k0, k0),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), ((qMk (3812992) 77625, qMk (-59422304) 77625, qMk (103157728) 139725, qMk (-27189824) 139725), qh0, qh0, qh0)),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), ((qMk (-3812992) 77625, qMk (59422304) 77625, qMk (-103157728) 139725, qMk (27189824) 139725), qh0, qh0, qh0))
⟩
def B2NC_w_r3 : Vec5 C16 := ⟨
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (380848) 46575, qMk (-27237176) 139725, qMk (4198664) 15525, qMk (-520816) 5589)), k0, (qh0, (qMk (-303728) 15525, qMk (10615784) 46575, qMk (-46637336) 139725, qMk (3182224) 27945), (qMk (34384) 621, qMk (-13920808) 15525, qMk (24988744) 27945, qMk (-30460592) 139725), qh0), k0),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), ((qMk (-3812992) 77625, qMk (59422304) 77625, qMk (-103157728) 139725, qMk (27189824) 139725), qh0, qh0, qh0)),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), ((qMk (3812992) 77625, qMk (-59422304) 77625, qMk (103157728) 139725, qMk (-27189824) 139725), qh0, qh0, qh0)),
  (((qMk (-2564504) 46575, qMk (139753816) 139725, qMk (-52913168) 46575, qMk (10321696) 27945), qh0, qh0, (qMk (-1169072) 46575, qMk (63020968) 139725, qMk (-16278104) 46575, qMk (2396272) 27945)), k0, k0, k0),
  (((qMk (-2232482) 46575, qMk (106968772) 139725, qMk (-10280546) 9315, qMk (2093660) 5589), qh0, qh0, (qMk (788224) 46575, qMk (-35783792) 139725, qMk (3682112) 46575, qMk (207808) 27945)), k0, (qh0, (qMk (-307664) 9315, qMk (107962952) 139725, qMk (-118454584) 139725, qMk (6391696) 27945), (qMk (-7226192) 232875, qMk (325285672) 698625, qMk (-1529896) 5175, qMk (6402512) 139725), qh0), k0)
⟩
def B2NC_w_r4 : Vec5 C16 := ⟨
  (((qMk (1868596) 46575, qMk (-97682576) 139725, qMk (7831012) 9315, qMk (-1352632) 5589), qh0, qh0, (qMk (380848) 46575, qMk (-27237176) 139725, qMk (4198664) 15525, qMk (-520816) 5589)), k0, (qh0, (qMk (303728) 15525, qMk (-10615784) 46575, qMk (46637336) 139725, qMk (-3182224) 27945), (qMk (-34384) 621, qMk (13920808) 15525, qMk (-24988744) 27945, qMk (30460592) 139725), qh0), k0),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (-2833904) 232875, qMk (150575344) 698625, qMk (-41818264) 139725, qMk (89104) 1035), qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), ((qMk (3812992) 77625, qMk (-59422304) 77625, qMk (103157728) 139725, qMk (-27189824) 139725), qh0, qh0, qh0)),
  (((qMk (97613) 3105, qMk (-24840002) 46575, qMk (32580419) 46575, qMk (-2337806) 9315), qh0, qh0, qh0), (qh0, (qMk (1224752) 46575, qMk (-69905152) 139725, qMk (5503064) 9315, qMk (-957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), (qh0, (qMk (-1224752) 46575, qMk (69905152) 139725, qMk (-5503064) 9315, qMk (957392) 5589), (qMk (2833904) 232875, qMk (-150575344) 698625, qMk (41818264) 139725, qMk (-89104) 1035), qh0), ((qMk (-3812992) 77625, qMk (59422304) 77625, qMk (-103157728) 139725, qMk (27189824) 139725), qh0, qh0, qh0)),
  (((qMk (-2232482) 46575, qMk (106968772) 139725, qMk (-10280546) 9315, qMk (2093660) 5589), qh0, qh0, (qMk (788224) 46575, qMk (-35783792) 139725, qMk (3682112) 46575, qMk (207808) 27945)), k0, (qh0, (qMk (307664) 9315, qMk (-107962952) 139725, qMk (118454584) 139725, qMk (-6391696) 27945), (qMk (7226192) 232875, qMk (-325285672) 698625, qMk (1529896) 5175, qMk (-6402512) 139725), qh0), k0),
  (((qMk (-2564504) 46575, qMk (139753816) 139725, qMk (-52913168) 46575, qMk (10321696) 27945), qh0, qh0, (qMk (-1169072) 46575, qMk (63020968) 139725, qMk (-16278104) 46575, qMk (2396272) 27945)), k0, k0, k0)
⟩
def B2NC_w : Mat5 C16 := ⟨B2NC_w_r0, B2NC_w_r1, B2NC_w_r2, B2NC_w_r3, B2NC_w_r4⟩

def checkRowEq (M1 M2 : Mat5 C16) (i : Nat) : Bool :=
  all5 fun j => M1.get i j == M2.get i j

theorem nc_A_r0 : checkRowEq ANC ANC_w 0 = true := rfl
theorem nc_A_r1 : checkRowEq ANC ANC_w 1 = true := rfl
theorem nc_A_r2 : checkRowEq ANC ANC_w 2 = true := rfl
theorem nc_A_r3 : checkRowEq ANC ANC_w 3 = true := rfl
theorem nc_A_r4 : checkRowEq ANC ANC_w 4 = true := rfl

def BNC_from_Aw : Mat5 C16 :=
  Mat5.ofFn fun i j => sum5 cAdd fun k => cMul (ANC_w.get i k) (cConj (ANC_w.get k j))

theorem nc_B_r0 : checkRowEq BNC_from_Aw BNC_w 0 = true := rfl
theorem nc_B_r1 : checkRowEq BNC_from_Aw BNC_w 1 = true := rfl
theorem nc_B_r2 : checkRowEq BNC_from_Aw BNC_w 2 = true := rfl
theorem nc_B_r3 : checkRowEq BNC_from_Aw BNC_w 3 = true := rfl
theorem nc_B_r4 : checkRowEq BNC_from_Aw BNC_w 4 = true := rfl

def B2NC_from_Bw : Mat5 C16 := matMul5 cAdd cMul BNC_w BNC_w

theorem nc_B2_r0 : checkRowEq B2NC_from_Bw B2NC_w 0 = true := rfl
theorem nc_B2_r1 : checkRowEq B2NC_from_Bw B2NC_w 1 = true := rfl
theorem nc_B2_r2 : checkRowEq B2NC_from_Bw B2NC_w 2 = true := rfl
theorem nc_B2_r3 : checkRowEq B2NC_from_Bw B2NC_w 3 = true := rfl
theorem nc_B2_r4 : checkRowEq B2NC_from_Bw B2NC_w 4 = true := rfl

def isQHOnly (x : C16) : Bool :=
  x.2.1 == k0 && x.2.2.1 == k0 && x.2.2.2 == k0 &&
  x.1.2.1 == qh0 && x.1.2.2.1 == qh0 && x.1.2.2.2 == qh0

def expected_e1 : QH := (qMk 1832 345, qMk 26168 1035, qMk (-2020) 207, qMk 1352 207)
def expected_e2 : QH := (qMk (-9712) 345, qMk 600928 1035, qMk (-2108848) 3105, qMk 1024864 3105)
def expected_e3 : QH := (qMk (-883712) 1035, qMk 41830912 3105, qMk (-45607168) 3105, qMk 3661312 1035)

def checkNCP3 : Bool :=
  let t1 := tr5 cAdd BNC_w
  let t2 := tr5 cAdd B2NC_w
  let t3 := trProd5 cAdd cMul B2NC_w BNC_w
  let p1 := qhSub t1.1.1 (qInt 4, q0, q0, q0)
  let p2 := qhSub t2.1.1 (qInt 16, q0, q0, q0)
  let p3 := qhSub t3.1.1 (qInt 64, q0, q0, q0)
  let e1 := p1
  let e2 := qhScale (qMk 1 2) (qhSub (qhMul p1 p1) p2)
  let e3 := qhScale (qMk 1 6) (qhAdd (qhSub (qhMul (qhMul p1 p1) p1) (qhScale (qInt 3) (qhMul p1 p2))) (qhScale (qInt 2) p3))
  isQHOnly t1 && isQHOnly t2 && isQHOnly t3 &&
  (e1 == expected_e1) && (e2 == expected_e2) && (e3 == expected_e3)

theorem nc_invs_verified : checkNCInvs = true := rfl
theorem nc_eq_verified : checkNCEq = true := rfl
theorem nc_P3_verified : checkNCP3 = true := rfl

end FiveVortex.ExactAlgebra
