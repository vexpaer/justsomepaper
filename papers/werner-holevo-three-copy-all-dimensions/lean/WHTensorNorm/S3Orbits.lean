import WHTensorNorm.RatBasic

/-!
# Symmetric Group `S_3`, Exact Orbit Counts, and Local Test Matrices

Formalizes the finite group `S_3` (6 elements in lexicographic order matching `polyblocks.py`),
its exact group laws, cycle counts, signs, exact two-Bob (`⟨(1,2)⟩ × ⟨(1,2)⟩ × ℤ_2`) and
full-`S_3` (`S_3 × S_3 × ℤ_2`) orbit counts across tensor powers `n = 3, 4, 5, 6, 7, 8`
(via Burnside's lemma on the exact `S_3` action, cross-checked against brute-force canonical
histogram enumeration at `n = 3, 4`), the `105` seven-copy matchings, the `2 × 2` standard
representation and partial-transpose local test matrices (Eq. 2), and the `6 × 6` `S_3`
convolution operator `L(y)` with its exact irrep eigenvalues (Theorem 6).

Zero Mathlib, zero external dependencies, standard Lean 4 axioms only.
-/

namespace WHTensorNorm

/-- Exact binomial coefficient `C(n, k)` defined purely in Lean 4 core. -/
def binom : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The 6 elements of the symmetric group `S_3` in lexicographic order:
`e = (0,1,2)`, `s12 = (0,2,1)`, `s01 = (1,0,2)`, `c012 = (1,2,0)`, `c021 = (2,0,1)`, `s02 = (2,1,0)`. -/
inductive S3 : Type where
  | e    : S3
  | s12  : S3
  | s01  : S3
  | c012 : S3
  | c021 : S3
  | s02  : S3
  deriving DecidableEq, Repr

namespace S3

/-- Enumeration of all 6 elements of `S_3`. -/
def all : List S3 := [.e, .s12, .s01, .c012, .c021, .s02]

/-- Bijection `S_3 → Fin 6`. -/
def toFin : S3 → Fin 6
  | .e    => ⟨0, by omega⟩
  | .s12  => ⟨1, by omega⟩
  | .s01  => ⟨2, by omega⟩
  | .c012 => ⟨3, by omega⟩
  | .c021 => ⟨4, by omega⟩
  | .s02  => ⟨5, by omega⟩

/-- Inverse bijection `Fin 6 → S_3`. -/
def ofFin : Fin 6 → S3
  | ⟨0, _⟩ => .e
  | ⟨1, _⟩ => .s12
  | ⟨2, _⟩ => .s01
  | ⟨3, _⟩ => .c012
  | ⟨4, _⟩ => .c021
  | ⟨5, _⟩ => .s02

/-- Action of `S_3` on `Fin 3` matching the tuple notation `(p(0), p(1), p(2))`. -/
def act : S3 → Fin 3 → Fin 3
  | .e,    ⟨0, _⟩ => ⟨0, by omega⟩
  | .e,    ⟨1, _⟩ => ⟨1, by omega⟩
  | .e,    ⟨2, _⟩ => ⟨2, by omega⟩
  | .s12,  ⟨0, _⟩ => ⟨0, by omega⟩
  | .s12,  ⟨1, _⟩ => ⟨2, by omega⟩
  | .s12,  ⟨2, _⟩ => ⟨1, by omega⟩
  | .s01,  ⟨0, _⟩ => ⟨1, by omega⟩
  | .s01,  ⟨1, _⟩ => ⟨0, by omega⟩
  | .s01,  ⟨2, _⟩ => ⟨2, by omega⟩
  | .c012, ⟨0, _⟩ => ⟨1, by omega⟩
  | .c012, ⟨1, _⟩ => ⟨2, by omega⟩
  | .c012, ⟨2, _⟩ => ⟨0, by omega⟩
  | .c021, ⟨0, _⟩ => ⟨2, by omega⟩
  | .c021, ⟨1, _⟩ => ⟨0, by omega⟩
  | .c021, ⟨2, _⟩ => ⟨1, by omega⟩
  | .s02,  ⟨0, _⟩ => ⟨2, by omega⟩
  | .s02,  ⟨1, _⟩ => ⟨1, by omega⟩
  | .s02,  ⟨2, _⟩ => ⟨0, by omega⟩

/-- Recover an element of `S_3` from its values `(p(0), p(1), p(2))`. -/
def ofTriple (a b c : Fin 3) : S3 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => .e
  | 0, 2, 1 => .s12
  | 1, 0, 2 => .s01
  | 1, 2, 0 => .c012
  | 2, 0, 1 => .c021
  | _, _, _ => .s02

/-- Group multiplication `(p * q)(i) = p(q(i))`. -/
def mul (p q : S3) : S3 :=
  ofTriple (act p (act q ⟨0, by omega⟩))
           (act p (act q ⟨1, by omega⟩))
           (act p (act q ⟨2, by omega⟩))

/-- Group inverse in `S_3`. -/
def inv : S3 → S3
  | .e    => .e
  | .s12  => .s12
  | .s01  => .s01
  | .c012 => .c021
  | .c021 => .c012
  | .s02  => .s02

/-- Number of disjoint cycles `c(p)` of a permutation `p ∈ S_3`. -/
def cyc : S3 → Nat
  | .e    => 3
  | .s12  => 2
  | .s01  => 2
  | .c012 => 1
  | .c021 => 1
  | .s02  => 2

/-- Permutation parity (`true` for even permutations, `false` for odd transpositions). -/
def isEven : S3 → Bool
  | .e    => true
  | .s12  => false
  | .s01  => false
  | .c012 => true
  | .c021 => true
  | .s02  => false

/-- Sign `sgn(p) ∈ {1, -1}` of a permutation `p ∈ S_3`. -/
def sgn (p : S3) : Int := if isEven p then 1 else -1

theorem ofFin_toFin (p : S3) : ofFin (toFin p) = p := by cases p <;> rfl
theorem toFin_ofFin (i : Fin 6) : toFin (ofFin i) = i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl

theorem mul_assoc (a b c : S3) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem e_mul (a : S3) : mul .e a = a := by cases a <;> rfl
theorem mul_e (a : S3) : mul a .e = a := by cases a <;> rfl
theorem inv_mul (a : S3) : mul (inv a) a = .e := by cases a <;> rfl
theorem mul_inv (a : S3) : mul a (inv a) = .e := by cases a <;> rfl
theorem inv_inv (a : S3) : inv (inv a) = a := by cases a <;> rfl

theorem inv_mul_rev (a b : S3) : inv (mul a b) = mul (inv b) (inv a) := by
  cases a <;> cases b <;> rfl

theorem cyc_inv (a : S3) : cyc (inv a) = cyc a := by cases a <;> rfl

theorem cyc_mul_comm (a b : S3) : cyc (mul a b) = cyc (mul b a) := by
  cases a <;> cases b <;> rfl

theorem cyc_inv_mul_symm (p q : S3) : cyc (mul (inv p) q) = cyc (mul (inv q) p) := by
  cases p <;> cases q <;> rfl

theorem cyc_eq_three_iff (p : S3) : cyc p = 3 ↔ p = .e := by
  cases p <;> simp [cyc]

theorem sgn_mul (a b : S3) : sgn (mul a b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

theorem sgn_inv (a : S3) : sgn (inv a) = sgn a := by cases a <;> rfl

theorem sgn_eq_pow_cyc (p : S3) : sgn p = (-1 : Int) ^ (3 - cyc p) := by
  cases p <;> rfl

theorem s12_mul_s12 : mul .s12 .s12 = .e := rfl

/-- Exact cardinalities of the 3 conjugacy classes of `S_3`:
1 identity (`c=3`), 3 transpositions (`c=2`), 2 three-cycles (`c=1`). -/
theorem conjugacy_class_sizes :
    (all.filter (fun p => cyc p == 3)).length = 1 ∧
    (all.filter (fun p => cyc p == 2)).length = 3 ∧
    (all.filter (fun p => cyc p == 1)).length = 2 := by
  decide

/-! ## Exact Local Test Matrices (`2 × 2` Standard Irrep & Partial Transpose, Eq. 2) -/

/-- Exact `2 × 2` integer-scaled standard representation matrix `2 · ρ_std(π)` for `π ∈ S_3`. -/
def stdRep2x : S3 → Fin 2 → Fin 2 → Int
  | .e,    ⟨0, _⟩, ⟨0, _⟩ =>  2
  | .e,    ⟨0, _⟩, ⟨1, _⟩ =>  0
  | .e,    ⟨1, _⟩, ⟨0, _⟩ =>  0
  | .e,    ⟨1, _⟩, ⟨1, _⟩ =>  2
  | .s12,  ⟨0, _⟩, ⟨0, _⟩ =>  2
  | .s12,  ⟨0, _⟩, ⟨1, _⟩ =>  0
  | .s12,  ⟨1, _⟩, ⟨0, _⟩ =>  0
  | .s12,  ⟨1, _⟩, ⟨1, _⟩ => -2
  | .s01,  ⟨0, _⟩, ⟨0, _⟩ => -1
  | .s01,  ⟨0, _⟩, ⟨1, _⟩ =>  3
  | .s01,  ⟨1, _⟩, ⟨0, _⟩ =>  1
  | .s01,  ⟨1, _⟩, ⟨1, _⟩ =>  1
  | .c012, ⟨0, _⟩, ⟨0, _⟩ => -1
  | .c012, ⟨0, _⟩, ⟨1, _⟩ => -3
  | .c012, ⟨1, _⟩, ⟨0, _⟩ =>  1
  | .c012, ⟨1, _⟩, ⟨1, _⟩ => -1
  | .c021, ⟨0, _⟩, ⟨0, _⟩ => -1
  | .c021, ⟨0, _⟩, ⟨1, _⟩ =>  3
  | .c021, ⟨1, _⟩, ⟨0, _⟩ => -1
  | .c021, ⟨1, _⟩, ⟨1, _⟩ => -1
  | .s02,  ⟨0, _⟩, ⟨0, _⟩ => -1
  | .s02,  ⟨0, _⟩, ⟨1, _⟩ => -3
  | .s02,  ⟨1, _⟩, ⟨0, _⟩ => -1
  | .s02,  ⟨1, _⟩, ⟨1, _⟩ =>  1

/-- Matrix multiplication of `2 × 2` integer matrices. -/
def mat2Mul (A B : Fin 2 → Fin 2 → Int) (i j : Fin 2) : Int :=
  A i ⟨0, by omega⟩ * B ⟨0, by omega⟩ j + A i ⟨1, by omega⟩ * B ⟨1, by omega⟩ j

/-- `stdRep2x` is an exact group homomorphism (up to the scaling factor `2`):
`stdRep2x(p) * stdRep2x(q) = 2 * stdRep2x(p * q)`. -/
theorem stdRep2x_hom (p q : S3) (i j : Fin 2) :
    mat2Mul (stdRep2x p) (stdRep2x q) i j = 2 * stdRep2x (mul p q) i j := by
  cases p <;> cases q <;> rcases i with ⟨iv, hiv⟩ <;> rcases j with ⟨jv, hjv⟩ <;>
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

/-- Exact character of the 2D standard representation: `2 · tr(ρ_std(p))` equals
`4` on `e`, `0` on transpositions, and `-2` on 3-cycles. -/
theorem stdRep2x_trace (p : S3) :
    stdRep2x p ⟨0, by omega⟩ ⟨0, by omega⟩ + stdRep2x p ⟨1, by omega⟩ ⟨1, by omega⟩ =
      match cyc p with
      | 3 => 4
      | 2 => 0
      | _ => -2 := by
  cases p <;> rfl

/-- Exact `2 × 2` partial-transpose local test matrices `a_2(π)` from Eq. (2) of `paper.tex`:
`a_2(e) = E_{00}`, `a_2(s12) = E_{11}`, `a_2(s01) = E_{01}`, `a_2(s02) = E_{10}`,
and `0` on the two 3-cycles. -/
def partialTransposeLocal : S3 → Fin 2 → Fin 2 → Int
  | .e,    ⟨0, _⟩, ⟨0, _⟩ => 1
  | .s12,  ⟨1, _⟩, ⟨1, _⟩ => 1
  | .s01,  ⟨0, _⟩, ⟨1, _⟩ => 1
  | .s02,  ⟨1, _⟩, ⟨0, _⟩ => 1
  | _,     _,      _      => 0

/-- Partial-transpose local test matrices satisfy transpose-conjugation under `s12`
on the off-diagonal transpositions (`s12 * s01 * s12 = s02`) and fix the diagonal blocks. -/
theorem partialTransposeLocal_s12_symm (p : S3) :
    partialTransposeLocal (mul .s12 (mul p .s12)) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      partialTransposeLocal p ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
    partialTransposeLocal (mul .s12 (mul p .s12)) ⟨1, by omega⟩ ⟨0, by omega⟩ =
      partialTransposeLocal p ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  cases p <;> decide

/-! ## Exact Two-Bob and Full-`S_3` Orbit Counts (`n = 3, 4, 5, 6, 7, 8`) -/

/-- Action of a symmetry element `(gL, gR, doInv)` on `S_3`: `p ↦ gL * p^{±1} * gR`. -/
def symAct (gL gR : S3) (doInv : Bool) (p : S3) : S3 :=
  mul gL (mul (if doInv then inv p else p) gR)

/-- Decidable structural boolean equality on `S_3`. -/
def beq (a b : S3) : Bool := (toFin a).val == (toFin b).val

/-- Cycle length of `p` under a permutation `f : S_3 → S_3` (bounded by 6 steps). -/
def orbitLenAux (f : S3 → S3) (start cur : S3) : Nat → Nat
  | 0 => 6
  | fuel + 1 =>
    let nxt := f cur
    if beq nxt start then 1 else 1 + orbitLenAux f start nxt fuel

/-- Check whether `start` is the smallest element in its cycle under `f`. -/
def isMinInCycle (f : S3 → S3) (start cur : S3) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    let nxt := f cur
    if beq nxt start then true
    else if (toFin nxt).val < (toFin start).val then false
    else isMinInCycle f start nxt fuel

/-- Cycle lengths of all disjoint cycles of `f : S_3 → S_3` (each cycle counted once via
its smallest element in `toFin` order). -/
def cycleLengths (f : S3 → S3) : List Nat :=
  all.filterMap fun p =>
    if isMinInCycle f p p 6 then some (orbitLenAux f p p 6) else none

/-- Helper summing `f (n - k)` for `k = 0, c, 2c, … ≤ n` by structural recursion on `fuel`. -/
def sumStep (cont : Nat → Nat) (c n k : Nat) : Nat → Nat
  | 0 => if k ≤ n then cont (n - k) else 0
  | fuel + 1 =>
    if k ≤ n then cont (n - k) + sumStep cont c n (k + c) fuel
    else 0

/-- Number of multisets (histograms) of size `n` fixed by a permutation of `S_3`
with cycle-length multiset `cs`, i.e., `[x^n] ∏_{c ∈ cs} (1 - x^c)^{-1}`. -/
def fixedHistCount : List Nat → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | c :: cs, n =>
    if c == 0 then 0
    else sumStep (fixedHistCount cs) c n 0 n

/-- Elements of the two-Bob symmetry group `⟨(1,2)⟩ × ⟨(1,2)⟩ × ℤ_2` (order 8). -/
def twoBobGroup : List (S3 × S3 × Bool) :=
  [.e, .s12].flatMap fun gL =>
    [.e, .s12].flatMap fun gR =>
      [false, true].map fun t => (gL, gR, t)

/-- Elements of the full-`S_3` bosonic symmetry group `S_3 × S_3 × ℤ_2` (order 72). -/
def fullS3Group : List (S3 × S3 × Bool) :=
  all.flatMap fun gL =>
    all.flatMap fun gR =>
      [false, true].map fun t => (gL, gR, t)

/-- Exact Burnside orbit count of `n`-copy histograms under a symmetry group `G`. -/
def burnsideOrbitCount (G : List (S3 × S3 × Bool)) (n : Nat) : Nat :=
  let total := G.foldl (fun acc (gL, gR, t) =>
    acc + fixedHistCount (cycleLengths (symAct gL gR t)) n) 0
  total / G.length

/-- **Theorem 1 orbit count (`n = 3`, two-Bob symmetry)**: exactly `14` orbits. -/
theorem orbit_count_n3 : burnsideOrbitCount twoBobGroup 3 = 14 := by decide

/-- **Theorem 2 orbit count (`n = 4`, full `S_3` symmetry)**: exactly `10` orbits. -/
theorem orbit_count_n4 : burnsideOrbitCount fullS3Group 4 = 10 := by decide

/-- **Theorem 3 orbit count (`n = 5`, two-Bob symmetry)**: exactly `54` orbits. -/
theorem orbit_count_n5 : burnsideOrbitCount twoBobGroup 5 = 54 := by decide

/-- **Theorem 4 orbit count (`n = 6`, full `S_3` symmetry)**: exactly `26` orbits. -/
theorem orbit_count_n6 : burnsideOrbitCount fullS3Group 6 = 26 := by decide

/-- **Theorems 5 & 6 orbit count (`n = 7`, two-Bob symmetry)**: exactly `154` orbits. -/
theorem orbit_count_n7 : burnsideOrbitCount twoBobGroup 7 = 154 := by decide

/-- **Theorem 7 orbit count (`n = 8`, full `S_3` symmetry)**: exactly `57` orbits. -/
theorem orbit_count_n8 : burnsideOrbitCount fullS3Group 8 = 57 := by decide

/-- **Exact group orders**: `|H_twoBob| = 8` and `|H_fullS3| = 72`. -/
theorem symmetry_group_orders :
    twoBobGroup.length = 8 ∧ fullS3Group.length = 72 := by
  decide

/-- **Theorem 6 matching count**: the number of ways to partition 7 copies into
3 unordered disjoint pairs and 1 singleton is `C(7,2) · C(5,2) · C(3,2) / 3! = 105`. -/
theorem seven_copy_matching_count :
    (binom 7 2 * binom 5 2 * binom 3 2) / 6 = 105 := by
  decide

/-! ## Exact `S_3` Convolution Matrix `L(y)` and Its Irrep Eigenvalues (Theorem 6) -/

section ConvolutionMatrix

variable {K : Type} [OrderedField K]

/-- Entry `(p, q)` of the `6 × 6` `S_3` convolution matrix `L(y)` from Theorem 6:
`L_{p,q}(y) = (y + 2)^{c(p⁻¹q) - 1} · y^{3 - c(p⁻¹q)}`. -/
def convL (y : K) (p q : S3) : K :=
  let t := y + OrderedField.ofNat K 2
  match cyc (mul (inv p) q) with
  | 3 => t * t
  | 2 => t * y
  | _ => y * y

/-- `L(y)` is symmetric: `L_{p,q}(y) = L_{q,p}(y)` for all `p, q ∈ S_3`. -/
theorem convL_symm (y : K) (p q : S3) : convL y p q = convL y q p := by
  unfold convL
  rw [cyc_inv_mul_symm]

/-- Matrix-vector product `(L(y) v)_p = ∑_{q ∈ S_3} L_{p,q}(y) v_q`. -/
def convLApply (y : K) (v : S3 → K) (p : S3) : K :=
  convL y p .e * v .e +
  convL y p .s12 * v .s12 +
  convL y p .s01 * v .s01 +
  convL y p .c012 * v .c012 +
  convL y p .c021 * v .c021 +
  convL y p .s02 * v .s02

/-- Eigenvalue of `L(y)` on the trivial representation: `(t + y)(t + 2y)` where `t = y + 2`. -/
def eigTriv (y : K) : K :=
  let t := y + OrderedField.ofNat K 2
  (t + y) * (t + OrderedField.ofNat K 2 * y)

/-- Eigenvalue of `L(y)` on the sign representation: `(t - y)(t - 2y)` where `t = y + 2`. -/
def eigSgn (y : K) : K :=
  let t := y + OrderedField.ofNat K 2
  (t - y) * (t - OrderedField.ofNat K 2 * y)

/-- Eigenvalue of `L(y)` on the standard representation: `(t - y)(t + y)` where `t = y + 2`. -/
def eigStd (y : K) : K :=
  let t := y + OrderedField.ofNat K 2
  (t - y) * (t + y)

theorem eigTriv_expanded (y : K) :
    eigTriv y = (y + OrderedField.ofNat K 2) * (y + OrderedField.ofNat K 2) +
                OrderedField.ofNat K 3 * ((y + OrderedField.ofNat K 2) * y) +
                OrderedField.ofNat K 2 * (y * y) := by
  unfold eigTriv
  let t := y + OrderedField.ofNat K 2
  change (t + y) * (t + OrderedField.ofNat K 2 * y) =
    t * t + OrderedField.ofNat K 3 * (t * y) + OrderedField.ofNat K 2 * (y * y)
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h3 : OrderedField.ofNat K 3 = (1 : K) + 1 + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add', OrderedField.add_assoc]
  rw [h2, h3]
  simp only [OrderedField.left_distrib, OrderedField.right_distrib, OrderedField.one_mul']
  have hyt : y * t = t * y := OrderedField.mul_comm y t
  rw [hyt]
  ac_rfl

theorem eigSgn_expanded (y : K) :
    eigSgn y = (y + OrderedField.ofNat K 2) * (y + OrderedField.ofNat K 2) -
               OrderedField.ofNat K 3 * ((y + OrderedField.ofNat K 2) * y) +
               OrderedField.ofNat K 2 * (y * y) := by
  unfold eigSgn
  let t := y + OrderedField.ofNat K 2
  change (t - y) * (t - OrderedField.ofNat K 2 * y) =
    t * t - OrderedField.ofNat K 3 * (t * y) + OrderedField.ofNat K 2 * (y * y)
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h3 : OrderedField.ofNat K 3 = (1 : K) + 1 + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add', OrderedField.add_assoc]
  rw [h2, h3]
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
    OrderedField.one_mul', OrderedField.neg_mul, OrderedField.mul_neg,
    OrderedField.neg_neg, OrderedField.neg_add]
  have hyt : y * t = t * y := OrderedField.mul_comm y t
  rw [hyt]
  ac_rfl

theorem eigStd_expanded (y : K) :
    eigStd y = (y + OrderedField.ofNat K 2) * (y + OrderedField.ofNat K 2) - y * y := by
  unfold eigStd
  let t := y + OrderedField.ofNat K 2
  change (t - y) * (t + y) = t * t - y * y
  simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, OrderedField.right_distrib,
    OrderedField.neg_mul]
  have hyt : y * t = t * y := OrderedField.mul_comm y t
  rw [hyt]
  have hcancel : t * y + -(t * y) = 0 := OrderedField.add_neg_cancel' (t * y)
  calc
    t * t + -(t * y) + (t * y + -(y * y))
        = t * t + (t * y + -(t * y)) + -(y * y) := by ac_rfl
    _ = t * t + 0 + -(y * y) := by rw [hcancel]
    _ = t * t + -(y * y) := by rw [OrderedField.add_zero]

/-- `L(y)` acts on the trivial vector `v ≡ 1` by the exact scalar `eigTriv y`. -/
theorem convL_on_triv (y : K) (p : S3) :
    convLApply y (fun _ => (1 : K)) p = eigTriv y := by
  rw [eigTriv_expanded]
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h3 : OrderedField.ofNat K 3 = (1 : K) + 1 + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add', OrderedField.add_assoc]
  cases p <;>
    simp only [convLApply, convL, mul, inv, cyc, ofTriple, act, OrderedField.mul_one, h2, h3,
      OrderedField.right_distrib, OrderedField.one_mul'] <;>
    ac_rfl

/-- Sign character embedded into any ordered field `K`. -/
def sgnK (p : S3) : K := if isEven p then 1 else -1

/-- `L(y)` acts on the sign vector `v_q = sgnK q` by the exact scalar `eigSgn y`. -/
theorem convL_on_sgn (y : K) (p : S3) :
    convLApply y (sgnK (K := K)) p = eigSgn y * sgnK p := by
  rw [eigSgn_expanded]
  have h2 : OrderedField.ofNat K 2 = (1 : K) + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add']
  have h3 : OrderedField.ofNat K 3 = (1 : K) + 1 + 1 := by
    simp [OrderedField.ofNat, OrderedField.zero_add', OrderedField.add_assoc]
  cases p <;>
    simp only [convLApply, convL, mul, inv, cyc, ofTriple, act, sgnK, isEven, ↓reduceIte,
      Bool.false_eq_true, OrderedField.mul_one, OrderedField.mul_neg,
      OrderedField.neg_neg, OrderedField.sub_eq_add_neg, OrderedField.neg_add, h2, h3,
      OrderedField.right_distrib, OrderedField.one_mul'] <;>
    ac_rfl

/-- `L(y)` acts on any vector in the 4D standard isotypic subspace
`{ v | v(e) + v(c012) + v(c021) = 0 ∧ v(s12) + v(s01) + v(s02) = 0 }`
by the exact scalar `eigStd y`. -/
theorem convL_on_std (y : K) (v : S3 → K)
    (heven : v .e + v .c012 + v .c021 = 0)
    (hodd  : v .s12 + v .s01 + v .s02 = 0) (p : S3) :
    convLApply y v p = eigStd y * v p := by
  rw [eigStd_expanded]
  let t := y + OrderedField.ofNat K 2
  have he1 : v .c012 + v .c021 = -v .e := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .e) (b := v .c012 + v .c021)
      (by rw [← OrderedField.add_assoc]; exact heven)
    exact this.symm
  have he2 : v .e + v .c021 = -v .c012 := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .c012) (b := v .e + v .c021)
      (by calc v .c012 + (v .e + v .c021) = v .e + v .c012 + v .c021 := by ac_rfl
               _ = 0 := heven)
    exact this.symm
  have he3 : v .e + v .c012 = -v .c021 := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .c021) (b := v .e + v .c012)
      (by calc v .c021 + (v .e + v .c012) = v .e + v .c012 + v .c021 := by ac_rfl
               _ = 0 := heven)
    exact this.symm
  have ho1 : v .s01 + v .s02 = -v .s12 := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .s12) (b := v .s01 + v .s02)
      (by rw [← OrderedField.add_assoc]; exact hodd)
    exact this.symm
  have ho2 : v .s12 + v .s02 = -v .s01 := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .s01) (b := v .s12 + v .s02)
      (by calc v .s01 + (v .s12 + v .s02) = v .s12 + v .s01 + v .s02 := by ac_rfl
               _ = 0 := hodd)
    exact this.symm
  have ho3 : v .s12 + v .s01 = -v .s02 := by
    have := OrderedField.neg_eq_of_add_eq_zero (a := v .s02) (b := v .s12 + v .s01)
      (by calc v .s02 + (v .s12 + v .s01) = v .s12 + v .s01 + v .s02 := by ac_rfl
               _ = 0 := hodd)
    exact this.symm
  cases p
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change t * t * v .e + t * y * v .s12 + t * y * v .s01 + y * y * v .c012 + y * y * v .c021 + t * y * v .s02 =
      (t * t - y * y) * v .e
    calc
      t * t * v .e + t * y * v .s12 + t * y * v .s01 + y * y * v .c012 + y * y * v .c021 + t * y * v .s02
          = t * t * v .e + t * y * (v .s12 + v .s01 + v .s02) + y * y * (v .c012 + v .c021) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .e + t * y * 0 + y * y * (-v .e) := by rw [hodd, he1]
      _ = (t * t - y * y) * v .e := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change t * y * v .e + t * t * v .s12 + y * y * v .s01 + t * y * v .c012 + t * y * v .c021 + y * y * v .s02 =
      (t * t - y * y) * v .s12
    calc
      t * y * v .e + t * t * v .s12 + y * y * v .s01 + t * y * v .c012 + t * y * v .c021 + y * y * v .s02
          = t * t * v .s12 + t * y * (v .e + v .c012 + v .c021) + y * y * (v .s01 + v .s02) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .s12 + t * y * 0 + y * y * (-v .s12) := by rw [heven, ho1]
      _ = (t * t - y * y) * v .s12 := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change t * y * v .e + y * y * v .s12 + t * t * v .s01 + t * y * v .c012 + t * y * v .c021 + y * y * v .s02 =
      (t * t - y * y) * v .s01
    calc
      t * y * v .e + y * y * v .s12 + t * t * v .s01 + t * y * v .c012 + t * y * v .c021 + y * y * v .s02
          = t * t * v .s01 + t * y * (v .e + v .c012 + v .c021) + y * y * (v .s12 + v .s02) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .s01 + t * y * 0 + y * y * (-v .s01) := by rw [heven, ho2]
      _ = (t * t - y * y) * v .s01 := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change y * y * v .e + t * y * v .s12 + t * y * v .s01 + t * t * v .c012 + y * y * v .c021 + t * y * v .s02 =
      (t * t - y * y) * v .c012
    calc
      y * y * v .e + t * y * v .s12 + t * y * v .s01 + t * t * v .c012 + y * y * v .c021 + t * y * v .s02
          = t * t * v .c012 + t * y * (v .s12 + v .s01 + v .s02) + y * y * (v .e + v .c021) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .c012 + t * y * 0 + y * y * (-v .c012) := by rw [hodd, he2]
      _ = (t * t - y * y) * v .c012 := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change y * y * v .e + t * y * v .s12 + t * y * v .s01 + y * y * v .c012 + t * t * v .c021 + t * y * v .s02 =
      (t * t - y * y) * v .c021
    calc
      y * y * v .e + t * y * v .s12 + t * y * v .s01 + y * y * v .c012 + t * t * v .c021 + t * y * v .s02
          = t * t * v .c021 + t * y * (v .s12 + v .s01 + v .s02) + y * y * (v .e + v .c012) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .c021 + t * y * 0 + y * y * (-v .c021) := by rw [hodd, he3]
      _ = (t * t - y * y) * v .c021 := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]
  · simp only [convLApply, convL, mul, inv, cyc, ofTriple, act]
    change t * y * v .e + y * y * v .s12 + y * y * v .s01 + t * y * v .c012 + t * y * v .c021 + t * t * v .s02 =
      (t * t - y * y) * v .s02
    calc
      t * y * v .e + y * y * v .s12 + y * y * v .s01 + t * y * v .c012 + t * y * v .c021 + t * t * v .s02
          = t * t * v .s02 + t * y * (v .e + v .c012 + v .c021) + y * y * (v .s12 + v .s01) := by
            simp only [OrderedField.left_distrib]; ac_rfl
      _ = t * t * v .s02 + t * y * 0 + y * y * (-v .s02) := by rw [heven, ho3]
      _ = (t * t - y * y) * v .s02 := by
            rw [OrderedField.mul_zero, OrderedField.add_zero, OrderedField.mul_neg,
              OrderedField.sub_eq_add_neg, OrderedField.right_distrib (t * t) (-(y * y)),
              OrderedField.neg_mul]

end ConvolutionMatrix

end S3
end WHTensorNorm
