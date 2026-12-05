/-
  Open Quantum Problem A19: Noncryptographic Classical Verification of BQP
  Standalone Lean 4.36.0 (`Init`-only) formalization.

  Scope: `Improved` (exact arbitrary-width w and arbitrary-StarCRing formalization
  of Mahadev's Trapdoor Claw-Free state-commitment Hadamard decoding identity,
  decoded-outcome weight sums and parallelogram conservation, the exact
  unbounded-prover claw-forging obstruction and F_2 parity-orthogonality
  half-split, Pauli-X expectation recovery from decoded Hadamard probabilities,
  sequential soundness-error decay, and three zero-axiom Lean kernel certificates).
  The full official A19 question (whether every BQP decision problem admits a
  single-prover classical-verifier interactive proof with information-theoretic /
  noncryptographic soundness) remains open.

  Zero `sorry`, zero warnings, zero custom axioms, zero `native_decide`.
-/

namespace A19ClassicalBQPVerification

-- ============================================================================
-- SECTION 0: Abstract Commutative Ring, Star-Ring & Gauss R = R[i]
-- ============================================================================

/-- Abstract commutative ring with unity (valid over ℤ, ℚ, ℝ, ℂ, 𝔽_p, etc.). -/
class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type u} [CRing R]

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_comm (neg a) a, add_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_zero : neg (zero : R) = zero := by
  have h : add (zero : R) (neg zero) = add zero zero := by rw [add_neg, zero_add]
  exact add_left_cancel h

theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by rw [add_neg, add_comm, add_neg]
  exact add_left_cancel h

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (neg (add a b)) = add (add a b) (add (neg a) (neg b)) := by
    rw [add_neg]
    calc (zero : R) = add zero zero := (zero_add zero).symm
      _ = add (add a (neg a)) (add b (neg b)) := by rw [add_neg, add_neg]
      _ = add a (add (neg a) (add b (neg b))) := by rw [add_assoc]
      _ = add a (add (add (neg a) b) (neg b)) := by rw [← add_assoc (neg a) b (neg b)]
      _ = add a (add (add b (neg a)) (neg b)) := by rw [add_comm (neg a) b]
      _ = add a (add b (add (neg a) (neg b))) := by rw [add_assoc b (neg a) (neg b)]
      _ = add (add a b) (add (neg a) (neg b)) := by rw [← add_assoc]
  exact add_left_cancel h

def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one

theorem natCast_add (m n : Nat) :
    (natCast (m + n) : R) = add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ n ih => rw [Nat.add_succ, natCast, ih, natCast, add_assoc]

theorem natCast_mul (m n : Nat) :
    (natCast (m * n) : R) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, mul_zero]
  | succ n ih =>
      rw [Nat.mul_succ, natCast_add, ih, natCast, left_distrib, mul_one]

end CRing

class StarCRing (R : Type u) extends CRing R where
  star : R → R
  star_zero : star CRing.zero = CRing.zero
  star_one : star CRing.one = CRing.one
  star_add : ∀ a b : R, star (CRing.add a b) = CRing.add (star a) (star b)
  star_neg : ∀ a : R, star (CRing.neg a) = CRing.neg (star a)
  star_mul : ∀ a b : R, star (CRing.mul a b) = CRing.mul (star a) (star b)
  star_star : ∀ a : R, star (star a) = a

instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

instance : StarCRing Int where
  star := id
  star_zero := rfl
  star_one := rfl
  star_add _ _ := rfl
  star_neg _ := rfl
  star_mul _ _ := rfl
  star_star _ := rfl

structure Gauss (R : Type u) where
  re : R
  im : R
  deriving DecidableEq, Repr

namespace Gauss

theorem ext {R : Type u} {z w : Gauss R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

variable {R : Type u} [CRing R]

def zero : Gauss R := ⟨CRing.zero, CRing.zero⟩
def one : Gauss R := ⟨CRing.one, CRing.zero⟩
def imag : Gauss R := ⟨CRing.zero, CRing.one⟩
def add (z w : Gauss R) : Gauss R := ⟨CRing.add z.re w.re, CRing.add z.im w.im⟩
def neg (z : Gauss R) : Gauss R := ⟨CRing.neg z.re, CRing.neg z.im⟩
def mul (z w : Gauss R) : Gauss R :=
  ⟨CRing.add (CRing.mul z.re w.re) (CRing.neg (CRing.mul z.im w.im)),
   CRing.add (CRing.mul z.re w.im) (CRing.mul z.im w.re)⟩
def conj (z : Gauss R) : Gauss R := ⟨z.re, CRing.neg z.im⟩

instance : CRing (Gauss R) where
  zero := Gauss.zero
  one := Gauss.one
  add := Gauss.add
  neg := Gauss.neg
  mul := Gauss.mul
  add_assoc a b c := ext (CRing.add_assoc _ _ _) (CRing.add_assoc _ _ _)
  add_comm a b := ext (CRing.add_comm _ _) (CRing.add_comm _ _)
  zero_add a := ext (CRing.zero_add _) (CRing.zero_add _)
  add_neg a := ext (CRing.add_neg _) (CRing.add_neg _)
  mul_assoc a b c := by
    apply ext
    · dsimp [mul]
      rw [CRing.right_distrib, CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
      rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_add, CRing.neg_add]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, ← CRing.add_assoc]
      rw [CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.re)))]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [CRing.add_comm]
    · dsimp [mul]
      rw [CRing.right_distrib, CRing.right_distrib, CRing.left_distrib, CRing.left_distrib]
      rw [CRing.neg_mul, CRing.mul_neg]
      rw [CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc, CRing.mul_assoc]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, ← CRing.add_assoc]
      rw [CRing.add_comm (CRing.neg (CRing.mul a.im (CRing.mul b.im c.im)))]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [CRing.add_comm]
  mul_comm a b := by
    apply ext
    · dsimp [mul]; rw [CRing.mul_comm a.re b.re, CRing.mul_comm a.im b.im]
    · dsimp [mul]; rw [CRing.mul_comm a.re b.im, CRing.mul_comm a.im b.re, CRing.add_comm]
  one_mul a := by
    apply ext
    · dsimp [mul, one]; rw [CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero]
    · dsimp [mul, one]; rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
  left_distrib a b c := by
    apply ext
    · dsimp [mul, add]
      rw [CRing.left_distrib, CRing.left_distrib, CRing.neg_add]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul a.re c.re), CRing.add_assoc]
    · dsimp [mul, add]
      rw [CRing.left_distrib, CRing.left_distrib]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (CRing.mul a.re c.im), CRing.add_assoc]

instance : StarCRing (Gauss R) where
  star := Gauss.conj
  star_zero := ext rfl CRing.neg_zero
  star_one := ext rfl CRing.neg_zero
  star_add a b := ext rfl (CRing.neg_add _ _)
  star_neg a := ext rfl rfl
  star_mul a b := by
    apply ext
    · dsimp [conj, CRing.mul, mul]; rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
    · dsimp [conj, CRing.mul, mul]; rw [CRing.neg_add, CRing.mul_neg, CRing.neg_mul]
  star_star a := ext rfl (CRing.neg_neg _)

end Gauss

-- ============================================================================
-- SECTION 1: Mahadev TCF State-Commitment & Hadamard Decoding (Theorem 1)
-- ============================================================================

/-- `w`-bit claw register string. -/
abbrev Bits (w : Nat) := Fin w → Bool

/-- Bitwise XOR on `Bits w`. -/
def xorBits {w : Nat} (x y : Bits w) : Bits w := fun i => xor (x i) (y i)

/-- Exact 𝔽₂ inner product `a · b ∈ Bool` on `Bits w`. -/
def dotF2 : (w : Nat) → Bits w → Bits w → Bool
  | 0, _, _ => false
  | w + 1, a, b =>
      xor (a ⟨0, Nat.zero_lt_succ w⟩ && b ⟨0, Nat.zero_lt_succ w⟩)
          (dotF2 w (fun i => a i.succ) (fun i => b i.succ))

/-- Exact linearity of `dotF2` under bitwise XOR. -/
theorem dotF2_xor_right :
    ∀ (w : Nat) (d x y : Bits w), dotF2 w d (xorBits x y) = xor (dotF2 w d x) (dotF2 w d y)
  | 0, _, _, _ => rfl
  | w + 1, d, x, y => by
      dsimp only [dotF2]
      have hsucc : (fun i => xorBits x y i.succ) = xorBits (fun i => x i.succ) (fun i => y i.succ) := rfl
      rw [hsucc, dotF2_xor_right w (fun i => d i.succ) (fun i => x i.succ) (fun i => y i.succ)]
      dsimp only [xorBits]
      cases d ⟨0, Nat.zero_lt_succ w⟩ <;> cases x ⟨0, Nat.zero_lt_succ w⟩ <;>
        cases y ⟨0, Nat.zero_lt_succ w⟩ <;>
        cases dotF2 w (fun i => d i.succ) (fun i => x i.succ) <;>
        cases dotF2 w (fun i => d i.succ) (fun i => y i.succ) <;> rfl

/-- Exact sign `(-1)^b ∈ {+1, -1}` in any `CRing R`. -/
def signBool {R : Type u} [CRing R] (b : Bool) : R :=
  if b then CRing.neg CRing.one else CRing.one

theorem signBool_xor {R : Type u} [CRing R] (b c : Bool) :
    signBool (R := R) (xor b c) = CRing.mul (signBool b) (signBool c) := by
  cases b <;> cases c
  · exact (CRing.one_mul _).symm
  · exact (CRing.one_mul _).symm
  · exact (CRing.mul_one _).symm
  · dsimp [signBool]; rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]

/-- Mahadev's cleared-denominator Hadamard-round amplitude on outcome `(bp, d)`:
    `⟨bp, d | H^{⊗(w+1)} | Ψ_comm⟩ = (-1)^{d·x0} α0 + (-1)^{bp ⊕ (d·x1)} α1`. -/
def mahadevAmp {R : Type u} [CRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) (bp : Bool) (d : Bits w) : R :=
  CRing.add
    (CRing.mul (signBool (dotF2 w d x0)) a0)
    (CRing.mul (signBool (xor bp (dotF2 w d x1))) a1)

/-- Mahadev's classical Hadamard-measurement decoding rule:
    `m = bp ⊕ (d · (x0 ⊕ x1))`. -/
def decodeBit {w : Nat} (x0 x1 : Bits w) (bp : Bool) (d : Bits w) : Bool :=
  xor bp (dotF2 w d (xorBits x0 x1))

/-- Theorem 1(a): Exact Mahadev amplitude factorization over ANY `CRing R` and ANY `w`:
    `⟨bp, d | H^{⊗(w+1)} | Ψ_comm⟩ = (-1)^{d·x0} · (α0 + (-1)^m α1)`. -/
theorem mahadev_amp_factor {R : Type u} [CRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) (bp : Bool) (d : Bits w) :
    mahadevAmp a0 a1 x0 x1 bp d =
      CRing.mul (signBool (dotF2 w d x0))
        (CRing.add a0 (CRing.mul (signBool (decodeBit x0 x1 bp d)) a1)) := by
  dsimp [mahadevAmp, decodeBit]
  rw [CRing.left_distrib, ← CRing.mul_assoc, ← signBool_xor]
  have hbit : xor (dotF2 w d x0) (xor bp (dotF2 w d (xorBits x0 x1))) =
      xor bp (dotF2 w d x1) := by
    rw [dotF2_xor_right]
    cases dotF2 w d x0 <;> cases dotF2 w d x1 <;> cases bp <;> rfl
  rw [hbit]

/-- Squared modulus `|a|^2 = a^* a` in any `StarCRing R`. -/
def sqNorm {R : Type u} [StarCRing R] (a : R) : R :=
  CRing.mul (StarCRing.star a) a

theorem sqNorm_signBool_mul {R : Type u} [StarCRing R] (b : Bool) (a : R) :
    sqNorm (CRing.mul (signBool b) a) = sqNorm a := by
  cases b
  · dsimp [signBool]; rw [CRing.one_mul]
  · dsimp [signBool, sqNorm]
    rw [CRing.neg_mul, CRing.one_mul, StarCRing.star_neg, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]

/-- Theorem 1(b): Exact squared amplitude of every Hadamard outcome `(bp, d)`:
    equals `|α0 + α1|^2` when `m = false` and `|α0 - α1|^2` when `m = true`. -/
theorem mahadev_sqNorm_decoded {R : Type u} [StarCRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) (bp : Bool) (d : Bits w) :
    sqNorm (mahadevAmp a0 a1 x0 x1 bp d) =
      if decodeBit x0 x1 bp d then
        sqNorm (CRing.add a0 (CRing.neg a1))
      else
        sqNorm (CRing.add a0 a1) := by
  rw [mahadev_amp_factor, sqNorm_signBool_mul]
  cases decodeBit x0 x1 bp d
  · dsimp [signBool]; rw [CRing.one_mul]
  · dsimp [signBool]; rw [CRing.neg_mul, CRing.one_mul]

/-- Exact sum over all `2^w` strings `d : Bits w` in any `CRing R`. -/
def sumBits {R : Type u} [CRing R] : (w : Nat) → (Bits w → R) → R
  | 0, f => f (fun i => Fin.elim0 i)
  | w + 1, f =>
      CRing.add
        (sumBits w (fun d => f (Fin.cases false d)))
        (sumBits w (fun d => f (Fin.cases true d)))

theorem sumBits_congr {R : Type u} [CRing R] {w : Nat} {f g : Bits w → R}
    (h : ∀ d, f d = g d) : sumBits w f = sumBits w g := by
  induction w with
  | zero => exact h _
  | succ w ih =>
      simp only [sumBits]
      rw [ih (fun d => h (Fin.cases false d)), ih (fun d => h (Fin.cases true d))]

theorem sumBits_const {R : Type u} [CRing R] (w : Nat) (c : R) :
    sumBits w (fun _ => c) = CRing.mul (CRing.natCast (2 ^ w)) c := by
  induction w with
  | zero => simp [sumBits, CRing.natCast, CRing.zero_add, CRing.one_mul]
  | succ w ih =>
      simp only [sumBits, ih, Nat.pow_succ, Nat.mul_two, CRing.natCast_add, CRing.right_distrib]

/-- Total squared weight of all `(bp, d)` outcomes decoding to target bit `target`. -/
def decodedWeight {R : Type u} [StarCRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) (target : Bool) : R :=
  CRing.add
    (sumBits w (fun d => if decodeBit x0 x1 false d == target then sqNorm (mahadevAmp a0 a1 x0 x1 false d) else CRing.zero))
    (sumBits w (fun d => if decodeBit x0 x1 true d == target then sqNorm (mahadevAmp a0 a1 x0 x1 true d) else CRing.zero))

theorem sumBits_add {R : Type u} [CRing R] (w : Nat) (f g : Bits w → R) :
    sumBits w (fun d => CRing.add (f d) (g d)) = CRing.add (sumBits w f) (sumBits w g) := by
  induction w with
  | zero => rfl
  | succ w ih =>
      simp only [sumBits, ih]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (sumBits w (fun d => g (Fin.cases false d))), CRing.add_assoc]

/-- Theorem 1(c): Exact Mahadev completeness — total decoded weights for `m = 0`
    and `m = 1` over all `2^{w+1}` outcomes equal `2^w |α0 + α1|^2` and
    `2^w |α0 - α1|^2`, independent of the claw `(x0, x1)`. -/
theorem mahadev_decodedWeight_false {R : Type u} [StarCRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) :
    decodedWeight a0 a1 x0 x1 false =
      CRing.mul (CRing.natCast (2 ^ w)) (sqNorm (CRing.add a0 a1)) := by
  dsimp [decodedWeight]
  rw [← sumBits_add]
  have hpoint : ∀ d : Bits w,
      CRing.add
        (if decodeBit x0 x1 false d == false then sqNorm (mahadevAmp a0 a1 x0 x1 false d) else CRing.zero)
        (if decodeBit x0 x1 true d == false then sqNorm (mahadevAmp a0 a1 x0 x1 true d) else CRing.zero) =
      sqNorm (CRing.add a0 a1) := by
    intro d
    rw [mahadev_sqNorm_decoded, mahadev_sqNorm_decoded]
    dsimp [decodeBit]
    by_cases h : dotF2 w d (xorBits x0 x1) = true
    · simp [h, CRing.zero_add]
    · have hf : dotF2 w d (xorBits x0 x1) = false := Bool.eq_false_iff.mpr h
      simp [hf, CRing.add_zero]
  rw [sumBits_congr hpoint, sumBits_const]

theorem mahadev_decodedWeight_true {R : Type u} [StarCRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) :
    decodedWeight a0 a1 x0 x1 true =
      CRing.mul (CRing.natCast (2 ^ w)) (sqNorm (CRing.add a0 (CRing.neg a1))) := by
  dsimp [decodedWeight]
  rw [← sumBits_add]
  have hpoint : ∀ d : Bits w,
      CRing.add
        (if decodeBit x0 x1 false d == true then sqNorm (mahadevAmp a0 a1 x0 x1 false d) else CRing.zero)
        (if decodeBit x0 x1 true d == true then sqNorm (mahadevAmp a0 a1 x0 x1 true d) else CRing.zero) =
      sqNorm (CRing.add a0 (CRing.neg a1)) := by
    intro d
    rw [mahadev_sqNorm_decoded, mahadev_sqNorm_decoded]
    dsimp [decodeBit]
    by_cases h : dotF2 w d (xorBits x0 x1) = true
    · simp [h, CRing.add_zero]
    · have hf : dotF2 w d (xorBits x0 x1) = false := Bool.eq_false_iff.mpr h
      simp [hf, CRing.zero_add]
  rw [sumBits_congr hpoint, sumBits_const]

/-- Exact parallelogram identity `|a + b|^2 + |a - b|^2 = 2(|a|^2 + |b|^2)` in any `StarCRing R`. -/
theorem parallelogram_sqNorm {R : Type u} [StarCRing R] (a b : R) :
    CRing.add (sqNorm (CRing.add a b)) (sqNorm (CRing.add a (CRing.neg b))) =
      CRing.mul (CRing.natCast 2) (CRing.add (sqNorm a) (sqNorm b)) := by
  dsimp [sqNorm]
  rw [StarCRing.star_add, StarCRing.star_add, StarCRing.star_neg]
  rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib]
  rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib]
  rw [CRing.neg_mul, CRing.mul_neg, CRing.mul_neg, CRing.neg_mul, CRing.neg_neg]
  simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
  let A := CRing.mul (StarCRing.star a) a
  let B := CRing.mul (StarCRing.star b) b
  let C := CRing.mul (StarCRing.star a) b
  let D := CRing.mul (StarCRing.star b) a
  -- Goal: ((A + D) + (C + B)) + ((A + -D) + (-C + B)) = (A + B) + (A + B)
  have h1 : CRing.add (CRing.add A D) (CRing.add C B) = CRing.add (CRing.add A B) (CRing.add D C) := by
    rw [CRing.add_assoc A D (CRing.add C B), CRing.add_comm C B, ← CRing.add_assoc D B C,
        CRing.add_comm D B, CRing.add_assoc B D C, ← CRing.add_assoc A B (CRing.add D C)]
  have h2 : CRing.add (CRing.add A (CRing.neg D)) (CRing.add (CRing.neg C) B) =
      CRing.add (CRing.add A B) (CRing.neg (CRing.add D C)) := by
    rw [CRing.neg_add, CRing.add_assoc A (CRing.neg D), CRing.add_comm (CRing.neg C) B,
        ← CRing.add_assoc (CRing.neg D) B (CRing.neg C), CRing.add_comm (CRing.neg D) B,
        CRing.add_assoc B (CRing.neg D) (CRing.neg C), ← CRing.add_assoc A B]
  rw [h1, h2]
  rw [CRing.add_assoc (CRing.add A B) (CRing.add D C),
      ← CRing.add_assoc (CRing.add D C) (CRing.add A B),
      CRing.add_comm (CRing.add D C) (CRing.add A B),
      CRing.add_assoc (CRing.add A B) (CRing.add D C), CRing.add_neg, CRing.add_zero,
      ← CRing.add_assoc]

/-- Theorem 1(d): Exact probability conservation of Mahadev's Hadamard decoding:
    `W_0 + W_1 = 2^{w+1} (|α0|^2 + |α1|^2)`. -/
theorem mahadev_parallelogram_conservation {R : Type u} [StarCRing R] {w : Nat}
    (a0 a1 : R) (x0 x1 : Bits w) :
    CRing.add (decodedWeight a0 a1 x0 x1 false) (decodedWeight a0 a1 x0 x1 true) =
      CRing.mul (CRing.natCast (2 ^ (w + 1))) (CRing.add (sqNorm a0) (sqNorm a1)) := by
  rw [mahadev_decodedWeight_false, mahadev_decodedWeight_true, ← CRing.left_distrib,
      parallelogram_sqNorm, ← CRing.mul_assoc, ← CRing.natCast_mul, Nat.pow_succ]

-- ============================================================================
-- SECTION 2: Unbounded-Prover Forging Obstruction & 𝔽₂ Half-Split (Theorem 2)
-- ============================================================================

/-- Theorem 2(a): Information-theoretic claw-forging obstruction: any unbounded
    prover knowing `Δ = x0 ⊕ x1` deterministically forges ANY target bit `m*`
    for ANY choice of `d : Bits w`. -/
theorem unbounded_prover_forge {w : Nat} (x0 x1 : Bits w) (mStar : Bool) (d : Bits w) :
    decodeBit x0 x1 (xor mStar (dotF2 w d (xorBits x0 x1))) d = mStar := by
  dsimp [decodeBit]
  cases mStar <;> cases dotF2 w d (xorBits x0 x1) <;> rfl

/-- Exact natural-number count of `d : Bits w` satisfying predicate `P d = true`. -/
def countBits : (w : Nat) → (Bits w → Bool) → Nat
  | 0, P => if P (fun i => Fin.elim0 i) then 1 else 0
  | w + 1, P =>
      countBits w (fun d => P (Fin.cases false d)) +
      countBits w (fun d => P (Fin.cases true d))

theorem countBits_congr {w : Nat} {P Q : Bits w → Bool} (h : ∀ d, P d = Q d) :
    countBits w P = countBits w Q := by
  induction w with
  | zero => simp [countBits, h]
  | succ w ih =>
      simp only [countBits]
      rw [ih (fun d => h (Fin.cases false d)), ih (fun d => h (Fin.cases true d))]

theorem countBits_compl (w : Nat) (P : Bits w → Bool) :
    countBits w P + countBits w (fun d => !(P d)) = 2 ^ w := by
  induction w with
  | zero =>
      dsimp [countBits]
      by_cases h : P (fun i => Fin.elim0 i) = true
      · simp [h]
      · have hf : P (fun i => Fin.elim0 i) = false := Bool.eq_false_iff.mpr h
        simp [hf]
  | succ w ih =>
      simp only [countBits, Nat.pow_succ, Nat.mul_two]
      have h0 := ih (fun d => P (Fin.cases false d))
      have h1 := ih (fun d => P (Fin.cases true d))
      omega

/-- Theorem 2(b): Exact 𝔽₂ parity-orthogonality half-split: for EVERY `w ≥ 1`
    and EVERY nonzero claw difference `Δ : Bits w` (`∃ i, Δ i = true`),
    exact half (`2^{w-1}`) of all `d ∈ {0,1}^w` satisfy `d · Δ = false` and
    exact half (`2^{w-1}`) satisfy `d · Δ = true`. -/
theorem dotF2_cases (w : Nat) (b : Bool) (d : Bits w) (Δ : Bits (w + 1)) :
    dotF2 (w + 1) (Fin.cases b d) Δ =
      xor (b && Δ ⟨0, Nat.zero_lt_succ w⟩) (dotF2 w d (fun i => Δ i.succ)) := rfl

theorem f2_parity_half_split :
    ∀ (w : Nat) (Δ : Bits (w + 1)), (∃ i : Fin (w + 1), Δ i = true) →
      countBits (w + 1) (fun d => !(dotF2 (w + 1) d Δ)) = 2 ^ w ∧
      countBits (w + 1) (fun d => dotF2 (w + 1) d Δ) = 2 ^ w
  | w, Δ, hex => by
      cases h0 : Δ ⟨0, Nat.zero_lt_succ w⟩ with
      | true =>
          dsimp only [countBits]
          have hc0 : countBits w (fun d => !(dotF2 (w + 1) (Fin.cases false d) Δ)) =
              countBits w (fun d => !(dotF2 w d (fun i => Δ i.succ))) := by
            apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
          have hc1 : countBits w (fun d => !(dotF2 (w + 1) (Fin.cases true d) Δ)) =
              countBits w (fun d => dotF2 w d (fun i => Δ i.succ)) := by
            apply countBits_congr; intro d; rw [dotF2_cases, h0]
            cases dotF2 w d (fun i => Δ i.succ) <;> rfl
          have hd0 : countBits w (fun d => dotF2 (w + 1) (Fin.cases false d) Δ) =
              countBits w (fun d => dotF2 w d (fun i => Δ i.succ)) := by
            apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
          have hd1 : countBits w (fun d => dotF2 (w + 1) (Fin.cases true d) Δ) =
              countBits w (fun d => !(dotF2 w d (fun i => Δ i.succ))) := by
            apply countBits_congr; intro d; rw [dotF2_cases, h0]
            cases dotF2 w d (fun i => Δ i.succ) <;> rfl
          have htot := countBits_compl w (fun d => dotF2 w d (fun i => Δ i.succ))
          rw [hc0, hc1, hd0, hd1]
          omega
      | false =>
          cases w with
          | zero =>
              obtain ⟨i, hi⟩ := hex
              have hi0 : i = ⟨0, Nat.zero_lt_succ 0⟩ := by
                cases i with | mk v hv => simp [Nat.lt_one_iff.mp hv]
              rw [hi0, h0] at hi; cases hi
          | succ w' =>
              have hex' : ∃ j : Fin (w' + 1), Δ j.succ = true := by
                obtain ⟨i, hi⟩ := hex
                refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
                intro hcontra
                change Δ ⟨0, Nat.zero_lt_succ (w' + 1)⟩ = true at hcontra
                rw [h0] at hcontra; cases hcontra
              have ⟨ih0, ih1⟩ := f2_parity_half_split w' (fun i => Δ i.succ) hex'
              have hstep0 : countBits (w' + 2) (fun d => !(dotF2 (w' + 2) d Δ)) =
                  countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases false d) Δ)) +
                  countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases true d) Δ)) := rfl
              have hstep1 : countBits (w' + 2) (fun d => dotF2 (w' + 2) d Δ) =
                  countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases false d) Δ) +
                  countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases true d) Δ) := rfl
              have ha : countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases false d) Δ)) = 2 ^ w' := by
                calc countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases false d) Δ))
                    = countBits (w' + 1) (fun d => !(dotF2 (w' + 1) d (fun i => Δ i.succ))) := by
                        apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
                  _ = 2 ^ w' := ih0
              have hb : countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases true d) Δ)) = 2 ^ w' := by
                calc countBits (w' + 1) (fun d => !(dotF2 (w' + 2) (Fin.cases true d) Δ))
                    = countBits (w' + 1) (fun d => !(dotF2 (w' + 1) d (fun i => Δ i.succ))) := by
                        apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
                  _ = 2 ^ w' := ih0
              have hc : countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases false d) Δ) = 2 ^ w' := by
                calc countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases false d) Δ)
                    = countBits (w' + 1) (fun d => dotF2 (w' + 1) d (fun i => Δ i.succ)) := by
                        apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
                  _ = 2 ^ w' := ih1
              have hd : countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases true d) Δ) = 2 ^ w' := by
                calc countBits (w' + 1) (fun d => dotF2 (w' + 2) (Fin.cases true d) Δ)
                    = countBits (w' + 1) (fun d => dotF2 (w' + 1) d (fun i => Δ i.succ)) := by
                        apply countBits_congr; intro d; rw [dotF2_cases, h0]; simp
                  _ = 2 ^ w' := ih1
              rw [hstep0, hstep1, ha, hb, hc, hd, Nat.pow_succ, Nat.mul_two]
              exact ⟨rfl, rfl⟩

-- ============================================================================
-- SECTION 3: Pauli-X Expectation Decoding & Soundness Decay (Theorem 3)
-- ============================================================================

/-- Theorem 3(a): Exact Pauli-X expectation recovery from Mahadev's decoded
    Hadamard probabilities over ANY `StarCRing R`:
    `|α0 + α1|^2 - |α0 - α1|^2 = 2 · (α0^* α1 + α1^* α0) = 2 ⟨ψ | X | ψ⟩`. -/
theorem pauli_X_from_hadamard {R : Type u} [StarCRing R] (a0 a1 : R) :
    CRing.add (sqNorm (CRing.add a0 a1)) (CRing.neg (sqNorm (CRing.add a0 (CRing.neg a1)))) =
      CRing.mul (CRing.natCast 2)
        (CRing.add (CRing.mul (StarCRing.star a0) a1) (CRing.mul (StarCRing.star a1) a0)) := by
  dsimp [sqNorm]
  rw [StarCRing.star_add, StarCRing.star_add, StarCRing.star_neg]
  rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib]
  rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib]
  rw [CRing.neg_mul, CRing.mul_neg, CRing.mul_neg, CRing.neg_mul, CRing.neg_neg]
  simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
  let A := CRing.mul (StarCRing.star a0) a0
  let B := CRing.mul (StarCRing.star a1) a1
  let C := CRing.mul (StarCRing.star a0) a1
  let D := CRing.mul (StarCRing.star a1) a0
  have h1 : CRing.add (CRing.add A D) (CRing.add C B) = CRing.add (CRing.add A B) (CRing.add C D) := by
    rw [CRing.add_assoc A D (CRing.add C B), CRing.add_comm C B, ← CRing.add_assoc D B C,
        CRing.add_comm D B, CRing.add_assoc B D C, CRing.add_comm D C, ← CRing.add_assoc A B]
  have h2 : CRing.add (CRing.add A (CRing.neg D)) (CRing.add (CRing.neg C) B) =
      CRing.add (CRing.add A B) (CRing.neg (CRing.add C D)) := by
    rw [CRing.neg_add, CRing.add_assoc A (CRing.neg D), CRing.add_comm (CRing.neg C) B,
        ← CRing.add_assoc (CRing.neg D) B (CRing.neg C), CRing.add_comm (CRing.neg D) B,
        CRing.add_assoc B (CRing.neg D) (CRing.neg C), CRing.add_comm (CRing.neg D) (CRing.neg C),
        ← CRing.add_assoc A B]
  rw [h1, h2, CRing.neg_add, CRing.neg_neg]
  rw [CRing.add_assoc (CRing.add A B) (CRing.add C D),
      ← CRing.add_assoc (CRing.add C D) (CRing.neg (CRing.add A B)),
      CRing.add_comm (CRing.add C D) (CRing.neg (CRing.add A B)),
      CRing.add_assoc (CRing.neg (CRing.add A B)) (CRing.add C D) (CRing.add C D),
      ← CRing.add_assoc (CRing.add A B) (CRing.neg (CRing.add A B)),
      CRing.add_neg, CRing.zero_add]

/-- Theorem 3(b): Exact sequential-repetition soundness decay: for `0 ≤ s < q`
    and `k ≥ 1`, `s^k < q^k` and `s^{k+1} ≤ s^k · q`. -/
theorem soundness_pow_lt (s q k : Nat) (hsq : s < q) (hk : 1 ≤ k) : s ^ k < q ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simpa using hsq
      | succ k' =>
          have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 : s ^ (k' + 1) * s ≤ s ^ (k' + 1) * q := Nat.mul_le_mul_left _ (by omega)
          have h2 : s ^ (k' + 1) * q < q ^ (k' + 1) * q := Nat.mul_lt_mul_of_pos_right ih' (by omega)
          exact Nat.lt_of_le_of_lt h1 h2

theorem soundness_monotone (s q k : Nat) (hsq : s ≤ q) : s ^ (k + 1) ≤ s ^ k * q := by
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_left _ hsq

-- ============================================================================
-- SECTION 4: Concrete Machine-Checked Certificates (Theorem 4)
-- ============================================================================

def clawX0_3 : Bits 3
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false

def clawX1_3 : Bits 3
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

/-- Certificate 4(a): Concrete `w = 3` claw `(010, 111)` with complex state
    `(1, i) ∈ ℤ[i]^2`: exact decoded Hadamard weights `W_0 = 16`, `W_1 = 16`,
    and exact forging of `m* = false` and `m* = true`. -/
theorem cert_mahadev_claw_w3 :
    decodedWeight (CRing.one : Gauss Int) Gauss.imag clawX0_3 clawX1_3 false = ⟨16, 0⟩ ∧
    decodedWeight (CRing.one : Gauss Int) Gauss.imag clawX0_3 clawX1_3 true = ⟨16, 0⟩ ∧
    decodeBit clawX0_3 clawX1_3 (xor false (dotF2 3 clawX1_3 (xorBits clawX0_3 clawX1_3))) clawX1_3 = false ∧
    decodeBit clawX0_3 clawX1_3 (xor true (dotF2 3 clawX1_3 (xorBits clawX0_3 clawX1_3))) clawX1_3 = true := by
  decide

/-- Certificate 4(b): Exact Pauli-X and Pauli-Z expectation decoding on
    `ψ = (2, 1 + i) ∈ ℤ[i]^2`: `|α0+α1|^2 - |α0-α1|^2 = 8 = 2⟨ψ|X|ψ⟩` and
    `|α0|^2 - |α1|^2 = 2 = ⟨ψ|Z|ψ⟩`. -/
theorem cert_xz_pauli_decoding_gauss :
    let a0 : Gauss Int := ⟨2, 0⟩
    let a1 : Gauss Int := ⟨1, 1⟩
    CRing.add (sqNorm (CRing.add a0 a1)) (CRing.neg (sqNorm (CRing.add a0 (CRing.neg a1)))) = ⟨8, 0⟩ ∧
    CRing.mul (CRing.natCast 2) (CRing.add (CRing.mul (StarCRing.star a0) a1) (CRing.mul (StarCRing.star a1) a0)) = ⟨8, 0⟩ ∧
    CRing.add (sqNorm a0) (CRing.neg (sqNorm a1)) = ⟨2, 0⟩ := by
  decide

def delta4 : Bits 4
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Certificate 4(c): Exact `w = 4` nonzero claw difference `Δ = 1011` splits
    all 16 strings `d ∈ {0,1}^4` into 8 with `d·Δ = 0` and 8 with `d·Δ = 1`. -/
theorem cert_claw_half_w4 :
    countBits 4 (fun d => !(dotF2 4 d delta4)) = 8 ∧
    countBits 4 (fun d => dotF2 4 d delta4) = 8 := by
  decide

end A19ClassicalBQPVerification

-- Axiom audit of main theorems
#print axioms A19ClassicalBQPVerification.dotF2_xor_right
#print axioms A19ClassicalBQPVerification.mahadev_amp_factor
#print axioms A19ClassicalBQPVerification.mahadev_sqNorm_decoded
#print axioms A19ClassicalBQPVerification.mahadev_decodedWeight_false
#print axioms A19ClassicalBQPVerification.mahadev_decodedWeight_true
#print axioms A19ClassicalBQPVerification.mahadev_parallelogram_conservation
#print axioms A19ClassicalBQPVerification.unbounded_prover_forge
#print axioms A19ClassicalBQPVerification.f2_parity_half_split
#print axioms A19ClassicalBQPVerification.pauli_X_from_hadamard
#print axioms A19ClassicalBQPVerification.soundness_pow_lt
#print axioms A19ClassicalBQPVerification.soundness_monotone
#print axioms A19ClassicalBQPVerification.cert_mahadev_claw_w3
#print axioms A19ClassicalBQPVerification.cert_xz_pauli_decoding_gauss
#print axioms A19ClassicalBQPVerification.cert_claw_half_w4

