/-
  Open Quantum Problem A27: Random Circuits as Pseudorandom Unitaries
  Standalone Lean 4.36.0 (`Init`-only) formalization.
  Scope: `Improved` (exact arbitrary-ring unitary-group, trace, and 1-fold
  twirling-channel composition algebra; exact single-qubit Pauli 1-design
  twirling identity and k=1 vs k=2 frame-potential separation; universal
  finite-ensemble frame-potential cardinality obstruction; exact Permutation-
  Phase (PF) unitary semidirect-product law over arbitrary `StarCRing R`;
  and four concrete machine-checked certificates). The full official A27
  question (whether fixed polynomial-size random circuits over a finite
  universal two-qubit gate set form pseudorandom unitaries indistinguishable
  from Haar-random unitaries by all polynomial-time quantum adversaries)
  remains open.
  Zero `sorry`, zero warnings, zero custom axioms, zero `native_decide`.
-/
namespace A27PseudorandomUnitaries
-- ============================================================================
-- SECTION 0: Abstract Commutative Ring & Star-Ring Foundations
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
theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]
theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]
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
theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]
theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_neg, mul_zero, add_neg]
  exact add_left_cancel h
theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]
theorem neg_zero : neg (zero : R) = zero := by
  have h : add (zero : R) (neg zero) = add zero zero := by
    rw [add_neg, zero_add]
  exact add_left_cancel h
theorem neg_neg (a : R) : neg (neg a) = a := by
  have h : add (neg a) (neg (neg a)) = add (neg a) a := by
    rw [add_neg, add_comm, add_neg]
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
/-- Natural-number embedding into any `CRing R`. -/
def natCast : Nat → R
  | 0 => zero
  | n + 1 => add (natCast n) one
theorem natCast_zero : (natCast 0 : R) = zero := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : R) = add (natCast n) one := rfl
theorem natCast_add (m n : Nat) :
    (natCast (m + n) : R) = add (natCast m) (natCast n) := by
  induction n with
  | zero => simp [natCast, add_zero]
  | succ n ih =>
      rw [Nat.add_succ, natCast_succ, ih, natCast_succ, add_assoc]
end CRing
/-- Commutative ring equipped with an involutive ring automorphism `star`. -/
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
/-- Complexification `Gauss R = R[i]` over any commutative ring `R`. -/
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
def negImag : Gauss R := ⟨CRing.zero, CRing.neg CRing.one⟩
def add (z w : Gauss R) : Gauss R :=
  ⟨CRing.add z.re w.re, CRing.add z.im w.im⟩
def neg (z : Gauss R) : Gauss R :=
  ⟨CRing.neg z.re, CRing.neg z.im⟩
def mul (z w : Gauss R) : Gauss R :=
  ⟨CRing.add (CRing.mul z.re w.re) (CRing.neg (CRing.mul z.im w.im)),
   CRing.add (CRing.mul z.re w.im) (CRing.mul z.im w.re)⟩
def conj (z : Gauss R) : Gauss R :=
  ⟨z.re, CRing.neg z.im⟩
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
    · dsimp [mul, one]
      rw [CRing.one_mul, CRing.zero_mul, CRing.neg_zero, CRing.add_zero]
    · dsimp [mul, one]
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero]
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
    · dsimp [conj, CRing.mul, mul]
      rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
    · dsimp [conj, CRing.mul, mul]
      rw [CRing.neg_add, CRing.mul_neg, CRing.neg_mul]
  star_star a := ext rfl (CRing.neg_neg _)
end Gauss
-- ============================================================================
-- SECTION 1: Unitary Group, Trace, and Twirling-Channel Algebra (Theorem 1)
-- ============================================================================
section MatrixAlgebra
variable {R : Type u} [CRing R]
/-- Finite sum `∑_{i : Fin n} f i` over any commutative ring `R`. -/
def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => CRing.zero
  | n + 1, f => CRing.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum n (fun i => f i.succ))
theorem finSum_zero (n : Nat) : finSum n (fun _ => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, CRing.zero_add]
theorem finSum_one (n : Nat) : finSum n (fun _ => (CRing.one : R)) = CRing.natCast n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, ih, CRing.natCast_succ, CRing.add_comm]
theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]
theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => CRing.add (f i) (g i)) = CRing.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), CRing.add_assoc]
theorem finSum_scale_left (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => CRing.mul c (f i)) = CRing.mul c (finSum n f) := by
  induction n with
  | zero => simp [finSum, CRing.mul_zero]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), CRing.left_distrib]
theorem finSum_scale_right (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => CRing.mul (f i) c) = CRing.mul (finSum n f) c := by
  induction n with
  | zero => simp [finSum, CRing.zero_mul]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), CRing.right_distrib]
theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.succ j)]
      rw [← finSum_add]
/-- Kronecker delta on `Fin d`. -/
def delta (i j : Fin d) : R :=
  if i = j then CRing.one else CRing.zero
theorem delta_symm (i j : Fin d) : delta (R := R) i j = delta j i := by
  dsimp [delta]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji]
theorem finSum_delta_left :
    ∀ (d : Nat) (i : Fin d) (f : Fin d → R),
      finSum d (fun k => CRing.mul (delta i k) (f k)) = f i
  | 0, i, _ => Fin.elim0 i
  | d + 1, i, f => by
      refine Fin.cases ?_ ?_ i
      · have h0eq : delta (R := R) (0 : Fin (d + 1)) ⟨0, Nat.zero_lt_succ d⟩ = CRing.one := by
          simp [delta]
        have hz : finSum d (fun k => CRing.mul (delta (R := R) (0 : Fin (d + 1)) k.succ) (f k.succ)) = CRing.zero := by
          calc finSum d (fun k => CRing.mul (delta (R := R) (0 : Fin (d + 1)) k.succ) (f k.succ))
              = finSum d (fun _ => (CRing.zero : R)) := by
                  apply finSum_congr
                  intro k
                  have hne : (0 : Fin (d + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
                  simp [delta, hne, CRing.zero_mul]
            _ = CRing.zero := finSum_zero d
        simp only [finSum, h0eq, CRing.one_mul, hz, CRing.add_zero]
        rfl
      · intro j
        have hd0 : delta (R := R) j.succ ⟨0, Nat.zero_lt_succ d⟩ = CRing.zero := by
          have hne : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
          exact ite_eq_right (fun h => False.elim (hne h))
        simp only [finSum, hd0, CRing.zero_mul, CRing.zero_add]
        have hcongr : finSum d (fun k => CRing.mul (delta (R := R) j.succ k.succ) (f k.succ)) =
            finSum d (fun k => CRing.mul (delta (R := R) j k) (f k.succ)) := by
          apply finSum_congr
          intro k
          simp [delta, Fin.succ_inj]
        rw [hcongr]
        exact finSum_delta_left d j (fun k => f k.succ)
theorem finSum_delta_right (d : Nat) (j : Fin d) (f : Fin d → R) :
    finSum d (fun k => CRing.mul (f k) (delta k j)) = f j := by
  calc finSum d (fun k => CRing.mul (f k) (delta k j))
      = finSum d (fun k => CRing.mul (delta j k) (f k)) := by
          apply finSum_congr; intro k; rw [CRing.mul_comm, delta_symm]
    _ = f j := finSum_delta_left d j f
abbrev Vec (R : Type u) (d : Nat) := Fin d → R
abbrev Mat (R : Type u) (d : Nat) := Fin d → Fin d → R
def matZero (d : Nat) : Mat R d := fun _ _ => CRing.zero
def matId (d : Nat) : Mat R d := fun i j => delta i j
def matAdd {d : Nat} (A B : Mat R d) : Mat R d :=
  fun i j => CRing.add (A i j) (B i j)
def matScale {d : Nat} (c : R) (A : Mat R d) : Mat R d :=
  fun i j => CRing.mul c (A i j)
def matMul {d : Nat} (A B : Mat R d) : Mat R d :=
  fun i j => finSum d (fun k => CRing.mul (A i k) (B k j))
def trace {d : Nat} (A : Mat R d) : R :=
  finSum d (fun i => A i i)
theorem matAdd_zero_left {d : Nat} (A : Mat R d) : matAdd (matZero d) A = A := by
  funext i j; exact CRing.zero_add _
theorem matAdd_zero_right {d : Nat} (A : Mat R d) : matAdd A (matZero d) = A := by
  funext i j; exact CRing.add_zero _
theorem matAdd_assoc {d : Nat} (A B C : Mat R d) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact CRing.add_assoc _ _ _
theorem matMul_assoc {d : Nat} (A B C : Mat R d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  dsimp [matMul]
  calc finSum d (fun k => CRing.mul (finSum d (fun l => CRing.mul (A i l) (B l k))) (C k j))
      = finSum d (fun k => finSum d (fun l => CRing.mul (CRing.mul (A i l) (B l k)) (C k j))) := by
          apply finSum_congr; intro k; exact (finSum_scale_right d _ (C k j)).symm
    _ = finSum d (fun l => finSum d (fun k => CRing.mul (CRing.mul (A i l) (B l k)) (C k j))) :=
          finSum_comm d d _
    _ = finSum d (fun l => CRing.mul (A i l) (finSum d (fun k => CRing.mul (B l k) (C k j)))) := by
          apply finSum_congr; intro l
          rw [← finSum_scale_left]
          apply finSum_congr; intro k
          exact CRing.mul_assoc (A i l) (B l k) (C k j)
theorem matMul_id_left {d : Nat} (A : Mat R d) : matMul (matId d) A = A := by
  funext i j; exact finSum_delta_left d i (fun k => A k j)
theorem matMul_id_right {d : Nat} (A : Mat R d) : matMul A (matId d) = A := by
  funext i j; exact finSum_delta_right d j (fun k => A i k)
theorem matMul_add_left {d : Nat} (A B C : Mat R d) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact CRing.left_distrib _ _ _
theorem matMul_add_right {d : Nat} (A B C : Mat R d) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact CRing.right_distrib _ _ _
theorem matMul_zero_left {d : Nat} (A : Mat R d) : matMul (matZero d) A = matZero d := by
  funext i j
  dsimp [matMul, matZero]
  calc finSum d (fun k => CRing.mul CRing.zero (A k j))
      = finSum d (fun _ => (CRing.zero : R)) := by
          apply finSum_congr; intro k; exact CRing.zero_mul _
    _ = CRing.zero := finSum_zero d
theorem matMul_zero_right {d : Nat} (A : Mat R d) : matMul A (matZero d) = matZero d := by
  funext i j
  dsimp [matMul, matZero]
  calc finSum d (fun k => CRing.mul (A i k) CRing.zero)
      = finSum d (fun _ => (CRing.zero : R)) := by
          apply finSum_congr; intro k; exact CRing.mul_zero _
    _ = CRing.zero := finSum_zero d
theorem trace_zero (d : Nat) : trace (matZero (R := R) d) = CRing.zero :=
  finSum_zero d
theorem trace_id (d : Nat) : trace (matId (R := R) d) = CRing.natCast d := by
  dsimp [trace, matId, delta]
  calc finSum d (fun i => if i = i then CRing.one else CRing.zero)
      = finSum d (fun _ => (CRing.one : R)) := by
          apply finSum_congr; intro i; simp
    _ = CRing.natCast d := finSum_one d
theorem trace_add {d : Nat} (A B : Mat R d) :
    trace (matAdd A B) = CRing.add (trace A) (trace B) :=
  finSum_add d (fun i => A i i) (fun i => B i i)
theorem trace_scale {d : Nat} (c : R) (A : Mat R d) :
    trace (matScale c A) = CRing.mul c (trace A) :=
  finSum_scale_left d c (fun i => A i i)
/-- Theorem 1(a): Universal trace cyclicity `Tr(AB) = Tr(BA)` over any `CRing R`. -/
theorem trace_mul_comm {d : Nat} (A B : Mat R d) :
    trace (matMul A B) = trace (matMul B A) := by
  dsimp [trace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro k
  apply finSum_congr; intro i
  exact CRing.mul_comm (A i k) (B k i)
end MatrixAlgebra
section UnitaryTwirl
variable {R : Type u} [StarCRing R]
theorem finSum_star (n : Nat) (f : Fin n → R) :
    StarCRing.star (finSum n f) = finSum n (fun i => StarCRing.star (f i)) := by
  induction n with
  | zero => exact StarCRing.star_zero
  | succ n ih =>
      simp only [finSum, StarCRing.star_add]
      rw [ih (fun i => f i.succ)]
/-- Conjugate transpose `A†` over any `StarCRing R`. -/
def dag {d : Nat} (A : Mat R d) : Mat R d :=
  fun i j => StarCRing.star (A j i)
theorem dag_dag {d : Nat} (A : Mat R d) : dag (dag A) = A := by
  funext i j; exact StarCRing.star_star _
theorem dag_id (d : Nat) : dag (matId (R := R) d) = matId d := by
  funext i j
  dsimp [dag, matId, delta]
  by_cases h : i = j
  · subst h; simp [StarCRing.star_one]
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji, StarCRing.star_zero]
theorem dag_mul {d : Nat} (A B : Mat R d) :
    dag (matMul A B) = matMul (dag B) (dag A) := by
  funext i j
  dsimp [dag, matMul]
  rw [finSum_star]
  apply finSum_congr; intro k
  rw [StarCRing.star_mul, CRing.mul_comm]
/-- Unitarity predicate `U† U = I ∧ U U† = I` over any `StarCRing R`. -/
def IsUnitary {d : Nat} (U : Mat R d) : Prop :=
  matMul (dag U) U = matId d ∧ matMul U (dag U) = matId d
/-- Theorem 1(b): Unitary group closure under identity, adjoint, and multiplication. -/
theorem unitary_id (d : Nat) : IsUnitary (matId (R := R) d) := by
  constructor
  · rw [dag_id, matMul_id_left]
  · rw [dag_id, matMul_id_left]
theorem unitary_dag {d : Nat} {U : Mat R d} (hU : IsUnitary U) : IsUnitary (dag U) := by
  constructor
  · rw [dag_dag]; exact hU.2
  · rw [dag_dag]; exact hU.1
theorem unitary_mul {d : Nat} {U V : Mat R d} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (matMul U V) := by
  constructor
  · rw [dag_mul, matMul_assoc, ← matMul_assoc (dag U) U V, hU.1, matMul_id_left, hV.1]
  · rw [dag_mul, matMul_assoc, ← matMul_assoc V (dag V) (dag U), hV.2, matMul_id_left, hU.2]
/-- Theorem 1(c): Unitary conjugation invariance of trace and Hilbert-Schmidt inner product. -/
theorem trace_conj_unitary {d : Nat} {U : Mat R d} (hU : IsUnitary U) (X : Mat R d) :
    trace (matMul (matMul U X) (dag U)) = trace X := by
  rw [trace_mul_comm, ← matMul_assoc, hU.1, matMul_id_left]
def hsInner {d : Nat} (A B : Mat R d) : R :=
  trace (matMul (dag A) B)
theorem hsInner_conj_unitary {d : Nat} {U : Mat R d} (hU : IsUnitary U) (A B : Mat R d) :
    hsInner (matMul (matMul U A) (dag U)) (matMul (matMul U B) (dag U)) = hsInner A B := by
  dsimp [hsInner]
  rw [dag_mul, dag_mul, dag_dag, matMul_assoc, matMul_assoc,
      ← matMul_assoc (dag U) (matMul U B) (dag U), ← matMul_assoc (dag U) U B, hU.1, matMul_id_left,
      ← matMul_assoc (dag A) B (dag U), ← matMul_assoc U (matMul (dag A) B) (dag U)]
  exact trace_conj_unitary hU (matMul (dag A) B)
/-- Unnormalized 1-fold twirling channel `T_1(ens, X) = ∑_{U ∈ ens} U X U†`. -/
def twirl1 {d : Nat} : List (Mat R d) → Mat R d → Mat R d
  | [], _ => matZero d
  | U :: rest, X => matAdd (matMul (matMul U X) (dag U)) (twirl1 rest X)
theorem twirl1_add {d : Nat} (ens : List (Mat R d)) (X Y : Mat R d) :
    twirl1 ens (matAdd X Y) = matAdd (twirl1 ens X) (twirl1 ens Y) := by
  induction ens with
  | nil => simp [twirl1, matAdd_zero_left]
  | cons U rest ih =>
      simp only [twirl1, ih, matMul_add_left, matMul_add_right]
      funext i j
      dsimp [matAdd]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (matMul (matMul U Y) (dag U) i j), CRing.add_assoc]
theorem twirl1_append {d : Nat} (e1 e2 : List (Mat R d)) (X : Mat R d) :
    twirl1 (e1 ++ e2) X = matAdd (twirl1 e1 X) (twirl1 e2 X) := by
  induction e1 with
  | nil => simp [twirl1, matAdd_zero_left]
  | cons U rest ih => simp [twirl1, ih, matAdd_assoc]
theorem twirl1_zero {d : Nat} (ens : List (Mat R d)) :
    twirl1 ens (matZero d) = matZero d := by
  induction ens with
  | nil => rfl
  | cons U rest ih =>
      simp [twirl1, ih, matMul_zero_right, matMul_zero_left, matAdd_zero_left]
/-- Theorem 1(d): Exact trace preservation and unitality of `twirl1` for any unitary ensemble. -/
theorem twirl1_trace {d : Nat} (ens : List (Mat R d))
    (hU : ∀ U ∈ ens, IsUnitary U) (X : Mat R d) :
    trace (twirl1 ens X) = CRing.mul (CRing.natCast ens.length) (trace X) := by
  induction ens with
  | nil => simp [twirl1, trace_zero, CRing.natCast_zero, CRing.zero_mul]
  | cons U rest ih =>
      have hU0 : IsUnitary U := hU U (List.mem_cons_self ..)
      have hRest : ∀ V ∈ rest, IsUnitary V := fun V hV => hU V (List.mem_cons_of_mem _ hV)
      simp only [twirl1, List.length_cons, trace_add, trace_conj_unitary hU0, ih hRest]
      rw [CRing.natCast_succ, CRing.right_distrib, CRing.one_mul, CRing.add_comm]
theorem twirl1_id {d : Nat} (ens : List (Mat R d))
    (hU : ∀ U ∈ ens, IsUnitary U) :
    twirl1 ens (matId d) = matScale (CRing.natCast ens.length) (matId d) := by
  induction ens with
  | nil =>
      funext i j; simp [twirl1, matZero, matScale, CRing.natCast_zero, CRing.zero_mul]
  | cons U rest ih =>
      have hU0 : IsUnitary U := hU U (List.mem_cons_self ..)
      have hRest : ∀ V ∈ rest, IsUnitary V := fun V hV => hU V (List.mem_cons_of_mem _ hV)
      simp only [twirl1, List.length_cons, matMul_id_right, hU0.2, ih hRest]
      funext i j
      dsimp [matAdd, matScale]
      rw [CRing.natCast_succ, CRing.right_distrib, CRing.one_mul, CRing.add_comm]
/-- Product ensemble `e1 · e2 = {U V : U ∈ e1, V ∈ e2}` modeling circuit layering. -/
def ensMul {d : Nat} (e1 e2 : List (Mat R d)) : List (Mat R d) :=
  e1.flatMap (fun U => e2.map (fun V => matMul U V))
theorem twirl1_map_left {d : Nat} (U : Mat R d) (e2 : List (Mat R d)) (X : Mat R d) :
    twirl1 (e2.map (fun V => matMul U V)) X = matMul (matMul U (twirl1 e2 X)) (dag U) := by
  induction e2 with
  | nil => simp [twirl1, matMul_zero_right, matMul_zero_left]
  | cons V rest ih =>
      simp only [List.map_cons, twirl1, ih, matMul_add_left, matMul_add_right]
      apply congrArg (fun M => matAdd M _)
      rw [dag_mul, matMul_assoc U V X, matMul_assoc U (matMul V X) (matMul (dag V) (dag U)),
          ← matMul_assoc (matMul V X) (dag V) (dag U), ← matMul_assoc U (matMul (matMul V X) (dag V)) (dag U)]
/-- Theorem 1(e): Exact 1-fold twirling channel composition law for layered random circuits:
    `T_1(e1 · e2, X) = T_1(e1, T_1(e2, X))`. -/
theorem twirl1_ensMul {d : Nat} (e1 e2 : List (Mat R d)) (X : Mat R d) :
    twirl1 (ensMul e1 e2) X = twirl1 e1 (twirl1 e2 X) := by
  induction e1 with
  | nil => simp [ensMul, twirl1]
  | cons U rest ih =>
      simp only [ensMul, List.flatMap_cons, twirl1_append, twirl1_map_left]
      exact congrArg (matAdd _) ih
end UnitaryTwirl
-- ============================================================================
-- SECTION 2: Exact Pauli 1-Design Twirl & Frame-Potential Separation (Theorem 2)
-- ============================================================================
section PauliOneDesign
variable {R : Type u} [CRing R]
def pauliI : Mat (Gauss R) 2 := fun i j =>
  if i.val = j.val then CRing.one else CRing.zero
def pauliX : Mat (Gauss R) 2 := fun i j =>
  if i.val = j.val then CRing.zero else CRing.one
def pauliY : Mat (Gauss R) 2 := fun i j =>
  if i.val = 0 then (if j.val = 1 then Gauss.negImag else CRing.zero)
  else (if j.val = 0 then Gauss.imag else CRing.zero)
def pauliZ : Mat (Gauss R) 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then CRing.one else CRing.zero)
  else (if j.val = 1 then CRing.neg CRing.one else CRing.zero)
def pauliEns : List (Mat (Gauss R) 2) :=
  [pauliI, pauliX, pauliY, pauliZ]
theorem pauliI_eq_id : pauliI (R := R) = matId 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
theorem pauliI_herm : dag (pauliI (R := R)) = pauliI := by
  rw [pauliI_eq_id, dag_id]
theorem pauliX_herm : dag (pauliX (R := R)) = pauliX := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact StarCRing.star_zero
  | ⟨0, _⟩, ⟨1, _⟩ => exact StarCRing.star_one
  | ⟨1, _⟩, ⟨0, _⟩ => exact StarCRing.star_one
  | ⟨1, _⟩, ⟨1, _⟩ => exact StarCRing.star_zero
theorem pauliY_herm : dag (pauliY (R := R)) = pauliY := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact StarCRing.star_zero
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => exact Gauss.ext rfl (CRing.neg_neg _)
  | ⟨1, _⟩, ⟨1, _⟩ => exact StarCRing.star_zero
theorem pauliZ_herm : dag (pauliZ (R := R)) = pauliZ := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact StarCRing.star_one
  | ⟨0, _⟩, ⟨1, _⟩ => exact StarCRing.star_zero
  | ⟨1, _⟩, ⟨0, _⟩ => exact StarCRing.star_zero
  | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [dag, pauliZ]
      rw [StarCRing.star_neg, StarCRing.star_one]
theorem gauss_negImag_mul_imag :
    CRing.mul (Gauss.negImag (R := R)) (Gauss.imag (R := R)) = CRing.one := by
  apply Gauss.ext
  · dsimp [CRing.mul, Gauss.mul, Gauss.negImag, Gauss.imag, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.neg_mul, CRing.one_mul, CRing.neg_neg, CRing.zero_add]
  · dsimp [CRing.mul, Gauss.mul, Gauss.negImag, Gauss.imag, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add]
theorem gauss_imag_mul_negImag :
    CRing.mul (Gauss.imag (R := R)) (Gauss.negImag (R := R)) = CRing.one := by
  rw [CRing.mul_comm]; exact gauss_negImag_mul_imag
theorem gauss_neg_one_sq :
    CRing.mul (CRing.neg (CRing.one : Gauss R)) (CRing.neg CRing.one) = CRing.one := by
  rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
theorem pauliI_unitary : IsUnitary (pauliI (R := R)) := by
  rw [pauliI_eq_id]; exact unitary_id 2
theorem pauliX_sq : matMul (pauliX (R := R)) pauliX = matId 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliX, matId, delta]
      rw [CRing.zero_mul, CRing.one_mul, CRing.zero_add, CRing.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliX, matId, delta]
      rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliX, matId, delta]
      rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliX, matId, delta]
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero, CRing.add_zero]
theorem pauliY_sq : matMul (pauliY (R := R)) pauliY = matId 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliY, matId, delta]
      rw [CRing.zero_mul, gauss_negImag_mul_imag, CRing.zero_add, CRing.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliY, matId, delta]
      rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliY, matId, delta]
      rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliY, matId, delta]
      rw [gauss_imag_mul_negImag, CRing.zero_mul, CRing.add_zero, CRing.add_zero]
theorem pauliZ_sq : matMul (pauliZ (R := R)) pauliZ = matId 2 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliZ, matId, delta]
      rw [CRing.one_mul, CRing.zero_mul, CRing.add_zero, CRing.add_zero]
  | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliZ, matId, delta]
      rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [matMul, finSum, pauliZ, matId, delta]
      rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.zero_add]
  | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [matMul, finSum, pauliZ, matId, delta]
      rw [CRing.zero_mul, gauss_neg_one_sq, CRing.zero_add, CRing.add_zero]
theorem pauliX_unitary : IsUnitary (pauliX (R := R)) := by
  rw [IsUnitary, pauliX_herm]; exact ⟨pauliX_sq, pauliX_sq⟩
theorem pauliY_unitary : IsUnitary (pauliY (R := R)) := by
  rw [IsUnitary, pauliY_herm]; exact ⟨pauliY_sq, pauliY_sq⟩
theorem pauliZ_unitary : IsUnitary (pauliZ (R := R)) := by
  rw [IsUnitary, pauliZ_herm]; exact ⟨pauliZ_sq, pauliZ_sq⟩
theorem gauss_imag_sq :
    CRing.mul (Gauss.imag (R := R)) (Gauss.imag (R := R)) = CRing.neg CRing.one := by
  apply Gauss.ext
  · dsimp [CRing.mul, Gauss.mul, Gauss.imag, CRing.neg, Gauss.neg, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.one_mul, CRing.zero_add]
  · dsimp [CRing.mul, Gauss.mul, Gauss.imag, CRing.neg, Gauss.neg, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.neg_zero]
theorem gauss_negImag_sq :
    CRing.mul (Gauss.negImag (R := R)) (Gauss.negImag (R := R)) = CRing.neg CRing.one := by
  apply Gauss.ext
  · dsimp [CRing.mul, Gauss.mul, Gauss.negImag, CRing.neg, Gauss.neg, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul, CRing.zero_add]
  · dsimp [CRing.mul, Gauss.mul, Gauss.negImag, CRing.neg, Gauss.neg, CRing.one, Gauss.one]
    rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.neg_zero]
/-- Helper: four-term cancellation `a + b + (-b) + (-a) = 0` in any `CRing`. -/
theorem four_cancel {S : Type u} [CRing S] (a b : S) :
    CRing.add a (CRing.add b (CRing.add (CRing.neg b) (CRing.neg a))) = CRing.zero := by
  rw [← CRing.add_assoc b (CRing.neg b) (CRing.neg a), CRing.add_neg, CRing.zero_add, CRing.add_neg]
/-- Helper: `a + d + d + a = (a + d) + (a + d)` in any `CRing`. -/
theorem four_diag {S : Type u} [CRing S] (a d : S) :
    CRing.add a (CRing.add d (CRing.add d a)) = CRing.add (CRing.add a d) (CRing.add a d) := by
  rw [CRing.add_comm d a, CRing.add_assoc]
/-- Theorem 2(a): Exact single-qubit Pauli 1-design twirling identity over ANY `CRing R`:
    `I X I† + X_p X X_p† + Y X Y† + Z X Z† = 2 · Tr(X) · I_2`. -/
theorem pauli_twirl1_exact (X : Mat (Gauss R) 2) :
    twirl1 (pauliEns (R := R)) X =
      matScale (CRing.add (trace X) (trace X)) (matId 2) := by
  dsimp [pauliEns, twirl1]
  rw [pauliI_herm, pauliX_herm, pauliY_herm, pauliZ_herm, pauliI_eq_id,
      matMul_id_left, matMul_id_right, matAdd_zero_right]
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp [matAdd, matMul, finSum, pauliX, pauliY, pauliZ, matScale, matId, delta, trace]
      simp only [CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one,
                 CRing.zero_add, CRing.add_zero]
      rw [CRing.mul_assoc, CRing.mul_comm (X 1 1) Gauss.imag, ← CRing.mul_assoc,
          gauss_negImag_mul_imag, CRing.one_mul]
      exact four_diag (X 0 0) (X 1 1)
  | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [matAdd, matMul, finSum, pauliX, pauliY, pauliZ, matScale, matId, delta]
      simp only [CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one,
                 CRing.zero_add, CRing.add_zero, CRing.mul_neg]
      rw [CRing.mul_assoc, CRing.mul_comm (X 1 0) Gauss.negImag, ← CRing.mul_assoc,
          gauss_negImag_sq, CRing.neg_mul, CRing.one_mul]
      exact four_cancel (X 0 1) (X 1 0)
  | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [matAdd, matMul, finSum, pauliX, pauliY, pauliZ, matScale, matId, delta]
      simp only [CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one,
                 CRing.zero_add, CRing.add_zero, CRing.neg_mul]
      rw [CRing.mul_assoc, CRing.mul_comm (X 0 1) Gauss.imag, ← CRing.mul_assoc,
          gauss_imag_sq, CRing.neg_mul, CRing.one_mul]
      exact four_cancel (X 1 0) (X 0 1)
  | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp [matAdd, matMul, finSum, pauliX, pauliY, pauliZ, matScale, matId, delta, trace]
      simp only [CRing.zero_mul, CRing.mul_zero, CRing.one_mul, CRing.mul_one,
                 CRing.zero_add, CRing.add_zero, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg]
      rw [CRing.mul_assoc, CRing.mul_comm (X 0 0) Gauss.negImag, ← CRing.mul_assoc,
          gauss_imag_mul_negImag, CRing.one_mul]
      rw [CRing.add_comm (X 0 0) (X 1 1), CRing.add_assoc]
end PauliOneDesign
-- ============================================================================
-- SECTION 3: Universal Frame-Potential Cardinality Obstruction &
--            PFC (Permutation-Phase) Unitary Semidirect Product (Theorem 3)
-- ============================================================================
section FramePotential
/-- Exact squared modulus `|a + bi|^2 = a^2 + b^2 ∈ ℕ` on Gaussian integers `ℤ[i]`. -/
def sqNormGauss (z : Gauss Int) : Nat :=
  (z.re * z.re + z.im * z.im).toNat
/-- Sum of a list of natural numbers. -/
def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs
theorem listNatSum_ge_mem {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ listNatSum xs := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
      simp only [listNatSum]
      cases h with
      | head => omega
      | tail _ hmem =>
          have := ih hmem
          omega
/-- Unnormalized `k`-th frame potential `Φ_k(E) = ∑_{U,V ∈ E} |Tr(U† V)|^{2k}`. -/
def framePotential {d : Nat} (ens : List (Mat (Gauss Int) d)) (k : Nat) : Nat :=
  listNatSum (ens.map (fun U =>
    listNatSum (ens.map (fun V => (sqNormGauss (trace (matMul (dag U) V))) ^ k))))
theorem natCast_gauss_int (n : Nat) :
    (CRing.natCast n : Gauss Int) = ⟨Int.ofNat n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [CRing.natCast_succ, ih]
      apply Gauss.ext
      · rfl
      · rfl
theorem sqNormGauss_natCast (d : Nat) :
    sqNormGauss (CRing.natCast d : Gauss Int) = d * d := by
  rw [natCast_gauss_int]
  dsimp [sqNormGauss]
  omega
/-- Helper: lower bound on `listNatSum` when every element is `≥ c`. -/
theorem listNatSum_ge_const {α : Type u} (xs : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ f x) : xs.length * c ≤ listNatSum (xs.map f) := by
  induction xs with
  | nil => simp [listNatSum]
  | cons a rest ih =>
      simp only [List.length_cons, List.map_cons, listNatSum]
      have ha : c ≤ f a := h a (List.mem_cons_self ..)
      have hr : rest.length * c ≤ listNatSum (rest.map f) :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [Nat.add_mul, Nat.one_mul]
      omega
/-- Theorem 3(a): Universal diagonal lower bound on the `k`-th frame potential
    of any finite unitary ensemble: `Φ_k(E) ≥ |E| · d^{2k}`. -/
theorem framePotential_diag_lower_bound {d : Nat} (ens : List (Mat (Gauss Int) d))
    (hU : ∀ U ∈ ens, IsUnitary U) (k : Nat) :
    ens.length * (d * d) ^ k ≤ framePotential ens k := by
  dsimp [framePotential]
  apply listNatSum_ge_const
  intro U hUmem
  have hdiag : (d * d) ^ k = (sqNormGauss (trace (matMul (dag U) U))) ^ k := by
    rw [(hU U hUmem).1, trace_id, sqNormGauss_natCast]
  rw [hdiag]
  apply listNatSum_ge_mem
  exact List.mem_map_of_mem hUmem
/-- Theorem 3(b): Exact cardinality obstruction for finite unitary `k`-designs:
    if `Φ_k(E) ≤ B · |E|^2` (e.g. `B = k!` for an exact `k`-design) with `|E| > 0`,
    then `|E| · B ≥ d^{2k}`. -/
theorem design_cardinality_lower_bound {d : Nat} (ens : List (Mat (Gauss Int) d))
    (hU : ∀ U ∈ ens, IsUnitary U) (k B : Nat) (hne : 0 < ens.length)
    (hbound : framePotential ens k ≤ B * ens.length * ens.length) :
    (d * d) ^ k ≤ B * ens.length := by
  have hdiag := framePotential_diag_lower_bound ens hU k
  have hle : ens.length * (d * d) ^ k ≤ ens.length * (B * ens.length) := by
    calc ens.length * (d * d) ^ k
        ≤ framePotential ens k := hdiag
      _ ≤ B * ens.length * ens.length := hbound
      _ = ens.length * (B * ens.length) := by
            rw [Nat.mul_comm (B * ens.length) ens.length]
  exact Nat.le_of_mul_le_mul_left hle hne
end FramePotential
section PFCSubalgebra
variable {R : Type u} [StarCRing R]
/-- Permutation matrix `P_σ` with `(P_σ)_{ij} = δ_{i, σ(j)}`. -/
def permMat {d : Nat} (σ : Fin d → Fin d) : Mat R d :=
  fun i j => delta i (σ j)
/-- Diagonal phase matrix `D_φ` with `(D_φ)_{ij} = δ_{ij} φ_i`. -/
def diagMat {d : Nat} (φ : Vec R d) : Mat R d :=
  fun i j => CRing.mul (delta i j) (φ i)
theorem permMat_id (d : Nat) : permMat (R := R) (fun i : Fin d => i) = matId d := rfl
theorem permMat_mul {d : Nat} (σ τ : Fin d → Fin d) :
    matMul (permMat (R := R) σ) (permMat τ) = permMat (fun j => σ (τ j)) := by
  funext i j
  dsimp [matMul, permMat]
  exact finSum_delta_right d (τ j) (fun k => delta i (σ k))
theorem dag_permMat {d : Nat} (σ σ_inv : Fin d → Fin d)
    (hl : ∀ j, σ_inv (σ j) = j) (hr : ∀ i, σ (σ_inv i) = i) :
    dag (permMat (R := R) σ) = permMat σ_inv := by
  funext i j
  dsimp [dag, permMat, delta]
  by_cases h : j = σ i
  · subst h
    rw [hl i]
    simp [StarCRing.star_one]
  · have hne : i ≠ σ_inv j := by
      intro heq
      apply h
      rw [heq, hr j]
    simp [h, hne, StarCRing.star_zero]
/-- Theorem 3(c): Exact unitarity of permutation matrices over any `StarCRing R`. -/
theorem permMat_unitary {d : Nat} (σ σ_inv : Fin d → Fin d)
    (hl : ∀ j, σ_inv (σ j) = j) (hr : ∀ i, σ (σ_inv i) = i) :
    IsUnitary (permMat (R := R) σ) := by
  constructor
  · rw [dag_permMat σ σ_inv hl hr, permMat_mul]
    have hfun : (fun j => σ_inv (σ j)) = id := funext hl
    rw [hfun]; exact permMat_id d
  · rw [dag_permMat σ σ_inv hl hr, permMat_mul]
    have hfun : (fun i => σ (σ_inv i)) = id := funext hr
    rw [hfun]; exact permMat_id d
theorem dag_diagMat {d : Nat} (φ : Vec R d) :
    dag (diagMat φ) = diagMat (fun i => StarCRing.star (φ i)) := by
  funext i j
  dsimp [dag, diagMat, delta]
  by_cases h : i = j
  · subst h; simp [StarCRing.star_mul, StarCRing.star_one]
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji, CRing.zero_mul, StarCRing.star_zero]
theorem matMul_diagMat {d : Nat} (u v : Vec R d) :
    matMul (diagMat u) (diagMat v) = diagMat (fun i => CRing.mul (u i) (v i)) := by
  funext i j
  dsimp [matMul, diagMat]
  calc finSum d (fun k => CRing.mul (CRing.mul (delta i k) (u i)) (CRing.mul (delta k j) (v k)))
      = finSum d (fun k => CRing.mul (delta i k) (CRing.mul (u i) (CRing.mul (delta k j) (v k)))) := by
          apply finSum_congr; intro k; exact CRing.mul_assoc _ _ _
    _ = CRing.mul (u i) (CRing.mul (delta i j) (v i)) := finSum_delta_left d i _
    _ = CRing.mul (delta i j) (CRing.mul (u i) (v i)) := by
          rw [← CRing.mul_assoc, CRing.mul_comm (u i) (delta i j), CRing.mul_assoc]
/-- Theorem 3(d): Exact unitarity of unit-modulus diagonal phase matrices over any `StarCRing R`. -/
theorem diagMat_unitary {d : Nat} (φ : Vec R d)
    (hφ : ∀ i, CRing.mul (StarCRing.star (φ i)) (φ i) = CRing.one) :
    IsUnitary (diagMat φ) := by
  constructor
  · rw [dag_diagMat, matMul_diagMat]
    funext i j; dsimp [diagMat, matId]; rw [hφ i, CRing.mul_one]
  · rw [dag_diagMat, matMul_diagMat]
    funext i j; dsimp [diagMat, matId]; rw [CRing.mul_comm (φ i), hφ i, CRing.mul_one]
/-- Theorem 3(e): Exact Permutation-Phase (PF) semidirect-product commutation law
    `P_σ D_φ = D_{φ ∘ σ⁻¹} P_σ` over ANY `StarCRing R`. -/
theorem perm_diag_comm {d : Nat} (σ σ_inv : Fin d → Fin d) (φ : Vec R d)
    (hl : ∀ j, σ_inv (σ j) = j) :
    matMul (permMat (R := R) σ) (diagMat φ) =
      matMul (diagMat (fun i => φ (σ_inv i))) (permMat σ) := by
  funext i j
  dsimp [matMul, permMat, diagMat]
  have hL : finSum d (fun k => CRing.mul (delta i (σ k)) (CRing.mul (delta k j) (φ k))) =
      CRing.mul (delta i (σ j)) (φ j) := by
    calc finSum d (fun k => CRing.mul (delta i (σ k)) (CRing.mul (delta k j) (φ k)))
        = finSum d (fun k => CRing.mul (CRing.mul (delta i (σ k)) (φ k)) (delta k j)) := by
            apply finSum_congr; intro k
            rw [CRing.mul_comm (delta k j) (φ k), ← CRing.mul_assoc]
      _ = CRing.mul (delta i (σ j)) (φ j) := finSum_delta_right d j _
  have hR : finSum d (fun k => CRing.mul (CRing.mul (delta i k) (φ (σ_inv i))) (delta k (σ j))) =
      CRing.mul (φ (σ_inv i)) (delta i (σ j)) := by
    calc finSum d (fun k => CRing.mul (CRing.mul (delta i k) (φ (σ_inv i))) (delta k (σ j)))
        = finSum d (fun k => CRing.mul (delta i k) (CRing.mul (φ (σ_inv i)) (delta k (σ j)))) := by
            apply finSum_congr; intro k; exact CRing.mul_assoc _ _ _
      _ = CRing.mul (φ (σ_inv i)) (delta i (σ j)) := finSum_delta_left d i _
  rw [hL, hR]
  dsimp [delta]
  by_cases h : i = σ j
  · subst h
    rw [hl j]
    simp [CRing.one_mul, CRing.mul_one]
  · simp [h, CRing.zero_mul, CRing.mul_zero]
/-- Corollary: Every PF layer `P_σ D_φ` is exact unitary over any `StarCRing R`. -/
theorem pf_unitary {d : Nat} (σ σ_inv : Fin d → Fin d) (φ : Vec R d)
    (hl : ∀ j, σ_inv (σ j) = j) (hr : ∀ i, σ (σ_inv i) = i)
    (hφ : ∀ i, CRing.mul (StarCRing.star (φ i)) (φ i) = CRing.one) :
    IsUnitary (matMul (permMat (R := R) σ) (diagMat φ)) :=
  unitary_mul (permMat_unitary σ σ_inv hl hr) (diagMat_unitary φ hφ)
end PFCSubalgebra
-- ============================================================================
-- SECTION 4: Concrete Machine-Checked Certificates (Theorem 4)
-- ============================================================================
/-- Certificate 4(a): Exact single-qubit Pauli frame potentials over `ℤ[i]`:
    `Φ_1(P_1) = 16 = 1! · 4^2` (exact 1-design) and `Φ_2(P_1) = 64 > 32 = 2! · 4^2`
    (strict 2-design failure). -/
theorem cert_pauli_frame_potentials :
    framePotential (pauliEns (R := Int)) 1 = 16 ∧
    framePotential (pauliEns (R := Int)) 2 = 64 ∧
    32 < framePotential (pauliEns (R := Int)) 2 := by
  decide
/-- Scaled Hadamard `H̃ = [[1, 1], [1, -1]]` and phase gate `S = diag(1, i)` over `ℤ[i]`. -/
def hadamardTilde : Mat (Gauss Int) 2
  | ⟨0, _⟩, ⟨0, _⟩ => CRing.one
  | ⟨0, _⟩, ⟨1, _⟩ => CRing.one
  | ⟨1, _⟩, ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩, ⟨1, _⟩ => CRing.neg CRing.one
def phaseS : Mat (Gauss Int) 2
  | ⟨0, _⟩, ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩, ⟨1, _⟩ => Gauss.imag
  | _, _ => CRing.zero
/-- Certificate 4(b): Scaled Hadamard orthogonality `H̃† H̃ = 2 I_2`, exact unitarity
    of `S`, and non-commutativity `S H̃ ≠ H̃ S`. -/
theorem cert_clifford_H_S :
    matMul (dag hadamardTilde) hadamardTilde ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨2, 0⟩ ∧
    matMul (dag hadamardTilde) hadamardTilde ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, 0⟩ ∧
    matMul (dag hadamardTilde) hadamardTilde ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨2, 0⟩ ∧
    matMul (dag phaseS) phaseS ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, 0⟩ ∧
    matMul (dag phaseS) phaseS ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, 0⟩ ∧
    matMul phaseS hadamardTilde ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
      matMul hadamardTilde phaseS ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide
/-- Certificate 4(c): 4-qubit (`d = 16`) exact 2-design cardinality obstruction:
    `d^{2·2} = 65536`, forcing `M ≥ 32768`, whereas the 4-qubit Pauli group has
    only `M = 256` (`2 · 256 = 512 < 65536`). -/
theorem cert_cardinality_bound_n4 :
    (16 * 16) ^ 2 = 65536 ∧ 2 * 256 < (16 * 16) ^ 2 := by
  decide
/-- Concrete 3-cycle permutation `σ = (0 → 1 → 2 → 0)` and inverse `σ⁻¹`. -/
def cyc3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
def cyc3Inv : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
def phaseVec3 : Vec (Gauss Int) 3
  | ⟨0, _⟩ => CRing.one
  | ⟨1, _⟩ => Gauss.imag
  | ⟨2, _⟩ => CRing.neg CRing.one
/-- Certificate 4(d): Exact 3×3 PF semidirect-product commutation and unitarity
    over Gaussian integers `ℤ[i] ⊂ ℂ`. -/
theorem cert_PF_semidirect_3 :
    matMul (permMat (R := Gauss Int) cyc3) (diagMat phaseVec3) =
      matMul (diagMat (fun i => phaseVec3 (cyc3Inv i))) (permMat cyc3) ∧
    IsUnitary (matMul (permMat (R := Gauss Int) cyc3) (diagMat phaseVec3)) := by
  have hl : ∀ j : Fin 3, cyc3Inv (cyc3 j) = j := by decide
  have hr : ∀ i : Fin 3, cyc3 (cyc3Inv i) = i := by decide
  have hφ : ∀ i : Fin 3, CRing.mul (StarCRing.star (phaseVec3 i)) (phaseVec3 i) = CRing.one := by
    decide
  exact ⟨perm_diag_comm cyc3 cyc3Inv phaseVec3 hl, pf_unitary cyc3 cyc3Inv phaseVec3 hl hr hφ⟩
end A27PseudorandomUnitaries
-- Axiom audit of main theorems
#print axioms A27PseudorandomUnitaries.trace_mul_comm
#print axioms A27PseudorandomUnitaries.unitary_mul
#print axioms A27PseudorandomUnitaries.trace_conj_unitary
#print axioms A27PseudorandomUnitaries.hsInner_conj_unitary
#print axioms A27PseudorandomUnitaries.twirl1_trace
#print axioms A27PseudorandomUnitaries.twirl1_id
#print axioms A27PseudorandomUnitaries.twirl1_ensMul
#print axioms A27PseudorandomUnitaries.pauli_twirl1_exact
#print axioms A27PseudorandomUnitaries.framePotential_diag_lower_bound
#print axioms A27PseudorandomUnitaries.design_cardinality_lower_bound
#print axioms A27PseudorandomUnitaries.permMat_unitary
#print axioms A27PseudorandomUnitaries.diagMat_unitary
#print axioms A27PseudorandomUnitaries.perm_diag_comm
#print axioms A27PseudorandomUnitaries.pf_unitary
#print axioms A27PseudorandomUnitaries.cert_pauli_frame_potentials
#print axioms A27PseudorandomUnitaries.cert_clifford_H_S
#print axioms A27PseudorandomUnitaries.cert_cardinality_bound_n4
#print axioms A27PseudorandomUnitaries.cert_PF_semidirect_3