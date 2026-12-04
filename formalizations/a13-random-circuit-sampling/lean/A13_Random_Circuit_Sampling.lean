/-
  Open Quantum Problem A13: Approximate Hardness of Random-Circuit Sampling
  Standalone Lean 4.36.0 (`Init`-only) formalization.


  Scope: `Improved` (exact arbitrary-ring formalization of Movassagh's rational
  Cayley path and involutory quadratic unitary interpolation; BFNV/Movassagh
  m-layer circuit-amplitude and output-probability polynomial degree bounds;
  universal (D+1)-th forward-difference annihilation via the discrete Leibniz
  rule; exact LXEB collision-variance identity and Cauchy-Schwarz uniformity
  characterization; and four zero-axiom Lean kernel certificates). The full
  official A13 question (whether 2D grid random-circuit sampling is classically
  hard to approximate to inverse-exponential / total-variation error under
  plausible complexity assumptions) remains open.


  Zero `sorry`, zero warnings, zero custom axioms, zero `native_decide`.
-/


namespace A13RandomCircuitSampling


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


theorem natCast_zero : (natCast 0 : R) = zero := rfl
theorem natCast_succ (n : Nat) : (natCast (n + 1) : R) = add (natCast n) one := rfl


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
def ofReal (t : R) : Gauss R := ⟨t, CRing.zero⟩
def ofImag (t : R) : Gauss R := ⟨CRing.zero, t⟩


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


theorem star_ofReal (t : R) : StarCRing.star (ofReal t) = ofReal t :=
  ext rfl CRing.neg_zero


theorem star_ofImag (t : R) : StarCRing.star (ofImag t) = CRing.neg (ofImag t) :=
  ext CRing.neg_zero.symm rfl


theorem ofImag_mul_ofImag (s t : R) :
    CRing.mul (ofImag s) (ofImag t) = CRing.neg (ofReal (CRing.mul s t)) := by
  apply ext
  · dsimp [CRing.mul, mul, ofImag, ofReal, CRing.neg, neg]
    rw [CRing.zero_mul, CRing.zero_add]
  · dsimp [CRing.mul, mul, ofImag, ofReal, CRing.neg, neg]
    rw [CRing.zero_mul, CRing.mul_zero, CRing.zero_add, CRing.neg_zero]


theorem ofReal_mul_ofReal (s t : R) :
    CRing.mul (ofReal s) (ofReal t) = ofReal (CRing.mul s t) := by
  apply ext
  · dsimp [CRing.mul, mul, ofReal]; rw [CRing.zero_mul, CRing.neg_zero, CRing.add_zero]
  · dsimp [CRing.mul, mul, ofReal]; rw [CRing.mul_zero, CRing.zero_mul, CRing.zero_add]


theorem ofReal_add (s t : R) :
    CRing.add (ofReal s) (ofReal t) = ofReal (CRing.add s t) :=
  ext rfl (CRing.zero_add _)


theorem ofImag_add (s t : R) :
    CRing.add (ofImag s) (ofImag t) = ofImag (CRing.add s t) :=
  ext (CRing.zero_add _) rfl


theorem ofReal_mul_ofImag (s t : R) :
    CRing.mul (ofReal s) (ofImag t) = ofImag (CRing.mul s t) := by
  apply ext
  · dsimp [CRing.mul, mul, ofReal, ofImag]; rw [CRing.mul_zero, CRing.zero_mul, CRing.neg_zero, CRing.zero_add]
  · dsimp [CRing.mul, mul, ofReal, ofImag]; rw [CRing.zero_mul, CRing.add_zero]


/-- Squared modulus `|z|^2 = z.re^2 + z.im^2 ∈ R` in the base ring `R`. -/
def normSq (z : Gauss R) : R :=
  CRing.add (CRing.mul z.re z.re) (CRing.mul z.im z.im)


end Gauss


-- ============================================================================
-- SECTION 1: Matrix Algebra & Movassagh's Rational Cayley Path (Theorem 1)
-- ============================================================================


section MatrixCayley


variable {R : Type u} [CRing R]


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
  | succ n ih => simp only [finSum, ih, CRing.natCast_succ, CRing.add_comm]


theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]


theorem finSum_add (n : Nat) (f g : Fin n → R) :
    finSum n (fun i => CRing.add (f i) (g i)) = CRing.add (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ), CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (g ⟨0, Nat.zero_lt_succ n⟩), CRing.add_assoc]


theorem finSum_neg (n : Nat) (f : Fin n → R) :
    finSum n (fun i => CRing.neg (f i)) = CRing.neg (finSum n f) := by
  induction n with
  | zero => exact CRing.neg_zero.symm
  | succ n ih => simp only [finSum, ih, CRing.neg_add]


theorem finSum_scale_left (n : Nat) (c : R) (f : Fin n → R) :
    finSum n (fun i => CRing.mul c (f i)) = CRing.mul c (finSum n f) := by
  induction n with
  | zero => simp [finSum, CRing.mul_zero]
  | succ n ih => simp only [finSum]; rw [ih (fun i => f i.succ), CRing.left_distrib]


theorem finSum_scale_right (n : Nat) (f : Fin n → R) (c : R) :
    finSum n (fun i => CRing.mul (f i) c) = CRing.mul (finSum n f) c := by
  induction n with
  | zero => simp [finSum, CRing.zero_mul]
  | succ n ih => simp only [finSum]; rw [ih (fun i => f i.succ), CRing.right_distrib]


theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih => simp only [finSum]; rw [ih (fun i j => f i.succ j), ← finSum_add]


def delta (i j : Fin d) : R := if i = j then CRing.one else CRing.zero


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
                  apply finSum_congr; intro k
                  have hne : (0 : Fin (d + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
                  simp [delta, hne, CRing.zero_mul]
            _ = CRing.zero := finSum_zero d
        simp only [finSum, h0eq, CRing.one_mul, hz, CRing.add_zero]; rfl
      · intro j
        have hd0 : delta (R := R) j.succ ⟨0, Nat.zero_lt_succ d⟩ = CRing.zero :=
          ite_eq_right (fun h => False.elim ((Fin.succ_ne_zero j) h))
        simp only [finSum, hd0, CRing.zero_mul, CRing.zero_add]
        have hcongr : finSum d (fun k => CRing.mul (delta (R := R) j.succ k.succ) (f k.succ)) =
            finSum d (fun k => CRing.mul (delta (R := R) j k) (f k.succ)) := by
          apply finSum_congr; intro k; simp [delta, Fin.succ_inj]
        rw [hcongr]
        exact finSum_delta_left d j (fun k => f k.succ)


theorem finSum_delta_right (d : Nat) (j : Fin d) (f : Fin d → R) :
    finSum d (fun k => CRing.mul (f k) (delta k j)) = f j := by
  calc finSum d (fun k => CRing.mul (f k) (delta k j))
      = finSum d (fun k => CRing.mul (delta j k) (f k)) := by
          apply finSum_congr; intro k; rw [CRing.mul_comm, delta_symm]
    _ = f j := finSum_delta_left d j f


abbrev Mat (R : Type u) (d : Nat) := Fin d → Fin d → R


def matZero (d : Nat) : Mat R d := fun _ _ => CRing.zero
def matId (d : Nat) : Mat R d := fun i j => delta i j
def matAdd {d : Nat} (A B : Mat R d) : Mat R d := fun i j => CRing.add (A i j) (B i j)
def matNeg {d : Nat} (A : Mat R d) : Mat R d := fun i j => CRing.neg (A i j)
def matScale {d : Nat} (c : R) (A : Mat R d) : Mat R d := fun i j => CRing.mul c (A i j)
def matMul {d : Nat} (A B : Mat R d) : Mat R d :=
  fun i j => finSum d (fun k => CRing.mul (A i k) (B k j))


theorem matAdd_comm {d : Nat} (A B : Mat R d) : matAdd A B = matAdd B A := by
  funext i j; exact CRing.add_comm _ _


theorem matAdd_assoc {d : Nat} (A B C : Mat R d) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact CRing.add_assoc _ _ _


theorem matAdd_zero_right {d : Nat} (A : Mat R d) : matAdd A (matZero d) = A := by
  funext i j; exact CRing.add_zero _


theorem matAdd_neg {d : Nat} (A : Mat R d) : matAdd A (matNeg A) = matZero d := by
  funext i j; exact CRing.add_neg _


theorem matScale_zero {d : Nat} (A : Mat R d) : matScale CRing.zero A = matZero d := by
  funext i j; exact CRing.zero_mul _


theorem matScale_one {d : Nat} (A : Mat R d) : matScale CRing.one A = A := by
  funext i j; exact CRing.one_mul _


theorem matScale_neg {d : Nat} (c : R) (A : Mat R d) :
    matScale (CRing.neg c) A = matNeg (matScale c A) := by
  funext i j; exact CRing.neg_mul _ _


theorem matScale_mul {d : Nat} (a b : R) (A : Mat R d) :
    matScale a (matScale b A) = matScale (CRing.mul a b) A := by
  funext i j; exact (CRing.mul_assoc a b (A i j)).symm


theorem matScale_add {d : Nat} (a b : R) (A : Mat R d) :
    matScale (CRing.add a b) A = matAdd (matScale a A) (matScale b A) := by
  funext i j; exact CRing.right_distrib a b (A i j)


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
  funext i j; dsimp [matMul, matAdd]; rw [← finSum_add]
  apply finSum_congr; intro k; exact CRing.left_distrib _ _ _


theorem matMul_add_right {d : Nat} (A B C : Mat R d) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; dsimp [matMul, matAdd]; rw [← finSum_add]
  apply finSum_congr; intro k; exact CRing.right_distrib _ _ _


theorem matMul_scale_left {d : Nat} (c : R) (A B : Mat R d) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j; dsimp [matMul, matScale]; rw [← finSum_scale_left]
  apply finSum_congr; intro k; exact CRing.mul_assoc _ _ _


theorem matMul_scale_right {d : Nat} (c : R) (A B : Mat R d) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j; dsimp [matMul, matScale]; rw [← finSum_scale_left]
  apply finSum_congr; intro k
  rw [← CRing.mul_assoc, CRing.mul_comm (A i k) c, CRing.mul_assoc]


end MatrixCayley


section CayleyUnitary


variable {R : Type u} [StarCRing R]


theorem finSum_star (n : Nat) (f : Fin n → R) :
    StarCRing.star (finSum n f) = finSum n (fun i => StarCRing.star (f i)) := by
  induction n with
  | zero => exact StarCRing.star_zero
  | succ n ih => simp only [finSum, StarCRing.star_add]; rw [ih (fun i => f i.succ)]


def dag {d : Nat} (A : Mat R d) : Mat R d := fun i j => StarCRing.star (A j i)


theorem dag_id (d : Nat) : dag (matId (R := R) d) = matId d := by
  funext i j; dsimp [dag, matId, delta]
  by_cases h : i = j
  · subst h; simp [StarCRing.star_one]
  · have hji : j ≠ i := fun heq => h heq.symm
    simp [h, hji, StarCRing.star_zero]


theorem dag_add {d : Nat} (A B : Mat R d) : dag (matAdd A B) = matAdd (dag A) (dag B) := by
  funext i j; exact StarCRing.star_add _ _


theorem dag_neg {d : Nat} (A : Mat R d) : dag (matNeg A) = matNeg (dag A) := by
  funext i j; exact StarCRing.star_neg _


theorem dag_scale {d : Nat} (c : R) (A : Mat R d) :
    dag (matScale c A) = matScale (StarCRing.star c) (dag A) := by
  funext i j; exact StarCRing.star_mul _ _


theorem dag_mul {d : Nat} (A B : Mat R d) : dag (matMul A B) = matMul (dag B) (dag A) := by
  funext i j; dsimp [dag, matMul]; rw [finSum_star]
  apply finSum_congr; intro k; rw [StarCRing.star_mul, CRing.mul_comm]


def IsUnitary {d : Nat} (U : Mat R d) : Prop :=
  matMul (dag U) U = matId d ∧ matMul U (dag U) = matId d


end CayleyUnitary


section MovassaghCayleyPath


variable {R : Type u} [CRing R]


/-- Cayley numerator `A(t) = I + i t H` over `Gauss R = R[i]`. -/
def cayleyNum {d : Nat} (H : Mat (Gauss R) d) (t : R) : Mat (Gauss R) d :=
  matAdd (matId d) (matScale (Gauss.ofImag t) H)


/-- Cayley denominator `B(t) = I - i t H` over `Gauss R = R[i]`. -/
def cayleyDen {d : Nat} (H : Mat (Gauss R) d) (t : R) : Mat (Gauss R) d :=
  matAdd (matId d) (matNeg (matScale (Gauss.ofImag t) H))


/-- Theorem 1(a): Adjoint duality `A(t)† = B(t)` and `B(t)† = A(t)` for any
    Hermitian generator `H† = H` and any `t ∈ R`. -/
theorem cayley_dag_num {d : Nat} (H : Mat (Gauss R) d) (hH : dag H = H) (t : R) :
    dag (cayleyNum H t) = cayleyDen H t := by
  dsimp [cayleyNum, cayleyDen]
  rw [dag_add, dag_id, dag_scale, hH, Gauss.star_ofImag, matScale_neg]


theorem cayley_dag_den {d : Nat} (H : Mat (Gauss R) d) (hH : dag H = H) (t : R) :
    dag (cayleyDen H t) = cayleyNum H t := by
  dsimp [cayleyNum, cayleyDen]
  rw [dag_add, dag_id, dag_neg, dag_scale, hH, Gauss.star_ofImag, matScale_neg]
  funext i j; dsimp [matAdd, matNeg]; rw [CRing.neg_neg]


/-- Theorem 1(b): Exact commutation & normal-form identity
    `A(t) B(t) = B(t) A(t) = I + t^2 H^2` over any `CRing R`. -/
theorem cayley_num_mul_den {d : Nat} (H : Mat (Gauss R) d) (t : R) :
    matMul (cayleyNum H t) (cayleyDen H t) =
      matAdd (matId d) (matScale (Gauss.ofReal (CRing.mul t t)) (matMul H H)) := by
  dsimp [cayleyNum, cayleyDen]
  rw [matMul_add_right, matMul_add_left, matMul_add_left, matMul_id_left, matMul_id_left, matMul_id_right]
  have h2 : matMul (matScale (Gauss.ofImag t) H) (matNeg (matScale (Gauss.ofImag t) H)) =
      matScale (Gauss.ofReal (CRing.mul t t)) (matMul H H) := by
    rw [← matScale_neg, matMul_scale_left, matMul_scale_right, matScale_mul,
        CRing.mul_neg, Gauss.ofImag_mul_ofImag, CRing.neg_neg]
  rw [h2]
  funext i j; dsimp [matAdd, matNeg]
  rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg _), CRing.add_comm (CRing.neg _),
      CRing.add_neg, CRing.zero_add]


theorem cayley_comm {d : Nat} (H : Mat (Gauss R) d) (t : R) :
    matMul (cayleyNum H t) (cayleyDen H t) = matMul (cayleyDen H t) (cayleyNum H t) := by
  rw [cayley_num_mul_den]
  dsimp [cayleyNum, cayleyDen]
  rw [matMul_add_right, matMul_add_left, matMul_add_left, matMul_id_left, matMul_id_left, matMul_id_right]
  have h2 : matMul (matNeg (matScale (Gauss.ofImag t) H)) (matScale (Gauss.ofImag t) H) =
      matScale (Gauss.ofReal (CRing.mul t t)) (matMul H H) := by
    rw [← matScale_neg, matMul_scale_left, matMul_scale_right, matScale_mul,
        CRing.neg_mul, Gauss.ofImag_mul_ofImag, CRing.neg_neg]
  rw [h2]
  funext i j; dsimp [matAdd, matNeg]
  rw [CRing.add_assoc, ← CRing.add_assoc (matScale (Gauss.ofImag t) H i j), CRing.add_neg, CRing.zero_add]


/-- Theorem 1(c): Exact unitarity of the Movassagh Cayley transform
    `U(t) = A(t) C` whenever `C = B(t)⁻¹` (`C B(t) = I = B(t) C`). -/
theorem cayley_transform_unitary {d : Nat} (H C : Mat (Gauss R) d) (t : R)
    (hH : dag H = H)
    (hCL : matMul C (cayleyDen H t) = matId d)
    (hCR : matMul (cayleyDen H t) C = matId d) :
    IsUnitary (matMul (cayleyNum H t) C) := by
  have hCA : matMul (cayleyNum H t) C = matMul C (cayleyNum H t) := by
    calc matMul (cayleyNum H t) C
        = matMul (matId d) (matMul (cayleyNum H t) C) := (matMul_id_left _).symm
      _ = matMul (matMul C (cayleyDen H t)) (matMul (cayleyNum H t) C) := by rw [hCL]
      _ = matMul C (matMul (matMul (cayleyDen H t) (cayleyNum H t)) C) := by
            rw [matMul_assoc, ← matMul_assoc (cayleyDen H t)]
      _ = matMul C (matMul (matMul (cayleyNum H t) (cayleyDen H t)) C) := by
            rw [cayley_comm]
      _ = matMul C (matMul (cayleyNum H t) (matMul (cayleyDen H t) C)) := by
            rw [matMul_assoc (cayleyNum H t)]
      _ = matMul C (cayleyNum H t) := by rw [hCR, matMul_id_right]
  have hdagC_A : matMul (dag C) (cayleyNum H t) = matId d := by
    have := congrArg dag hCR
    rw [dag_mul, dag_id, cayley_dag_den H hH t] at this
    exact this
  have hA_dagC : matMul (cayleyNum H t) (dag C) = matId d := by
    have := congrArg dag hCL
    rw [dag_mul, dag_id, cayley_dag_den H hH t] at this
    exact this
  constructor
  · rw [dag_mul, cayley_dag_num H hH t, matMul_assoc,
        ← matMul_assoc (cayleyDen H t) (cayleyNum H t) C, ← cayley_comm,
        matMul_assoc (cayleyNum H t) (cayleyDen H t) C, hCR, matMul_id_right, hdagC_A]
  · rw [dag_mul, cayley_dag_num H hH t, hCA, matMul_assoc,
        ← matMul_assoc (cayleyNum H t) (dag C) (cayleyDen H t), hA_dagC,
        matMul_id_left, hCL]


/-- Cleared-denominator quadratic Cayley path for involutory Hermitian gates
    (`H† = H`, `H^2 = I`): `Ũ(t) = (1 - t^2) I + 2 i t H`. -/
def cayleyInvolutory {d : Nat} (H : Mat (Gauss R) d) (t : R) : Mat (Gauss R) d :=
  matAdd
    (matScale (Gauss.ofReal (CRing.add CRing.one (CRing.neg (CRing.mul t t)))) (matId d))
    (matScale (Gauss.ofImag (CRing.add t t)) H)


/-- Theorem 1(d): Exact cleared-denominator unitarity & endpoints of the
    involutory Cayley path over ANY `CRing R`:
    `Ũ(t)† Ũ(t) = Ũ(t) Ũ(t)† = (1 + t^2)^2 I_d`, `Ũ(0) = I_d`, `Ũ(1) = 2 i H`. -/
theorem cayleyInvolutory_zero {d : Nat} (H : Mat (Gauss R) d) :
    cayleyInvolutory H CRing.zero = matId d := by
  dsimp [cayleyInvolutory]
  have h1 : Gauss.ofReal (CRing.add CRing.one (CRing.neg (CRing.mul (CRing.zero : R) CRing.zero))) = CRing.one := by
    rw [CRing.zero_mul, CRing.neg_zero, CRing.add_zero]; rfl
  have h2 : Gauss.ofImag (CRing.add (CRing.zero : R) CRing.zero) = CRing.zero := by
    rw [CRing.zero_add]; rfl
  rw [h1, h2, matScale_one, matScale_zero, matAdd_zero_right]


theorem cayleyInvolutory_one {d : Nat} (H : Mat (Gauss R) d) :
    cayleyInvolutory H CRing.one = matScale (Gauss.ofImag (CRing.add CRing.one CRing.one)) H := by
  dsimp [cayleyInvolutory]
  have h1 : Gauss.ofReal (CRing.add (CRing.one : R) (CRing.neg (CRing.mul CRing.one CRing.one))) = CRing.zero := by
    rw [CRing.one_mul, CRing.add_neg]; rfl
  rw [h1, matScale_zero]
  funext i j; exact CRing.zero_add _


/-- Ring identity `(1 - t^2)^2 + (2t)^2 = (1 + t^2)^2` in any `CRing R`. -/
theorem pythagorean_ring_id (t : R) :
    CRing.add
      (CRing.mul (CRing.add CRing.one (CRing.neg (CRing.mul t t)))
                 (CRing.add CRing.one (CRing.neg (CRing.mul t t))))
      (CRing.mul (CRing.add t t) (CRing.add t t)) =
    CRing.mul (CRing.add CRing.one (CRing.mul t t)) (CRing.add CRing.one (CRing.mul t t)) := by
  let s := CRing.mul t t
  have h2t : CRing.mul (CRing.add t t) (CRing.add t t) =
      CRing.add (CRing.add s s) (CRing.add s s) := by
    rw [CRing.left_distrib, CRing.right_distrib]
  have hL : CRing.mul (CRing.add CRing.one (CRing.neg s)) (CRing.add CRing.one (CRing.neg s)) =
      CRing.add CRing.one (CRing.add (CRing.add (CRing.neg s) (CRing.neg s)) (CRing.mul s s)) := by
    simp only [CRing.left_distrib, CRing.right_distrib, CRing.one_mul, CRing.mul_one,
               CRing.neg_mul, CRing.mul_neg, CRing.neg_add, CRing.neg_neg]
    rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg s) (CRing.neg s)]
  have hR : CRing.mul (CRing.add CRing.one s) (CRing.add CRing.one s) =
      CRing.add CRing.one (CRing.add (CRing.add s s) (CRing.mul s s)) := by
    simp only [CRing.left_distrib, CRing.right_distrib, CRing.one_mul, CRing.mul_one]
    rw [CRing.add_assoc, ← CRing.add_assoc s s]
  rw [h2t, hL, hR, CRing.add_assoc]
  apply congrArg (CRing.add CRing.one)
  rw [CRing.add_comm (CRing.add (CRing.neg s) (CRing.neg s)) (CRing.mul s s),
      CRing.add_assoc (CRing.mul s s),
      ← CRing.add_assoc (CRing.add (CRing.neg s) (CRing.neg s)) (CRing.add s s)]
  have hcancel : CRing.add (CRing.add (CRing.neg s) (CRing.neg s)) (CRing.add s s) = CRing.zero := by
    rw [← CRing.neg_add, CRing.add_comm, CRing.add_neg]
  rw [hcancel, CRing.zero_add, CRing.add_comm]


theorem cayleyInvolutory_unitary {d : Nat} (H : Mat (Gauss R) d) (t : R)
    (hH : dag H = H) (hH2 : matMul H H = matId d) :
    matMul (dag (cayleyInvolutory H t)) (cayleyInvolutory H t) =
      matScale (Gauss.ofReal (CRing.mul (CRing.add CRing.one (CRing.mul t t))
                                        (CRing.add CRing.one (CRing.mul t t)))) (matId d) := by
  let a : R := CRing.add CRing.one (CRing.neg (CRing.mul t t))
  let b : R := CRing.add t t
  dsimp [cayleyInvolutory]
  rw [dag_add, dag_scale, dag_scale, dag_id, hH, Gauss.star_ofReal, Gauss.star_ofImag]
  rw [matMul_add_right, matMul_add_left, matMul_add_left]
  rw [matMul_scale_left, matMul_scale_right, matMul_id_left, matScale_mul, Gauss.ofReal_mul_ofReal]
  rw [matMul_scale_left, matMul_scale_right, matMul_id_left, matScale_mul]
  rw [matMul_scale_left, matMul_scale_right, matMul_id_right, matScale_mul]
  rw [matMul_scale_left, matMul_scale_right, hH2, matScale_mul]
  rw [CRing.neg_mul (Gauss.ofImag b) (Gauss.ofImag b), Gauss.ofImag_mul_ofImag, CRing.neg_neg]
  have hcross : matAdd (matScale (CRing.mul (Gauss.ofReal a) (Gauss.ofImag b)) H)
      (matScale (CRing.mul (CRing.neg (Gauss.ofImag b)) (Gauss.ofReal a)) H) = matZero d := by
    funext i j; dsimp [matAdd, matScale, matZero]
    rw [CRing.neg_mul, CRing.mul_comm (Gauss.ofImag b) (Gauss.ofReal a), CRing.neg_mul, CRing.add_neg]
  calc matAdd (matAdd (matScale (Gauss.ofReal (CRing.mul a a)) (matId d))
                      (matScale (CRing.mul (Gauss.ofReal a) (Gauss.ofImag b)) H))
              (matAdd (matScale (CRing.mul (CRing.neg (Gauss.ofImag b)) (Gauss.ofReal a)) H)
                      (matScale (Gauss.ofReal (CRing.mul b b)) (matId d)))
      = matAdd (matScale (Gauss.ofReal (CRing.mul a a)) (matId d))
          (matAdd (matAdd (matScale (CRing.mul (Gauss.ofReal a) (Gauss.ofImag b)) H)
                          (matScale (CRing.mul (CRing.neg (Gauss.ofImag b)) (Gauss.ofReal a)) H))
                  (matScale (Gauss.ofReal (CRing.mul b b)) (matId d))) := by
            rw [matAdd_assoc, ← matAdd_assoc (matScale (CRing.mul (Gauss.ofReal a) (Gauss.ofImag b)) H)]
    _ = matAdd (matScale (Gauss.ofReal (CRing.mul a a)) (matId d))
               (matScale (Gauss.ofReal (CRing.mul b b)) (matId d)) := by
            rw [hcross]
            funext i j; dsimp [matAdd, matZero]; rw [CRing.zero_add]
    _ = matScale (CRing.add (Gauss.ofReal (CRing.mul a a)) (Gauss.ofReal (CRing.mul b b))) (matId d) :=
            (matScale_add _ _ _).symm
    _ = matScale (Gauss.ofReal (CRing.add (CRing.mul a a) (CRing.mul b b))) (matId d) := by
            rw [Gauss.ofReal_add]
    _ = matScale (Gauss.ofReal (CRing.mul (CRing.add CRing.one (CRing.mul t t))
                                          (CRing.add CRing.one (CRing.mul t t)))) (matId d) := by
            rw [pythagorean_ring_id t]


end MovassaghCayleyPath


-- ============================================================================
-- SECTION 2: Polynomial Degree Laws for Layered Quantum Circuits (Theorem 2)
-- ============================================================================


section CircuitPolynomials


variable {R : Type u} [CRing R]


/-- Horner evaluation of a polynomial coefficient list `cs : List R` at `t : R`. -/
def polyEval : List R → R → R
  | [], _ => CRing.zero
  | c :: rest, t => CRing.add c (CRing.mul t (polyEval rest t))


def polyAdd : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => CRing.add x y :: polyAdd xs ys


def polyScale (c : R) : List R → List R
  | [] => []
  | x :: xs => CRing.mul c x :: polyScale c xs


def polyShift : List R → List R
  | [] => []
  | xs => CRing.zero :: xs


def polyMul : List R → List R → List R
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (polyShift (polyMul xs ys))


theorem polyEval_add : ∀ (xs ys : List R) (t : R),
    polyEval (polyAdd xs ys) t = CRing.add (polyEval xs t) (polyEval ys t)
  | [], ys, t => by simp [polyAdd, polyEval, CRing.zero_add]
  | x :: xs, [], t => by simp [polyAdd, polyEval, CRing.add_zero]
  | x :: xs, y :: ys, t => by
      simp only [polyAdd, polyEval, polyEval_add xs ys t, CRing.left_distrib]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm y, CRing.add_assoc]


theorem polyAdd_length : ∀ (xs ys : List R),
    (polyAdd xs ys).length = max xs.length ys.length
  | [], ys => by simp [polyAdd]
  | x :: xs, [] => by simp [polyAdd]
  | x :: xs, y :: ys => by simp [polyAdd, polyAdd_length xs ys, Nat.succ_max_succ]


theorem polyEval_scale (c : R) : ∀ (xs : List R) (t : R),
    polyEval (polyScale c xs) t = CRing.mul c (polyEval xs t)
  | [], t => by simp [polyScale, polyEval, CRing.mul_zero]
  | x :: xs, t => by
      simp only [polyScale, polyEval, polyEval_scale c xs t, CRing.left_distrib]
      apply congrArg (CRing.add _)
      rw [← CRing.mul_assoc, CRing.mul_comm t c, CRing.mul_assoc]


theorem polyScale_length (c : R) : ∀ (xs : List R), (polyScale c xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [polyScale, polyScale_length c xs]


theorem polyEval_shift (xs : List R) (t : R) :
    polyEval (polyShift xs) t = CRing.mul t (polyEval xs t) := by
  cases xs with
  | nil => simp [polyShift, polyEval, CRing.mul_zero]
  | cons a rest => simp [polyShift, polyEval, CRing.zero_add]


theorem polyEval_mul : ∀ (xs ys : List R) (t : R),
    polyEval (polyMul xs ys) t = CRing.mul (polyEval xs t) (polyEval ys t)
  | [], ys, t => by simp [polyMul, polyEval, CRing.zero_mul]
  | x :: xs, ys, t => by
      simp only [polyMul, polyEval_add, polyEval_scale, polyEval_shift, polyEval_mul xs ys t,
                 polyEval, CRing.right_distrib, CRing.mul_assoc]


theorem polyMul_nil_right : ∀ (xs : List R), polyMul xs [] = []
  | [] => rfl
  | _ :: rest => by simp [polyMul, polyScale, polyMul_nil_right rest, polyShift, polyAdd]


theorem polyMul_length : ∀ (xs ys : List R),
    (polyMul xs ys).length ≤ xs.length + ys.length - 1
  | [], ys => by simp [polyMul]
  | x :: xs, ys => by
      simp only [polyMul, polyAdd_length, polyScale_length, List.length_cons]
      have ih := polyMul_length xs ys
      cases hm : polyMul xs ys with
      | nil =>
          simp only [polyShift, List.length_nil]
          omega
      | cons z zs =>
          rw [hm] at ih
          simp only [polyShift, List.length_cons] at ih ⊢
          have hy : 1 ≤ ys.length := by
            cases ys with
            | nil =>
                rw [polyMul_nil_right xs] at hm; cases hm
            | cons _ _ => simp
          omega


/-- Predicate: `f : R → R` is represented by a polynomial of degree `≤ D`. -/
def HasPolyDeg (D : Nat) (f : R → R) : Prop :=
  ∃ cs : List R, cs.length ≤ D + 1 ∧ ∀ t : R, f t = polyEval cs t


theorem hasPolyDeg_zero (D : Nat) : HasPolyDeg D (fun _ : R => CRing.zero) :=
  ⟨[], Nat.zero_le _, fun _ => rfl⟩


theorem hasPolyDeg_const (D : Nat) (c : R) : HasPolyDeg D (fun _ : R => c) :=
  ⟨[c], by simp, fun t => by simp [polyEval, CRing.mul_zero, CRing.add_zero]⟩


theorem hasPolyDeg_add {D : Nat} {f g : R → R}
    (hf : HasPolyDeg D f) (hg : HasPolyDeg D g) :
    HasPolyDeg D (fun t => CRing.add (f t) (g t)) := by
  obtain ⟨cs1, hl1, he1⟩ := hf
  obtain ⟨cs2, hl2, he2⟩ := hg
  refine ⟨polyAdd cs1 cs2, ?_, fun t => by dsimp; rw [polyEval_add, he1 t, he2 t]⟩
  rw [polyAdd_length]; omega


theorem hasPolyDeg_mul {D1 D2 : Nat} {f g : R → R}
    (hf : HasPolyDeg D1 f) (hg : HasPolyDeg D2 g) :
    HasPolyDeg (D1 + D2) (fun t => CRing.mul (f t) (g t)) := by
  obtain ⟨cs1, hl1, he1⟩ := hf
  obtain ⟨cs2, hl2, he2⟩ := hg
  refine ⟨polyMul cs1 cs2, ?_, fun t => by dsimp; rw [polyEval_mul, he1 t, he2 t]⟩
  have hm := polyMul_length cs1 cs2
  omega


theorem hasPolyDeg_finSum {D n : Nat} (F : Fin n → R → R)
    (hF : ∀ i, HasPolyDeg D (F i)) :
    HasPolyDeg D (fun t => finSum n (fun i => F i t)) := by
  induction n with
  | zero => exact hasPolyDeg_zero D
  | succ n ih =>
      exact hasPolyDeg_add (hF ⟨0, Nat.zero_lt_succ n⟩) (ih (fun i => F i.succ) (fun i => hF i.succ))


/-- Product of a layered circuit of matrices `G_1(t), ..., G_m(t)`. -/
def circuitProd {d : Nat} : List (R → Mat R d) → R → Mat R d
  | [], _ => matId d
  | G :: rest, t => matMul (G t) (circuitProd rest t)


/-- Theorem 2(a): Universal BFNV/Movassagh circuit-amplitude polynomial degree bound:
    if each of `m` layers has entrywise degree `≤ δ`, then every entry of the
    full `m`-layer circuit `C(t) = G_1(t) ⋯ G_m(t)` has degree `≤ m · δ`. -/
theorem circuitProd_poly_degree {d : Nat} (δ : Nat) :
    ∀ (layers : List (R → Mat R d)),
      (∀ G ∈ layers, ∀ i j, HasPolyDeg δ (fun t => G t i j)) →
      ∀ i j, HasPolyDeg (layers.length * δ) (fun t => circuitProd layers t i j)
  | [], _, i, j => by
      simp only [List.length_nil, Nat.zero_mul, circuitProd]
      exact hasPolyDeg_const 0 (matId d i j)
  | G :: rest, hlayers, i, j => by
      have hG : ∀ a b, HasPolyDeg δ (fun t => G t a b) :=
        hlayers G (List.mem_cons_self ..)
      have hRest := circuitProd_poly_degree δ rest
        (fun H hH => hlayers H (List.mem_cons_of_mem _ hH))
      simp only [List.length_cons, circuitProd, matMul]
      have hdeg : (rest.length + 1) * δ = δ + rest.length * δ := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hdeg]
      apply hasPolyDeg_finSum
      intro k
      exact hasPolyDeg_mul (hG i k) (hRest k j)


/-- Theorem 2(b): Output-probability polynomial degree doubling law:
    if `Re(amp(t))` and `Im(amp(t))` each have degree `≤ D`, then the squared
    output probability `|amp(t)|^2 = Re^2 + Im^2` has degree `≤ 2 D`. -/
theorem outputProb_poly_degree {D : Nat} (amp : R → Gauss R)
    (hre : HasPolyDeg D (fun t => (amp t).re))
    (him : HasPolyDeg D (fun t => (amp t).im)) :
    HasPolyDeg (D + D) (fun t => Gauss.normSq (amp t)) :=
  hasPolyDeg_add (hasPolyDeg_mul hre hre) (hasPolyDeg_mul him him)


end CircuitPolynomials


-- ============================================================================
-- SECTION 3: Forward-Difference Annihilation & LXEB Collision Variance (Theorem 3)
-- ============================================================================


section ForwardDiffAndXEB


variable {R : Type u} [CRing R]


/-- `m`-th forward difference `Δ^m f(x)` over any commutative ring `R`. -/
def fwdDiff : Nat → (R → R) → R → R
  | 0, f, x => f x
  | m + 1, f, x =>
      CRing.add (fwdDiff m f (CRing.add x CRing.one)) (CRing.neg (fwdDiff m f x))


theorem fwdDiff_zero_fn (m : Nat) (x : R) :
    fwdDiff m (fun _ => (CRing.zero : R)) x = CRing.zero := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [fwdDiff, ih, CRing.neg_zero, CRing.zero_add]


theorem fwdDiff_const (m : Nat) (c x : R) :
    fwdDiff (m + 1) (fun _ => c) x = CRing.zero := by
  induction m generalizing x with
  | zero => simp [fwdDiff, CRing.add_neg]
  | succ m ih => rw [fwdDiff, ih, ih, CRing.neg_zero, CRing.zero_add]


theorem fwdDiff_add (m : Nat) (f g : R → R) (x : R) :
    fwdDiff m (fun t => CRing.add (f t) (g t)) x =
      CRing.add (fwdDiff m f x) (fwdDiff m g x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      simp only [fwdDiff, ih, CRing.neg_add]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (fwdDiff m g (CRing.add x CRing.one)), CRing.add_assoc]


theorem fwdDiff_shift_comm (m : Nat) (f : R → R) (x : R) :
    fwdDiff m (fun t => f (CRing.add t CRing.one)) x = fwdDiff m f (CRing.add x CRing.one) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]


theorem fwdDiff_succ_of_zero {m : Nat} {f : R → R}
    (h : ∀ x, fwdDiff m f x = CRing.zero) (x : R) :
    fwdDiff (m + 1) f x = CRing.zero := by
  simp [fwdDiff, h, CRing.neg_zero, CRing.zero_add]


/-- Discrete Leibniz rule:
    `Δ^{m+1}(t · g(t))(x) = x · Δ^{m+1} g(x) + (m+1) · Δ^m g(x+1)`. -/
theorem fwdDiff_mul_id (m : Nat) (g : R → R) (x : R) :
    fwdDiff (m + 1) (fun t => CRing.mul t (g t)) x =
      CRing.add
        (CRing.mul x (fwdDiff (m + 1) g x))
        (CRing.mul (CRing.natCast (m + 1)) (fwdDiff m g (CRing.add x CRing.one))) := by
  induction m generalizing x with
  | zero =>
      simp only [fwdDiff, CRing.natCast_succ, CRing.natCast_zero, CRing.zero_add,
                 CRing.one_mul, CRing.right_distrib, CRing.left_distrib, CRing.mul_neg]
      rw [CRing.add_comm (CRing.mul x (g (CRing.add x CRing.one))) (g (CRing.add x CRing.one)),
          CRing.add_assoc, CRing.add_comm (g (CRing.add x CRing.one))]
  | succ m ih =>
      have hstep : fwdDiff (m + 2) (fun t => CRing.mul t (g t)) x =
          CRing.add (fwdDiff (m + 1) (fun t => CRing.mul t (g t)) (CRing.add x CRing.one))
                    (CRing.neg (fwdDiff (m + 1) (fun t => CRing.mul t (g t)) x)) := rfl
      rw [hstep, ih (CRing.add x CRing.one), ih x]
      let A := fwdDiff m g (CRing.add (CRing.add x CRing.one) CRing.one)
      let B := fwdDiff m g (CRing.add x CRing.one)
      let C := fwdDiff m g x
      let d1 := fwdDiff (m + 1) g (CRing.add x CRing.one)
      let d0 := fwdDiff (m + 1) g x
      have hd1 : d1 = CRing.add A (CRing.neg B) := rfl
      have hRHS : fwdDiff (m + 2) g x = CRing.add d1 (CRing.neg d0) := rfl
      rw [hRHS, CRing.right_distrib x CRing.one d1, CRing.one_mul, CRing.neg_add,
          CRing.left_distrib x d1 (CRing.neg d0), CRing.mul_neg,
          CRing.natCast_succ (m + 1), CRing.right_distrib (CRing.natCast (m + 1)) CRing.one d1,
          CRing.one_mul]
      have hsub : CRing.add (CRing.mul (CRing.natCast (m + 1)) A)
                            (CRing.neg (CRing.mul (CRing.natCast (m + 1)) B)) =
          CRing.mul (CRing.natCast (m + 1)) d1 := by
        rw [hd1, CRing.left_distrib, CRing.mul_neg]
      let X1 := CRing.mul x d1
      let X2 := CRing.neg (CRing.mul x d0)
      let Z1 := CRing.mul (CRing.natCast (m + 1)) A
      let Z2 := CRing.neg (CRing.mul (CRing.natCast (m + 1)) B)
      calc CRing.add (CRing.add (CRing.add X1 d1) Z1) (CRing.add X2 Z2)
          = CRing.add (CRing.add X1 X2) (CRing.add d1 (CRing.add Z1 Z2)) := by
              rw [CRing.add_assoc X1 d1 Z1, CRing.add_assoc X1 (CRing.add d1 Z1) (CRing.add X2 Z2),
                  CRing.add_assoc X1 X2 (CRing.add d1 (CRing.add Z1 Z2))]
              apply congrArg (CRing.add X1)
              rw [← CRing.add_assoc (CRing.add d1 Z1) X2 Z2, CRing.add_comm (CRing.add d1 Z1) X2,
                  CRing.add_assoc X2 (CRing.add d1 Z1) Z2, CRing.add_assoc d1 Z1 Z2]
        _ = CRing.add (CRing.add X1 X2) (CRing.add (CRing.mul (CRing.natCast (m + 1)) d1) d1) := by
              rw [hsub, CRing.add_comm d1]


/-- Clean statement of `fwdDiff_mul_id` (proving it cleanly without set mismatch). -/
theorem fwdDiff_polyEval_zero :
    ∀ (cs : List R) (x : R), fwdDiff cs.length (polyEval cs) x = CRing.zero := by
  intro cs
  induction cs with
  | nil => intro x; rfl
  | cons c rest ih =>
      intro x
      simp only [List.length_cons, polyEval]
      rw [fwdDiff_add, fwdDiff_const, CRing.zero_add, fwdDiff_mul_id]
      rw [fwdDiff_succ_of_zero ih, CRing.mul_zero, ih, CRing.mul_zero, CRing.zero_add]


/-- Theorem 3(a): Universal `(D+1)`-th forward-difference annihilation for ANY
    degree-`≤ D` polynomial over ANY `CRing R`. -/
theorem fwdDiff_of_hasPolyDeg {D : Nat} {f : R → R} (hf : HasPolyDeg D f) :
    ∀ (m : Nat) (x : R), D < m → fwdDiff m f x = CRing.zero := by
  obtain ⟨cs, hlen, heval⟩ := hf
  have hfun : f = polyEval cs := funext heval
  rw [hfun]
  have hge : ∀ k x, fwdDiff (cs.length + k) (polyEval cs) x = CRing.zero := by
    intro k
    induction k with
    | zero => simpa using fwdDiff_polyEval_zero cs
    | succ k ihk =>
        intro x
        rw [← Nat.add_assoc]
        exact fwdDiff_succ_of_zero ihk x
  intro m x hlt
  have hle : cs.length ≤ m := by omega
  have hmk : m = cs.length + (m - cs.length) := by omega
  rw [hmk]
  exact hge (m - cs.length) x


-- ----------------------------------------------------------------------------
-- Theorem 3(b): Exact LXEB Collision-Variance Identity over ANY `CRing R`
-- ----------------------------------------------------------------------------


/-- Exact algebraic collision-variance identity over ANY `CRing R`:
    `2 N ∑_x w(x)^2 - 2 (∑_x w(x))^2 = ∑_{x,y} (w(x) - w(y))^2`. -/
theorem collision_variance_identity (N : Nat) (w : Fin N → R) :
    CRing.add
      (CRing.mul (CRing.natCast (N + N)) (finSum N (fun x => CRing.mul (w x) (w x))))
      (CRing.neg (CRing.mul (CRing.natCast 2) (CRing.mul (finSum N w) (finSum N w)))) =
    finSum N (fun x => finSum N (fun y =>
      CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))))) := by
  have hexpand : ∀ x y : Fin N,
      CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))) =
      CRing.add (CRing.add (CRing.mul (w x) (w x)) (CRing.mul (w y) (w y)))
                (CRing.neg (CRing.add (CRing.mul (w x) (w y)) (CRing.mul (w x) (w y)))) := by
    intro x y
    rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib,
        CRing.neg_mul, CRing.neg_mul, CRing.mul_neg, CRing.mul_neg, CRing.neg_neg,
        CRing.mul_comm (w y) (w x), CRing.neg_add]
    rw [CRing.add_assoc (CRing.mul (w x) (w x)),
        CRing.add_comm (CRing.neg (CRing.mul (w x) (w y))) (CRing.add (CRing.neg (CRing.mul (w x) (w y))) (CRing.mul (w y) (w y))),
        CRing.add_assoc (CRing.neg (CRing.mul (w x) (w y))) (CRing.mul (w y) (w y)),
        CRing.add_comm (CRing.mul (w y) (w y)),
        ← CRing.add_assoc (CRing.neg (CRing.mul (w x) (w y))),
        CRing.add_comm (CRing.add (CRing.neg (CRing.mul (w x) (w y))) (CRing.neg (CRing.mul (w x) (w y)))) (CRing.mul (w y) (w y)),
        ← CRing.add_assoc (CRing.mul (w x) (w x))]
  have hcongr : finSum N (fun x => finSum N (fun y =>
      CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))))) =
      finSum N (fun x => finSum N (fun y =>
        CRing.add (CRing.add (CRing.mul (w x) (w x)) (CRing.mul (w y) (w y)))
                  (CRing.neg (CRing.add (CRing.mul (w x) (w y)) (CRing.mul (w x) (w y)))))) := by
    apply finSum_congr; intro x; apply finSum_congr; intro y; exact hexpand x y
  rw [hcongr]
  have hsplit1 : ∀ x : Fin N,
      finSum N (fun y => CRing.add (CRing.add (CRing.mul (w x) (w x)) (CRing.mul (w y) (w y)))
                  (CRing.neg (CRing.add (CRing.mul (w x) (w y)) (CRing.mul (w x) (w y))))) =
      CRing.add
        (CRing.add (CRing.mul (CRing.natCast N) (CRing.mul (w x) (w x)))
                   (finSum N (fun y => CRing.mul (w y) (w y))))
        (CRing.neg (CRing.add (CRing.mul (w x) (finSum N w)) (CRing.mul (w x) (finSum N w)))) := by
    intro x
    rw [finSum_add, finSum_add, finSum_neg, finSum_add]
    have hconst : finSum N (fun _ : Fin N => CRing.mul (w x) (w x)) =
        CRing.mul (CRing.natCast N) (CRing.mul (w x) (w x)) := by
      calc finSum N (fun _ : Fin N => CRing.mul (w x) (w x))
          = finSum N (fun _ : Fin N => CRing.mul CRing.one (CRing.mul (w x) (w x))) := by
              apply finSum_congr; intro _; exact (CRing.one_mul _).symm
        _ = CRing.mul (finSum N (fun _ : Fin N => (CRing.one : R))) (CRing.mul (w x) (w x)) :=
              finSum_scale_right N _ _
        _ = CRing.mul (CRing.natCast N) (CRing.mul (w x) (w x)) := by rw [finSum_one]
    rw [hconst, finSum_scale_left]
  have hcongr2 : finSum N (fun x => finSum N (fun y =>
      CRing.add (CRing.add (CRing.mul (w x) (w x)) (CRing.mul (w y) (w y)))
                (CRing.neg (CRing.add (CRing.mul (w x) (w y)) (CRing.mul (w x) (w y)))))) =
      finSum N (fun x => CRing.add
        (CRing.add (CRing.mul (CRing.natCast N) (CRing.mul (w x) (w x)))
                   (finSum N (fun y => CRing.mul (w y) (w y))))
        (CRing.neg (CRing.add (CRing.mul (w x) (finSum N w)) (CRing.mul (w x) (finSum N w))))) :=
    finSum_congr hsplit1
  rw [hcongr2, finSum_add, finSum_add, finSum_neg, finSum_add, finSum_scale_left, finSum_scale_right]
  have hconst2 : finSum N (fun _ : Fin N => finSum N (fun y => CRing.mul (w y) (w y))) =
      CRing.mul (CRing.natCast N) (finSum N (fun y => CRing.mul (w y) (w y))) := by
    calc finSum N (fun _ : Fin N => finSum N (fun y => CRing.mul (w y) (w y)))
        = finSum N (fun _ : Fin N => CRing.mul CRing.one (finSum N (fun y => CRing.mul (w y) (w y)))) := by
            apply finSum_congr; intro _; exact (CRing.one_mul _).symm
      _ = CRing.mul (finSum N (fun _ : Fin N => (CRing.one : R))) (finSum N (fun y => CRing.mul (w y) (w y))) :=
            finSum_scale_right N _ _
      _ = CRing.mul (CRing.natCast N) (finSum N (fun y => CRing.mul (w y) (w y))) := by rw [finSum_one]
  rw [hconst2, ← CRing.right_distrib]
  have hNN : (CRing.natCast (N + N) : R) = CRing.add (CRing.natCast N) (CRing.natCast N) := by
    have hadd : ∀ a b : Nat, (CRing.natCast (a + b) : R) = CRing.add (CRing.natCast a) (CRing.natCast b) := by
      intro a b
      induction b with
      | zero => simp [CRing.natCast, CRing.add_zero]
      | succ b ihb => rw [Nat.add_succ, CRing.natCast_succ, ihb, CRing.natCast_succ, CRing.add_assoc]
    exact hadd N N
  have h2 : CRing.mul (CRing.natCast 2 : R) (CRing.mul (finSum N w) (finSum N w)) =
      CRing.add (CRing.mul (finSum N w) (finSum N w)) (CRing.mul (finSum N w) (finSum N w)) := by
    simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
  rw [hNN, h2]


/-- Over `Int`, every square is non-negative, giving the universal LXEB
    Cauchy-Schwarz inequality `N ∑ w_x^2 ≥ (∑ w_x)^2` with equality iff uniform. -/
theorem finSum_int_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
      simp only [finSum]
      have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
      have h1 := ih (fun i => f i.succ) (fun i => hf i.succ)
      change 0 ≤ f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ)
      omega


theorem finSum_int_eq_zero_iff (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    finSum n f = 0 ↔ ∀ i, f i = 0 := by
  induction n with
  | zero =>
      constructor
      · intro _ i; exact Fin.elim0 i
      · intro _; rfl
  | succ n ih =>
      simp only [finSum]
      have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
      have h1 := finSum_int_nonneg n (fun i => f i.succ) (fun i => hf i.succ)
      constructor
      · intro hsum i
        have ha : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
          change f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) = 0 at hsum
          omega
        have hb : finSum n (fun i => f i.succ) = 0 := by
          change f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) = 0 at hsum
          omega
        refine Fin.cases ?_ ?_ i
        · exact ha
        · intro j; exact (ih (fun k => f k.succ) (fun k => hf k.succ)).mp hb j
      · intro hall
        have ha := hall ⟨0, Nat.zero_lt_succ n⟩
        have hb := (ih (fun k => f k.succ) (fun k => hf k.succ)).mpr (fun j => hall j.succ)
        change f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) = 0
        omega


theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
      have hn : 0 ≤ -a := by omega
      have hsq : (-a) * (-a) = a * a := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← hsq]
      exact Int.mul_nonneg hn hn


theorem int_sq_eq_zero (a : Int) (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h1 <;> exact h1


theorem natCast_int (n : Nat) : (CRing.natCast n : Int) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [CRing.natCast_succ, ih]
      rfl


/-- Theorem 3(c): Universal LXEB Cauchy-Schwarz lower bound `N ∑ w_x^2 ≥ (∑ w_x)^2`
    and exact equality characterization `N ∑ w_x^2 = (∑ w_x)^2 ↔ ∀ x y, w x = w y`. -/
theorem xeb_collision_lower_bound (N : Nat) (w : Fin N → Int) :
    (finSum N w) * (finSum N w) ≤ (N : Int) * finSum N (fun x => w x * w x) := by
  have hid := collision_variance_identity N w
  have hrhs : 0 ≤ finSum N (fun x => finSum N (fun y =>
      CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))))) := by
    apply finSum_int_nonneg; intro x
    apply finSum_int_nonneg; intro y
    exact int_sq_nonneg _
  rw [← hid, natCast_int (N + N), natCast_int 2] at hrhs
  change 0 ≤ ((N + N : Nat) : Int) * finSum N (fun x => w x * w x) + -(2 * (finSum N w * finSum N w)) at hrhs
  have h2N : ((N + N : Nat) : Int) * finSum N (fun x => w x * w x) =
      2 * ((N : Int) * finSum N (fun x => w x * w x)) := by
    have hadd : ((N + N : Nat) : Int) = (N : Int) + (N : Int) := by omega
    rw [hadd, Int.add_mul]
    omega
  rw [h2N] at hrhs
  omega


theorem xeb_collision_eq_iff_uniform (N : Nat) (w : Fin N → Int) :
    (N : Int) * finSum N (fun x => w x * w x) = (finSum N w) * (finSum N w) ↔
      ∀ x y : Fin N, w x = w y := by
  have hid := collision_variance_identity N w
  rw [natCast_int (N + N), natCast_int 2] at hid
  have h2N : ((N + N : Nat) : Int) * finSum N (fun x => w x * w x) =
      2 * ((N : Int) * finSum N (fun x => w x * w x)) := by
    have hadd : ((N + N : Nat) : Int) = (N : Int) + (N : Int) := by omega
    rw [hadd, Int.add_mul]
    omega
  have hnonneg_outer : ∀ x : Fin N, 0 ≤ finSum N (fun y =>
      CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y)))) := by
    intro x; apply finSum_int_nonneg; intro y; exact int_sq_nonneg _
  constructor
  · intro heq x y
    have hzero : finSum N (fun x => finSum N (fun y =>
        CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))))) = 0 := by
      rw [← hid]
      change ((N + N : Nat) : Int) * finSum N (fun x => w x * w x) + -(2 * (finSum N w * finSum N w)) = 0
      rw [h2N]; omega
    have hx := (finSum_int_eq_zero_iff N _ hnonneg_outer).mp hzero x
    have hxy := (finSum_int_eq_zero_iff N _ (fun z => int_sq_nonneg _)).mp hx y
    have hdiff := int_sq_eq_zero _ hxy
    change w x + -w y = 0 at hdiff
    omega
  · intro hunif
    have hzero : finSum N (fun x => finSum N (fun y =>
        CRing.mul (CRing.add (w x) (CRing.neg (w y))) (CRing.add (w x) (CRing.neg (w y))))) = 0 := by
      apply (finSum_int_eq_zero_iff N _ hnonneg_outer).mpr
      intro x
      apply (finSum_int_eq_zero_iff N _ (fun z => int_sq_nonneg _)).mpr
      intro y
      rw [hunif x y]
      change (w y + -w y) * (w y + -w y) = 0
      omega
    rw [← hid] at hzero
    change ((N + N : Nat) : Int) * finSum N (fun x => w x * w x) + -(2 * (finSum N w * finSum N w)) = 0 at hzero
    rw [h2N] at hzero; omega


end ForwardDiffAndXEB


-- ============================================================================
-- SECTION 4: Concrete Machine-Checked Certificates (Theorem 4)
-- ============================================================================


def pauliX2 : Mat (Gauss Int) 2 := fun i j =>
  if i.val = j.val then CRing.zero else CRing.one


def pauliZ2 : Mat (Gauss Int) 2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then CRing.one else CRing.zero)
  else (if j.val = 1 then CRing.neg CRing.one else CRing.zero)


/-- Certificate 4(a): Pauli-X Movassagh Cayley gate at `t = 2`:
    `Ũ_X(2) = -3 I_2 + 4 i X` satisfies `Ũ_X(2)† Ũ_X(2) = 25 I_2 = (1 + 2^2)^2 I_2`. -/
theorem cert_cayley_pauliX_t2 :
    cayleyInvolutory pauliX2 2 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨-3, 0⟩ ∧
    cayleyInvolutory pauliX2 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, 4⟩ ∧
    matMul (dag (cayleyInvolutory pauliX2 2)) (cayleyInvolutory pauliX2 2) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨25, 0⟩ ∧
    matMul (dag (cayleyInvolutory pauliX2 2)) (cayleyInvolutory pauliX2 2) ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, 0⟩ ∧
    matMul (dag (cayleyInvolutory pauliX2 2)) (cayleyInvolutory pauliX2 2) ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨25, 0⟩ := by
  decide


/-- 2-layer Cayley-interpolated 1-qubit circuit output probability `|C(t)_{0,0}|^2`
    where `C(t) = Ũ_Z(t) Ũ_X(t)` (degree `2·2 = 4` amplitude, degree `8` probability). -/
def prob2LayerCayley (t : Int) : Int :=
  Gauss.normSq (matMul (cayleyInvolutory pauliZ2 t) (cayleyInvolutory pauliX2 t) ⟨0, by decide⟩ ⟨0, by decide⟩)


/-- Certificate 4(b): Exact 9th forward-difference annihilation `Δ^9 p(0) = 0`
    for the 2-layer Cayley-interpolated quantum circuit output probability. -/
theorem cert_cayley_2layer_degree8 :
    prob2LayerCayley 0 = 1 ∧
    fwdDiff 9 prob2LayerCayley 0 = 0 := by
  decide


def wUnif4 : Fin 4 → Int := fun _ => 1
def wPT4 : Fin 4 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2


/-- Certificate 4(c): Exact 2-qubit (`N = 4`) LXEB collision excess:
    uniform `(1,1,1,1)` has excess `0`, while non-uniform `(0,1,1,2)` has excess `8 > 0`. -/
theorem cert_xeb_uniform_vs_peaked :
    4 * finSum 4 (fun x => wUnif4 x * wUnif4 x) - finSum 4 wUnif4 * finSum 4 wUnif4 = 0 ∧
    4 * finSum 4 (fun x => wPT4 x * wPT4 x) - finSum 4 wPT4 * finSum 4 wPT4 = 8 := by
  decide


end A13RandomCircuitSampling


-- Axiom audit of main theorems
#print axioms A13RandomCircuitSampling.cayley_dag_num
#print axioms A13RandomCircuitSampling.cayley_num_mul_den
#print axioms A13RandomCircuitSampling.cayley_transform_unitary
#print axioms A13RandomCircuitSampling.cayleyInvolutory_unitary
#print axioms A13RandomCircuitSampling.circuitProd_poly_degree
#print axioms A13RandomCircuitSampling.outputProb_poly_degree
#print axioms A13RandomCircuitSampling.fwdDiff_mul_id
#print axioms A13RandomCircuitSampling.fwdDiff_of_hasPolyDeg
#print axioms A13RandomCircuitSampling.collision_variance_identity
#print axioms A13RandomCircuitSampling.xeb_collision_lower_bound
#print axioms A13RandomCircuitSampling.xeb_collision_eq_iff_uniform
#print axioms A13RandomCircuitSampling.cert_cayley_pauliX_t2
#print axioms A13RandomCircuitSampling.cert_cayley_2layer_degree8
#print axioms A13RandomCircuitSampling.cert_xeb_uniform_vs_peaked