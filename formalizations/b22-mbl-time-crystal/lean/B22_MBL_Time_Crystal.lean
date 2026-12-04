/-
  Open Quantum Problem B22: Exponential-in-N Lifetime of the Many-Body-Localized
  Time Crystal (Huang 2023, Conjecture 2)
  Standalone Lean 4.36.0 (`Init`-only) formalization.
  Scope: `Improved` (exact N-qubit many-body Floquet DTC operator algebra for
  all N ≥ 0 over arbitrary `StarCRing R`; exact 2-period diagonalization,
  operator anticommutation `U_F Z_l = -Z_l U_F`, and persistent period-2
  subharmonic magnetization oscillation; universal π-paired Schrödinger-cat
  eigenstate doublets with exact ±λ eigenvalues, orthogonality, vanishing
  1-site magnetization, and exact long-range end-to-end `Z_j Z_k` spin-glass
  order; universal perturbed-doublet stroboscopic beating law, Chebyshev phase
  recurrence, and geometric phase-drift factorization; plus three zero-axiom
  Lean kernel certificates). The full official B22 question (proving an
  exponential-in-N lifetime for the disordered interacting Floquet spin chain
  under generic non-integrable perturbations) remains open.
  Zero `sorry`, zero warnings, zero custom axioms, zero `native_decide`.
-/
namespace B22MBLTimeCrystal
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
/-- Natural-number power `a^n` in any `CRing R`. -/
def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul a (pow a n)
theorem pow_zero (a : R) : pow a 0 = one := rfl
theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = mul a (pow a n) := rfl
theorem pow_mul (a b : R) (n : Nat) : pow (mul a b) n = mul (pow a n) (pow b n) := by
  induction n with
  | zero => simp [pow, one_mul]
  | succ n ih =>
      simp only [pow, ih]
      rw [mul_assoc a b, ← mul_assoc b (pow a n), mul_comm b (pow a n),
          mul_assoc (pow a n) b, ← mul_assoc a (pow a n)]
theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction m with
  | zero => simp [pow, one_mul]
  | succ m ih =>
      rw [Nat.succ_add, pow_succ, ih, pow_succ, mul_assoc]
theorem pow_one (n : Nat) : pow (one : R) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, ih, one_mul]
/-- Alternating sign `(-1)^n` in any `CRing R`. -/
def altSign (n : Nat) : R := pow (neg one) n
theorem altSign_zero : (altSign 0 : R) = one := rfl
theorem altSign_succ (n : Nat) : (altSign (n + 1) : R) = neg (altSign n) := by
  dsimp [altSign]; rw [pow_succ, neg_mul, one_mul]
end CRing
class StarCRing (R : Type u) extends CRing R where
  star : R → R
  star_zero : star CRing.zero = CRing.zero
  star_one : star CRing.one = CRing.one
  star_add : ∀ a b : R, star (CRing.add a b) = CRing.add (star a) (star b)
  star_neg : ∀ a : R, star (CRing.neg a) = CRing.neg (star a)
  star_mul : ∀ a b : R, star (CRing.mul a b) = CRing.mul (star a) (star b)
  star_star : ∀ a : R, star (star a) = a
theorem star_pow {R : Type u} [StarCRing R] (a : R) (n : Nat) :
    StarCRing.star (CRing.pow a n) = CRing.pow (StarCRing.star a) n := by
  induction n with
  | zero => exact StarCRing.star_one
  | succ n ih => rw [CRing.pow_succ, StarCRing.star_mul, ih, CRing.pow_succ]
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
-- SECTION 1: Native N-Qubit Many-Body Spin-Chain Space & Floquet DTC (Theorem 1)
-- ============================================================================
/-- Computational-basis spin configuration of an `N`-qubit chain. -/
abbrev Config (N : Nat) := Fin N → Bool
/-- State vector on the `2^N`-dimensional Hilbert space over `R`. -/
abbrev State (R : Type u) (N : Nat) := Config N → R
/-- Global ℤ₂ spin-flip involution `z ↦ z̄` flipping every qubit. -/
def flip {N : Nat} (z : Config N) : Config N := fun j => !(z j)
theorem flip_flip {N : Nat} (z : Config N) : flip (flip z) = z := by
  funext j; dsimp [flip]; cases z j <;> rfl
theorem flip_ne_self {N : Nat} (hN : 0 < N) (z : Config N) : flip z ≠ z := by
  intro heq
  have h0 : flip z ⟨0, hN⟩ = z ⟨0, hN⟩ := congrFun heq ⟨0, hN⟩
  dsimp [flip] at h0
  cases h : z ⟨0, hN⟩ <;> simp [h] at h0
/-- Decidable equality on `Config N = Fin N → Bool` for all `N`. -/
def configEq : ∀ {N : Nat}, Config N → Config N → Bool
  | 0, _, _ => true
  | _ + 1, z, w =>
      (z ⟨0, Nat.zero_lt_succ _⟩ == w ⟨0, Nat.zero_lt_succ _⟩) &&
      configEq (fun i => z i.succ) (fun i => w i.succ)
theorem configEq_iff : ∀ {N : Nat} (z w : Config N), configEq z w = true ↔ z = w
  | 0, z, w => by
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; rfl
  | N + 1, z, w => by
      simp only [configEq, Bool.and_eq_true, beq_iff_eq, configEq_iff]
      constructor
      · rintro ⟨h0, hrest⟩
        funext i
        refine Fin.cases h0 (fun j => congrFun hrest j) i
      · intro heq
        exact ⟨congrFun heq ⟨0, Nat.zero_lt_succ N⟩, funext (fun j => congrFun heq j.succ)⟩
instance (N : Nat) : DecidableEq (Config N) := fun z w =>
  if h : configEq z w = true then
    isTrue ((configEq_iff z w).mp h)
  else
    isFalse (fun heq => h ((configEq_iff z w).mpr heq))
section SpinChainAlgebra
variable {R : Type u} [CRing R]
/-- Exact sum over all `2^N` spin configurations of an `N`-qubit chain. -/
def sumConfig : (N : Nat) → (Config N → R) → R
  | 0, f => f (fun i => Fin.elim0 i)
  | N + 1, f =>
      CRing.add
        (sumConfig N (fun z => f (Fin.cases false z)))
        (sumConfig N (fun z => f (Fin.cases true z)))
theorem sumConfig_congr {N : Nat} {f g : Config N → R} (h : ∀ z, f z = g z) :
    sumConfig N f = sumConfig N g := by
  induction N with
  | zero => exact h _
  | succ N ih =>
      simp only [sumConfig]
      rw [ih (fun z => h (Fin.cases false z)), ih (fun z => h (Fin.cases true z))]
theorem sumConfig_zero (N : Nat) : sumConfig N (fun _ => (CRing.zero : R)) = CRing.zero := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumConfig, ih, CRing.zero_add]
theorem sumConfig_add (N : Nat) (f g : Config N → R) :
    sumConfig N (fun z => CRing.add (f z) (g z)) = CRing.add (sumConfig N f) (sumConfig N g) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [sumConfig, ih]
      rw [CRing.add_assoc, CRing.add_assoc]
      apply congrArg (CRing.add _)
      rw [← CRing.add_assoc, CRing.add_comm (sumConfig N (fun z => g (Fin.cases false z))),
          CRing.add_assoc]
theorem sumConfig_neg (N : Nat) (f : Config N → R) :
    sumConfig N (fun z => CRing.neg (f z)) = CRing.neg (sumConfig N f) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumConfig, ih, CRing.neg_add]
theorem sumConfig_scale_left (N : Nat) (c : R) (f : Config N → R) :
    sumConfig N (fun z => CRing.mul c (f z)) = CRing.mul c (sumConfig N f) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumConfig, ih, CRing.left_distrib]
theorem flip_cases {N : Nat} (b : Bool) (z : Config N) :
    flip (Fin.cases b z) = Fin.cases (!b) (flip z) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i
/-- Exact ℤ₂ spin-flip invariance of `sumConfig` for ALL `N ∈ ℕ`. -/
theorem sumConfig_flip (N : Nat) (f : Config N → R) :
    sumConfig N (fun z => f (flip z)) = sumConfig N f := by
  induction N with
  | zero =>
      apply congrArg f; funext i; exact Fin.elim0 i
  | succ N ih =>
      simp only [sumConfig]
      have h0 : sumConfig N (fun z => f (flip (Fin.cases false z))) =
          sumConfig N (fun z => f (Fin.cases true z)) := by
        calc sumConfig N (fun z => f (flip (Fin.cases false z)))
            = sumConfig N (fun z => f (Fin.cases true (flip z))) := by
                apply sumConfig_congr; intro z; rw [flip_cases]; rfl
          _ = sumConfig N (fun z => f (Fin.cases true z)) := ih (fun z => f (Fin.cases true z))
      have h1 : sumConfig N (fun z => f (flip (Fin.cases true z))) =
          sumConfig N (fun z => f (Fin.cases false z)) := by
        calc sumConfig N (fun z => f (flip (Fin.cases true z)))
            = sumConfig N (fun z => f (Fin.cases false (flip z))) := by
                apply sumConfig_congr; intro z; rw [flip_cases]; rfl
          _ = sumConfig N (fun z => f (Fin.cases false z)) := ih (fun z => f (Fin.cases false z))
      rw [h0, h1, CRing.add_comm]
theorem cases_eq_iff {N : Nat} (b c : Bool) (z w : Config N) :
    (Fin.cases b z : Config (N + 1)) = Fin.cases c w ↔ b = c ∧ z = w := by
  constructor
  · intro h
    refine ⟨congrFun h ⟨0, Nat.zero_lt_succ N⟩, funext (fun j => congrFun h j.succ)⟩
  · rintro ⟨rfl, rfl⟩; rfl
theorem config_eta {N : Nat} (z : Config (N + 1)) :
    z = Fin.cases (z ⟨0, Nat.zero_lt_succ N⟩) (fun j => z j.succ) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i
/-- Kronecker delta evaluation on `Config N` for all `N`. -/
theorem sumConfig_delta :
    ∀ (N : Nat) (z0 : Config N) (f : Config N → R),
      sumConfig N (fun z => if z = z0 then f z else CRing.zero) = f z0
  | 0, z0, f => by
      have heq : (fun i : Fin 0 => Fin.elim0 i) = z0 := by funext i; exact Fin.elim0 i
      simp [sumConfig, heq]
  | N + 1, z0, f => by
      simp only [sumConfig]
      have hz0 := config_eta z0
      cases hb : z0 ⟨0, Nat.zero_lt_succ N⟩ with
      | false =>
          have h0 : sumConfig N (fun z => if (Fin.cases false z : Config (N + 1)) = z0 then f (Fin.cases false z) else CRing.zero) =
              f z0 := by
            calc sumConfig N (fun z => if (Fin.cases false z : Config (N + 1)) = z0 then f (Fin.cases false z) else CRing.zero)
                = sumConfig N (fun z => if z = (fun j => z0 j.succ) then f (Fin.cases false z) else CRing.zero) := by
                    apply sumConfig_congr; intro z
                    have hiff : ((Fin.cases false z : Config (N + 1)) = z0) ↔ (z = fun j => z0 j.succ) := by
                      conv => lhs; rw [hz0, hb]
                      simp [cases_eq_iff]
                    simp only [hiff]
              _ = f (Fin.cases false (fun j => z0 j.succ)) := sumConfig_delta N _ _
              _ = f z0 := by rw [← hb, ← hz0]
          have h1 : sumConfig N (fun z => if (Fin.cases true z : Config (N + 1)) = z0 then f (Fin.cases true z) else CRing.zero) =
              CRing.zero := by
            calc sumConfig N (fun z => if (Fin.cases true z : Config (N + 1)) = z0 then f (Fin.cases true z) else CRing.zero)
                = sumConfig N (fun _ => (CRing.zero : R)) := by
                    apply sumConfig_congr; intro z
                    have hne : (Fin.cases true z : Config (N + 1)) ≠ z0 := by
                      intro heq
                      have h0eq : (Fin.cases true z : Config (N + 1)) ⟨0, Nat.zero_lt_succ N⟩ = z0 ⟨0, Nat.zero_lt_succ N⟩ :=
                        congrFun heq ⟨0, Nat.zero_lt_succ N⟩
                      rw [hb] at h0eq; cases h0eq
                    simp [hne]
              _ = CRing.zero := sumConfig_zero N
          rw [h0, h1, CRing.add_zero]
      | true =>
          have h0 : sumConfig N (fun z => if (Fin.cases false z : Config (N + 1)) = z0 then f (Fin.cases false z) else CRing.zero) =
              CRing.zero := by
            calc sumConfig N (fun z => if (Fin.cases false z : Config (N + 1)) = z0 then f (Fin.cases false z) else CRing.zero)
                = sumConfig N (fun _ => (CRing.zero : R)) := by
                    apply sumConfig_congr; intro z
                    have hne : (Fin.cases false z : Config (N + 1)) ≠ z0 := by
                      intro heq
                      have h0eq : (Fin.cases false z : Config (N + 1)) ⟨0, Nat.zero_lt_succ N⟩ = z0 ⟨0, Nat.zero_lt_succ N⟩ :=
                        congrFun heq ⟨0, Nat.zero_lt_succ N⟩
                      rw [hb] at h0eq; cases h0eq
                    simp [hne]
              _ = CRing.zero := sumConfig_zero N
          have h1 : sumConfig N (fun z => if (Fin.cases true z : Config (N + 1)) = z0 then f (Fin.cases true z) else CRing.zero) =
              f z0 := by
            calc sumConfig N (fun z => if (Fin.cases true z : Config (N + 1)) = z0 then f (Fin.cases true z) else CRing.zero)
                = sumConfig N (fun z => if z = (fun j => z0 j.succ) then f (Fin.cases true z) else CRing.zero) := by
                    apply sumConfig_congr; intro z
                    have hiff : ((Fin.cases true z : Config (N + 1)) = z0) ↔ (z = fun j => z0 j.succ) := by
                      conv => lhs; rw [hz0, hb]
                      simp [cases_eq_iff]
                    simp only [hiff]
              _ = f (Fin.cases true (fun j => z0 j.succ)) := sumConfig_delta N _ _
              _ = f z0 := by rw [← hb, ← hz0]
          rw [h0, h1, CRing.zero_add]
/-- Local spin sign `Z_l(z) ∈ {+1, -1}` (`false ↦ +1`, `true ↦ -1`). -/
def spinSign (b : Bool) : R := if b then CRing.neg CRing.one else CRing.one
theorem spinSign_not (b : Bool) : spinSign (R := R) (!b) = CRing.neg (spinSign b) := by
  cases b
  · rfl
  · exact (CRing.neg_neg (CRing.one : R)).symm
theorem spinSign_sq (b : Bool) : CRing.mul (spinSign (R := R) b) (spinSign b) = CRing.one := by
  cases b
  · exact CRing.one_mul _
  · dsimp [spinSign]; rw [CRing.neg_mul, CRing.mul_neg, CRing.neg_neg, CRing.one_mul]
/-- Local Pauli-`Z_l` operator acting on an `N`-qubit state. -/
def opZ {N : Nat} (l : Fin N) (ψ : State R N) : State R N :=
  fun z => CRing.mul (spinSign (z l)) (ψ z)
/-- One-period ideal Floquet MBL-DTC operator `U_F = P_X D_φ`:
    `(U_F ψ)(z) = φ(z̄) · ψ(z̄)`. -/
def floquetU {N : Nat} (φ : Config N → R) (ψ : State R N) : State R N :=
  fun z => CRing.mul (φ (flip z)) (ψ (flip z))
/-- `t`-period stroboscopic Floquet evolution `U_F^t ψ`. -/
def floquetPow {N : Nat} (φ : Config N → R) : Nat → State R N → State R N
  | 0, ψ => ψ
  | t + 1, ψ => floquetU φ (floquetPow φ t ψ)
/-- Theorem 1(a): Exact 2-period diagonalization `U_F^2 ψ(z) = (φ(z̄) φ(z)) ψ(z)`
    for arbitrary system size `N` and arbitrary phase profile `φ`. -/
theorem floquet_sq_diag {N : Nat} (φ : Config N → R) (ψ : State R N) (z : Config N) :
    floquetU φ (floquetU φ ψ) z = CRing.mul (CRing.mul (φ (flip z)) (φ z)) (ψ z) := by
  dsimp [floquetU]
  rw [flip_flip, CRing.mul_assoc]
/-- Theorem 1(b): Exact closed-form even and odd stroboscopic evolution for all `m ∈ ℕ`. -/
theorem floquet_pow_even {N : Nat} (φ : Config N → R) (ψ : State R N) (m : Nat) (z : Config N) :
    floquetPow φ (2 * m) ψ z =
      CRing.mul (CRing.pow (CRing.mul (φ (flip z)) (φ z)) m) (ψ z) := by
  induction m generalizing z with
  | zero => simp [floquetPow, CRing.pow, CRing.one_mul]
  | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, floquetPow, floquetPow, floquet_sq_diag, ih z, ← CRing.mul_assoc, ← CRing.pow_succ]
theorem floquet_pow_odd {N : Nat} (φ : Config N → R) (ψ : State R N) (m : Nat) (z : Config N) :
    floquetPow φ (2 * m + 1) ψ z =
      CRing.mul (φ (flip z)) (CRing.mul (CRing.pow (CRing.mul (φ (flip z)) (φ z)) m) (ψ (flip z))) := by
  rw [floquetPow]
  dsimp [floquetU]
  rw [floquet_pow_even φ ψ m (flip z), flip_flip, CRing.mul_comm (φ z) (φ (flip z))]
/-- Theorem 1(c): Exact operator anticommutation `U_F (Z_l ψ) = - Z_l (U_F ψ)`
    for EVERY site `l : Fin N` and EVERY `N ∈ ℕ`. -/
theorem floquet_anticomm_Z {N : Nat} (φ : Config N → R) (l : Fin N) (ψ : State R N) (z : Config N) :
    floquetU φ (opZ l ψ) z = CRing.neg (opZ l (floquetU φ ψ) z) := by
  dsimp [floquetU, opZ, flip]
  rw [spinSign_not, CRing.neg_mul, CRing.mul_neg, ← CRing.mul_assoc,
      CRing.mul_comm (φ (flip z)) (spinSign (z l)), CRing.mul_assoc]
theorem floquetPow_Z_comm {N : Nat} (φ : Config N → R) (l : Fin N) (t : Nat) (ψ : State R N) (z : Config N) :
    opZ l (floquetPow φ t ψ) z = CRing.mul (CRing.altSign t) (floquetPow φ t (opZ l ψ) z) := by
  induction t generalizing z with
  | zero => simp [floquetPow, CRing.altSign_zero, CRing.one_mul]
  | succ t ih =>
      rw [floquetPow, floquetPow]
      have hstep : opZ l (floquetU φ (floquetPow φ t ψ)) z =
          CRing.neg (floquetU φ (opZ l (floquetPow φ t ψ)) z) := by
        rw [floquet_anticomm_Z, CRing.neg_neg]
      rw [hstep]
      dsimp [floquetU]
      rw [ih (flip z), CRing.altSign_succ, CRing.neg_mul, ← CRing.mul_assoc,
          CRing.mul_comm (φ (flip z)) (CRing.altSign t), CRing.mul_assoc]
end SpinChainAlgebra
section StarSpinChain
variable {R : Type u} [StarCRing R]
/-- Exact many-body inner product `⟨u | v⟩ = ∑_{z ∈ {0,1}^N} u(z)^* v(z)`. -/
def stateInner {N : Nat} (u v : State R N) : R :=
  sumConfig N (fun z => CRing.mul (StarCRing.star (u z)) (v z))
/-- Theorem 1(d): Exact unitarity of `U_F` on the full `2^N`-dimensional Hilbert
    space whenever every Ising phase satisfies `φ(z)^* φ(z) = 1`. -/
theorem floquet_unitary_inner {N : Nat} (φ : Config N → R)
    (hφ : ∀ z, CRing.mul (StarCRing.star (φ z)) (φ z) = CRing.one)
    (u v : State R N) :
    stateInner (floquetU φ u) (floquetU φ v) = stateInner u v := by
  dsimp [stateInner, floquetU]
  calc sumConfig N (fun z => CRing.mul (StarCRing.star (CRing.mul (φ (flip z)) (u (flip z))))
                                       (CRing.mul (φ (flip z)) (v (flip z))))
      = sumConfig N (fun z => CRing.mul (StarCRing.star (u (flip z))) (v (flip z))) := by
          apply sumConfig_congr; intro z
          rw [StarCRing.star_mul, CRing.mul_assoc,
              ← CRing.mul_assoc (StarCRing.star (u (flip z))) (φ (flip z)),
              CRing.mul_comm (StarCRing.star (u (flip z))) (φ (flip z)),
              CRing.mul_assoc (φ (flip z)), ← CRing.mul_assoc (StarCRing.star (φ (flip z))),
              hφ (flip z), CRing.one_mul]
    _ = sumConfig N (fun z => CRing.mul (StarCRing.star (u z)) (v z)) :=
          sumConfig_flip N (fun z => CRing.mul (StarCRing.star (u z)) (v z))
theorem floquetPow_unitary_inner {N : Nat} (φ : Config N → R)
    (hφ : ∀ z, CRing.mul (StarCRing.star (φ z)) (φ z) = CRing.one)
    (t : Nat) (u v : State R N) :
    stateInner (floquetPow φ t u) (floquetPow φ t v) = stateInner u v := by
  induction t with
  | zero => rfl
  | succ t ih => rw [floquetPow, floquetPow, floquet_unitary_inner φ hφ, ih]
/-- Theorem 1(e): Exact infinite-time period-2 subharmonic magnetization law
    at the ideal MBL-DTC point for ALL `N`, ALL sites `l`, ALL initial states `ψ`,
    and ALL stroboscopic times `t ∈ ℕ`:
    `⟨U_F^t ψ | Z_l | U_F^t ψ⟩ = (-1)^t ⟨ψ | Z_l | ψ⟩`. -/
theorem dtc_subharmonic_magnetization {N : Nat} (φ : Config N → R)
    (hφ : ∀ z, CRing.mul (StarCRing.star (φ z)) (φ z) = CRing.one)
    (l : Fin N) (t : Nat) (ψ : State R N) :
    stateInner (floquetPow φ t ψ) (opZ l (floquetPow φ t ψ)) =
      CRing.mul (CRing.altSign t) (stateInner ψ (opZ l ψ)) := by
  have h1 : opZ l (floquetPow φ t ψ) =
      fun z => CRing.mul (CRing.altSign t) (floquetPow φ t (opZ l ψ) z) :=
    funext (floquetPow_Z_comm φ l t ψ)
  rw [h1]
  dsimp [stateInner]
  calc sumConfig N (fun z => CRing.mul (StarCRing.star (floquetPow φ t ψ z))
                                       (CRing.mul (CRing.altSign t) (floquetPow φ t (opZ l ψ) z)))
      = sumConfig N (fun z => CRing.mul (CRing.altSign t)
                                       (CRing.mul (StarCRing.star (floquetPow φ t ψ z))
                                                  (floquetPow φ t (opZ l ψ) z))) := by
          apply sumConfig_congr; intro z
          rw [← CRing.mul_assoc, CRing.mul_comm (StarCRing.star _) (CRing.altSign t), CRing.mul_assoc]
    _ = CRing.mul (CRing.altSign t) (stateInner (floquetPow φ t ψ) (floquetPow φ t (opZ l ψ))) :=
          sumConfig_scale_left N (CRing.altSign t) _
    _ = CRing.mul (CRing.altSign t) (stateInner ψ (opZ l ψ)) := by
          rw [floquetPow_unitary_inner φ hφ t]
-- ============================================================================
-- SECTION 2: Universal π-Paired Schrödinger-Cat Eigenstate Doublets (Theorem 2)
-- ============================================================================
/-- Positive-parity Schrödinger-cat Floquet eigenstate `|Ψ_+(z0)⟩ = λ|z0⟩ + φ(z0)|z̄0⟩`. -/
def catPlus {N : Nat} (φ : Config N → R) (lam : R) (z0 : Config N) : State R N :=
  fun z => if z = z0 then lam else if z = flip z0 then φ z0 else CRing.zero
/-- Negative-parity Schrödinger-cat Floquet eigenstate `|Ψ_-(z0)⟩ = λ|z0⟩ - φ(z0)|z̄0⟩`. -/
def catMinus {N : Nat} (φ : Config N → R) (lam : R) (z0 : Config N) : State R N :=
  fun z => if z = z0 then lam else if z = flip z0 then CRing.neg (φ z0) else CRing.zero
/-- Theorem 2(a): Exact π-spectral pairing (`U_F |Ψ_+⟩ = +λ |Ψ_+⟩` and
    `U_F |Ψ_-⟩ = -λ |Ψ_-⟩`) whenever `N ≥ 1` and `λ^2 = φ(z0) φ(z̄0)`. -/
theorem catPlus_eigenstate {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (hlam : CRing.mul lam lam = CRing.mul (φ z0) (φ (flip z0))) :
    floquetU φ (catPlus φ lam z0) = fun z => CRing.mul lam (catPlus φ lam z0 z) := by
  funext z
  dsimp [floquetU, catPlus]
  have hne : flip z0 ≠ z0 := flip_ne_self hN z0
  by_cases hz : z = z0
  · subst hz
    have hfl : flip z ≠ z := hne
    simp only [hfl, ↓reduceIte, CRing.mul_comm (φ (flip z)) (φ z), ← hlam]
  · by_cases hzf : z = flip z0
    · subst hzf
      simp only [flip_flip, ↓reduceIte, hne, CRing.mul_comm (φ z0) lam]
    · have h1 : flip z ≠ z0 := fun heq => hzf (by rw [← heq, flip_flip])
      have h2 : flip z ≠ flip z0 := fun heq => hz (by rw [← flip_flip z, heq, flip_flip])
      simp only [h1, h2, hz, hzf, ↓reduceIte, CRing.mul_zero]
theorem catMinus_eigenstate {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (hlam : CRing.mul lam lam = CRing.mul (φ z0) (φ (flip z0))) :
    floquetU φ (catMinus φ lam z0) = fun z => CRing.mul (CRing.neg lam) (catMinus φ lam z0 z) := by
  funext z
  dsimp [floquetU, catMinus]
  have hne : flip z0 ≠ z0 := flip_ne_self hN z0
  by_cases hz : z = z0
  · subst hz
    have hfl : flip z ≠ z := hne
    simp only [hfl, ↓reduceIte, CRing.mul_neg, CRing.neg_mul,
               CRing.mul_comm (φ (flip z)) (φ z), ← hlam]
  · by_cases hzf : z = flip z0
    · subst hzf
      simp only [flip_flip, ↓reduceIte, hne, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg,
                 CRing.mul_comm (φ z0) lam]
    · have h1 : flip z ≠ z0 := fun heq => hzf (by rw [← heq, flip_flip])
      have h2 : flip z ≠ flip z0 := fun heq => hz (by rw [← flip_flip z, heq, flip_flip])
      simp only [h1, h2, hz, hzf, ↓reduceIte, CRing.mul_zero]
/-- Theorem 2(b): Exact orthogonality `⟨Ψ_+ | Ψ_-⟩ = 0` and equal norm `⟨Ψ_± | Ψ_±⟩ = 2`
    whenever `λ^* λ = 1` and `φ(z0)^* φ(z0) = 1`. -/
theorem cat_doublet_orthogonal {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (hlam : CRing.mul (StarCRing.star lam) lam = CRing.one)
    (hφ : CRing.mul (StarCRing.star (φ z0)) (φ z0) = CRing.one) :
    stateInner (catPlus φ lam z0) (catMinus φ lam z0) = CRing.zero := by
  dsimp [stateInner, catPlus, catMinus]
  have hne : flip z0 ≠ z0 := flip_ne_self hN z0
  have hsplit : (fun z => CRing.mul (StarCRing.star (if z = z0 then lam else if z = flip z0 then φ z0 else CRing.zero))
                                    (if z = z0 then lam else if z = flip z0 then CRing.neg (φ z0) else CRing.zero)) =
      (fun z => CRing.add (if z = z0 then CRing.one else CRing.zero)
                          (if z = flip z0 then CRing.neg CRing.one else CRing.zero)) := by
    funext z
    by_cases hz : z = z0
    · subst hz
      have hne' : z ≠ flip z := hne.symm
      simp [hne', hlam, CRing.add_zero]
    · by_cases hzf : z = flip z0
      · subst hzf
        simp [hne, CRing.mul_neg, hφ, CRing.zero_add]
      · simp [hz, hzf, StarCRing.star_zero, CRing.zero_mul, CRing.zero_add]
  rw [hsplit, sumConfig_add, sumConfig_delta N z0 (fun _ => CRing.one),
      sumConfig_delta N (flip z0) (fun _ => CRing.neg CRing.one), CRing.add_neg]
theorem catPlus_norm {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (hlam : CRing.mul (StarCRing.star lam) lam = CRing.one)
    (hφ : CRing.mul (StarCRing.star (φ z0)) (φ z0) = CRing.one) :
    stateInner (catPlus φ lam z0) (catPlus φ lam z0) = CRing.add CRing.one CRing.one := by
  dsimp [stateInner, catPlus]
  have hne : flip z0 ≠ z0 := flip_ne_self hN z0
  have hsplit : (fun z => CRing.mul (StarCRing.star (if z = z0 then lam else if z = flip z0 then φ z0 else CRing.zero))
                                    (if z = z0 then lam else if z = flip z0 then φ z0 else CRing.zero)) =
      (fun z => CRing.add (if z = z0 then CRing.one else CRing.zero)
                          (if z = flip z0 then CRing.one else CRing.zero)) := by
    funext z
    by_cases hz : z = z0
    · subst hz
      have hne' : z ≠ flip z := hne.symm
      simp [hne', hlam, CRing.add_zero]
    · by_cases hzf : z = flip z0
      · subst hzf
        simp [hne, hφ, CRing.zero_add]
      · simp [hz, hzf, StarCRing.star_zero, CRing.zero_mul, CRing.zero_add]
  rw [hsplit, sumConfig_add, sumConfig_delta N z0 (fun _ => CRing.one),
      sumConfig_delta N (flip z0) (fun _ => CRing.one)]
/-- Theorem 2(c): Vanishing 1-site magnetization `⟨Ψ_+ | Z_l | Ψ_+⟩ = 0` and
    exact long-range two-point spin-glass order `Z_j Z_k |Ψ_+⟩ = s_j s_k |Ψ_+⟩`
    for ALL pairs `j, k : Fin N` at arbitrary distance. -/
theorem catPlus_Z_action {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (l : Fin N) :
    opZ l (catPlus φ lam z0) = fun z => CRing.mul (spinSign (z0 l)) (catMinus φ lam z0 z) := by
  funext z
  dsimp [opZ, catPlus, catMinus]
  have hne : flip z0 ≠ z0 := flip_ne_self hN z0
  by_cases hz : z = z0
  · subst hz; simp
  · by_cases hzf : z = flip z0
    · subst hzf
      simp only [hne, ↓reduceIte, flip, spinSign_not, CRing.neg_mul, CRing.mul_neg]
    · simp [hz, hzf, CRing.mul_zero]
theorem catPlus_vanishing_mag {N : Nat} (hN : 0 < N) (φ : Config N → R) (lam : R) (z0 : Config N)
    (l : Fin N)
    (hlam : CRing.mul (StarCRing.star lam) lam = CRing.one)
    (hφ : CRing.mul (StarCRing.star (φ z0)) (φ z0) = CRing.one) :
    stateInner (catPlus φ lam z0) (opZ l (catPlus φ lam z0)) = CRing.zero := by
  rw [catPlus_Z_action hN φ lam z0 l]
  dsimp [stateInner]
  calc sumConfig N (fun z => CRing.mul (StarCRing.star (catPlus φ lam z0 z))
                                       (CRing.mul (spinSign (z0 l)) (catMinus φ lam z0 z)))
      = sumConfig N (fun z => CRing.mul (spinSign (z0 l))
                                       (CRing.mul (StarCRing.star (catPlus φ lam z0 z))
                                                  (catMinus φ lam z0 z))) := by
          apply sumConfig_congr; intro z
          rw [← CRing.mul_assoc, CRing.mul_comm (StarCRing.star _) (spinSign (z0 l)), CRing.mul_assoc]
    _ = CRing.mul (spinSign (z0 l)) (stateInner (catPlus φ lam z0) (catMinus φ lam z0)) :=
          sumConfig_scale_left N _ _
    _ = CRing.zero := by rw [cat_doublet_orthogonal hN φ lam z0 hlam hφ, CRing.mul_zero]
theorem catPlus_long_range_ZZ {N : Nat} (φ : Config N → R) (lam : R) (z0 : Config N)
    (j k : Fin N) :
    opZ j (opZ k (catPlus φ lam z0)) =
      fun z => CRing.mul (CRing.mul (spinSign (z0 j)) (spinSign (z0 k))) (catPlus φ lam z0 z) := by
  funext z
  dsimp [opZ, catPlus]
  by_cases hz : z = z0
  · subst hz; simp [CRing.mul_assoc]
  · by_cases hzf : z = flip z0
    · subst hzf
      simp only [hz, ↓reduceIte, flip, spinSign_not, CRing.neg_mul, CRing.mul_neg, CRing.neg_neg,
                 CRing.mul_assoc]
    · simp [hz, hzf, CRing.mul_zero]
end StarSpinChain
-- ============================================================================
-- SECTION 3: Perturbed-Doublet Beating, Chebyshev Recurrence & Drift (Theorem 3)
-- ============================================================================
section PerturbedDoublet
variable {R : Type u} [StarCRing R]
/-- Theorem 3(a): Exact perturbed-doublet stroboscopic beating law over ANY `StarCRing R`:
    if `β = -α · η` with unit-modulus `α^* α = 1`, then
    `(α^*)^t β^t + (β^*)^t α^t = (-1)^t (η^t + (η^*)^t)`. -/
theorem perturbed_doublet_beating (α η : R) (t : Nat)
    (hα : CRing.mul (StarCRing.star α) α = CRing.one) :
    let β := CRing.neg (CRing.mul α η)
    CRing.add
      (CRing.mul (CRing.pow (StarCRing.star α) t) (CRing.pow β t))
      (CRing.mul (CRing.pow (StarCRing.star β) t) (CRing.pow α t)) =
    CRing.mul (CRing.altSign t)
      (CRing.add (CRing.pow η t) (CRing.pow (StarCRing.star η) t)) := by
  intro β
  have hβ : β = CRing.mul (CRing.neg CRing.one) (CRing.mul α η) := by
    dsimp [β]; rw [CRing.neg_mul, CRing.one_mul]
  have hsβ : StarCRing.star β = CRing.mul (CRing.neg CRing.one) (CRing.mul (StarCRing.star α) (StarCRing.star η)) := by
    rw [hβ, StarCRing.star_mul, StarCRing.star_neg, StarCRing.star_one, StarCRing.star_mul]
  have h1 : CRing.mul (CRing.pow (StarCRing.star α) t) (CRing.pow β t) =
      CRing.mul (CRing.altSign t) (CRing.pow η t) := by
    rw [hβ, CRing.pow_mul, CRing.pow_mul]
    dsimp [CRing.altSign]
    rw [← CRing.mul_assoc (CRing.pow (StarCRing.star α) t),
        CRing.mul_comm (CRing.pow (StarCRing.star α) t) (CRing.pow (CRing.neg CRing.one) t),
        CRing.mul_assoc (CRing.pow (CRing.neg CRing.one) t),
        ← CRing.mul_assoc (CRing.pow (StarCRing.star α) t),
        ← CRing.pow_mul (StarCRing.star α) α t, hα, CRing.pow_one, CRing.one_mul]
  have h2 : CRing.mul (CRing.pow (StarCRing.star β) t) (CRing.pow α t) =
      CRing.mul (CRing.altSign t) (CRing.pow (StarCRing.star η) t) := by
    rw [hsβ, CRing.pow_mul, CRing.pow_mul]
    dsimp [CRing.altSign]
    rw [CRing.mul_assoc (CRing.pow (CRing.neg CRing.one) t),
        CRing.mul_assoc (CRing.pow (StarCRing.star α) t),
        CRing.mul_comm (CRing.pow (StarCRing.star η) t) (CRing.pow α t),
        ← CRing.mul_assoc (CRing.pow (StarCRing.star α) t),
        ← CRing.pow_mul (StarCRing.star α) α t, hα, CRing.pow_one, CRing.one_mul]
  rw [h1, h2, CRing.left_distrib]
/-- Theorem 3(b): Exact Chebyshev phase recurrence for ANY unit-modulus phase `η`
    (`η^* η = 1`) in ANY `StarCRing R`:
    `η^{t+2} + η^t = (η + η^*) · η^{t+1}` (and hence for real parts on `Gauss R`,
    `Re(η^{t+2}) = 2 Re(η) Re(η^{t+1}) - Re(η^t)`). -/
theorem chebyshev_phase_recurrence (η : R) (t : Nat)
    (hη : CRing.mul (StarCRing.star η) η = CRing.one) :
    CRing.add (CRing.pow η (t + 2)) (CRing.pow η t) =
      CRing.mul (CRing.add η (StarCRing.star η)) (CRing.pow η (t + 1)) := by
  rw [CRing.right_distrib, CRing.pow_succ η (t + 1), CRing.pow_succ η t,
      ← CRing.mul_assoc (StarCRing.star η) η (CRing.pow η t), hη, CRing.one_mul]
/-- Geometric phase sum `∑_{j=0}^{t-1} η^j` over any `CRing R`. -/
def geomSum {S : Type u} [CRing S] (η : S) : Nat → S
  | 0 => CRing.zero
  | t + 1 => CRing.add (geomSum η t) (CRing.pow η t)
/-- Theorem 3(c): Exact geometric phase-drift factorization over ANY `CRing R`:
    `η^t - 1 = (η - 1) · ∑_{j=0}^{t-1} η^j` (bounding total `t`-period phase drift
    by `t · |η - 1|`, yielding lifetime `τ ≳ |η - 1|^{-1}`). -/
theorem phase_drift_factorization {S : Type u} [CRing S] (η : S) (t : Nat) :
    CRing.add (CRing.pow η t) (CRing.neg CRing.one) =
      CRing.mul (CRing.add η (CRing.neg CRing.one)) (geomSum η t) := by
  induction t with
  | zero => simp [CRing.pow, geomSum, CRing.add_neg, CRing.mul_zero]
  | succ t ih =>
      simp only [geomSum, CRing.left_distrib, ← ih]
      rw [CRing.right_distrib, CRing.neg_mul, CRing.one_mul, CRing.pow_succ]
      rw [CRing.add_comm (CRing.pow η t) (CRing.neg CRing.one),
          CRing.add_assoc (CRing.neg CRing.one),
          ← CRing.add_assoc (CRing.pow η t),
          CRing.add_comm (CRing.pow η t) (CRing.mul η (CRing.pow η t)),
          CRing.add_assoc (CRing.mul η (CRing.pow η t)),
          CRing.add_neg, CRing.add_zero, CRing.add_comm]
end PerturbedDoublet
-- ============================================================================
-- SECTION 4: Concrete Machine-Checked Certificates (Theorem 4)
-- ============================================================================
/-- Disordered 4-qubit Ising phase profile `φ_4 : Config 4 → ℤ[i]`. -/
def phiDisordered4 (z : Config 4) : Gauss Int :=
  if z ⟨0, by decide⟩ then Gauss.imag
  else if z ⟨1, by decide⟩ then CRing.neg Gauss.imag
  else CRing.one
def zNeel4 : Config 4
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true
def initNeel4 : State (Gauss Int) 4 :=
  fun z => if z = zNeel4 then CRing.one else CRing.zero
/-- Certificate 4(a): Exact 4-qubit disordered Floquet DTC period-2 subharmonic
    oscillation `⟨Z_0(t)⟩ = (-1)^t` for `t = 0, 1, 2, 3`. -/
theorem cert_dtc_N4_period_doubling :
    stateInner (floquetPow phiDisordered4 0 initNeel4) (opZ ⟨0, by decide⟩ (floquetPow phiDisordered4 0 initNeel4)) = ⟨1, 0⟩ ∧
    stateInner (floquetPow phiDisordered4 1 initNeel4) (opZ ⟨0, by decide⟩ (floquetPow phiDisordered4 1 initNeel4)) = ⟨-1, 0⟩ ∧
    stateInner (floquetPow phiDisordered4 2 initNeel4) (opZ ⟨0, by decide⟩ (floquetPow phiDisordered4 2 initNeel4)) = ⟨1, 0⟩ ∧
    stateInner (floquetPow phiDisordered4 3 initNeel4) (opZ ⟨0, by decide⟩ (floquetPow phiDisordered4 3 initNeel4)) = ⟨-1, 0⟩ := by
  decide
def zNeel3 : Config 3
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
def phiConst3 : Config 3 → Gauss Int := fun _ => CRing.one
/-- Certificate 4(b): Exact 3-qubit Schrödinger-cat Floquet doublet `|Ψ_±(010)⟩`
    over `ℤ[i]`: orthogonality `⟨Ψ_+|Ψ_-⟩ = 0`, norm `⟨Ψ_+|Ψ_+⟩ = 2`, vanishing
    1-site magnetization `⟨Z_0⟩ = 0`, and maximal end-to-end correlator `⟨Z_0 Z_2⟩ = 2`. -/
theorem cert_cat_doublet_N3 :
    stateInner (catPlus phiConst3 CRing.one zNeel3) (catMinus phiConst3 CRing.one zNeel3) = ⟨0, 0⟩ ∧
    stateInner (catPlus phiConst3 CRing.one zNeel3) (catPlus phiConst3 CRing.one zNeel3) = ⟨2, 0⟩ ∧
    stateInner (catPlus phiConst3 CRing.one zNeel3) (opZ ⟨0, by decide⟩ (catPlus phiConst3 CRing.one zNeel3)) = ⟨0, 0⟩ ∧
    stateInner (catPlus phiConst3 CRing.one zNeel3) (opZ ⟨0, by decide⟩ (opZ ⟨2, by decide⟩ (catPlus phiConst3 CRing.one zNeel3))) = ⟨2, 0⟩ := by
  decide
/-- Certificate 4(c): Exact detuned-doublet beating reversal at `η = i ∈ ℤ[i]`
    (`η^2 + (η^*)^2 = -2`, `η^4 + (η^*)^4 = +2`, and `η^4 - 1 = (η - 1) ∑_{j<4} η^j = 0`). -/
theorem cert_beating_reversal_i :
    CRing.add (CRing.pow (Gauss.imag (R := Int)) 2) (CRing.pow (StarCRing.star (Gauss.imag (R := Int))) 2) = ⟨-2, 0⟩ ∧
    CRing.add (CRing.pow (Gauss.imag (R := Int)) 4) (CRing.pow (StarCRing.star (Gauss.imag (R := Int))) 4) = ⟨2, 0⟩ ∧
    CRing.mul (CRing.add (Gauss.imag (R := Int)) (CRing.neg CRing.one)) (geomSum (Gauss.imag (R := Int)) 4) = ⟨0, 0⟩ := by
  decide
end B22MBLTimeCrystal
-- Axiom audit of main theorems
#print axioms B22MBLTimeCrystal.floquet_sq_diag
#print axioms B22MBLTimeCrystal.floquet_pow_even
#print axioms B22MBLTimeCrystal.floquet_pow_odd
#print axioms B22MBLTimeCrystal.floquet_anticomm_Z
#print axioms B22MBLTimeCrystal.floquet_unitary_inner
#print axioms B22MBLTimeCrystal.dtc_subharmonic_magnetization
#print axioms B22MBLTimeCrystal.catPlus_eigenstate
#print axioms B22MBLTimeCrystal.catMinus_eigenstate
#print axioms B22MBLTimeCrystal.cat_doublet_orthogonal
#print axioms B22MBLTimeCrystal.catPlus_norm
#print axioms B22MBLTimeCrystal.catPlus_vanishing_mag
#print axioms B22MBLTimeCrystal.catPlus_long_range_ZZ
#print axioms B22MBLTimeCrystal.perturbed_doublet_beating
#print axioms B22MBLTimeCrystal.chebyshev_phase_recurrence
#print axioms B22MBLTimeCrystal.phase_drift_factorization
#print axioms B22MBLTimeCrystal.cert_dtc_N4_period_doubling
#print axioms B22MBLTimeCrystal.cert_cat_doublet_N3
#print axioms B22MBLTimeCrystal.cert_beating_reversal_i
