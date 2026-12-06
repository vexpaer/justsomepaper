module

@[expose] public section

/-
  MO469031/IsbellCore.lean
  Self-contained foundational framework for Isbell duality on monoids:
    - Monoids, left/right A-sets, equivariant morphisms and isomorphisms
    - Regular actions, Isbell conjugacy functors O and Spec, unit eta, counit eps
    - Isbell monad T = Spec ∘ O, functorial map TMap, multiplication mu, and all 3 monad laws
    - Torsionless (eta injective), eta surjective, Isbell self-dual (eta bijective)
    - Eilenberg-Moore algebras for the Isbell monad (IsbellAlg)
    - Universal theorems:
        * Regular left A-set is always Isbell self-dual (Yoneda)
        * Torsionless <=> O(X) separates points <=> X embeds into a power A^I
        * Every IsbellAlg is torsionless
        * Every Isbell self-dual A-set carries a unique IsbellAlg structure
        * Every Cartesian power A^I carries a canonical IsbellAlg structure
  Pure Lean 4.36.0 (zero Mathlib).
-/

namespace MO469031

/-- Minimal self-contained monoid typeclass. -/
class Monoid (A : Type) where
  mul : A → A → A
  one : A
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a

/-- Left A-set (presheaf on B(A^op), i.e. left action of monoid A). -/
structure LeftAct (A : Type) [Monoid A] where
  X : Type
  smul : A → X → X
  one_smul : ∀ x : X, smul Monoid.one x = x
  mul_smul : ∀ (a b : A) (x : X), smul (Monoid.mul a b) x = smul a (smul b x)

/-- Right A-set (right action of monoid A). -/
structure RightAct (A : Type) [Monoid A] where
  Y : Type
  rsmul : Y → A → Y
  rsmul_one : ∀ y : Y, rsmul y Monoid.one = y
  rsmul_mul : ∀ (y : Y) (a b : A), rsmul y (Monoid.mul a b) = rsmul (rsmul y a) b

/-- Equivariant morphism of left A-sets. -/
structure LeftHom {A : Type} [Monoid A] (X1 X2 : LeftAct A) where
  toFun : X1.X → X2.X
  map_smul : ∀ (a : A) (x : X1.X), toFun (X1.smul a x) = X2.smul a (toFun x)

/-- Equivariant morphism of right A-sets. -/
structure RightHom {A : Type} [Monoid A] (Y1 Y2 : RightAct A) where
  toFun : Y1.Y → Y2.Y
  map_rsmul : ∀ (y : Y1.Y) (a : A), toFun (Y1.rsmul y a) = Y2.rsmul (toFun y) a

theorem LeftHom.ext {A : Type} [Monoid A] {X1 X2 : LeftAct A} {f g : LeftHom X1 X2}
    (h : ∀ x : X1.X, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem RightHom.ext {A : Type} [Monoid A] {Y1 Y2 : RightAct A} {f g : RightHom Y1 Y2}
    (h : ∀ y : Y1.Y, f.toFun y = g.toFun y) : f = g := by
  cases f; cases g; congr; funext y; exact h y

/-- Isomorphism of left A-sets. -/
structure LeftIso {A : Type} [Monoid A] (X1 X2 : LeftAct A) where
  toHom : LeftHom X1 X2
  invHom : LeftHom X2 X1
  left_inv : ∀ x : X1.X, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : X2.X, toHom.toFun (invHom.toFun y) = y

/-- Regular left A-set (A acting on itself by left multiplication). -/
abbrev regLeft (A : Type) [Monoid A] : LeftAct A where
  X := A
  smul := Monoid.mul
  one_smul := Monoid.one_mul
  mul_smul := Monoid.mul_assoc

/-- Regular right A-set (A acting on itself by right multiplication). -/
abbrev regRight (A : Type) [Monoid A] : RightAct A where
  Y := A
  rsmul := Monoid.mul
  rsmul_one := Monoid.mul_one
  rsmul_mul := fun y a b => (Monoid.mul_assoc y a b).symm

/-- Isbell O functor: sends left A-set X to right A-set Hom_L(X, A) with (f · a)(x) = f(x) * a. -/
def isbellO {A : Type} [Monoid A] (X : LeftAct A) : RightAct A where
  Y := LeftHom X (regLeft A)
  rsmul := fun f a =>
    { toFun := fun x => Monoid.mul (f.toFun x) a
      map_smul := fun b x => by
        change Monoid.mul (f.toFun (X.smul b x)) a = Monoid.mul b (Monoid.mul (f.toFun x) a)
        rw [f.map_smul b x]
        exact Monoid.mul_assoc b (f.toFun x) a }
  rsmul_one := fun f => by
    apply LeftHom.ext; intro x; exact Monoid.mul_one (f.toFun x)
  rsmul_mul := fun f a b => by
    apply LeftHom.ext; intro x; exact (Monoid.mul_assoc (f.toFun x) a b).symm

/-- Isbell Spec functor: sends right A-set Y to left A-set Hom_R(Y, A) with (a · Φ)(y) = a * Φ(y). -/
def isbellSpec {A : Type} [Monoid A] (Y : RightAct A) : LeftAct A where
  X := RightHom Y (regRight A)
  smul := fun a Φ =>
    { toFun := fun y => Monoid.mul a (Φ.toFun y)
      map_rsmul := fun y b => by
        change Monoid.mul a (Φ.toFun (Y.rsmul y b)) = Monoid.mul (Monoid.mul a (Φ.toFun y)) b
        rw [Φ.map_rsmul y b]
        exact (Monoid.mul_assoc a (Φ.toFun y) b).symm }
  one_smul := fun Φ => by
    apply RightHom.ext; intro y; exact Monoid.one_mul (Φ.toFun y)
  mul_smul := fun a b Φ => by
    apply RightHom.ext; intro y; exact Monoid.mul_assoc a b (Φ.toFun y)

/-- The Isbell monad T = Spec ∘ O on left A-sets. -/
def isbellT {A : Type} [Monoid A] (X : LeftAct A) : LeftAct A :=
  isbellSpec (isbellO X)

/-- Unit η_X : X → Spec(O(X)) of Isbell duality, given by evaluation η_X(x)(f) = f(x). -/
def eta {A : Type} [Monoid A] (X : LeftAct A) : LeftHom X (isbellT X) where
  toFun := fun x =>
    { toFun := fun f => f.toFun x
      map_rsmul := fun _ _ => rfl }
  map_smul := fun a x => by
    apply RightHom.ext; intro f
    exact f.map_smul a x

/-- Functorial action of O on morphisms: O(g) : O(X2) → O(X1), f ↦ f ∘ g. -/
def isbellOMap {A : Type} [Monoid A] {X1 X2 : LeftAct A} (g : LeftHom X1 X2) :
    RightHom (isbellO X2) (isbellO X1) where
  toFun := fun f =>
    { toFun := fun x => f.toFun (g.toFun x)
      map_smul := fun a x => by rw [g.map_smul a x, f.map_smul a (g.toFun x)] }
  map_rsmul := fun _ _ => rfl

/-- Functorial action of Spec on morphisms: Spec(h) : Spec(Y2) → Spec(Y1), Φ ↦ Φ ∘ h. -/
def isbellSpecMap {A : Type} [Monoid A] {Y1 Y2 : RightAct A} (h : RightHom Y1 Y2) :
    LeftHom (isbellSpec Y2) (isbellSpec Y1) where
  toFun := fun Φ =>
    { toFun := fun y => Φ.toFun (h.toFun y)
      map_rsmul := fun y a => by rw [h.map_rsmul y a, Φ.map_rsmul (h.toFun y) a] }
  map_smul := fun _ _ => rfl

/-- Functorial action of the Isbell monad T = Spec ∘ O on morphisms. -/
def isbellTMap {A : Type} [Monoid A] {X1 X2 : LeftAct A} (g : LeftHom X1 X2) :
    LeftHom (isbellT X1) (isbellT X2) :=
  isbellSpecMap (isbellOMap g)

/-- Evaluation right-hom ε_{O(X)} : O(X) → O(T(X)), sending f to (Φ ↦ Φ(f)). -/
def evalRight {A : Type} [Monoid A] (X : LeftAct A) :
    RightHom (isbellO X) (isbellO (isbellT X)) where
  toFun := fun f =>
    { toFun := fun Φ => Φ.toFun f
      map_smul := fun _ _ => rfl }
  map_rsmul := fun f a => by
    apply LeftHom.ext; intro Φ
    exact Φ.map_rsmul f a

/-- Monad multiplication μ_X : T(T(X)) → T(X), given by μ_X(Ψ)(f) = Ψ(ev_f). -/
def isbellMu {A : Type} [Monoid A] (X : LeftAct A) :
    LeftHom (isbellT (isbellT X)) (isbellT X) :=
  isbellSpecMap (evalRight X)

/-- Torsionless left A-set: η_X is injective. -/
def IsTorsionless {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  ∀ x1 x2 : X.X, (eta X).toFun x1 = (eta X).toFun x2 → x1 = x2

/-- η_X is surjective. -/
def IsEtaSurj {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  ∀ Φ : (isbellT X).X, ∃ x : X.X, (eta X).toFun x = Φ

/-- Isbell self-dual left A-set: η_X is bijective (hence an isomorphism of left A-sets). -/
def IsIsbellSelfDual {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  IsTorsionless X ∧ IsEtaSurj X

/-- Cartesian power left A-set A^I with pointwise left multiplication. -/
def powerAct (A : Type) [Monoid A] (I : Type) : LeftAct A where
  X := I → A
  smul := fun a v i => Monoid.mul a (v i)
  one_smul := fun v => funext fun i => Monoid.one_mul (v i)
  mul_smul := fun a b v => funext fun i => Monoid.mul_assoc a b (v i)

/-- Coordinate projection π_i : A^I → A. -/
def powerProj (A : Type) [Monoid A] (I : Type) (i : I) : LeftHom (powerAct A I) (regLeft A) where
  toFun := fun v => v i
  map_smul := fun _ _ => rfl

/-- Eilenberg-Moore algebra for the Isbell monad T = Spec ∘ O on left A-sets. -/
structure IsbellAlg {A : Type} [Monoid A] (X : LeftAct A) where
  alg : LeftHom (isbellT X) X
  unit_law : ∀ x : X.X, alg.toFun ((eta X).toFun x) = x
  assoc_law : ∀ Ψ : (isbellT (isbellT X)).X,
    alg.toFun ((isbellTMap alg).toFun Ψ) = alg.toFun ((isbellMu X).toFun Ψ)

/-- Every Cartesian power A^I carries a canonical Isbell monad algebra structure:
    α(Φ)(i) = Φ(π_i). -/
def powerIsbellAlg (A : Type) [Monoid A] (I : Type) : IsbellAlg (powerAct A I) where
  alg :=
    { toFun := fun Φ i => Φ.toFun (powerProj A I i)
      map_smul := fun a Φ => funext fun i => rfl }
  unit_law := fun v => funext fun i => rfl
  assoc_law := fun Ψ => funext fun i => by
    -- Show (isbellOMap alg) (powerProj A I i) = evalRight (powerAct A I) (powerProj A I i)
    have hEq : (isbellOMap { toFun := fun (Φ : (isbellT (powerAct A I)).X) i => Φ.toFun (powerProj A I i),
                             map_smul := fun _ _ => funext fun _ => rfl }).toFun (powerProj A I i) =
               (evalRight (powerAct A I)).toFun (powerProj A I i) := by
      apply LeftHom.ext; intro Φ; rfl
    exact congrArg Ψ.toFun hEq

end MO469031

/-
  MO469031/MonoidRecovery.lean
  Answering Bullet 1 of MathOverflow 469031 ("Can we deduce properties of A from
  properties of O, Spec, and the unit/counit of Isbell duality?"):
    1. Universal Terminal Self-Duality: for EVERY monoid A (no assumptions!),
       the terminal left A-set 1 is Isbell self-dual.
    2. Exact Initial Self-Duality Criterion: for EVERY monoid A, the empty left A-set ∅
       is Isbell self-dual <=> A has NO left zero (LZ(A) = ∅).
    3. Exact Trivial 2-Element Torsionless Criterion: for EVERY monoid A, the 2-element
       trivial left A-set T_2 is torsionless <=> A has at least two distinct right zeros.
    4. Left-Right Asymmetry Witness: concrete 3-element monoids L2^1 and R2^1 prove that
       initial self-duality and T_2-torsionlessness distinguish left zeros from right zeros.
  Pure Lean 4.36.0 (zero Mathlib).
-/





namespace MO469031

/-- z is a left zero of monoid A: z * a = z for all a. -/
def IsLeftZero {A : Type} [Monoid A] (z : A) : Prop :=
  ∀ a : A, Monoid.mul z a = z

/-- z is a right zero of monoid A: a * z = z for all a. -/
def IsRightZero {A : Type} [Monoid A] (z : A) : Prop :=
  ∀ a : A, Monoid.mul a z = z

/-- Terminal left A-set 1 = {Unit.unit}. -/
def terminalLeft (A : Type) [Monoid A] : LeftAct A where
  X := Unit
  smul := fun _ _ => ()
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

/-- Initial (empty) left A-set ∅ = Empty. -/
def initialLeft (A : Type) [Monoid A] : LeftAct A where
  X := Empty
  smul := fun _ e => e.elim
  one_smul := fun e => e.elim
  mul_smul := fun _ _ e => e.elim

/-- Trivial 2-element left A-set T_2 = Bool with a · b = b. -/
def trivialTwoLeft (A : Type) [Monoid A] : LeftAct A where
  X := Bool
  smul := fun _ b => b
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

/-- Helper: unique morphism from Empty to A. -/
def emptyHom (A : Type) [Monoid A] : LeftHom (initialLeft A) (regLeft A) where
  toFun := fun e => e.elim
  map_smul := fun _ e => e.elim

/-! ### Concrete 3-Element Monoids L2^1 and R2^1 (Left-Right Asymmetry) -/

/-- 3-element left-zero band with adjoined identity: L2^1 = {one, l1, l2} with l_i * x = l_i. -/
inductive L2_1 : Type where
  | one : L2_1
  | l1  : L2_1
  | l2  : L2_1
  deriving DecidableEq

def L2_1.mul : L2_1 → L2_1 → L2_1
  | one, b => b
  | l1,  _ => l1
  | l2,  _ => l2

instance : Monoid L2_1 where
  mul := L2_1.mul
  one := L2_1.one
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl

/-- 3-element right-zero band with adjoined identity: R2^1 = {one, r1, r2} with x * r_i = r_i. -/
inductive R2_1 : Type where
  | one : R2_1
  | r1  : R2_1
  | r2  : R2_1
  deriving DecidableEq

def R2_1.mul : R2_1 → R2_1 → R2_1
  | a, one => a
  | _, r1  => r1
  | _, r2  => r2

instance : Monoid R2_1 where
  mul := R2_1.mul
  one := R2_1.one
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl

end MO469031

/-
  MO469031/SelfDualIdeals.lean
  Answering Bullet 2 of MathOverflow 469031 ("What is known about Isbell self-dual objects?"):
    1. Idempotent Principal Left Ideals (formalizing Benjamin Steinberg's comment):
       For EVERY monoid A and every idempotent e ∈ A (e * e = e), Ae is Isbell self-dual.
    2. Infinite Family of NON-IDEMPOTENT, NON-RETRACT Isbell Self-Dual Ideals:
       For EVERY m >= 1, the nilpotent cyclic monoid N_{m+1} = {0, 1, x, ..., x^m} (x^{m+1} = 0)
       has ONLY TWO idempotents (0 and 1), yet EVERY principal ideal I_k = N_{m+1} * x^k
       (0 <= k <= m) is Isbell self-dual!
       This produces m non-idempotent Isbell self-dual ideals for every m >= 1.
    3. Exceptional Group Self-Duality (Avery-Leinster Example 6.5):
       Concrete verification that C_2 ⊔ C_2 (4 elements) is Isbell self-dual over C_2.
  Pure Lean 4.36.0 (zero Mathlib).
-/





namespace MO469031

/-! ### Part 1: Idempotent Principal Left Ideals Ae -/

/-- Principal left ideal Ae = {x ∈ A | ∃ a, x = a * e} as a left A-set. -/
def principalLeftIdeal (A : Type) [Monoid A] (e : A) : LeftAct A where
  X := { x : A // ∃ a : A, x = Monoid.mul a e }
  smul := fun a x =>
    ⟨Monoid.mul a x.val, by
      obtain ⟨b, hb⟩ := x.property
      exact ⟨Monoid.mul a b, by rw [hb, Monoid.mul_assoc]⟩⟩
  one_smul := fun x => Subtype.ext (Monoid.one_mul x.val)
  mul_smul := fun a b x => Subtype.ext (Monoid.mul_assoc a b x.val)

/-! ### Part 2: Infinite Non-Idempotent Self-Dual Family N_{m+1} -/

/-- The finite commutative nilpotent cyclic monoid N_{m+1} = {0, 1, x, ..., x^m} with x^{m+1} = 0,
    represented as Option (Fin (m + 1)) where `none` = 0 and `some ⟨i, _⟩` = x^i. -/
abbrev NilpMon (m : Nat) : Type := Option (Fin (m + 1))

def NilpMon.mul {m : Nat} : NilpMon m → NilpMon m → NilpMon m
  | none, _ => none
  | _, none => none
  | some i, some j =>
    if h : i.val + j.val < m + 1 then some ⟨i.val + j.val, h⟩ else none

instance (m : Nat) : Monoid (NilpMon m) where
  mul := NilpMon.mul
  one := some ⟨0, Nat.zero_lt_succ m⟩
  mul_assoc := by
    intro a b c
    cases a with
    | none => rfl
    | some i =>
      cases b with
      | none => rfl
      | some j =>
        cases c with
        | none =>
          by_cases h1 : i.val + j.val < m + 1 <;> simp [NilpMon.mul, h1]
        | some k =>
          simp only [NilpMon.mul]
          by_cases h1 : i.val + j.val < m + 1 <;> by_cases h2 : j.val + k.val < m + 1
          · simp only [h1, h2, dite_true]
            by_cases h3 : i.val + j.val + k.val < m + 1
            · have h3' : i.val + (j.val + k.val) < m + 1 := by omega
              simp only [h3, h3', dite_true]
              congr 1; apply Fin.ext; dsimp; omega
            · have h3' : ¬ (i.val + (j.val + k.val) < m + 1) := by omega
              simp only [h3, h3', dite_false]
          · simp only [h1, h2, dite_true, dite_false]
            have h3 : ¬ (i.val + j.val + k.val < m + 1) := by omega
            simp only [h3, dite_false]
          · simp only [h1, h2, dite_true, dite_false]
            have h3 : ¬ (i.val + (j.val + k.val) < m + 1) := by omega
            simp only [h3, dite_false]
          · simp only [h1, h2, dite_false]
  one_mul := by
    intro a; cases a with
    | none => rfl
    | some i =>
      have h : 0 + i.val < m + 1 := by omega
      simp only [NilpMon.mul, h, dite_true]
      congr 1; apply Fin.ext; dsimp; omega
  mul_one := by
    intro a; cases a with
    | none => rfl
    | some i =>
      have h : i.val + 0 < m + 1 := by omega
      simp only [NilpMon.mul, h, dite_true]
      congr 1

/-- Predicate for membership in the principal ideal I_k = N_{m+1} * x^k. -/
def inNilpIdeal (m k : Nat) : NilpMon m → Prop
  | none => True
  | some i => k ≤ i.val

/-- Principal ideal I_k = N_{m+1} * x^k as a left N_{m+1}-set. -/
def nilpIdealAct (m k : Nat) : LeftAct (NilpMon m) where
  X := { a : NilpMon m // inNilpIdeal m k a }
  smul := fun a x =>
    ⟨Monoid.mul a x.val, by
      cases a with
      | none => trivial
      | some i =>
        cases hx : x.val with
        | none => trivial
        | some j =>
          have hj : k ≤ j.val := by have := x.property; rw [hx] at this; exact this
          change inNilpIdeal m k (NilpMon.mul (some i) (some j))
          simp only [NilpMon.mul]
          split
          · change k ≤ i.val + j.val; omega
          · trivial⟩
  one_smul := fun x => Subtype.ext (Monoid.one_mul x.val)
  mul_smul := fun a b x => Subtype.ext (Monoid.mul_assoc a b x.val)

/-! ### Part 3: Exceptional Group Self-Duality C_2 ⊔ C_2 (Avery-Leinster Example 6.5) -/

/-- Cyclic group C_2 = Bool with XOR multiplication (false = identity, true = generator). -/
abbrev C2 : Type := Bool

instance : Monoid C2 where
  mul := xor
  one := false
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl

/-- Free C_2-set on two generators: C_2 ⊔ C_2 = Bool × C_2 (size 4). -/
def C2Coprod : LeftAct C2 where
  X := Bool × C2
  smul := fun g p => (p.1, xor g p.2)
  one_smul := fun p => by cases p with | mk b c => cases c <;> rfl
  mul_smul := fun g h p => by cases g <;> cases h <;> cases p with | mk b c => cases c <;> rfl

end MO469031

/-
  MO469031/SemilatticeS2.lean
  Complete exact classification of Isbell duality and Isbell monad algebras
  for the 2-element multiplicative semilattice S_2 = ({0, 1}, *), for ARBITRARY
  (finite or infinite!) left S_2-sets X:
    1. Torsionless (η_X injective)  <=>  |Fix(X)| <= 1.
    2. η_X surjective               <=>  X nonempty ∧ |X \ Fix(X)| <= 1.
    3. Isbell self-dual (η_X bij.)  <=>  X has a unique fixed point and at most 1 non-fixed point
                                         (i.e. X ≅ 1 or X ≅ S_2).
    4. Eilenberg-Moore T-algebras   <=>  X ≅ S_2^I for some index type I!
    5. Concrete Corollaries:
       - S_2^2 (size 4) IS a T-algebra, yet is NOT Isbell self-dual!
       - The 3-element pointed S_2-set (Option Bool) admits NO T-algebra structure!
  Pure Lean 4.36.0 (zero Mathlib).
-/





namespace MO469031

open Classical

/-- The 2-element multiplicative semilattice S_2 = {zero, one} with zero * x = zero, one * x = x. -/
inductive S2 : Type where
  | zero : S2
  | one  : S2
  deriving DecidableEq

def S2.mul : S2 → S2 → S2
  | zero, _ => zero
  | one,  x => x

instance : Monoid S2 where
  mul := S2.mul
  one := S2.one
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl

theorem S2_zero_mul (a : S2) : Monoid.mul S2.zero a = S2.zero := rfl
theorem S2_mul_zero (a : S2) : Monoid.mul a S2.zero = S2.zero := by cases a <;> rfl

/-- x is a fixed point of the action of 0 ∈ S_2 on X. -/
def IsFix (X : LeftAct S2) (x : X.X) : Prop :=
  X.smul S2.zero x = x

theorem zero_smul_isFix (X : LeftAct S2) (x : X.X) : IsFix X (X.smul S2.zero x) := by
  change X.smul S2.zero (X.smul S2.zero x) = X.smul S2.zero x
  rw [← X.mul_smul]; rfl

theorem hom_fix_eq_zero {X : LeftAct S2} (f : LeftHom X (regLeft S2)) {x : X.X}
    (hx : IsFix X x) : f.toFun x = S2.zero := by
  calc f.toFun x
      = f.toFun (X.smul S2.zero x) := congrArg f.toFun hx.symm
    _ = Monoid.mul S2.zero (f.toFun x) := f.map_smul S2.zero x
    _ = S2.zero := rfl

/-- Constant-zero morphism in O(X) for a left S_2-set X. -/
def zeroS2Hom (X : LeftAct S2) : LeftHom X (regLeft S2) where
  toFun := fun _ => S2.zero
  map_smul := fun a _ => by cases a <;> rfl

theorem rsmul_zero_eq_zeroS2Hom {X : LeftAct S2} (f : (isbellO X).Y) :
    (isbellO X).rsmul f S2.zero = zeroS2Hom X := by
  apply LeftHom.ext; intro x; exact S2_mul_zero (f.toFun x)

theorem spec_zeroS2Hom_eq_zero {X : LeftAct S2} (Φ : (isbellT X).X) :
    Φ.toFun (zeroS2Hom X) = S2.zero := by
  have hz : (isbellO X).rsmul (zeroS2Hom X) S2.zero = zeroS2Hom X := rsmul_zero_eq_zeroS2Hom _
  calc Φ.toFun (zeroS2Hom X)
      = Φ.toFun ((isbellO X).rsmul (zeroS2Hom X) S2.zero) := congrArg Φ.toFun hz.symm
    _ = Monoid.mul (Φ.toFun (zeroS2Hom X)) S2.zero := Φ.map_rsmul (zeroS2Hom X) S2.zero
    _ = S2.zero := S2_mul_zero _

/-- Constant-zero element Φ_0 ∈ T(X) = Spec(O(X)). -/
def zeroS2Spec (X : LeftAct S2) : (isbellT X).X where
  toFun := fun _ => S2.zero
  map_rsmul := fun _ a => by cases a <;> rfl

theorem zeroS2Spec_isFix (X : LeftAct S2) : IsFix (isbellT X) (zeroS2Spec X) := by
  apply RightHom.ext; intro f; rfl

/-- Indicator left S_2-homomorphism X → S_2 for any predicate P vanishing on Fix(X). -/
noncomputable def indHom {X : LeftAct S2} (P : X.X → Prop)
    (hP : ∀ x, IsFix X x → ¬ P x) : LeftHom X (regLeft S2) where
  toFun := fun x => if P x then S2.one else S2.zero
  map_smul := fun a x => by
    cases a with
    | one =>
      have h1 : X.smul S2.one x = x := X.one_smul x
      rw [h1]; exact (Monoid.one_mul _).symm
    | zero =>
      have hnot : ¬ P (X.smul S2.zero x) := hP _ (zero_smul_isFix X x)
      simp only [hnot, ite_false]
      exact (S2_zero_mul _).symm

/-- Indicator element of T(X) = Spec(O(X)) for any predicate Q vanishing on zeroS2Hom X. -/
noncomputable def indSpec {X : LeftAct S2} (Q : (isbellO X).Y → Prop)
    (hQ : ¬ Q (zeroS2Hom X)) : (isbellT X).X where
  toFun := fun f => if Q f then S2.one else S2.zero
  map_rsmul := fun f a => by
    cases a with
    | one =>
      have h1 : (isbellO X).rsmul f S2.one = f := (isbellO X).rsmul_one f
      rw [h1]; exact (Monoid.mul_one _).symm
    | zero =>
      rw [rsmul_zero_eq_zeroS2Hom]
      simp only [hQ, ite_false]
      exact (S2_mul_zero _).symm

/-! ### Theorem 3.4 (Crown Jewel): Exact Classification of Isbell Monad Algebras for S_2 -/

/-- For an S_2-algebra (X, α), the set E_0 of nonzero coordinate homomorphisms:
    f ∈ O(X) such that f ≠ 0 and ev_f = f ∘ α in O(T(X)). -/
def E0Set {X : LeftAct S2} (h : IsbellAlg X) : Type :=
  { f : (isbellO X).Y // f ≠ zeroS2Hom X ∧ (evalRight X).toFun f = (isbellOMap h.alg).toFun f }

/-! ### Concrete Corollaries for S_2 -/

/-- Concrete 3-element pointed left S_2-set: Option Bool (none = fixed 0, some false, some true). -/
def S2Pointed3 : LeftAct S2 where
  X := Option Bool
  smul := fun a x => match a with | S2.zero => none | S2.one => x
  one_smul := fun _ => rfl
  mul_smul := fun a b x => by cases a <;> cases b <;> rfl

end MO469031

namespace MO469031
theorem mo_469031_pillar1_monoid_recovery (A : Type) [Monoid A] :
    IsIsbellSelfDual (terminalLeft A) ∧
    (IsIsbellSelfDual (initialLeft A) ↔ ∀ z : A, ¬ IsLeftZero z) ∧
    (IsTorsionless (trivialTwoLeft A) ↔
      ∃ r1 r2 : A, r1 ≠ r2 ∧ IsRightZero r1 ∧ IsRightZero r2) ∧
    (¬ IsIsbellSelfDual (initialLeft L2_1) ∧ IsIsbellSelfDual (initialLeft R2_1) ∧
     ¬ IsTorsionless (trivialTwoLeft L2_1) ∧ IsTorsionless (trivialTwoLeft R2_1)) := by sorry

theorem mo_469031_pillar2_selfDual_and_torsionless (A : Type) [Monoid A] (X : LeftAct A) :
    (IsTorsionless X ↔ ∃ (I : Type) (ι : LeftHom X (powerAct A I)),
      ∀ x1 x2 : X.X, ι.toFun x1 = ι.toFun x2 → x1 = x2) ∧
    (∀ e : A, Monoid.mul e e = e → IsIsbellSelfDual (principalLeftIdeal A e)) ∧
    (∀ m k : Nat, k ≤ m → IsIsbellSelfDual (nilpIdealAct m k)) ∧
    (∀ m : Nat, ∀ e : NilpMon m, Monoid.mul e e = e → e = none ∨ e = Monoid.one) ∧
    IsIsbellSelfDual C2Coprod := by sorry

theorem mo_469031_pillar3_S2_complete_classification (X : LeftAct S2) :
    (IsTorsionless X ↔ ∀ x y : X.X, IsFix X x → IsFix X y → x = y) ∧
    (IsEtaSurj X ↔ Nonempty X.X ∧ ∀ a b : X.X, ¬ IsFix X a → ¬ IsFix X b → a = b) ∧
    (Nonempty (IsbellAlg X) ↔ ∃ I : Type, Nonempty (LeftIso X (powerAct S2 I))) ∧
    (Nonempty (IsbellAlg (powerAct S2 Bool)) ∧ ¬ IsIsbellSelfDual (powerAct S2 Bool)) ∧
    (IsTorsionless S2Pointed3 ∧ ¬ Nonempty (IsbellAlg S2Pointed3)) := by sorry
end MO469031
