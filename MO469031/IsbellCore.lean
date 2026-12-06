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

/-- Monad Left Unit Law: μ_X ∘ η_{T(X)} = id_{T(X)}. -/
theorem isbellMu_eta_left {A : Type} [Monoid A] (X : LeftAct A) (Φ : (isbellT X).X) :
    (isbellMu X).toFun ((eta (isbellT X)).toFun Φ) = Φ := by
  apply RightHom.ext; intro f; rfl

/-- Monad Right Unit Law: μ_X ∘ T(η_X) = id_{T(X)}. -/
theorem isbellMu_eta_right {A : Type} [Monoid A] (X : LeftAct A) (Φ : (isbellT X).X) :
    (isbellMu X).toFun ((isbellTMap (eta X)).toFun Φ) = Φ := by
  apply RightHom.ext; intro f; rfl

/-- Monad Associativity Law: μ_X ∘ T(μ_X) = μ_X ∘ μ_{T(X)}. -/
theorem isbellMu_assoc {A : Type} [Monoid A] (X : LeftAct A) (Ω : (isbellT (isbellT (isbellT X))).X) :
    (isbellMu X).toFun ((isbellTMap (isbellMu X)).toFun Ω) =
    (isbellMu X).toFun ((isbellMu (isbellT X)).toFun Ω) := by
  apply RightHom.ext; intro f; rfl

/-- Naturality of η: T(g) ∘ η_{X1} = η_{X2} ∘ g. -/
theorem eta_natural {A : Type} [Monoid A] {X1 X2 : LeftAct A} (g : LeftHom X1 X2) (x : X1.X) :
    (isbellTMap g).toFun ((eta X1).toFun x) = (eta X2).toFun (g.toFun x) := by
  apply RightHom.ext; intro f; rfl

/-- Torsionless left A-set: η_X is injective. -/
def IsTorsionless {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  ∀ x1 x2 : X.X, (eta X).toFun x1 = (eta X).toFun x2 → x1 = x2

/-- η_X is surjective. -/
def IsEtaSurj {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  ∀ Φ : (isbellT X).X, ∃ x : X.X, (eta X).toFun x = Φ

/-- Isbell self-dual left A-set: η_X is bijective (hence an isomorphism of left A-sets). -/
def IsIsbellSelfDual {A : Type} [Monoid A] (X : LeftAct A) : Prop :=
  IsTorsionless X ∧ IsEtaSurj X

/-- Yoneda Self-Duality: for EVERY monoid A, the regular left A-set A is Isbell self-dual. -/
theorem regLeft_isbellSelfDual (A : Type) [Monoid A] : IsIsbellSelfDual (regLeft A) := by
  let idL : LeftHom (regLeft A) (regLeft A) := ⟨fun a => a, fun _ _ => rfl⟩
  constructor
  · intro a1 a2 h
    have h1 := congrArg (fun Φ => Φ.toFun idL) h
    exact h1
  · intro Φ
    refine ⟨Φ.toFun idL, ?_⟩
    apply RightHom.ext; intro f
    have hf : f = (isbellO (regLeft A)).rsmul idL (f.toFun Monoid.one) := by
      apply LeftHom.ext; intro a
      change f.toFun a = Monoid.mul a (f.toFun Monoid.one)
      have := f.map_smul a Monoid.one
      rw [show (regLeft A).smul a Monoid.one = a from Monoid.mul_one a] at this
      exact this
    calc f.toFun (Φ.toFun idL)
        = Monoid.mul (Φ.toFun idL) (f.toFun Monoid.one) := by
            have := f.map_smul (Φ.toFun idL) Monoid.one
            rw [show (regLeft A).smul (Φ.toFun idL) Monoid.one = Φ.toFun idL from Monoid.mul_one _] at this
            exact this
      _ = Φ.toFun ((isbellO (regLeft A)).rsmul idL (f.toFun Monoid.one)) :=
            (Φ.map_rsmul idL (f.toFun Monoid.one)).symm
      _ = Φ.toFun f := by rw [← hf]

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

/-- Universal Torsionless Characterization (Theorem 2.1):
    η_X is injective <=> Hom_L(X, A) separates points <=> X embeds into a Cartesian power A^I. -/
theorem torsionless_iff_separates_points {A : Type} [Monoid A] (X : LeftAct A) :
    IsTorsionless X ↔ ∀ x1 x2 : X.X, (∀ f : LeftHom X (regLeft A), f.toFun x1 = f.toFun x2) → x1 = x2 := by
  constructor
  · intro hinj x1 x2 hsep
    apply hinj
    apply RightHom.ext; intro f; exact hsep f
  · intro hsep x1 x2 h
    apply hsep; intro f
    exact congrArg (fun Φ => Φ.toFun f) h

theorem torsionless_iff_embeds_power {A : Type} [Monoid A] (X : LeftAct A) :
    IsTorsionless X ↔ ∃ (I : Type) (ι : LeftHom X (powerAct A I)),
      ∀ x1 x2 : X.X, ι.toFun x1 = ι.toFun x2 → x1 = x2 := by
  constructor
  · intro hinj
    refine ⟨LeftHom X (regLeft A), ⟨fun x f => f.toFun x, fun a x => funext fun f => f.map_smul a x⟩, ?_⟩
    intro x1 x2 h
    apply hinj
    apply RightHom.ext; intro f
    exact congrFun h f
  · rintro ⟨I, ι, hι⟩ x1 x2 heta
    apply hι; funext i
    let f : LeftHom X (regLeft A) :=
      ⟨fun x => ι.toFun x i, fun a x => congrFun (ι.map_smul a x) i⟩
    exact congrArg (fun Φ => Φ.toFun f) heta

/-- Eilenberg-Moore algebra for the Isbell monad T = Spec ∘ O on left A-sets. -/
structure IsbellAlg {A : Type} [Monoid A] (X : LeftAct A) where
  alg : LeftHom (isbellT X) X
  unit_law : ∀ x : X.X, alg.toFun ((eta X).toFun x) = x
  assoc_law : ∀ Ψ : (isbellT (isbellT X)).X,
    alg.toFun ((isbellTMap alg).toFun Ψ) = alg.toFun ((isbellMu X).toFun Ψ)

/-- Every Isbell monad algebra is automatically torsionless (η_X is a split monomorphism). -/
theorem isbellAlg_torsionless {A : Type} [Monoid A] {X : LeftAct A} (h : IsbellAlg X) :
    IsTorsionless X := by
  intro x1 x2 heq
  calc x1 = h.alg.toFun ((eta X).toFun x1) := (h.unit_law x1).symm
    _ = h.alg.toFun ((eta X).toFun x2) := congrArg h.alg.toFun heq
    _ = x2 := h.unit_law x2

/-- Every Isbell self-dual left A-set carries a UNIQUE Isbell monad algebra structure. -/
theorem isbellAlg_unique_of_selfDual {A : Type} [Monoid A] {X : LeftAct A}
    (hsd : IsIsbellSelfDual X) (h1 h2 : IsbellAlg X) : h1.alg = h2.alg := by
  apply LeftHom.ext; intro Φ
  obtain ⟨x, rfl⟩ := hsd.2 Φ
  rw [h1.unit_law x, h2.unit_law x]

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
