module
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

public import MO469031.IsbellCore

@[expose] public section

namespace MO469031

/-- z is a left zero of monoid A: z * a = z for all a. -/
def IsLeftZero {A : Type} [Monoid A] (z : A) : Prop :=
  ∀ a : A, Monoid.mul z a = z

/-- z is a right zero of monoid A: a * z = z for all a. -/
def IsRightZero {A : Type} [Monoid A] (z : A) : Prop :=
  ∀ a : A, Monoid.mul a z = z

/-- If a monoid has both a left zero and a right zero, they must be equal (unique two-sided zero). -/
theorem leftZero_eq_rightZero {A : Type} [Monoid A] {l r : A}
    (hl : IsLeftZero l) (hr : IsRightZero r) : l = r :=
  (hl r).symm.trans (hr l)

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

/-- Theorem 1.1 (Universal Terminal Self-Duality):
    For EVERY monoid A, the terminal left A-set 1 is ALWAYS Isbell self-dual! -/
theorem terminal_isbellSelfDual (A : Type) [Monoid A] : IsIsbellSelfDual (terminalLeft A) := by
  constructor
  · intro x1 x2 _; cases x1; cases x2; rfl
  · intro Φ
    refine ⟨(), ?_⟩
    apply RightHom.ext; intro f
    have hrz : IsRightZero (f.toFun ()) := fun a => (f.map_smul a ()).symm
    have hmul : (isbellO (terminalLeft A)).rsmul f (f.toFun ()) = f := by
      apply LeftHom.ext; intro u; cases u
      exact hrz (f.toFun ())
    calc ((eta (terminalLeft A)).toFun ()).toFun f
        = f.toFun () := rfl
      _ = Monoid.mul (Φ.toFun f) (f.toFun ()) := (hrz (Φ.toFun f)).symm
      _ = Φ.toFun ((isbellO (terminalLeft A)).rsmul f (f.toFun ())) :=
            (Φ.map_rsmul f (f.toFun ())).symm
      _ = Φ.toFun f := by rw [hmul]

/-- Helper: unique morphism from Empty to A. -/
def emptyHom (A : Type) [Monoid A] : LeftHom (initialLeft A) (regLeft A) where
  toFun := fun e => e.elim
  map_smul := fun _ e => e.elim

/-- Theorem 1.2 (Exact Characterization of Initial Self-Duality):
    For EVERY monoid A, ∅ is Isbell self-dual <=> A has NO left zero! -/
theorem initial_isbellSelfDual_iff_no_leftZero (A : Type) [Monoid A] :
    IsIsbellSelfDual (initialLeft A) ↔ ∀ z : A, ¬ IsLeftZero z := by
  constructor
  · intro hsd z hz
    let Φ : (isbellT (initialLeft A)).X :=
      { toFun := fun _ => z
        map_rsmul := fun _ a => (hz a).symm }
    obtain ⟨e, _⟩ := hsd.2 Φ
    exact e.elim
  · intro hno
    constructor
    · intro e _ _; exact e.elim
    · intro Φ
      have hlz : IsLeftZero (Φ.toFun (emptyHom A)) := by
        intro a
        have heq : (isbellO (initialLeft A)).rsmul (emptyHom A) a = emptyHom A := by
          apply LeftHom.ext; intro e; exact e.elim
        calc Monoid.mul (Φ.toFun (emptyHom A)) a
            = Φ.toFun ((isbellO (initialLeft A)).rsmul (emptyHom A) a) :=
                (Φ.map_rsmul (emptyHom A) a).symm
          _ = Φ.toFun (emptyHom A) := by rw [heq]
      exact False.elim (hno (Φ.toFun (emptyHom A)) hlz)

/-- Theorem 1.3 (Exact Characterization of T_2 Torsionlessness):
    For EVERY monoid A, the 2-element trivial left A-set T_2 is torsionless
    <=> A has at least two distinct right zeros! -/
theorem trivialTwo_torsionless_iff_two_rightZeros (A : Type) [Monoid A] :
    IsTorsionless (trivialTwoLeft A) ↔
    ∃ r1 r2 : A, r1 ≠ r2 ∧ IsRightZero r1 ∧ IsRightZero r2 := by
  constructor
  · intro hinj
    have hsep := (torsionless_iff_separates_points (trivialTwoLeft A)).mp hinj
    by_cases h : ∃ f : LeftHom (trivialTwoLeft A) (regLeft A), f.toFun false ≠ f.toFun true
    · obtain ⟨f, hf⟩ := h
      exact ⟨f.toFun false, f.toFun true, hf,
             fun a => (f.map_smul a false).symm,
             fun a => (f.map_smul a true).symm⟩
    · exfalso
      have hfalse_eq_true : (false : (trivialTwoLeft A).X) = true := by
        apply hsep; intro f
        by_cases hft : f.toFun false = f.toFun true
        · exact hft
        · exact False.elim (h ⟨f, hft⟩)
      cases hfalse_eq_true
  · rintro ⟨r1, r2, hne, hr1, hr2⟩
    rw [torsionless_iff_separates_points]
    intro b1 b2 hall
    let f : LeftHom (trivialTwoLeft A) (regLeft A) :=
      { toFun := fun b => match b with | true => r2 | false => r1
        map_smul := fun a b => by
          cases b
          · exact (hr1 a).symm
          · exact (hr2 a).symm }
    have hf := hall f
    cases b1 <;> cases b2
    · rfl
    · exact False.elim (hne hf)
    · exact False.elim (hne hf.symm)
    · rfl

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

/-- Left-Right Asymmetry Theorem:
    L2^1 and R2^1 are opposite monoids, yet their left Isbell dualities behave oppositely:
    - ∅ is NOT self-dual over L2^1, but IS self-dual over R2^1;
    - T_2 is NOT torsionless over L2^1, but IS torsionless over R2^1! -/
theorem L2_R2_asymmetry :
    ¬ IsIsbellSelfDual (initialLeft L2_1) ∧
    IsIsbellSelfDual (initialLeft R2_1) ∧
    ¬ IsTorsionless (trivialTwoLeft L2_1) ∧
    IsTorsionless (trivialTwoLeft R2_1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [initial_isbellSelfDual_iff_no_leftZero]
    intro h; exact h L2_1.l1 (fun a => by cases a <;> rfl)
  · rw [initial_isbellSelfDual_iff_no_leftZero]
    intro z hz
    cases z
    · have := hz R2_1.r1; cases this
    · have := hz R2_1.r2; cases this
    · have := hz R2_1.r1; cases this
  · rw [trivialTwo_torsionless_iff_two_rightZeros]
    rintro ⟨r1, r2, _, hr1, _⟩
    cases r1
    · have := hr1 L2_1.l1; cases this
    · have := hr1 L2_1.l2; cases this
    · have := hr1 L2_1.l1; cases this
  · rw [trivialTwo_torsionless_iff_two_rightZeros]
    exact ⟨R2_1.r1, R2_1.r2, by decide, fun a => by cases a <;> rfl, fun a => by cases a <;> rfl⟩

end MO469031
