module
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

public import MO469031.IsbellCore

@[expose] public section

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

/-- Theorem 3.1 (Exact Torsionless Criterion for S_2):
    A left S_2-set X is torsionless (η_X injective) <=> X has at most ONE fixed point! -/
theorem S2_torsionless_iff (X : LeftAct S2) :
    IsTorsionless X ↔ ∀ x y : X.X, IsFix X x → IsFix X y → x = y := by
  rw [torsionless_iff_separates_points]
  constructor
  · intro hsep x y hx hy
    apply hsep; intro f
    rw [hom_fix_eq_zero f hx, hom_fix_eq_zero f hy]
  · intro hfix x y hall
    by_cases hx : IsFix X x
    · by_cases hy : IsFix X y
      · exact hfix x y hx hy
      · let fy := indHom (X := X) (fun z => z = y) (fun z hz hzy => hy (hzy ▸ hz))
        have h := hall fy
        have hfx : fy.toFun x = S2.zero := hom_fix_eq_zero fy hx
        have hfy : fy.toFun y = S2.one := by simp [fy, indHom]
        rw [hfx, hfy] at h; cases h
    · let fx := indHom (X := X) (fun z => z = x) (fun z hz hzx => hx (hzx ▸ hz))
      have h := hall fx
      have hfx : fx.toFun x = S2.one := by simp [fx, indHom]
      rw [hfx] at h
      simp only [fx, indHom] at h
      by_cases hyx : y = x
      · exact hyx.symm
      · simp [hyx] at h

/-- Theorem 3.2 (Exact Surjectivity Criterion for S_2):
    η_X is surjective <=> X is nonempty AND X has at most ONE non-fixed point! -/
theorem S2_etaSurj_iff (X : LeftAct S2) :
    IsEtaSurj X ↔ Nonempty X.X ∧ ∀ a b : X.X, ¬ IsFix X a → ¬ IsFix X b → a = b := by
  constructor
  · intro hsurj
    constructor
    · obtain ⟨x, _⟩ := hsurj (zeroS2Spec X)
      exact ⟨x⟩
    · intro a b ha hb
      exact Classical.byContradiction fun hab => by
        let fa := indHom (X := X) (fun z => z = a) (fun z hz hza => ha (hza ▸ hz))
        let fb := indHom (X := X) (fun z => z = b) (fun z hz hzb => hb (hzb ▸ hz))
        have hfa_ne : fa ≠ zeroS2Hom X := by
          intro h; have := congrArg (fun f => f.toFun a) h; simp [fa, indHom, zeroS2Hom] at this
        have hfb_ne : fb ≠ zeroS2Hom X := by
          intro h; have := congrArg (fun f => f.toFun b) h; simp [fb, indHom, zeroS2Hom] at this
        let Φ := indSpec (X := X) (fun f => f = fa ∨ f = fb)
                   (by rintro (h | h); exact hfa_ne h.symm; exact hfb_ne h.symm)
        obtain ⟨x, hx⟩ := hsurj Φ
        have h1 : fa.toFun x = S2.one := by
          have := congrArg (fun Ψ => Ψ.toFun fa) hx
          simp only [eta, Φ, indSpec] at this
          split at this
          · exact this
          · exfalso; rename_i hneg; exact hneg (Or.inl rfl)
        have h2 : fb.toFun x = S2.one := by
          have := congrArg (fun Ψ => Ψ.toFun fb) hx
          simp only [eta, Φ, indSpec] at this
          split at this
          · exact this
          · exfalso; rename_i hneg; exact hneg (Or.inr rfl)
        have hxa : x = a := by
          simp only [fa, indHom] at h1
          by_cases h : x = a; exact h; simp [h] at h1
        have hxb : x = b := by
          simp only [fb, indHom] at h2
          by_cases h : x = b; exact h; simp [h] at h2
        exact hab (hxa.symm.trans hxb)
  · rintro ⟨⟨x_init⟩, hnonfix⟩ Φ
    let x0 := X.smul S2.zero x_init
    have hx0 : IsFix X x0 := zero_smul_isFix X x_init
    by_cases hex : ∃ a : X.X, ¬ IsFix X a
    · obtain ⟨a, ha⟩ := hex
      let fa := indHom (X := X) (fun z => z = a) (fun z hz hza => ha (hza ▸ hz))
      have hf_cases : ∀ f : (isbellO X).Y, f = zeroS2Hom X ∨ f = fa := by
        intro f
        cases hfa_val : f.toFun a with
        | zero =>
          left; apply LeftHom.ext; intro x
          by_cases hx : IsFix X x
          · exact hom_fix_eq_zero f hx
          · rw [hnonfix x a hx ha]; exact hfa_val
        | one =>
          right; apply LeftHom.ext; intro x
          by_cases hx : IsFix X x
          · rw [hom_fix_eq_zero f hx]
            have hxa : x ≠ a := fun h => ha (h ▸ hx)
            simp [fa, indHom, hxa]
          · rw [hnonfix x a hx ha, hfa_val]
            simp [fa, indHom]
      cases hΦa : Φ.toFun fa with
      | zero =>
        refine ⟨x0, ?_⟩
        apply RightHom.ext; intro f
        rcases hf_cases f with rfl | rfl
        · change (zeroS2Hom X).toFun x0 = Φ.toFun (zeroS2Hom X)
          rw [spec_zeroS2Hom_eq_zero Φ]; rfl
        · change fa.toFun x0 = Φ.toFun fa
          rw [hΦa]; exact hom_fix_eq_zero fa hx0
      | one =>
        refine ⟨a, ?_⟩
        apply RightHom.ext; intro f
        rcases hf_cases f with rfl | rfl
        · change (zeroS2Hom X).toFun a = Φ.toFun (zeroS2Hom X)
          rw [spec_zeroS2Hom_eq_zero Φ]; rfl
        · change fa.toFun a = Φ.toFun fa
          rw [hΦa]; simp [fa, indHom]
    · refine ⟨x0, ?_⟩
      apply RightHom.ext; intro f
      have hf0 : f = zeroS2Hom X := by
        apply LeftHom.ext; intro x
        have hx : IsFix X x := Classical.byContradiction fun hn => hex ⟨x, hn⟩
        exact hom_fix_eq_zero f hx
      rw [hf0]
      change (zeroS2Hom X).toFun x0 = Φ.toFun (zeroS2Hom X)
      rw [spec_zeroS2Hom_eq_zero Φ]; rfl

/-- Theorem 3.3 (Exact Isbell Self-Duality Criterion for S_2):
    X is Isbell self-dual <=> X has a UNIQUE fixed point and at most ONE non-fixed point! -/
theorem S2_selfDual_iff (X : LeftAct S2) :
    IsIsbellSelfDual X ↔
    (∃ x0 : X.X, IsFix X x0 ∧ ∀ x, IsFix X x → x = x0) ∧
    (∀ a b : X.X, ¬ IsFix X a → ¬ IsFix X b → a = b) := by
  unfold IsIsbellSelfDual
  rw [S2_torsionless_iff, S2_etaSurj_iff]
  constructor
  · rintro ⟨hfix, ⟨x_init⟩, hnonfix⟩
    exact ⟨⟨X.smul S2.zero x_init, zero_smul_isFix X x_init,
            fun x hx => hfix x _ hx (zero_smul_isFix X x_init)⟩, hnonfix⟩
  · rintro ⟨⟨x0, hx0, huniq⟩, hnonfix⟩
    exact ⟨fun x y hx hy => (huniq x hx).trans (huniq y hy).symm, ⟨x0⟩, hnonfix⟩

/-! ### Theorem 3.4 (Crown Jewel): Exact Classification of Isbell Monad Algebras for S_2 -/

/-- For an S_2-algebra (X, α), the set E_0 of nonzero coordinate homomorphisms:
    f ∈ O(X) such that f ≠ 0 and ev_f = f ∘ α in O(T(X)). -/
def E0Set {X : LeftAct S2} (h : IsbellAlg X) : Type :=
  { f : (isbellO X).Y // f ≠ zeroS2Hom X ∧ (evalRight X).toFun f = (isbellOMap h.alg).toFun f }

/-- Key Lemma: for any f, g ∈ O(X), if ev_f = g ∘ α then g = f! -/
private theorem evalRight_eq_comp_alg_imp {X : LeftAct S2} (h : IsbellAlg X)
    {f g : (isbellO X).Y} (heq : (evalRight X).toFun f = (isbellOMap h.alg).toFun g) :
    g = f := by
  apply LeftHom.ext; intro x
  have h1 := congrArg (fun k => k.toFun ((eta X).toFun x)) heq
  change f.toFun x = g.toFun (h.alg.toFun ((eta X).toFun x)) at h1
  rw [h.unit_law x] at h1
  exact h1.symm

/-- Theorem 3.4 (Complete Classification of Eilenberg-Moore Algebras for the Isbell Monad on S_2):
    An ARBITRARY (finite or infinite!) left S_2-set X admits an Isbell monad algebra structure
    IF AND ONLY IF X is isomorphic as a left S_2-set to a Cartesian power S_2^I! -/
theorem S2_isbellAlg_iff_power (X : LeftAct S2) :
    Nonempty (IsbellAlg X) ↔ ∃ I : Type, Nonempty (LeftIso X (powerAct S2 I)) := by
  constructor
  · rintro ⟨h⟩
    let I := E0Set h
    let toH : LeftHom X (powerAct S2 I) :=
      { toFun := fun x f => f.val.toFun x
        map_smul := fun a x => funext fun f => f.val.map_smul a x }
    let liftW : (I → S2) → (isbellT X).X := fun w =>
      indSpec (X := X)
        (fun f => ∃ pf : f ≠ zeroS2Hom X ∧ (evalRight X).toFun f = (isbellOMap h.alg).toFun f,
                  w ⟨f, pf⟩ = S2.one)
        (by rintro ⟨⟨hne, _⟩, _⟩; exact hne rfl)
    have hlift_eval : ∀ (w : I → S2) (f : I), (liftW w).toFun f.val = w f := by
      intro w f
      dsimp only [liftW, indSpec]
      split
      · rename_i hex; obtain ⟨pf, h1⟩ := hex
        have heq : (⟨f.val, pf⟩ : I) = f := Subtype.ext rfl
        rw [heq] at h1; exact h1.symm
      · rename_i hnot
        cases hwf : w f with
        | zero => rfl
        | one => exact False.elim (hnot ⟨f.property, hwf⟩)
    let invH : LeftHom (powerAct S2 I) X :=
      { toFun := fun w => h.alg.toFun (liftW w)
        map_smul := fun a w => by
          cases a with
          | one =>
            have h1 : (powerAct S2 I).smul S2.one w = w := (powerAct S2 I).one_smul w
            have h2 : X.smul S2.one (h.alg.toFun (liftW w)) = h.alg.toFun (liftW w) := X.one_smul _
            rw [h1, h2]
          | zero =>
            have h0 : liftW ((powerAct S2 I).smul S2.zero w) = zeroS2Spec X := by
              apply RightHom.ext; intro f
              dsimp only [liftW, indSpec, zeroS2Spec]
              split
              · rename_i hex; obtain ⟨pf, h1⟩ := hex; cases h1
              · rfl
            have hsmul0 : (isbellT X).smul S2.zero (liftW w) = zeroS2Spec X := by
              apply RightHom.ext; intro f; rfl
            rw [h0, ← h.alg.map_smul S2.zero (liftW w), hsmul0] }
    have hright : ∀ w : I → S2, toH.toFun (invH.toFun w) = w := by
      intro w; funext f
      change f.val.toFun (h.alg.toFun (liftW w)) = w f
      have heq := f.property.2
      have h1 := congrArg (fun k => k.toFun (liftW w)) heq
      change (liftW w).toFun f.val = f.val.toFun (h.alg.toFun (liftW w)) at h1
      rw [← h1, hlift_eval w f]
    have hleft : ∀ x : X.X, invH.toFun (toH.toFun x) = x := by
      intro x
      let Qx : (isbellO (isbellT X)).Y → Prop :=
        fun g => ∃ f : (isbellO X).Y, g = (evalRight X).toFun f ∧ f.toFun x = S2.one
      have hQx0 : ¬ Qx (zeroS2Hom (isbellT X)) := by
        rintro ⟨f, hgf, hfx⟩
        have h1 := congrArg (fun k => k.toFun ((eta X).toFun x)) hgf
        change S2.zero = f.toFun x at h1
        rw [hfx] at h1; cases h1
      let Ψx : (isbellT (isbellT X)).X := indSpec (X := isbellT X) Qx hQx0
      have hmu : (isbellMu X).toFun Ψx = (eta X).toFun x := by
        apply RightHom.ext; intro f
        dsimp only [isbellMu, isbellSpecMap, Ψx, indSpec, eta]
        split
        · rename_i hq; obtain ⟨f', heq, hf'x⟩ := hq
          have h1 := congrArg (fun k => k.toFun ((eta X).toFun x)) heq
          change f.toFun x = f'.toFun x at h1
          rw [h1, hf'x]
        · rename_i hnq
          cases hfx : f.toFun x with
          | zero => rfl
          | one => exact False.elim (hnq ⟨f, rfl, hfx⟩)
      have hTalg : (isbellTMap h.alg).toFun Ψx = liftW (toH.toFun x) := by
        apply RightHom.ext; intro f
        dsimp only [isbellTMap, isbellSpecMap, Ψx, liftW, indSpec]
        split
        · rename_i hq; obtain ⟨f', hgf, hf'x⟩ := hq
          have hff' : f = f' := evalRight_eq_comp_alg_imp h hgf.symm
          subst hff'
          have hne : f ≠ zeroS2Hom X := fun h0 => by rw [h0] at hf'x; cases hf'x
          split
          · rfl
          · rename_i hnot; exact False.elim (hnot ⟨⟨hne, hgf.symm⟩, hf'x⟩)
        · rename_i hnq
          split
          · rename_i hex; obtain ⟨⟨_, heq⟩, hfx⟩ := hex
            exact False.elim (hnq ⟨f, heq.symm, hfx⟩)
          · rfl
      calc invH.toFun (toH.toFun x)
          = h.alg.toFun (liftW (toH.toFun x)) := rfl
        _ = h.alg.toFun ((isbellTMap h.alg).toFun Ψx) := by rw [← hTalg]
        _ = h.alg.toFun ((isbellMu X).toFun Ψx) := h.assoc_law Ψx
        _ = h.alg.toFun ((eta X).toFun x) := by rw [hmu]
        _ = x := h.unit_law x
    exact ⟨I, ⟨⟨toH, invH, hleft, hright⟩⟩⟩
  · rintro ⟨I, ⟨iso⟩⟩
    let pAlg := powerIsbellAlg S2 I
    let algX : LeftHom (isbellT X) X :=
      { toFun := fun Φ => iso.invHom.toFun (pAlg.alg.toFun ((isbellTMap iso.toHom).toFun Φ))
        map_smul := fun a Φ => by
          rw [(isbellTMap iso.toHom).map_smul, pAlg.alg.map_smul, iso.invHom.map_smul] }
    refine ⟨⟨algX, ?_, ?_⟩⟩
    · intro x
      change iso.invHom.toFun (pAlg.alg.toFun ((isbellTMap iso.toHom).toFun ((eta X).toFun x))) = x
      rw [eta_natural, pAlg.unit_law, iso.left_inv]
    · intro Ψ
      change iso.invHom.toFun (pAlg.alg.toFun ((isbellTMap iso.toHom).toFun ((isbellTMap algX).toFun Ψ))) =
             iso.invHom.toFun (pAlg.alg.toFun ((isbellTMap iso.toHom).toFun ((isbellMu X).toFun Ψ)))
      congr 1; funext i
      have hsame : (isbellOMap algX).toFun ((isbellOMap iso.toHom).toFun (powerProj S2 I i)) =
                   (evalRight X).toFun ((isbellOMap iso.toHom).toFun (powerProj S2 I i)) := by
        apply LeftHom.ext; intro Φ
        change (iso.toHom.toFun (iso.invHom.toFun (pAlg.alg.toFun ((isbellTMap iso.toHom).toFun Φ)))) i =
               Φ.toFun ((isbellOMap iso.toHom).toFun (powerProj S2 I i))
        rw [iso.right_inv]
        rfl
      exact congrArg Ψ.toFun hsame

/-! ### Concrete Corollaries for S_2 -/

/-- Corollary 1: S_2^2 (powerAct S2 Bool, size 4) IS an Isbell monad algebra,
    yet is NOT Isbell self-dual! -/
theorem S2_power2_alg_not_selfDual :
    Nonempty (IsbellAlg (powerAct S2 Bool)) ∧ ¬ IsIsbellSelfDual (powerAct S2 Bool) := by
  refine ⟨⟨powerIsbellAlg S2 Bool⟩, ?_⟩
  rw [S2_selfDual_iff]
  rintro ⟨_, hnonfix⟩
  let a : Bool → S2 := fun b => if b then S2.zero else S2.one
  let b : Bool → S2 := fun b => if b then S2.one else S2.zero
  have ha : ¬ IsFix (powerAct S2 Bool) a := by
    intro h; have := congrFun h false; cases this
  have hb : ¬ IsFix (powerAct S2 Bool) b := by
    intro h; have := congrFun h true; cases this
  have hab : a = b := hnonfix a b ha hb
  have := congrFun hab false; cases this

/-- Concrete 3-element pointed left S_2-set: Option Bool (none = fixed 0, some false, some true). -/
def S2Pointed3 : LeftAct S2 where
  X := Option Bool
  smul := fun a x => match a with | S2.zero => none | S2.one => x
  one_smul := fun _ => rfl
  mul_smul := fun a b x => by cases a <;> cases b <;> rfl

/-- Corollary 2: S2Pointed3 (size 3, torsionless!) admits NO Isbell monad algebra structure
    (since 3 is not a power of 2, i.e. no bijection Option Bool ≃ (I → S2))! -/
theorem S2_pointed3_torsionless_no_alg :
    IsTorsionless S2Pointed3 ∧ ¬ Nonempty (IsbellAlg S2Pointed3) := by
  constructor
  · rw [S2_torsionless_iff]
    intro x y hx hy
    cases x <;> cases y
    · rfl
    · dsimp [IsFix, S2Pointed3] at hy; cases hy
    · dsimp [IsFix, S2Pointed3] at hx; cases hx
    · dsimp [IsFix, S2Pointed3] at hx; cases hx
  · rw [S2_isbellAlg_iff_power]
    rintro ⟨I, ⟨iso⟩⟩
    let v0 := iso.toHom.toFun none
    let v1 := iso.toHom.toFun (some false)
    let v2 := iso.toHom.toFun (some true)
    have hv0 : v0 = fun _ => S2.zero := by
      have hfix : S2Pointed3.smul S2.zero none = none := rfl
      have h1 := iso.toHom.map_smul S2.zero none
      rw [hfix] at h1; exact h1
    have h12 : v1 ≠ v2 := by
      intro h
      have h' : (some false : S2Pointed3.X) = some true := by
        rw [← iso.left_inv (some false), ← iso.left_inv (some true)]
        exact congrArg iso.invHom.toFun h
      cases h'
    have hv1_ne0 : v1 ≠ v0 := by
      intro h
      have h' : (some false : S2Pointed3.X) = none := by
        rw [← iso.left_inv (some false), ← iso.left_inv none]
        exact congrArg iso.invHom.toFun h
      cases h'
    have hv2_ne0 : v2 ≠ v0 := by
      intro h
      have h' : (some true : S2Pointed3.X) = none := by
        rw [← iso.left_inv (some true), ← iso.left_inv none]
        exact congrArg iso.invHom.toFun h
      cases h'
    let w_or : I → S2 := fun i => if v1 i = S2.one ∨ v2 i = S2.one then S2.one else S2.zero
    let w_d1 : I → S2 := fun i => if v1 i = S2.one ∧ v2 i = S2.zero then S2.one else S2.zero
    let w_d2 : I → S2 := fun i => if v1 i = S2.zero ∧ v2 i = S2.one then S2.one else S2.zero
    have hsurj : ∀ w : I → S2, w = v0 ∨ w = v1 ∨ w = v2 := by
      intro w
      cases hx : iso.invHom.toFun w with
      | none => left; rw [← iso.right_inv w, hx]
      | some b =>
        cases b with
        | false => right; left; rw [← iso.right_inv w, hx]
        | true => right; right; rw [← iso.right_inv w, hx]
    have ex_one : ∀ v : I → S2, v ≠ v0 → ∃ i : I, v i = S2.one := by
      intro v hne
      exact Classical.byContradiction fun hno => hne (funext fun i => by
        rw [hv0]
        cases hvi : v i with
        | zero => rfl
        | one => exact False.elim (hno ⟨i, hvi⟩))
    obtain ⟨i1, hi1⟩ := ex_one v1 hv1_ne0
    obtain ⟨i2, hi2⟩ := ex_one v2 hv2_ne0
    rcases hsurj w_or with h | h | h
    · have := congrFun h i1; rw [hv0] at this; simp [w_or, hi1] at this
    · have hle : ∀ i, v2 i = S2.one → v1 i = S2.one := by
        intro i h2; have := congrFun h i; simp [w_or, h2] at this; exact this.symm
      have hv1i2 : v1 i2 = S2.one := hle i2 hi2
      have ex_diff : ∃ i, v1 i = S2.one ∧ v2 i = S2.zero :=
        Classical.byContradiction fun hno => h12 (funext fun i => by
          cases h1 : v1 i <;> cases h2 : v2 i
          · rfl
          · have := hle i h2; rw [h1] at this; cases this
          · exact False.elim (hno ⟨i, h1, h2⟩)
          · rfl)
      obtain ⟨idiff, hd1, hd2⟩ := ex_diff
      rcases hsurj w_d1 with h0 | h1 | h2
      · have := congrFun h0 idiff; rw [hv0] at this; simp [w_d1, hd1, hd2] at this
      · have := congrFun h1 i2; simp [w_d1, hi2, hv1i2] at this
      · have := congrFun h2 idiff; simp [w_d1, hd1, hd2] at this
    · have hle : ∀ i, v1 i = S2.one → v2 i = S2.one := by
        intro i h1; have := congrFun h i; simp [w_or, h1] at this; exact this.symm
      have hv2i1 : v2 i1 = S2.one := hle i1 hi1
      have ex_diff : ∃ i, v1 i = S2.zero ∧ v2 i = S2.one :=
        Classical.byContradiction fun hno => h12 (funext fun i => by
          cases h1 : v1 i <;> cases h2 : v2 i
          · rfl
          · exact False.elim (hno ⟨i, h1, h2⟩)
          · have := hle i h1; rw [h2] at this; cases this
          · rfl)
      obtain ⟨idiff, hd1, hd2⟩ := ex_diff
      rcases hsurj w_d2 with h0 | h1 | h2
      · have := congrFun h0 idiff; rw [hv0] at this; simp [w_d2, hd1, hd2] at this
      · have := congrFun h1 idiff; simp [w_d2, hd1, hd2] at this
      · have := congrFun h2 i1; simp [w_d2, hi1, hv2i1] at this

end MO469031
