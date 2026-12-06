module
/-
  MO514527.Basic
  Foundational category theory, products, coproducts, biproducts,
  strict symmetric monoidal categories, Joyal-Street-Verity traced
  symmetric monoidal categories, and self-dual / compact closed categories
  in 100% pure Lean 4.36.0 (zero Mathlib).
-/
@[expose] public section

namespace MO514527

/-! ### 1. Categories, Functors, and Isomorphisms -/

structure Cat.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  comp_assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp (comp h g) f = comp h (comp g f)

def Cat.op (C : Cat.{u, v}) : Cat.{u, v} where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  id := C.id
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  comp_assoc h g f := (C.comp_assoc f g h).symm

structure Functor (C : Cat.{u1, v1}) (D : Cat.{u2, v2}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (g : C.Hom Y Z) → (f : C.Hom X Y) →
    map (C.comp g f) = D.comp (map g) (map f)

structure Iso (C : Cat.{u, v}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

def Iso.refl (C : Cat.{u, v}) (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

def Iso.symm {C : Cat.{u, v}} {X Y : C.Obj} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

def Iso.trans {C : Cat.{u, v}} {X Y Z : C.Obj} (e1 : Iso C X Y) (e2 : Iso C Y Z) : Iso C X Z where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e1.hom, e1.hom_inv, C.id_comp, e2.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e2.inv, e2.inv_hom, C.id_comp, e1.inv_hom]

/-! ### 2. Terminal, Initial, Zero Objects, Products, Coproducts, Biproducts -/

def IsTerminal (C : Cat.{u, v}) (T : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ t : C.Hom X T, ∀ f : C.Hom X T, f = t

def IsInitial (C : Cat.{u, v}) (I : C.Obj) : Prop :=
  ∀ X : C.Obj, ∃ i : C.Hom I X, ∀ f : C.Hom I X, f = i

def IsZero (C : Cat.{u, v}) (Z : C.Obj) : Prop :=
  IsTerminal C Z ∧ IsInitial C Z

structure IsBinaryProduct (C : Cat.{u, v}) (A B P : C.Obj) where
  fst : C.Hom P A
  snd : C.Hom P B
  lift : {X : C.Obj} → C.Hom X A → C.Hom X B → C.Hom X P
  fst_lift : {X : C.Obj} → (f : C.Hom X A) → (g : C.Hom X B) → C.comp fst (lift f g) = f
  snd_lift : {X : C.Obj} → (f : C.Hom X A) → (g : C.Hom X B) → C.comp snd (lift f g) = g
  uniq : {X : C.Obj} → (f : C.Hom X A) → (g : C.Hom X B) → (h : C.Hom X P) →
    C.comp fst h = f → C.comp snd h = g → h = lift f g

structure IsBinaryCoproduct (C : Cat.{u, v}) (A B S : C.Obj) where
  inl : C.Hom A S
  inr : C.Hom B S
  desc : {X : C.Obj} → C.Hom A X → C.Hom B X → C.Hom S X
  desc_inl : {X : C.Obj} → (f : C.Hom A X) → (g : C.Hom B X) → C.comp (desc f g) inl = f
  desc_inr : {X : C.Obj} → (f : C.Hom A X) → (g : C.Hom B X) → C.comp (desc f g) inr = g
  uniq : {X : C.Obj} → (f : C.Hom A X) → (g : C.Hom B X) → (h : C.Hom S X) →
    C.comp h inl = f → C.comp h inr = g → h = desc f g

/-- A category enriched in pointed sets (zero morphisms preserved by composition). -/
structure PointedCat (C : Cat.{u, v}) where
  zero : (X Y : C.Obj) → C.Hom X Y
  comp_zero : {X Y Z : C.Obj} → (g : C.Hom Y Z) → C.comp g (zero X Y) = zero X Z
  zero_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → C.comp (zero Y Z) f = zero X Z

/-- A category enriched in commutative monoids (semiadditive enrichment). -/
structure CMonCat (C : Cat.{u, v}) extends PointedCat C where
  add : {X Y : C.Obj} → C.Hom X Y → C.Hom X Y → C.Hom X Y
  add_assoc : {X Y : C.Obj} → (f g h : C.Hom X Y) → add (add f g) h = add f (add g h)
  zero_add : {X Y : C.Obj} → (f : C.Hom X Y) → add (zero X Y) f = f
  add_zero : {X Y : C.Obj} → (f : C.Hom X Y) → add f (zero X Y) = f
  add_comm : {X Y : C.Obj} → (f g : C.Hom X Y) → add f g = add g f
  comp_add : {X Y Z : C.Obj} → (h : C.Hom Y Z) → (f g : C.Hom X Y) →
    C.comp h (add f g) = add (C.comp h f) (C.comp h g)
  add_comp : {X Y Z : C.Obj} → (g h : C.Hom Y Z) → (f : C.Hom X Y) →
    C.comp (add g h) f = add (C.comp g f) (C.comp h f)

/-- Equational binary biproduct in a CMon-enriched category. -/
structure IsBinaryBiproduct {C : Cat.{u, v}} (M : CMonCat C) (A B P : C.Obj) where
  inl : C.Hom A P
  inr : C.Hom B P
  fst : C.Hom P A
  snd : C.Hom P B
  fst_inl : C.comp fst inl = C.id A
  snd_inr : C.comp snd inr = C.id B
  fst_inr : C.comp fst inr = M.zero B A
  snd_inl : C.comp snd inl = M.zero A B
  inl_fst_add_inr_snd : M.add (C.comp inl fst) (C.comp inr snd) = C.id P

/-- Every equational binary biproduct is both a binary product and a binary coproduct. -/
def IsBinaryBiproduct.toProduct {C : Cat.{u, v}} {M : CMonCat C} {A B P : C.Obj}
    (bp : IsBinaryBiproduct M A B P) : IsBinaryProduct C A B P where
  fst := bp.fst
  snd := bp.snd
  lift f g := M.add (C.comp bp.inl f) (C.comp bp.inr g)
  fst_lift f g := by
    rw [M.comp_add, ← C.comp_assoc, bp.fst_inl, C.id_comp,
        ← C.comp_assoc, bp.fst_inr, M.zero_comp, M.add_zero]
  snd_lift f g := by
    rw [M.comp_add, ← C.comp_assoc, bp.snd_inl, M.zero_comp,
        ← C.comp_assoc, bp.snd_inr, C.id_comp, M.zero_add]
  uniq f g h hf hg := by
    calc
      h = C.comp (C.id P) h := (C.id_comp h).symm
      _ = C.comp (M.add (C.comp bp.inl bp.fst) (C.comp bp.inr bp.snd)) h := by
            rw [bp.inl_fst_add_inr_snd]
      _ = M.add (C.comp (C.comp bp.inl bp.fst) h) (C.comp (C.comp bp.inr bp.snd) h) :=
            M.add_comp _ _ _
      _ = M.add (C.comp bp.inl (C.comp bp.fst h)) (C.comp bp.inr (C.comp bp.snd h)) := by
            rw [C.comp_assoc, C.comp_assoc]
      _ = M.add (C.comp bp.inl f) (C.comp bp.inr g) := by rw [hf, hg]

def IsBinaryBiproduct.toCoproduct {C : Cat.{u, v}} {M : CMonCat C} {A B P : C.Obj}
    (bp : IsBinaryBiproduct M A B P) : IsBinaryCoproduct C A B P where
  inl := bp.inl
  inr := bp.inr
  desc f g := M.add (C.comp f bp.fst) (C.comp g bp.snd)
  desc_inl f g := by
    rw [M.add_comp, C.comp_assoc, bp.fst_inl, C.comp_id,
        C.comp_assoc, bp.snd_inl, M.comp_zero, M.add_zero]
  desc_inr f g := by
    rw [M.add_comp, C.comp_assoc, bp.fst_inr, M.comp_zero,
        C.comp_assoc, bp.snd_inr, C.comp_id, M.zero_add]
  uniq f g h hf hg := by
    calc
      h = C.comp h (C.id P) := (C.comp_id h).symm
      _ = C.comp h (M.add (C.comp bp.inl bp.fst) (C.comp bp.inr bp.snd)) := by
            rw [bp.inl_fst_add_inr_snd]
      _ = M.add (C.comp h (C.comp bp.inl bp.fst)) (C.comp h (C.comp bp.inr bp.snd)) :=
            M.comp_add _ _ _
      _ = M.add (C.comp (C.comp h bp.inl) bp.fst) (C.comp (C.comp h bp.inr) bp.snd) := by
            rw [← C.comp_assoc, ← C.comp_assoc]
      _ = M.add (C.comp f bp.fst) (C.comp g bp.snd) := by rw [hf, hg]

/-- Transport of binary products along isomorphisms of the factors and product object. -/
def IsBinaryProduct.ofIso {C : Cat.{u, v}} {A A' B B' P P' : C.Obj}
    (eA : Iso C A A') (eB : Iso C B B') (eP : Iso C P P')
    (bp : IsBinaryProduct C A B P) : IsBinaryProduct C A' B' P' where
  fst := C.comp eA.hom (C.comp bp.fst eP.inv)
  snd := C.comp eB.hom (C.comp bp.snd eP.inv)
  lift f g := C.comp eP.hom (bp.lift (C.comp eA.inv f) (C.comp eB.inv g))
  fst_lift f g := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        bp.fst_lift, ← C.comp_assoc, eA.hom_inv, C.id_comp]
  snd_lift f g := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        bp.snd_lift, ← C.comp_assoc, eB.hom_inv, C.id_comp]
  uniq f g h hf hg := by
    have h1 : C.comp bp.fst (C.comp eP.inv h) = C.comp eA.inv f := by
      calc
        C.comp bp.fst (C.comp eP.inv h)
            = C.comp (C.id A) (C.comp bp.fst (C.comp eP.inv h)) := (C.id_comp _).symm
        _   = C.comp (C.comp eA.inv eA.hom) (C.comp bp.fst (C.comp eP.inv h)) := by rw [eA.inv_hom]
        _   = C.comp eA.inv (C.comp (C.comp eA.hom (C.comp bp.fst eP.inv)) h) := by
                rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
        _   = C.comp eA.inv f := by rw [hf]
    have h2 : C.comp bp.snd (C.comp eP.inv h) = C.comp eB.inv g := by
      calc
        C.comp bp.snd (C.comp eP.inv h)
            = C.comp (C.id B) (C.comp bp.snd (C.comp eP.inv h)) := (C.id_comp _).symm
        _   = C.comp (C.comp eB.inv eB.hom) (C.comp bp.snd (C.comp eP.inv h)) := by rw [eB.inv_hom]
        _   = C.comp eB.inv (C.comp (C.comp eB.hom (C.comp bp.snd eP.inv)) h) := by
                rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
        _   = C.comp eB.inv g := by rw [hg]
    have hu := bp.uniq (C.comp eA.inv f) (C.comp eB.inv g) (C.comp eP.inv h) h1 h2
    calc
      h = C.comp (C.id P') h := (C.id_comp h).symm
      _ = C.comp (C.comp eP.hom eP.inv) h := by rw [eP.hom_inv]
      _ = C.comp eP.hom (C.comp eP.inv h) := C.comp_assoc _ _ _
      _ = C.comp eP.hom (bp.lift (C.comp eA.inv f) (C.comp eB.inv g)) := by rw [hu]

/-- Transport of equational binary biproducts along isomorphisms. -/
def IsBinaryBiproduct.ofIso {C : Cat.{u, v}} {M : CMonCat C} {A A' B B' P P' : C.Obj}
    (eA : Iso C A A') (eB : Iso C B B') (eP : Iso C P P')
    (bp : IsBinaryBiproduct M A B P) : IsBinaryBiproduct M A' B' P' where
  inl := C.comp eP.hom (C.comp bp.inl eA.inv)
  inr := C.comp eP.hom (C.comp bp.inr eB.inv)
  fst := C.comp eA.hom (C.comp bp.fst eP.inv)
  snd := C.comp eB.hom (C.comp bp.snd eP.inv)
  fst_inl := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        ← C.comp_assoc bp.fst, bp.fst_inl, C.id_comp, eA.hom_inv]
  snd_inr := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        ← C.comp_assoc bp.snd, bp.snd_inr, C.id_comp, eB.hom_inv]
  fst_inr := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        ← C.comp_assoc bp.fst, bp.fst_inr, M.zero_comp, M.comp_zero]
  snd_inl := by
    rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eP.inv, eP.inv_hom, C.id_comp,
        ← C.comp_assoc bp.snd, bp.snd_inl, M.zero_comp, M.comp_zero]
  inl_fst_add_inr_snd := by
    have h1 : C.comp (C.comp eP.hom (C.comp bp.inl eA.inv)) (C.comp eA.hom (C.comp bp.fst eP.inv)) =
              C.comp eP.hom (C.comp (C.comp bp.inl bp.fst) eP.inv) := by
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eA.inv, eA.inv_hom, C.id_comp, ← C.comp_assoc bp.inl]
    have h2 : C.comp (C.comp eP.hom (C.comp bp.inr eB.inv)) (C.comp eB.hom (C.comp bp.snd eP.inv)) =
              C.comp eP.hom (C.comp (C.comp bp.inr bp.snd) eP.inv) := by
      rw [C.comp_assoc, C.comp_assoc, ← C.comp_assoc eB.inv, eB.inv_hom, C.id_comp, ← C.comp_assoc bp.inr]
    rw [h1, h2, ← M.comp_add, ← M.add_comp, bp.inl_fst_add_inr_snd, C.id_comp, eP.hom_inv]

/-! ### 3. Strict Symmetric Monoidal Categories & JSV Traced SMCs -/

/-- Transport a morphism across object equalities in a category. -/
def homCast {C : Cat.{u, v}} {A A' B B' : C.Obj} (hA : A = A') (hB : B = B')
    (f : C.Hom A B) : C.Hom A' B' :=
  hA ▸ hB ▸ f

theorem homCast_id {C : Cat.{u, v}} {A B : C.Obj} (h : A = B) :
    homCast h h (C.id A) = C.id B := by
  subst h; rfl

theorem homCast_rfl {C : Cat.{u, v}} {A B : C.Obj} (f : C.Hom A B) :
    homCast rfl rfl f = f := rfl

theorem homCast_trans {C : Cat.{u, v}} {A A' A'' B B' B'' : C.Obj}
    (hA1 : A = A') (hA2 : A' = A'') (hB1 : B = B') (hB2 : B' = B'') (f : C.Hom A B) :
    homCast hA2 hB2 (homCast hA1 hB1 f) = homCast (hA1.trans hA2) (hB1.trans hB2) f := by
  subst hA1; subst hA2; subst hB1; subst hB2; rfl

theorem comp_homCast {C : Cat.{u, v}} {A A' B B' D D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D') (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (homCast hB hD g) (homCast hA hB f) = homCast hA hD (C.comp g f) := by
  subst hA; subst hB; subst hD; rfl

/-- A strict symmetric monoidal category. -/
structure StrictSMC.{u, v} where
  cat : Cat.{u, v}
  unit : cat.Obj
  tens : cat.Obj → cat.Obj → cat.Obj
  tens_assoc : (X Y Z : cat.Obj) → tens (tens X Y) Z = tens X (tens Y Z)
  unit_tens : (X : cat.Obj) → tens unit X = X
  tens_unit : (X : cat.Obj) → tens X unit = X
  whisker : {A B C D : cat.Obj} → cat.Hom A B → cat.Hom C D → cat.Hom (tens A C) (tens B D)
  whisker_id : (A B : cat.Obj) → whisker (cat.id A) (cat.id B) = cat.id (tens A B)
  whisker_comp : {A1 A2 A3 B1 B2 B3 : cat.Obj} →
    (f2 : cat.Hom A2 A3) → (f1 : cat.Hom A1 A2) → (g2 : cat.Hom B2 B3) → (g1 : cat.Hom B1 B2) →
    whisker (cat.comp f2 f1) (cat.comp g2 g1) = cat.comp (whisker f2 g2) (whisker f1 g1)
  swap : (A B : cat.Obj) → cat.Hom (tens A B) (tens B A)
  swap_inv : (A B : cat.Obj) → cat.comp (swap B A) (swap A B) = cat.id (tens A B)
  swap_nat : {A1 A2 B1 B2 : cat.Obj} → (f : cat.Hom A1 A2) → (g : cat.Hom B1 B2) →
    cat.comp (swap A2 B2) (whisker f g) = cat.comp (whisker g f) (swap A1 B1)

/-- A Joyal-Street-Verity Traced Symmetric Monoidal Category (strict monoidal form). -/
structure TracedSMC.{u, v} where
  smc : StrictSMC.{u, v}
  tr : {A B U : smc.cat.Obj} → smc.cat.Hom (smc.tens A U) (smc.tens B U) → smc.cat.Hom A B
  /-- Vanishing (unit): `Tr^I(f) = f`. -/
  tr_vanish_unit : {A B : smc.cat.Obj} →
    (f : smc.cat.Hom (smc.tens A smc.unit) (smc.tens B smc.unit)) →
    tr f = homCast (smc.tens_unit A) (smc.tens_unit B) f
  /-- Vanishing (tensor): `Tr^{U ⊗ V}(f) = Tr^U(Tr^V(f))`. -/
  tr_vanish_tens : {A B U V : smc.cat.Obj} →
    (f : smc.cat.Hom (smc.tens A (smc.tens U V)) (smc.tens B (smc.tens U V))) →
    tr f = tr (tr (homCast (smc.tens_assoc A U V).symm (smc.tens_assoc B U V).symm f))
  /-- Tightening (left & right naturality in A, B). -/
  tr_tight : {A' A B B' U : smc.cat.Obj} →
    (g : smc.cat.Hom B B') → (f : smc.cat.Hom (smc.tens A U) (smc.tens B U)) →
    (h : smc.cat.Hom A' A) →
    tr (smc.cat.comp (smc.whisker g (smc.cat.id U))
         (smc.cat.comp f (smc.whisker h (smc.cat.id U)))) =
    smc.cat.comp g (smc.cat.comp (tr f) h)
  /-- Sliding (dinaturality in U). -/
  tr_slide : {A B U V : smc.cat.Obj} →
    (f : smc.cat.Hom (smc.tens A U) (smc.tens B V)) → (g : smc.cat.Hom V U) →
    tr (smc.cat.comp (smc.whisker (smc.cat.id B) g) f) =
    tr (smc.cat.comp f (smc.whisker (smc.cat.id A) g))
  /-- Superposing: `g ⊗ Tr^U(f) = Tr^U(g ⊗ f)`. -/
  tr_superpose : {A B C D U : smc.cat.Obj} →
    (g : smc.cat.Hom C D) → (f : smc.cat.Hom (smc.tens A U) (smc.tens B U)) →
    smc.whisker g (tr f) =
    tr (homCast (smc.tens_assoc C A U).symm (smc.tens_assoc D B U).symm (smc.whisker g f))
  /-- Yanking: `Tr^U(swap U U) = id U`. -/
  tr_yank : (U : smc.cat.Obj) → tr (smc.swap U U) = smc.cat.id U

theorem TracedSMC.tr_tight_left (T : TracedSMC.{u, v}) {A' A B U : T.smc.cat.Obj}
    (f : T.smc.cat.Hom (T.smc.tens A U) (T.smc.tens B U)) (h : T.smc.cat.Hom A' A) :
    T.tr (T.smc.cat.comp f (T.smc.whisker h (T.smc.cat.id U))) = T.smc.cat.comp (T.tr f) h := by
  have ht := T.tr_tight (T.smc.cat.id B) f h
  rw [T.smc.whisker_id, T.smc.cat.id_comp, T.smc.cat.id_comp] at ht
  exact ht

theorem TracedSMC.tr_tight_right (T : TracedSMC.{u, v}) {A B B' U : T.smc.cat.Obj}
    (g : T.smc.cat.Hom B B') (f : T.smc.cat.Hom (T.smc.tens A U) (T.smc.tens B U)) :
    T.tr (T.smc.cat.comp (T.smc.whisker g (T.smc.cat.id U)) f) = T.smc.cat.comp g (T.tr f) := by
  have ht := T.tr_tight g f (T.smc.cat.id A)
  rw [T.smc.whisker_id, T.smc.cat.comp_id, T.smc.cat.comp_id] at ht
  exact ht

/-! ### 4. Self-Duality & Exact Equivalence of Limits and Colimits -/

/-- A contravariant self-duality on a category `C` (given by an object map `dual` and
    an inverse-pair of contravariant hom bijections, with zero `homCast` overhead). -/
structure SelfDualCat (C : Cat.{u, v}) where
  dual : C.Obj → C.Obj
  dmap : {X Y : C.Obj} → C.Hom X Y → C.Hom (dual Y) (dual X)
  imap : {X Y : C.Obj} → C.Hom (dual Y) (dual X) → C.Hom X Y
  imap_dmap : {X Y : C.Obj} → (f : C.Hom X Y) → imap (dmap f) = f
  dmap_imap : {X Y : C.Obj} → (g : C.Hom (dual Y) (dual X)) → dmap (imap g) = g
  dmap_id : (X : C.Obj) → dmap (C.id X) = C.id (dual X)
  dmap_comp : {X Y Z : C.Obj} → (g : C.Hom Y Z) → (f : C.Hom X Y) →
    dmap (C.comp g f) = C.comp (dmap f) (dmap g)
  predual : C.Obj → C.Obj
  dual_predual : (Y : C.Obj) → dual (predual Y) = Y

theorem SelfDualCat.imap_comp {C : Cat.{u, v}} (S : SelfDualCat C) {X Y Z : C.Obj}
    (g : C.Hom (S.dual Y) (S.dual X)) (f : C.Hom (S.dual Z) (S.dual Y)) :
    S.imap (C.comp g f) = C.comp (S.imap f) (S.imap g) := by
  have h : S.dmap (C.comp (S.imap f) (S.imap g)) = C.comp g f := by
    rw [S.dmap_comp, S.dmap_imap, S.dmap_imap]
  rw [← h, S.imap_dmap]

/-- In any self-dual category, `T` is terminal iff `dual(T)` is initial. -/
theorem SelfDualCat.terminal_iff_dual_initial {C : Cat.{u, v}} (S : SelfDualCat C) (T : C.Obj) :
    IsTerminal C T ↔ IsInitial C (S.dual T) := by
  constructor
  · intro hT Y
    have hY := S.dual_predual Y; generalize S.predual Y = X at hY; cases hY
    rcases hT X with ⟨t, ht⟩
    refine ⟨S.dmap t, fun f => ?_⟩
    have hf : S.imap f = t := ht (S.imap f)
    rw [← S.dmap_imap f, hf]
  · intro hI X
    rcases hI (S.dual X) with ⟨i, hi⟩
    refine ⟨S.imap i, fun f => ?_⟩
    have hf : S.dmap f = i := hi (S.dmap f)
    rw [← S.imap_dmap f, hf]

/-- In any self-dual category, a binary product `P` of `A, B` dualizes to a binary coproduct `dual P` of `dual A, dual B`. -/
def SelfDualCat.productToDualCoproduct {C : Cat.{u, v}} (S : SelfDualCat C)
    {A B P : C.Obj} (bp : IsBinaryProduct C A B P) :
    IsBinaryCoproduct C (S.dual A) (S.dual B) (S.dual P) where
  inl := S.dmap bp.fst
  inr := S.dmap bp.snd
  desc {X} f g :=
    -- Use dual_surj on X? Better: define directly via Classical.choose or keep X = S.dual Y!
    -- Even better: require `dual (dual X) = X`? No, let's check!
    -- Wait: we only have `S.dual_surj X`, so let's make `dual_invol : ∀ X, dual (dual X) = X` or
    -- pass `dual_surj` constructively!
    homCast rfl (S.dual_predual X)
      (S.dmap (bp.lift (S.imap (homCast rfl (S.dual_predual X).symm f))
                       (S.imap (homCast rfl (S.dual_predual X).symm g))))
  desc_inl {X} f g := by
    have haux : ∀ (Y : C.Obj) (hY : S.dual Y = X),
        C.comp (homCast rfl hY (S.dmap (bp.lift (S.imap (homCast rfl hY.symm f)) (S.imap (homCast rfl hY.symm g)))))
               (S.dmap bp.fst) = f := by
      intro Y hY; cases hY
      simp only [homCast, ← S.dmap_comp, bp.fst_lift, S.dmap_imap]
    exact haux (S.predual X) (S.dual_predual X)
  desc_inr {X} f g := by
    have haux : ∀ (Y : C.Obj) (hY : S.dual Y = X),
        C.comp (homCast rfl hY (S.dmap (bp.lift (S.imap (homCast rfl hY.symm f)) (S.imap (homCast rfl hY.symm g)))))
               (S.dmap bp.snd) = g := by
      intro Y hY; cases hY
      simp only [homCast, ← S.dmap_comp, bp.snd_lift, S.dmap_imap]
    exact haux (S.predual X) (S.dual_predual X)
  uniq {X} f g h hf hg := by
    have haux : ∀ (Y : C.Obj) (hY : S.dual Y = X),
        h = homCast rfl hY (S.dmap (bp.lift (S.imap (homCast rfl hY.symm f)) (S.imap (homCast rfl hY.symm g)))) := by
      intro Y hY; cases hY
      simp only [homCast]
      have h1 : C.comp bp.fst (S.imap h) = S.imap f := by
        have := congrArg S.imap hf
        rw [S.imap_comp, S.imap_dmap] at this
        exact this
      have h2 : C.comp bp.snd (S.imap h) = S.imap g := by
        have := congrArg S.imap hg
        rw [S.imap_comp, S.imap_dmap] at this
        exact this
      have hu := bp.uniq (S.imap f) (S.imap g) (S.imap h) h1 h2
      rw [← S.dmap_imap h, hu]
    exact haux (S.predual X) (S.dual_predual X)

end MO514527
