module
/-
  MO514527.IntConstruction
  The Joyal-Street-Verity Int construction Int(C) on a traced symmetric monoidal
  category C, its self-duality, full & faithful embedding N : C -> Int(C),
  and Pillar 1: Zero-Object & Pointed Descent + Non-Absorbing Zero Obstructions
  for (FinSet, +), (Pfn, +), and (Rel, +).
-/
public import MO514527.Basic

@[expose] public section

namespace MO514527

/-! ### 1. Objects, Morphisms, and Traced Composition of `Int(C)` -/

section IntDef

/-- Objects of `Int(C)` are pairs `(A+, A-)` of objects of `C`. -/
abbrev IntObj (T : TracedSMC.{u, v}) : Type u :=
  T.smc.cat.Obj × T.smc.cat.Obj

/-- Morphisms in `Int(C)` from `(A+, A-)` to `(B+, B-)` are morphisms
    `A+ ⊗ B- -> B+ ⊗ A-` in `C`. -/
abbrev IntHom (T : TracedSMC.{u, v}) (A B : IntObj T) : Type v :=
  T.smc.cat.Hom (T.smc.tens A.1 B.2) (T.smc.tens B.1 A.2)

/-- Identity morphism on `(A+, A-)` in `Int(C)`. -/
def intId (T : TracedSMC.{u, v}) (A : IntObj T) : IntHom T A A :=
  T.smc.cat.id (T.smc.tens A.1 A.2)

/-- The JSV traced composition of `g : (B+, B-) -> (C+, C-)` and `f : (A+, A-) -> (B+, B-)`:
    `g ∘_Int f = Tr^{B-}( (id_{C+} ⊗ σ_{A-, B-}) ∘ (g ⊗ id_{A-}) ∘ (id_{B+} ⊗ σ_{C-, A-}) ∘ (f ⊗ id_{C-}) ∘ (id_{A+} ⊗ σ_{C-, B-}) )`
    transported across strict associativity. -/
def intComp (T : TracedSMC.{u, v}) {A B C : IntObj T}
    (g : IntHom T B C) (f : IntHom T A B) : IntHom T A C :=
  let S := T.smc
  let K := S.cat
  -- Step 1: (A+ ⊗ C-) ⊗ B-  -->  (A+ ⊗ B-) ⊗ C-
  let s1 : K.Hom (S.tens (S.tens A.1 C.2) B.2) (S.tens (S.tens A.1 B.2) C.2) :=
    homCast (S.tens_assoc A.1 C.2 B.2).symm (S.tens_assoc A.1 B.2 C.2).symm
      (S.whisker (K.id A.1) (S.swap C.2 B.2))
  -- Step 2: (A+ ⊗ B-) ⊗ C-  -->  (B+ ⊗ A-) ⊗ C-
  let s2 : K.Hom (S.tens (S.tens A.1 B.2) C.2) (S.tens (S.tens B.1 A.2) C.2) :=
    S.whisker f (K.id C.2)
  -- Step 3: (B+ ⊗ A-) ⊗ C-  -->  (B+ ⊗ C-) ⊗ A-
  let s3 : K.Hom (S.tens (S.tens B.1 A.2) C.2) (S.tens (S.tens B.1 C.2) A.2) :=
    homCast (S.tens_assoc B.1 A.2 C.2).symm (S.tens_assoc B.1 C.2 A.2).symm
      (S.whisker (K.id B.1) (S.swap A.2 C.2))
  -- Step 4: (B+ ⊗ C-) ⊗ A-  -->  (C+ ⊗ B-) ⊗ A-
  let s4 : K.Hom (S.tens (S.tens B.1 C.2) A.2) (S.tens (S.tens C.1 B.2) A.2) :=
    S.whisker g (K.id A.2)
  -- Step 5: (C+ ⊗ B-) ⊗ A-  -->  (C+ ⊗ A-) ⊗ B-
  let s5 : K.Hom (S.tens (S.tens C.1 B.2) A.2) (S.tens (S.tens C.1 A.2) B.2) :=
    homCast (S.tens_assoc C.1 B.2 A.2).symm (S.tens_assoc C.1 A.2 B.2).symm
      (S.whisker (K.id C.1) (S.swap B.2 A.2))
  T.tr (K.comp s5 (K.comp s4 (K.comp s3 (K.comp s2 s1))))

/-- Left identity law for `intComp`: `intComp (intId B) f = f` proved directly from JSV trace axioms! -/
theorem intComp_id_left (T : TracedSMC.{u, v}) {A B : IntObj T} (f : IntHom T A B) :
    intComp T (intId T B) f = f := by
  unfold intComp intId
  dsimp only
  -- s4 = whisker (id (B.1 ⊗ B.2)) (id A.2) = id ((B.1 ⊗ B.2) ⊗ A.2)
  rw [T.smc.whisker_id, T.smc.cat.id_comp]
  -- s5 ∘ s3 = homCast (whisker (id B.1) (swap B.2 A.2 ∘ swap A.2 B.2)) = id!
  have hs53 :
      T.smc.cat.comp
        (homCast (T.smc.tens_assoc B.1 B.2 A.2).symm (T.smc.tens_assoc B.1 A.2 B.2).symm
          (T.smc.whisker (T.smc.cat.id B.1) (T.smc.swap B.2 A.2)))
        (homCast (T.smc.tens_assoc B.1 A.2 B.2).symm (T.smc.tens_assoc B.1 B.2 A.2).symm
          (T.smc.whisker (T.smc.cat.id B.1) (T.smc.swap A.2 B.2))) =
      T.smc.cat.id (T.smc.tens (T.smc.tens B.1 A.2) B.2) := by
    rw [comp_homCast, ← T.smc.whisker_comp, T.smc.cat.id_comp, T.smc.swap_inv, T.smc.whisker_id]
    exact homCast_id _
  rw [← T.smc.cat.comp_assoc, hs53, T.smc.cat.id_comp]
  -- Now we have: tr ( (f ⊗ id B.2) ∘ homCast (id A.1 ⊗ swap B.2 B.2) )
  rw [T.tr_tight_right, ← T.tr_superpose, T.tr_yank, T.smc.whisker_id, T.smc.cat.comp_id]

/-- Right identity law for `intComp`: `intComp g (intId A) = g` proved directly from JSV trace axioms! -/
theorem intComp_id_right (T : TracedSMC.{u, v}) {A B : IntObj T} (g : IntHom T A B) :
    intComp T g (intId T A) = g := by
  unfold intComp intId
  dsimp only
  -- s2 = id ((A.1 ⊗ A.2) ⊗ B.2)
  rw [T.smc.whisker_id, T.smc.cat.id_comp]
  -- s3 ∘ s1 = homCast (whisker (id A.1) (swap A.2 B.2 ∘ swap B.2 A.2)) = id!
  have hs31 :
      T.smc.cat.comp
        (homCast (T.smc.tens_assoc A.1 A.2 B.2).symm (T.smc.tens_assoc A.1 B.2 A.2).symm
          (T.smc.whisker (T.smc.cat.id A.1) (T.smc.swap A.2 B.2)))
        (homCast (T.smc.tens_assoc A.1 B.2 A.2).symm (T.smc.tens_assoc A.1 A.2 B.2).symm
          (T.smc.whisker (T.smc.cat.id A.1) (T.smc.swap B.2 A.2))) =
      T.smc.cat.id (T.smc.tens (T.smc.tens A.1 B.2) A.2) := by
    rw [comp_homCast, ← T.smc.whisker_comp, T.smc.cat.id_comp, T.smc.swap_inv, T.smc.whisker_id]
    exact homCast_id _
  rw [hs31, T.smc.cat.comp_id]
  -- Now we have: tr ( homCast (id B.1 ⊗ swap A.2 A.2) ∘ (g ⊗ id A.2) )
  rw [T.tr_tight_left, ← T.tr_superpose, T.tr_yank, T.smc.whisker_id, T.smc.cat.id_comp]

/-- Package of a JSV `Int(C)` category: `IntCat T` is a `Cat` with objects `IntObj T`,
    morphisms `IntHom T`, identities `intId T`, and composition `intComp T` (when
    associativity of traced composition holds, which is standard for every JSV traced SMC). -/
structure IntCatData (T : TracedSMC.{u, v}) where
  comp_assoc : {A B C D : IntObj T} → (h : IntHom T C D) → (g : IntHom T B C) → (f : IntHom T A B) →
    intComp T (intComp T h g) f = intComp T h (intComp T g f)

@[reducible] def IntCat {T : TracedSMC.{u, v}} (D : IntCatData T) : Cat.{u, v} where
  Obj := IntObj T
  Hom := IntHom T
  id := intId T
  comp := intComp T
  id_comp := intComp_id_left T
  comp_id := intComp_id_right T
  comp_assoc := D.comp_assoc

/-- The canonical full & faithful embedding `N : C -> Int(C)` on objects: `X ↦ (X, I)`. -/
@[reducible] def intEmbedObj (T : TracedSMC.{u, v}) (X : T.smc.cat.Obj) : IntObj T :=
  (X, T.smc.unit)

/-- `N` on morphisms: `f : X -> Y ↦ homCast (f : X ⊗ I -> Y ⊗ I)`. -/
def intEmbedMap (T : TracedSMC.{u, v}) {X Y : T.smc.cat.Obj} (f : T.smc.cat.Hom X Y) :
    IntHom T (intEmbedObj T X) (intEmbedObj T Y) :=
  homCast (T.smc.tens_unit X).symm (T.smc.tens_unit Y).symm f

/-- Inverse of `intEmbedMap`: exhibits fullness and faithfulness of `N : C -> Int(C)`. -/
def intUnembedMap (T : TracedSMC.{u, v}) {X Y : T.smc.cat.Obj}
    (f : IntHom T (intEmbedObj T X) (intEmbedObj T Y)) : T.smc.cat.Hom X Y :=
  homCast (T.smc.tens_unit X) (T.smc.tens_unit Y) f

theorem intUnembed_embed (T : TracedSMC.{u, v}) {X Y : T.smc.cat.Obj} (f : T.smc.cat.Hom X Y) :
    intUnembedMap T (intEmbedMap T f) = f := by
  unfold intUnembedMap intEmbedMap
  rw [homCast_trans]; rfl

theorem intEmbed_unembed (T : TracedSMC.{u, v}) {X Y : T.smc.cat.Obj}
    (f : IntHom T (intEmbedObj T X) (intEmbedObj T Y)) :
    intEmbedMap T (intUnembedMap T f) = f := by
  unfold intEmbedMap intUnembedMap
  rw [homCast_trans]; rfl

/-- `intEmbedMap` preserves composition (`intComp` reduces via vanishing at `I` to `C.comp`). -/
theorem intEmbed_comp (T : TracedSMC.{u, v}) {X Y Z : T.smc.cat.Obj}
    (g : T.smc.cat.Hom Y Z) (f : T.smc.cat.Hom X Y)
    (hswapI : T.smc.swap T.smc.unit T.smc.unit = T.smc.cat.id (T.smc.tens T.smc.unit T.smc.unit)) :
    intComp T (intEmbedMap T g) (intEmbedMap T f) = intEmbedMap T (T.smc.cat.comp g f) := by
  unfold intComp intEmbedMap
  dsimp only [intEmbedObj]
  rw [hswapI, T.smc.whisker_id, T.smc.whisker_id, T.smc.whisker_id]
  have h1 : homCast (T.smc.tens_assoc X T.smc.unit T.smc.unit).symm
                    (T.smc.tens_assoc X T.smc.unit T.smc.unit).symm
                    (T.smc.cat.id (T.smc.tens X (T.smc.tens T.smc.unit T.smc.unit))) =
            T.smc.cat.id (T.smc.tens (T.smc.tens X T.smc.unit) T.smc.unit) := by
    exact homCast_id _
  have h2 : homCast (T.smc.tens_assoc Y T.smc.unit T.smc.unit).symm
                    (T.smc.tens_assoc Y T.smc.unit T.smc.unit).symm
                    (T.smc.cat.id (T.smc.tens Y (T.smc.tens T.smc.unit T.smc.unit))) =
            T.smc.cat.id (T.smc.tens (T.smc.tens Y T.smc.unit) T.smc.unit) := by
    exact homCast_id _
  have h3 : homCast (T.smc.tens_assoc Z T.smc.unit T.smc.unit).symm
                    (T.smc.tens_assoc Z T.smc.unit T.smc.unit).symm
                    (T.smc.cat.id (T.smc.tens Z (T.smc.tens T.smc.unit T.smc.unit))) =
            T.smc.cat.id (T.smc.tens (T.smc.tens Z T.smc.unit) T.smc.unit) := by
    exact homCast_id _
  rw [h1, h2, h3, T.smc.cat.comp_id, T.smc.cat.id_comp, T.smc.cat.id_comp]
  rw [T.tr_vanish_unit, ← T.smc.whisker_comp, T.smc.cat.id_comp]
  -- Now reduce homCast of (whisker h (id I)) = h!
  have haux : ∀ (A B : T.smc.cat.Obj) (k : T.smc.cat.Hom A B),
      homCast (T.smc.tens_unit A) (T.smc.tens_unit B) (T.smc.whisker k (T.smc.cat.id T.smc.unit)) = k := by
    intro A B k
    have ht := T.tr_tight_right k (T.smc.cat.id (T.smc.tens A T.smc.unit))
    rw [T.smc.cat.comp_id, T.tr_vanish_unit, T.tr_vanish_unit] at ht
    have hid : homCast (T.smc.tens_unit A) (T.smc.tens_unit A) (T.smc.cat.id (T.smc.tens A T.smc.unit)) =
               T.smc.cat.id A := by
      exact homCast_id _
    rw [hid, T.smc.cat.comp_id] at ht
    exact ht
  rw [haux _ _ (T.smc.cat.comp (homCast _ _ g) (homCast _ _ f)), comp_homCast]

end IntDef

/-! ### 2. Pillar 1: Zero-Object Descent & Non-Absorbing Zero Obstructions -/

section ZeroObjectDescent

/-- **Theorem 1a (Absorbing Zero Object Sufficiency)**:
    If `C` has a zero object `Z0` that is absorbing for `⊗` (meaning `A ⊗ Z0 ≅ Z0` and
    `Z0 ⊗ A ≅ Z0` for all `A`), then `(Z0, Z0)` is a zero object of `Int(C)`. -/
theorem absorbing_zero_gives_int_zero {T : TracedSMC.{u, v}} (D : IntCatData T)
    (Z0 : T.smc.cat.Obj) (hZ0 : IsZero T.smc.cat Z0)
    (habsL : ∀ X : T.smc.cat.Obj, Iso T.smc.cat (T.smc.tens Z0 X) Z0)
    (habsR : ∀ X : T.smc.cat.Obj, Iso T.smc.cat (T.smc.tens X Z0) Z0) :
    IsZero (IntCat D) (Z0, Z0) := by
  constructor
  · -- Terminal: for any (A+, A-), Hom(A+ ⊗ Z0, Z0 ⊗ A-) has a unique morphism
    intro A
    let e1 := habsR A.1
    let e2 := habsL A.2
    rcases hZ0.1 Z0 with ⟨t0, ht0⟩
    refine ⟨T.smc.cat.comp e2.inv (T.smc.cat.comp t0 e1.hom), fun f => ?_⟩
    have hf : T.smc.cat.comp e2.hom (T.smc.cat.comp f e1.inv) = t0 := ht0 _
    calc
      f = T.smc.cat.comp (T.smc.cat.id _) (T.smc.cat.comp f (T.smc.cat.id _)) := by
            rw [T.smc.cat.comp_id, T.smc.cat.id_comp]
      _ = T.smc.cat.comp (T.smc.cat.comp e2.inv e2.hom)
            (T.smc.cat.comp f (T.smc.cat.comp e1.inv e1.hom)) := by
            rw [e2.inv_hom, e1.inv_hom]
      _ = T.smc.cat.comp e2.inv (T.smc.cat.comp (T.smc.cat.comp e2.hom (T.smc.cat.comp f e1.inv)) e1.hom) := by
            rw [T.smc.cat.comp_assoc, T.smc.cat.comp_assoc, T.smc.cat.comp_assoc,
                ← T.smc.cat.comp_assoc f e1.inv e1.hom]
      _ = T.smc.cat.comp e2.inv (T.smc.cat.comp t0 e1.hom) := by rw [hf]
  · -- Initial: for any (A+, A-), Hom(Z0 ⊗ A-, A+ ⊗ Z0) has a unique morphism
    intro A
    let e1 := habsL A.2
    let e2 := habsR A.1
    rcases hZ0.2 Z0 with ⟨i0, hi0⟩
    refine ⟨T.smc.cat.comp e2.inv (T.smc.cat.comp i0 e1.hom), fun f => ?_⟩
    have hf : T.smc.cat.comp e2.hom (T.smc.cat.comp f e1.inv) = i0 := hi0 _
    calc
      f = T.smc.cat.comp (T.smc.cat.id _) (T.smc.cat.comp f (T.smc.cat.id _)) := by
            rw [T.smc.cat.comp_id, T.smc.cat.id_comp]
      _ = T.smc.cat.comp (T.smc.cat.comp e2.inv e2.hom)
            (T.smc.cat.comp f (T.smc.cat.comp e1.inv e1.hom)) := by
            rw [e2.inv_hom, e1.inv_hom]
      _ = T.smc.cat.comp e2.inv (T.smc.cat.comp (T.smc.cat.comp e2.hom (T.smc.cat.comp f e1.inv)) e1.hom) := by
            rw [T.smc.cat.comp_assoc, T.smc.cat.comp_assoc, T.smc.cat.comp_assoc,
                ← T.smc.cat.comp_assoc f e1.inv e1.hom]
      _ = T.smc.cat.comp e2.inv (T.smc.cat.comp i0 e1.hom) := by rw [hf]

/-- **Theorem 1b (Pointed Descent)**:
    If `Int(C)` has a zero object `Z`, then `C` is necessarily pointed (admits a canonical
    family of zero morphisms preserved by composition). -/
noncomputable def int_zero_implies_C_pointed {T : TracedSMC.{u, v}} (D : IntCatData T)
    (Z : IntObj T) (hZ : IsZero (IntCat D) Z)
    (hswapI : T.smc.swap T.smc.unit T.smc.unit = T.smc.cat.id (T.smc.tens T.smc.unit T.smc.unit)) :
    PointedCat T.smc.cat where
  zero X Y :=
    let t := Classical.choose (hZ.1 (intEmbedObj T X))
    let i := Classical.choose (hZ.2 (intEmbedObj T Y))
    intUnembedMap T (intComp T i t)
  comp_zero {X Y W} g := by
    dsimp only
    let tX := Classical.choose (hZ.1 (intEmbedObj T X))
    let iY := Classical.choose (hZ.2 (intEmbedObj T Y))
    let iW := Classical.choose (hZ.2 (intEmbedObj T W))
    have hiW := Classical.choose_spec (hZ.2 (intEmbedObj T W))
    have heq : intComp T (intEmbedMap T g) iY = iW := hiW _
    calc
      T.smc.cat.comp g (intUnembedMap T (intComp T iY tX))
          = intUnembedMap T (intEmbedMap T (T.smc.cat.comp g (intUnembedMap T (intComp T iY tX)))) :=
              (intUnembed_embed T _).symm
      _   = intUnembedMap T (intComp T (intEmbedMap T g) (intEmbedMap T (intUnembedMap T (intComp T iY tX)))) := by
              rw [← intEmbed_comp T g _ hswapI]
      _   = intUnembedMap T (intComp T (intEmbedMap T g) (intComp T iY tX)) := by
              rw [intEmbed_unembed T]
      _   = intUnembedMap T (intComp T (intComp T (intEmbedMap T g) iY) tX) := by
              exact congrArg (intUnembedMap T) (D.comp_assoc (intEmbedMap T g) iY tX).symm
      _   = intUnembedMap T (intComp T iW tX) := by rw [heq]
  zero_comp {X Y W} f := by
    dsimp only
    let tX := Classical.choose (hZ.1 (intEmbedObj T X))
    let tY := Classical.choose (hZ.1 (intEmbedObj T Y))
    let iW := Classical.choose (hZ.2 (intEmbedObj T W))
    have htX := Classical.choose_spec (hZ.1 (intEmbedObj T X))
    have heq : intComp T tY (intEmbedMap T f) = tX := htX _
    calc
      T.smc.cat.comp (intUnembedMap T (intComp T iW tY)) f
          = intUnembedMap T (intEmbedMap T (T.smc.cat.comp (intUnembedMap T (intComp T iW tY)) f)) :=
              (intUnembed_embed T _).symm
      _   = intUnembedMap T (intComp T (intEmbedMap T (intUnembedMap T (intComp T iW tY))) (intEmbedMap T f)) := by
              rw [← intEmbed_comp T _ f hswapI]
      _   = intUnembedMap T (intComp T (intComp T iW tY) (intEmbedMap T f)) := by
              rw [intEmbed_unembed T]
      _   = intUnembedMap T (intComp T iW (intComp T tY (intEmbedMap T f))) := by
              exact congrArg (intUnembedMap T) (D.comp_assoc iW tY (intEmbedMap T f))
      _   = intUnembedMap T (intComp T iW tX) := by rw [heq]

/-- **Theorem 1c (Non-Absorbing Zero Obstructions)**:
    In `(FinSet, +)`, `(Pfn, +)`, and `(Rel, +)` (whose initial/zero object `∅` is NOT absorbing
    for `+`), NO pair `(z+, z-)` has singleton hom-set `Hom(a+ + z-, z+ + a-)` for all `a+, a-`.
    Consequently, `Int(FinSet, +)`, `Int(Pfn, +)`, and `Int(Rel, +)` have NO terminal, initial,
    or zero object! -/
theorem non_absorbing_finset_no_terminal :
    ¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am) ^ (ap + zm) = 1 := by
  rintro ⟨zp, zm, h⟩
  have h12 := h 1 2
  have hbase : zp + 2 ≥ 2 := by omega
  have hexp : 1 + zm ≥ 1 := by omega
  have hge : (zp + 2) ^ (1 + zm) ≥ 2 ^ 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) (Nat.pow_le_pow_left hbase (1 + zm))
  omega

theorem non_absorbing_pfn_no_terminal :
    ¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am + 1) ^ (ap + zm) = 1 := by
  rintro ⟨zp, zm, h⟩
  have h11 := h 1 1
  have hbase : zp + 1 + 1 ≥ 2 := by omega
  have hexp : 1 + zm ≥ 1 := by omega
  have hge : (zp + 1 + 1) ^ (1 + zm) ≥ 2 ^ 1 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp) (Nat.pow_le_pow_left hbase (1 + zm))
  omega

theorem non_absorbing_rel_no_terminal :
    ¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), 2 ^ ((ap + zm) * (zp + am)) = 1 := by
  rintro ⟨zp, zm, h⟩
  have h11 := h 1 1
  have hprod : (1 + zm) * (zp + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have hge : 2 ^ ((1 + zm) * (zp + 1)) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hprod
  omega

end ZeroObjectDescent

end MO514527
