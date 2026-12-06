module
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

public import MO469031.IsbellCore

@[expose] public section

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

/-- Theorem 2.2 (Idempotent Retract Self-Duality):
    For EVERY monoid A and EVERY idempotent e ∈ A (e * e = e),
    the principal left ideal Ae is Isbell self-dual. -/
theorem idempotent_ideal_isbellSelfDual {A : Type} [Monoid A] {e : A}
    (he : Monoid.mul e e = e) : IsIsbellSelfDual (principalLeftIdeal A e) := by
  let I := principalLeftIdeal A e
  let incl : LeftHom I (regLeft A) := ⟨Subtype.val, fun _ _ => rfl⟩
  let eVal : I.X := ⟨e, ⟨Monoid.one, (Monoid.one_mul e).symm⟩⟩
  have hmul_e : ∀ x : I.X, Monoid.mul x.val e = x.val := by
    intro x; obtain ⟨a, ha⟩ := x.property
    rw [ha, Monoid.mul_assoc, he]
  constructor
  · intro x1 x2 h
    exact Subtype.ext (congrArg (fun Φ => Φ.toFun incl) h)
  · intro Φ
    have hincl_e : (isbellO I).rsmul incl e = incl := by
      apply LeftHom.ext; intro x; exact hmul_e x
    have hΦ_e : Monoid.mul (Φ.toFun incl) e = Φ.toFun incl := by
      calc Monoid.mul (Φ.toFun incl) e
          = Φ.toFun ((isbellO I).rsmul incl e) := (Φ.map_rsmul incl e).symm
        _ = Φ.toFun incl := by rw [hincl_e]
    let u : I.X := ⟨Φ.toFun incl, ⟨Φ.toFun incl, hΦ_e.symm⟩⟩
    refine ⟨u, ?_⟩
    apply RightHom.ext; intro f
    have hf_e : Monoid.mul e (f.toFun eVal) = f.toFun eVal := by
      have h1 := f.map_smul e eVal
      have h2 : I.smul e eVal = eVal := Subtype.ext he
      rw [h2] at h1
      exact h1.symm
    have hf_eq : f = (isbellO I).rsmul incl (f.toFun eVal) := by
      apply LeftHom.ext; intro x
      obtain ⟨a, ha⟩ := x.property
      have hx : x = I.smul a eVal := Subtype.ext ha
      calc f.toFun x
          = f.toFun (I.smul a eVal) := congrArg f.toFun hx
        _ = Monoid.mul a (f.toFun eVal) := f.map_smul a eVal
        _ = Monoid.mul a (Monoid.mul e (f.toFun eVal)) := by rw [hf_e]
        _ = Monoid.mul (Monoid.mul a e) (f.toFun eVal) := (Monoid.mul_assoc a e _).symm
        _ = Monoid.mul x.val (f.toFun eVal) := by rw [← ha]
    calc f.toFun u
        = ((isbellO I).rsmul incl (f.toFun eVal)).toFun u := by rw [← hf_eq]
      _ = Monoid.mul (Φ.toFun incl) (f.toFun eVal) := rfl
      _ = Φ.toFun ((isbellO I).rsmul incl (f.toFun eVal)) := (Φ.map_rsmul incl (f.toFun eVal)).symm
      _ = Φ.toFun f := by rw [← hf_eq]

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

/-- N_{m+1} has ONLY TWO idempotents: 0 (`none`) and 1 (`some 0`). -/
theorem nilpMon_idempotents (m : Nat) (e : NilpMon m) (he : Monoid.mul e e = e) :
    e = none ∨ e = Monoid.one := by
  cases e with
  | none => exact Or.inl rfl
  | some i =>
    right
    change NilpMon.mul (some i) (some i) = some i at he
    simp only [NilpMon.mul] at he
    by_cases h : i.val + i.val < m + 1
    · simp only [h, dite_true] at he
      have hv : i.val + i.val = i.val := congrArg Fin.val (Option.some.inj he)
      apply congrArg some; apply Fin.ext; dsimp; omega
    · simp only [h, dite_false] at he
      cases he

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

/-- Theorem 2.3 (Infinite Non-Idempotent Self-Dual Family):
    For EVERY m >= 1 and EVERY k <= m, the principal ideal I_k = N_{m+1} * x^k is
    Isbell self-dual (and for 1 <= k <= m, its generator x^k is NOT idempotent)! -/
theorem nilpMon_ideal_isbellSelfDual (m k : Nat) (hk : k ≤ m) :
    IsIsbellSelfDual (nilpIdealAct m k) := by
  let I := nilpIdealAct m k
  let incl : LeftHom I (regLeft (NilpMon m)) := ⟨Subtype.val, fun _ _ => rfl⟩
  let zeroHom : LeftHom I (regLeft (NilpMon m)) :=
    ⟨fun _ => none, fun a _ => by cases a <;> rfl⟩
  let gen : I.X := ⟨some ⟨k, by omega⟩, by simp [inNilpIdeal]⟩
  let zeroEl : I.X := ⟨none, trivial⟩
  constructor
  · intro x1 x2 h
    exact Subtype.ext (congrArg (fun Φ => Φ.toFun incl) h)
  · intro Φ
    have hΦ_zero : Φ.toFun zeroHom = none := by
      have hz : (isbellO I).rsmul zeroHom none = zeroHom := by
        apply LeftHom.ext; intro x; rfl
      calc Φ.toFun zeroHom
          = Φ.toFun ((isbellO I).rsmul zeroHom none) := by rw [hz]
        _ = Monoid.mul (Φ.toFun zeroHom) none := Φ.map_rsmul zeroHom none
        _ = none := by cases Φ.toFun zeroHom <;> rfl
    have hmem_of_ann : ∀ u : NilpMon m,
        (∀ c : NilpMon m, (∀ x : I.X, Monoid.mul x.val c = none) → Monoid.mul u c = none) →
        inNilpIdeal m k u := by
      intro u hann
      cases u with
      | none => trivial
      | some j =>
        by_cases hk0 : k = 0
        · subst hk0; exact Nat.zero_le _
        · let c : NilpMon m := some ⟨m + 1 - k, by omega⟩
          have hc : ∀ x : I.X, Monoid.mul x.val c = none := by
            intro x
            cases hx : x.val with
            | none => rfl
            | some i =>
              have hi : k ≤ i.val := by have := x.property; rw [hx] at this; exact this
              change NilpMon.mul (some i) (some ⟨m + 1 - k, by omega⟩) = none
              simp only [NilpMon.mul]
              have hge : ¬ (i.val + (m + 1 - k) < m + 1) := by omega
              simp [hge]
          have huc := hann c hc
          change NilpMon.mul (some j) (some ⟨m + 1 - k, by omega⟩) = none at huc
          simp only [NilpMon.mul] at huc
          by_cases hjk : k ≤ j.val
          · exact hjk
          · exfalso
            have hlt : j.val + (m + 1 - k) < m + 1 := by omega
            simp [hlt] at huc
    have hu_mem : inNilpIdeal m k (Φ.toFun incl) := by
      apply hmem_of_ann
      intro c hc
      have hrc : (isbellO I).rsmul incl c = zeroHom := by
        apply LeftHom.ext; intro x; exact hc x
      calc Monoid.mul (Φ.toFun incl) c
          = Φ.toFun ((isbellO I).rsmul incl c) := (Φ.map_rsmul incl c).symm
        _ = Φ.toFun zeroHom := by rw [hrc]
        _ = none := hΦ_zero
    let u : I.X := ⟨Φ.toFun incl, hu_mem⟩
    refine ⟨u, ?_⟩
    apply RightHom.ext; intro f
    have hf_zero : f.toFun zeroEl = none := by
      have hz : I.smul none zeroEl = zeroEl := Subtype.ext rfl
      calc f.toFun zeroEl
          = f.toFun (I.smul none zeroEl) := by rw [hz]
        _ = Monoid.mul none (f.toFun zeroEl) := f.map_smul none zeroEl
        _ = none := rfl
    have hfg_mem : inNilpIdeal m k (f.toFun gen) := by
      apply hmem_of_ann
      intro c hc
      have hcomm : ∀ a b : NilpMon m, Monoid.mul a b = Monoid.mul b a := by
        intro a b; cases a with
        | none => cases b <;> rfl
        | some i => cases b with
          | none => rfl
          | some j =>
            change NilpMon.mul (some i) (some j) = NilpMon.mul (some j) (some i)
            simp only [NilpMon.mul]
            by_cases h : i.val + j.val < m + 1
            · have h' : j.val + i.val < m + 1 := by omega
              simp only [h, h', dite_true]; congr 1; apply Fin.ext; dsimp; omega
            · have h' : ¬ (j.val + i.val < m + 1) := by omega
              simp only [h, h', dite_false]
      have hcg : I.smul c gen = zeroEl := Subtype.ext ((hcomm c gen.val).trans (hc gen))
      calc Monoid.mul (f.toFun gen) c
          = Monoid.mul c (f.toFun gen) := hcomm _ _
        _ = f.toFun (I.smul c gen) := (f.map_smul c gen).symm
        _ = f.toFun zeroEl := by rw [hcg]
        _ = none := hf_zero
    have hf_factor : ∃ s : NilpMon m, f = (isbellO I).rsmul incl s := by
      cases hfg : f.toFun gen with
      | none =>
        refine ⟨none, ?_⟩
        apply LeftHom.ext; intro x
        cases hx : x.val with
        | none =>
          have hx0 : x = zeroEl := Subtype.ext hx
          rw [hx0, hf_zero]; rfl
        | some j =>
          have hj : k ≤ j.val := by have := x.property; rw [hx] at this; exact this
          let a : NilpMon m := some ⟨j.val - k, by omega⟩
          have hxa : x = I.smul a gen := by
            apply Subtype.ext; rw [hx]
            change some j = NilpMon.mul (some ⟨j.val - k, by omega⟩) (some ⟨k, by omega⟩)
            simp only [NilpMon.mul]
            have hlt : j.val - k + k < m + 1 := by omega
            simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
          rw [hxa, f.map_smul a gen, hfg]
          change Monoid.mul a none = Monoid.mul (I.smul a gen).val none
          cases a <;> cases (I.smul _ gen).val <;> rfl
      | some r =>
        have hr : k ≤ r.val := by rw [hfg] at hfg_mem; exact hfg_mem
        let s : NilpMon m := some ⟨r.val - k, by omega⟩
        refine ⟨s, ?_⟩
        apply LeftHom.ext; intro x
        cases hx : x.val with
        | none =>
          have hx0 : x = zeroEl := Subtype.ext hx
          rw [hx0, hf_zero]; rfl
        | some j =>
          have hj : k ≤ j.val := by have := x.property; rw [hx] at this; exact this
          let a : NilpMon m := some ⟨j.val - k, by omega⟩
          have hxa : x = I.smul a gen := by
            apply Subtype.ext; rw [hx]
            change some j = NilpMon.mul (some ⟨j.val - k, by omega⟩) (some ⟨k, by omega⟩)
            simp only [NilpMon.mul]
            have hlt : j.val - k + k < m + 1 := by omega
            simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
          have hgs : Monoid.mul gen.val s = some r := by
            change NilpMon.mul (some ⟨k, by omega⟩) (some ⟨r.val - k, by omega⟩) = some r
            simp only [NilpMon.mul]
            have hlt : k + (r.val - k) < m + 1 := by omega
            simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
          calc f.toFun x
              = f.toFun (I.smul a gen) := congrArg f.toFun hxa
            _ = Monoid.mul a (f.toFun gen) := f.map_smul a gen
            _ = Monoid.mul a (Monoid.mul gen.val s) := by rw [hfg, hgs]
            _ = Monoid.mul (Monoid.mul a gen.val) s := (Monoid.mul_assoc a gen.val s).symm
            _ = Monoid.mul x.val s := by rw [hxa]; rfl
    obtain ⟨s, hs⟩ := hf_factor
    calc f.toFun u
        = ((isbellO I).rsmul incl s).toFun u := by rw [hs]
      _ = Monoid.mul (Φ.toFun incl) s := rfl
      _ = Φ.toFun ((isbellO I).rsmul incl s) := (Φ.map_rsmul incl s).symm
      _ = Φ.toFun f := by rw [← hs]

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

/-- Avery-Leinster's Exceptional Self-Dual Group Action: C_2 ⊔ C_2 is Isbell self-dual over C_2! -/
theorem C2_coprod_isbellSelfDual : IsIsbellSelfDual C2Coprod := by
  let f0 : LeftHom C2Coprod (regLeft C2) :=
    ⟨fun p => p.2, fun _ _ => rfl⟩
  let f1 : LeftHom C2Coprod (regLeft C2) :=
    ⟨fun p => if p.1 then xor true p.2 else p.2,
     fun g p => by cases g <;> cases p with | mk b c => cases b <;> cases c <;> rfl⟩
  constructor
  · intro p1 p2 h
    have h0 : f0.toFun p1 = f0.toFun p2 := congrArg (fun Φ => Φ.toFun f0) h
    have h1 : f1.toFun p1 = f1.toFun p2 := congrArg (fun Φ => Φ.toFun f1) h
    cases p1 with | mk b1 c1 => cases p2 with | mk b2 c2 =>
      cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> first | rfl | (simp [f0, f1] at h0 h1)
  · intro Φ
    let a0 := Φ.toFun f0
    let a1 := Φ.toFun f1
    refine ⟨(xor a0 a1, a0), ?_⟩
    apply RightHom.ext; intro f
    have hfeval : ∀ (b c : Bool), f.toFun (b, c) = xor c (f.toFun (b, false)) := by
      intro b c
      have hact : (b, c) = C2Coprod.smul c (b, false) := by cases c <;> rfl
      rw [hact, f.map_smul c (b, false)]
      rfl
    have hf_cases : f = (isbellO C2Coprod).rsmul f0 (f.toFun (false, false)) ∨
                    f = (isbellO C2Coprod).rsmul f1 (f.toFun (false, false)) := by
      cases hff : f.toFun (false, false) <;> cases htf : f.toFun (true, false)
      · left; apply LeftHom.ext; rintro ⟨b, c⟩; rw [hfeval]; cases b <;> cases c <;> (simp [isbellO, f0, hff, htf]; try rfl)
      · right; apply LeftHom.ext; rintro ⟨b, c⟩; rw [hfeval]; cases b <;> cases c <;> (simp [isbellO, f1, hff, htf]; try rfl)
      · right; apply LeftHom.ext; rintro ⟨b, c⟩; rw [hfeval]; cases b <;> cases c <;> (simp [isbellO, f1, hff, htf]; try rfl)
      · left; apply LeftHom.ext; rintro ⟨b, c⟩; rw [hfeval]; cases b <;> cases c <;> (simp [isbellO, f0, hff, htf]; try rfl)
    rcases hf_cases with hf | hf
    · rw [hf, Φ.map_rsmul f0]
      change xor a0 (f.toFun (false, false)) = xor a0 (f.toFun (false, false))
      rfl
    · rw [hf, Φ.map_rsmul f1]
      change xor (if xor a0 a1 then xor true a0 else a0) (f.toFun (false, false)) =
             xor a1 (f.toFun (false, false))
      cases a0 <;> cases a1 <;> rfl

end MO469031
