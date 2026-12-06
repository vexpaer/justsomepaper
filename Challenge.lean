module
@[expose] public section

namespace MO514527

structure Cat.{u, v} where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  comp_assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp (comp h g) f = comp h (comp g f)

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

def polyAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

def polySum : List Nat → Nat
  | [] => 0
  | x :: xs => x + polySum xs

def IsNoShift (p : List Nat) : Prop :=
  polySum p = 0 ∨ polyAt p 0 ≥ 1

theorem noShift_zero : IsNoShift [] := Or.inl rfl
theorem noShift_unit : IsNoShift [1] := Or.inr (by decide)

structure NoShiftObj where
  dims : List Nat
  noShift : IsNoShift dims

abbrev IntNoShiftObj := NoShiftObj × NoShiftObj

def sumFin : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

def phiDim (Ap Am : List Nat) : Int → Nat
  | Int.ofNat d => sumFin Am.length (fun j => polyAt Ap (j + d) * polyAt Am j)
  | Int.negSucc d => sumFin Ap.length (fun i => polyAt Ap i * polyAt Am (i + (d + 1)))

def f2Dot : {m : Nat} → (Fin m → Bool) → (Fin m → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, u, v => xor (u ⟨0, Nat.zero_lt_succ _⟩ && v ⟨0, Nat.zero_lt_succ _⟩)
                       (f2Dot (fun i => u i.succ) (fun i => v i.succ))

theorem f2Dot_false_left : ∀ {m : Nat} (v : Fin m → Bool), f2Dot (fun _ => false) v = false
  | 0, _ => rfl
  | _ + 1, v => by simp [f2Dot, f2Dot_false_left]

theorem f2Dot_false_right : ∀ {m : Nat} (u : Fin m → Bool), f2Dot u (fun _ => false) = false
  | 0, _ => rfl
  | _ + 1, u => by simp [f2Dot, f2Dot_false_right]

theorem f2Dot_xor_left : ∀ {m : Nat} (u1 u2 v : Fin m → Bool),
    f2Dot (fun i => xor (u1 i) (u2 i)) v = xor (f2Dot u1 v) (f2Dot u2 v)
  | 0, _, _, _ => rfl
  | _ + 1, u1, u2, v => by
    simp only [f2Dot, f2Dot_xor_left]
    cases u1 ⟨0, Nat.zero_lt_succ _⟩ <;> cases u2 ⟨0, Nat.zero_lt_succ _⟩ <;>
    cases v ⟨0, Nat.zero_lt_succ _⟩ <;> cases f2Dot (fun i => u1 i.succ) (fun i => v i.succ) <;>
    cases f2Dot (fun i => u2 i.succ) (fun i => v i.succ) <;> rfl

theorem f2Dot_delta_left : ∀ {m : Nat} (a : Fin m) (v : Fin m → Bool),
    f2Dot (fun i => decide (a = i)) v = v a
  | 0, a, _ => Fin.elim0 a
  | m + 1, ⟨0, _⟩, v => by
    simp only [f2Dot, decide_true, Bool.true_and]
    have h0 : (fun i : Fin m => decide ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = i.succ)) =
              (fun _ => false) := by
      funext i; simp [Fin.ext_iff]
    rw [h0, f2Dot_false_left, Bool.xor_false]
  | m + 1, ⟨a + 1, ha⟩, v => by
    simp only [f2Dot]
    have hne : decide ((⟨a + 1, ha⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩) = false := by
      simp [Fin.ext_iff]
    rw [hne, Bool.false_and, Bool.false_xor]
    have hsucc : (fun i : Fin m => decide ((⟨a + 1, ha⟩ : Fin (m + 1)) = i.succ)) =
                 (fun i : Fin m => decide ((⟨a, Nat.lt_of_succ_lt_succ ha⟩ : Fin m) = i)) := by
      funext i; simp [Fin.ext_iff]
    rw [hsucc]
    exact f2Dot_delta_left ⟨a, Nat.lt_of_succ_lt_succ ha⟩ (fun i => v i.succ)

theorem f2Dot_delta_right : ∀ {m : Nat} (u : Fin m → Bool) (b : Fin m),
    f2Dot u (fun i => decide (i = b)) = u b
  | 0, _, b => Fin.elim0 b
  | m + 1, u, ⟨0, _⟩ => by
    simp only [f2Dot, decide_true, Bool.and_true]
    have h0 : (fun i : Fin m => decide (i.succ = (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)))) =
              (fun _ => false) := by
      funext i; simp [Fin.ext_iff]
    rw [h0, f2Dot_false_right, Bool.xor_false]
  | m + 1, u, ⟨b + 1, hb⟩ => by
    simp only [f2Dot]
    have hne : decide ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = ⟨b + 1, hb⟩) = false := by
      simp [Fin.ext_iff]
    rw [hne, Bool.and_false, Bool.false_xor]
    have hsucc : (fun i : Fin m => decide (i.succ = (⟨b + 1, hb⟩ : Fin (m + 1)))) =
                 (fun i : Fin m => decide (i = (⟨b, Nat.lt_of_succ_lt_succ hb⟩ : Fin m))) := by
      funext i; simp [Fin.ext_iff]
    rw [hsucc]
    exact f2Dot_delta_right (fun i => u i.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩

theorem f2Dot_assoc : ∀ {m n : Nat} (a : Fin m → Bool) (M : Fin m → Fin n → Bool) (b : Fin n → Bool),
    f2Dot (fun j => f2Dot a (fun i => M i j)) b =
    f2Dot a (fun i => f2Dot (fun j => M i j) b)
  | 0, _, _, _, _ => by simp [f2Dot, f2Dot_false_left]
  | _ + 1, _, a, M, b => by
    simp only [f2Dot]
    rw [f2Dot_xor_left, ← f2Dot_assoc]
    congr 1
    cases a ⟨0, Nat.zero_lt_succ _⟩
    · simp [f2Dot_false_left]
    · simp

def IntNoShiftCat : Cat.{0, 0} where
  Obj := IntNoShiftObj
  Hom A B := (k : Int) → Fin (phiDim B.1.dims B.2.dims k) → Fin (phiDim A.1.dims A.2.dims k) → Bool
  id _ _ i j := decide (i = j)
  comp g f k r c := f2Dot (fun m => g k r m) (fun m => f k m c)
  id_comp f := by funext k r c; exact f2Dot_delta_left r (fun m => f k m c)
  comp_id f := by funext k r c; exact f2Dot_delta_right (fun m => f k r m) c
  comp_assoc h g f := by
    funext k r c; exact f2Dot_assoc (fun m => h k r m) (fun m j => g k m j) (fun j => f k j c)

@[reducible] def zeroNoShiftObj : IntNoShiftObj := (⟨[], noShift_zero⟩, ⟨[], noShift_zero⟩)

def witnessA : IntNoShiftCat.Obj := (⟨[1, 1], Or.inr (by decide)⟩, ⟨[1], noShift_unit⟩)
def witnessB : IntNoShiftCat.Obj := (⟨[1], noShift_unit⟩, ⟨[2, 1], Or.inr (by decide)⟩)

theorem mo514527_complete_resolution :
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am) ^ (ap + zm) = 1) ∧
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), (zp + am + 1) ^ (ap + zm) = 1) ∧
    (¬ ∃ (zp zm : Nat), ∀ (ap am : Nat), 2 ^ ((ap + zm) * (zp + am)) = 1) ∧
    IsZero IntNoShiftCat zeroNoShiftObj ∧
    (¬ ∃ (P : IntNoShiftObj), Nonempty (IsBinaryProduct IntNoShiftCat witnessA witnessB P)) ∧
    (¬ ∃ (S : IntNoShiftObj),
      Nonempty (IsBinaryCoproduct IntNoShiftCat (witnessA.2, witnessA.1) (witnessB.2, witnessB.1) S)) := by sorry

end MO514527
