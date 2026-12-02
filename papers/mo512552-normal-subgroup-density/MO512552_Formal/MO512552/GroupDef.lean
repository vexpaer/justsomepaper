/-
  MO512552/GroupDef.lean
  Abstract groups, subgroups, normal subgroups, finite index via left cosets,
  residual finiteness, infinitude, exact finite-index subgroup counting,
  product splitting theorem, and the α = 1 case (G = ℤ).
  Pure Lean 4.36.0 — zero Mathlib dependencies.
-/

import MO512552.RatReal

namespace MO512552

/-! ### 1. Bijections (`Equiv`), Bezout identity, and `Fin` cardinality helpers -/

/-- Elementary Euclidean Bezout coefficients: `a * u + b * v = gcd a b`. -/
def bezout (a b : Nat) : Int × Int :=
  if h : b = 0 then (1, 0)
  else
    have _ : 0 < b := Nat.pos_of_ne_zero h
    let (u, v) := bezout b (a % b)
    (v, u - v * ((a / b : Nat) : Int))
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem bezout_spec (a b : Nat) :
    (a : Int) * (bezout a b).1 + (b : Int) * (bezout a b).2 = (Nat.gcd a b : Int) := by
  unfold bezout
  split
  · rename_i hb
    subst hb; simp [Nat.gcd_zero_right]
  · rename_i hb
    have hpos : 0 < b := Nat.pos_of_ne_zero hb
    have ih := bezout_spec b (a % b)
    rw [Nat.gcd_comm a b, Nat.gcd_rec]
    simp only
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have := Nat.div_add_mod a b
      have h1 : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := congrArg Int.ofNat this.symm
      simpa [Int.natCast_add, Int.natCast_mul] using h1
    let u := (bezout b (a % b)).1
    let v := (bezout b (a % b)).2
    have h1 : (a : Int) * v + (b : Int) * (u - v * ((a / b : Nat) : Int))
        = (b : Int) * u + ((a % b : Nat) : Int) * v := by
      rw [hdiv, Int.add_mul, Int.mul_sub]
      have hcomm : (b : Int) * (v * ((a / b : Nat) : Int)) = (b : Int) * ((a / b : Nat) : Int) * v := by ac_rfl
      rw [hcomm]; omega
    change (a : Int) * v + (b : Int) * (u - v * ((a / b : Nat) : Int)) = ((a % b).gcd b : Int)
    rw [h1, Nat.gcd_comm]
    exact ih
termination_by b
decreasing_by exact Nat.mod_lt a hpos

structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

namespace Equiv

def refl (α : Type u) : Equiv α α where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def symm (e : Equiv α β) : Equiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def trans (e₁ : Equiv α β) (e₂ : Equiv β γ) : Equiv α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by simp [e₂.left_inv, e₁.left_inv]
  right_inv c := by simp [e₁.right_inv, e₂.right_inv]

def prodCongr (e₁ : Equiv α₁ β₁) (e₂ : Equiv α₂ β₂) : Equiv (α₁ × α₂) (β₁ × β₂) where
  toFun p := (e₁.toFun p.1, e₂.toFun p.2)
  invFun q := (e₁.invFun q.1, e₂.invFun q.2)
  left_inv p := by simp [e₁.left_inv, e₂.left_inv]
  right_inv q := by simp [e₁.right_inv, e₂.right_inv]

def finProd (m n : Nat) : Equiv (Fin m × Fin n) (Fin (m * n)) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have hmul : p.1.val * n + n ≤ m * n := by
      have : (p.1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega⟩
  invFun k :=
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    (⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩,
     ⟨k.val % n, Nat.mod_lt k.val hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    have h2 := p.2.isLt
    ext
    · simp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt h2, Nat.add_zero]
    · simp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  right_inv k := by
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    ext
    simp only
    rw [Nat.mul_comm (k.val / n) n]
    exact Nat.div_add_mod k.val n

def finSum (m n : Nat) : Equiv (Sum (Fin m) (Fin n)) (Fin (m + n)) where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩
    | Sum.inr j => ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩
  invFun k :=
    if h : k.val < m then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - m, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have hnot : ¬(m + j.val < m) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; simp; omega

/-- Pigeonhole principle: an injection `Fin m → Fin n` implies `m ≤ n`. -/
theorem le_of_inj_fin : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ i j, f i = f j → i = j) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, hinj => by
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y := f last
    let g : Fin m → Fin n := fun i =>
      let fi := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if h : fi.val < y.val then ⟨fi.val, by omega⟩
      else ⟨fi.val - 1, by
        have hne : fi ≠ y := fun heq => by
          have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
          have : i.val = m := congrArg Fin.val this
          omega
        have hval : fi.val ≠ y.val := fun hv => hne (Fin.ext hv)
        omega⟩
    have hginj : ∀ i j, g i = g j → i = j := by
      intro i j heq
      dsimp only [g] at heq
      have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ y.val := fun hv => by
        have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last (Fin.ext hv)
        have : i.val = m := congrArg Fin.val this; omega
      have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ y.val := fun hv => by
        have := hinj ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ last (Fin.ext hv)
        have : j.val = m := congrArg Fin.val this; omega
      have hval : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by
        split at heq <;> split at heq <;> (have hv := congrArg Fin.val heq; simp at hv; omega)
      have hpair : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        hinj _ _ (Fin.ext hval)
      have hv : i.val = j.val := congrArg (fun x : Fin (m + 1) => x.val) hpair
      exact Fin.ext hv
    exact Nat.succ_le_succ (le_of_inj_fin g hginj)

theorem fin_eq_of_equiv {m n : Nat} (e : Equiv (Fin m) (Fin n)) : m = n := by
  have h1 : m ≤ n := le_of_inj_fin e.toFun fun i j h => by
    have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
  have h2 : n ≤ m := le_of_inj_fin e.invFun fun i j h => by
    have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this
  omega

/-- Sigma type over `Fin n` with fibers `Fin (f i)` has cardinality `∑_{i < n} f i`. -/
def finSumRec : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumRec n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

def sigmaFinEquiv : (n : Nat) → (f : Fin n → Nat) →
    Equiv (Sigma (fun i : Fin n => Fin (f i))) (Fin (finSumRec n f))
  | 0, _ => {
      toFun := fun s => Fin.elim0 s.1
      invFun := fun k => Fin.elim0 k
      left_inv := fun s => Fin.elim0 s.1
      right_inv := fun k => Fin.elim0 k
    }
  | n + 1, f =>
    let ih := sigmaFinEquiv n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let splitEquiv : Equiv (Sigma (fun i : Fin (n + 1) => Fin (f i)))
        (Sum (Sigma (fun i : Fin n => Fin (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
             (Fin (f ⟨n, Nat.lt_succ_self n⟩))) := {
      toFun := fun ⟨i, x⟩ =>
        if h : i.val < n then Sum.inl ⟨⟨i.val, h⟩, x⟩
        else
          have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; simp only; omega)
          Sum.inr (heq ▸ x)
      invFun := fun s => match s with
        | Sum.inl ⟨i, x⟩ => ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, x⟩
        | Sum.inr x => ⟨⟨n, Nat.lt_succ_self n⟩, x⟩
      left_inv := fun ⟨i, x⟩ => by
        by_cases h : i.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]
          have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; simp only; omega)
          subst heq; rfl
      right_inv := fun s => by
        cases s with
        | inl p => simp [p.1.isLt]
        | inr x =>
          have hnot : ¬(n < n) := Nat.lt_irrefl n
          simp [hnot]
    }
    let sumCongr : Equiv
        (Sum (Sigma (fun i : Fin n => Fin (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
             (Fin (f ⟨n, Nat.lt_succ_self n⟩)))
        (Sum (Fin (finSumRec n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
             (Fin (f ⟨n, Nat.lt_succ_self n⟩))) := {
      toFun := fun s => match s with | Sum.inl a => Sum.inl (ih.toFun a) | Sum.inr b => Sum.inr b
      invFun := fun s => match s with | Sum.inl a => Sum.inl (ih.invFun a) | Sum.inr b => Sum.inr b
      left_inv := fun s => by cases s with | inl a => simp [ih.left_inv] | inr b => rfl
      right_inv := fun s => by cases s with | inl a => simp [ih.right_inv] | inr b => rfl
    }
    splitEquiv.trans (sumCongr.trans (finSum _ _))

/-- Helper: find index of an element in a list. -/
def listFindIdx {α : Type u} [DecidableEq α] (target : α) : (l : List α) → target ∈ l → Fin l.length
  | [], h => nomatch h
  | x :: xs, h =>
    if hx : target = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      let j := listFindIdx target xs (by
        cases h with
        | head => exact absurd rfl hx
        | tail _ ht => exact ht)
      ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem listFindIdx_getElem {α : Type u} [DecidableEq α] (target : α) :
    ∀ (l : List α) (hl : target ∈ l),
      l[(listFindIdx target l hl).val]'(listFindIdx target l hl).isLt = target
  | [], hl => nomatch hl
  | x :: xs, hl => by
    unfold listFindIdx
    by_cases hx : target = x
    · simp [hx]
    · simp only [hx, ↓reduceDIte, List.getElem_cons_succ]
      exact listFindIdx_getElem target xs _

/-- Any inhabited type injecting into `Fin k` has cardinality `1 ≤ m ≤ k`. -/
private theorem nodup_getElem_inj {α : Type u} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : x ∈ xs := by
      have : x = xs[j]'(Nat.lt_of_succ_lt_succ hj) := heq
      rw [this]; exact List.getElem_mem _
    exact absurd hmem hcons.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    have hcons := List.nodup_cons.mp hnd
    have hmem : x ∈ xs := by
      have : xs[i]'(Nat.lt_of_succ_lt_succ hi) = x := heq
      rw [← this]; exact List.getElem_mem _
    exact absurd hmem hcons.1
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have hcons := List.nodup_cons.mp hnd
    exact congrArg Nat.succ (nodup_getElem_inj hcons.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem card_of_inj_fin {α : Type u} {k : Nat} (inh : α) (f : α → Fin k)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∃ m : Nat, 1 ≤ m ∧ m ≤ k ∧ Nonempty (Equiv α (Fin m)) := by
  let hits : Nat → List (Fin k) := fun r =>
    Nat.rec [] (fun i acc =>
      if hi : i < k then
        @ite _ (∃ a : α, f a = ⟨i, hi⟩) (Classical.propDecidable _) (⟨i, hi⟩ :: acc) acc
      else acc) r
  have hhits_zero : hits 0 = [] := rfl
  have hhits_succ : ∀ r, hits (r + 1) =
      if hr : r < k then
        @ite _ (∃ a : α, f a = ⟨r, hr⟩) (Classical.propDecidable _) (⟨r, hr⟩ :: hits r) (hits r)
      else hits r := fun _ => rfl
  have hmem_aux : ∀ r (x : Fin k), x ∈ hits r ↔ x.val < r ∧ ∃ a : α, f a = x := by
    intro r
    induction r with
    | zero => intro x; simp [hhits_zero]
    | succ r ih =>
      intro x
      rw [hhits_succ]
      by_cases hr : r < k
      · simp only [hr, ↓reduceDIte]
        by_cases hex : ∃ a : α, f a = ⟨r, hr⟩
        · simp only [hex, ↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hlt, ha⟩)
            · exact ⟨Nat.lt_succ_self r, hex⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
          · rintro ⟨hlt, ha⟩
            by_cases heq : x.val = r
            · have hx : x = ⟨r, hr⟩ := Fin.ext heq
              exact Or.inl hx
            · exact Or.inr ⟨by omega, ha⟩
        · simp only [hex, ↓reduceIte, ih]
          constructor
          · rintro ⟨hlt, ha⟩; exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
          · rintro ⟨hlt, ha⟩
            by_cases heq : x.val = r
            · have hx : x = ⟨r, hr⟩ := Fin.ext heq
              exact absurd (hx ▸ ha) hex
            · exact ⟨by omega, ha⟩
      · simp only [hr, ↓reduceDIte, ih]
        constructor
        · rintro ⟨hlt, ha⟩; exact ⟨Nat.lt_succ_of_lt hlt, ha⟩
        · rintro ⟨_, ha⟩; exact ⟨by have := x.isLt; omega, ha⟩
  have hmem : ∀ x : Fin k, x ∈ hits k ↔ ∃ a : α, f a = x := fun x => by
    rw [hmem_aux k x]
    exact ⟨fun h => h.2, fun h => ⟨x.isLt, h⟩⟩
  have hnodup : ∀ r, (hits r).Nodup := by
    intro r
    induction r with
    | zero => rw [hhits_zero]; exact List.nodup_nil
    | succ r ih =>
      rw [hhits_succ]
      by_cases hr : r < k
      · simp only [hr, ↓reduceDIte]
        by_cases hex : ∃ a : α, f a = ⟨r, hr⟩
        · simp only [hex, ↓reduceIte, List.nodup_cons]
          refine ⟨fun hmemr => ?_, ih⟩
          have hlt := ((hmem_aux r ⟨r, hr⟩).mp hmemr).1
          exact Nat.lt_irrefl r hlt
        · simp only [hex, ↓reduceIte]; exact ih
      · simp only [hr, ↓reduceDIte]; exact ih
  let L := hits k
  have hlen_le : L.length ≤ k := by
    have aux : ∀ r, (hits r).length ≤ r := by
      intro r
      induction r with
      | zero => rw [hhits_zero]; exact Nat.le_refl 0
      | succ r ih =>
        rw [hhits_succ]
        by_cases hr : r < k
        · simp only [hr, ↓reduceDIte]
          by_cases hex : ∃ a : α, f a = ⟨r, hr⟩
          · simp only [hex, ↓reduceIte, List.length_cons]; omega
          · simp only [hex, ↓reduceIte]; omega
        · simp only [hr, ↓reduceDIte]; omega
    exact aux k
  have hlen_pos : 1 ≤ L.length := by
    have hm0 : f inh ∈ L := (hmem (f inh)).mpr ⟨inh, rfl⟩
    cases hL : L with
    | nil => rw [hL] at hm0; cases hm0
    | cons _ _ => simp
  have hnd : L.Nodup := hnodup k
  let toIdx : α → Fin L.length := fun a =>
    listFindIdx (f a) L ((hmem (f a)).mpr ⟨a, rfl⟩)
  let invF : Fin L.length → α := fun i =>
    Classical.choose ((hmem (L[i.val]'i.isLt)).mp (List.getElem_mem i.isLt))
  have hinv_spec : ∀ i : Fin L.length, f (invF i) = L[i.val]'i.isLt := fun i =>
    Classical.choose_spec ((hmem (L[i.val]'i.isLt)).mp (List.getElem_mem i.isLt))
  refine ⟨L.length, hlen_pos, hlen_le, ⟨{
    toFun := toIdx
    invFun := invF
    left_inv := fun a => hinj _ _ (by
      rw [hinv_spec]
      exact listFindIdx_getElem (f a) L _)
    right_inv := fun i => by
      have h1 : L[(toIdx (invF i)).val]'(toIdx (invF i)).isLt = L[i.val]'i.isLt := by
        rw [listFindIdx_getElem (f (invF i)) L _, hinv_spec]
      exact Fin.ext (nodup_getElem_inj hnd _ _ h1)
  }⟩⟩

end Equiv

/-! ### 2. Abstract Groups, Subgroups, Index, Residual Finiteness -/

class Group (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

namespace Group

variable {G : Type u} [Group G]

def pow (a : G) : Nat → G
  | 0 => Group.one
  | n + 1 => Group.mul (pow a n) a

def zpow (a : G) : Int → G
  | Int.ofNat n => pow a n
  | Int.negSucc n => Group.inv (pow a (n + 1))

theorem mul_left_cancel {a b c : G} (h : mul a b = mul a c) : b = c := by
  have := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at this
  exact this

theorem mul_right_cancel {a b c : G} (h : mul b a = mul c a) : b = c := by
  have := congrArg (fun x => mul x (inv a)) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at this
  exact this

theorem inv_one : inv (one : G) = one := by
  apply mul_left_cancel (a := (one : G))
  rw [mul_inv_cancel, mul_one]

theorem inv_inv (a : G) : inv (inv a) = a := by
  apply mul_left_cancel (a := inv a)
  rw [mul_inv_cancel, inv_mul_cancel]

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  apply mul_left_cancel (a := mul a b)
  rw [mul_inv_cancel, mul_assoc, ← mul_assoc b, mul_inv_cancel, one_mul, mul_inv_cancel]

theorem pow_add (a : G) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih =>
    rw [Nat.add_succ, pow, ih, pow, mul_assoc]

theorem pow_mul (a : G) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ih, pow]

theorem pow_one (a : G) : pow a 1 = a := by
  simp [pow, one_mul]

theorem one_pow (n : Nat) : pow (one : G) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow, ih, mul_one]

end Group

instance prodGroup {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] : Group (G₁ × G₂) where
  mul a b := (Group.mul a.1 b.1, Group.mul a.2 b.2)
  one := (Group.one, Group.one)
  inv a := (Group.inv a.1, Group.inv a.2)
  mul_assoc _ _ _ := Prod.ext (Group.mul_assoc _ _ _) (Group.mul_assoc _ _ _)
  one_mul _ := Prod.ext (Group.one_mul _) (Group.one_mul _)
  mul_one _ := Prod.ext (Group.mul_one _) (Group.mul_one _)
  inv_mul_cancel _ := Prod.ext (Group.inv_mul_cancel _) (Group.inv_mul_cancel _)
  mul_inv_cancel _ := Prod.ext (Group.mul_inv_cancel _) (Group.mul_inv_cancel _)

theorem prodGroup_pow {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (a : G₁ × G₂) (n : Nat) : Group.pow a n = (Group.pow a.1 n, Group.pow a.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext (congrArg (fun p => Group.mul p.1 a.1) ih) (congrArg (fun p => Group.mul p.2 a.2) ih)

structure Subgroup (G : Type u) [Group G] where
  mem : G → Prop
  one_mem : mem Group.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (Group.mul a b)
  inv_mem : ∀ {a}, mem a → mem (Group.inv a)

namespace Subgroup

variable {G : Type u} [Group G]

theorem ext {H₁ H₂ : Subgroup G} (h : ∀ g, H₁.mem g ↔ H₂.mem g) : H₁ = H₂ := by
  cases H₁; cases H₂
  congr
  funext g
  exact propext (h g)

theorem pow_mem (H : Subgroup G) {a : G} (ha : H.mem a) (n : Nat) : H.mem (Group.pow a n) := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem ih ha

theorem zpow_mem (H : Subgroup G) {a : G} (ha : H.mem a) (n : Int) : H.mem (Group.zpow a n) := by
  cases n with
  | ofNat m => exact pow_mem H ha m
  | negSucc m => exact H.inv_mem (pow_mem H ha (m + 1))

def IsNormal (H : Subgroup G) : Prop :=
  ∀ (g h : G), H.mem h → H.mem (Group.mul (Group.mul g h) (Group.inv g))

def top : Subgroup G where
  mem _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial

theorem top_isNormal : (top : Subgroup G).IsNormal := fun _ _ _ => trivial

def leftCosetRel (H : Subgroup G) (a b : G) : Prop :=
  H.mem (Group.mul (Group.inv a) b)

theorem leftCosetRel_refl (H : Subgroup G) (a : G) : leftCosetRel H a a := by
  unfold leftCosetRel
  rw [Group.inv_mul_cancel]
  exact H.one_mem

theorem leftCosetRel_symm (H : Subgroup G) {a b : G} (h : leftCosetRel H a b) : leftCosetRel H b a := by
  unfold leftCosetRel at *
  have h1 := H.inv_mem h
  rw [Group.mul_inv_rev, Group.inv_inv] at h1
  exact h1

theorem leftCosetRel_trans (H : Subgroup G) {a b c : G}
    (hab : leftCosetRel H a b) (hbc : leftCosetRel H b c) : leftCosetRel H a c := by
  unfold leftCosetRel at *
  have h1 := H.mul_mem hab hbc
  rw [Group.mul_assoc, ← Group.mul_assoc b, Group.mul_inv_cancel, Group.one_mul] at h1
  exact h1

def leftCosetSetoid (H : Subgroup G) : Setoid G where
  r := leftCosetRel H
  iseqv := ⟨leftCosetRel_refl H, fun h => leftCosetRel_symm H h, fun h1 h2 => leftCosetRel_trans H h1 h2⟩

abbrev LeftCoset (H : Subgroup G) := Quotient (leftCosetSetoid H)

def HasIndex (H : Subgroup G) (n : Nat) : Prop :=
  Nonempty (Equiv (LeftCoset H) (Fin n))

def HasIndexLe (H : Subgroup G) (k : Nat) : Prop :=
  ∃ n : Nat, 1 ≤ n ∧ n ≤ k ∧ HasIndex H n

theorem hasIndex_unique {H : Subgroup G} {m n : Nat} (hm : HasIndex H m) (hn : HasIndex H n) : m = n := by
  obtain ⟨em⟩ := hm
  obtain ⟨en⟩ := hn
  exact Equiv.fin_eq_of_equiv (em.symm.trans en)

theorem hasIndex_top : HasIndex (top : Subgroup G) 1 := by
  refine ⟨{
    toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
    invFun := fun _ => Quotient.mk (leftCosetSetoid top) Group.one
    left_inv := fun q => by
      induction q using Quotient.ind with | _ a =>
      exact Quotient.sound trivial
    right_inv := fun i => Fin.ext (by omega)
  }⟩

/-- Product subgroup `H₁ × H₂` inside `G₁ × G₂`. -/
def prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) : Subgroup (G₁ × G₂) where
  mem p := H₁.mem p.1 ∧ H₂.mem p.2
  one_mem := ⟨H₁.one_mem, H₂.one_mem⟩
  mul_mem ha hb := ⟨H₁.mul_mem ha.1 hb.1, H₂.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨H₁.inv_mem ha.1, H₂.inv_mem ha.2⟩

theorem isNormal_prod_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    (prod H₁ H₂).IsNormal ↔ H₁.IsNormal ∧ H₂.IsNormal := by
  constructor
  · intro hn
    refine ⟨fun g h hh => ?_, fun g h hh => ?_⟩
    · exact (hn (g, Group.one) (h, Group.one) ⟨hh, H₂.one_mem⟩).1
    · exact (hn (Group.one, g) (Group.one, h) ⟨H₁.one_mem, hh⟩).2
  · rintro ⟨h1, h2⟩ ⟨g1, g2⟩ ⟨x1, x2⟩ ⟨hx1, hx2⟩
    exact ⟨h1 g1 x1 hx1, h2 g2 x2 hx2⟩

def leftCosetProdEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) :
    Equiv (LeftCoset (prod H₁ H₂)) (LeftCoset H₁ × LeftCoset H₂) where
  toFun := Quotient.lift
    (fun p => (Quotient.mk (leftCosetSetoid H₁) p.1, Quotient.mk (leftCosetSetoid H₂) p.2))
    (fun _ _ h => Prod.ext (Quotient.sound h.1) (Quotient.sound h.2))
  invFun := fun ⟨q1, q2⟩ =>
    Quotient.lift₂ (fun a b => Quotient.mk (leftCosetSetoid (prod H₁ H₂)) (a, b))
      (fun _ _ _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩) q1 q2
  left_inv q := by
    induction q using Quotient.ind with | _ p => rfl
  right_inv p := by
    rcases p with ⟨q1, q2⟩
    induction q1 using Quotient.ind with | _ a =>
    induction q2 using Quotient.ind with | _ b => rfl

theorem hasIndex_prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {m n : Nat}
    (hm : HasIndex H₁ m) (hn : HasIndex H₂ n) :
    HasIndex (prod H₁ H₂) (m * n) := by
  obtain ⟨e1⟩ := hm
  obtain ⟨e2⟩ := hn
  exact ⟨(leftCosetProdEquiv H₁ H₂).trans ((Equiv.prodCongr e1 e2).trans (Equiv.finProd m n))⟩

/-- Coordinate slice subgroups of `H ≤ G₁ × G₂`. -/
def slice1 {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) : Subgroup G₁ where
  mem a := H.mem (a, Group.one)
  one_mem := H.one_mem
  mul_mem ha hb := by
    have h : H.mem (Group.mul _ _, Group.mul Group.one Group.one) := H.mul_mem ha hb
    rwa [Group.mul_one] at h
  inv_mem ha := by
    have h : H.mem (Group.inv _, Group.inv Group.one) := H.inv_mem ha
    rwa [Group.inv_one] at h

def slice2 {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) : Subgroup G₂ where
  mem b := H.mem (Group.one, b)
  one_mem := H.one_mem
  mul_mem ha hb := by
    have h : H.mem (Group.mul Group.one Group.one, Group.mul _ _) := H.mul_mem ha hb
    rwa [Group.mul_one] at h
  inv_mem ha := by
    have h : H.mem (Group.inv Group.one, Group.inv _) := H.inv_mem ha
    rwa [Group.inv_one] at h

theorem hasIndex_le_of_inj_coset {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) {k : Nat} (hk : HasIndex H k) :
    (∃ m, 1 ≤ m ∧ m ≤ k ∧ HasIndex (slice1 H) m) ∧
    (∃ n, 1 ≤ n ∧ n ≤ k ∧ HasIndex (slice2 H) n) := by
  obtain ⟨ek⟩ := hk
  constructor
  · let inj1 : LeftCoset (slice1 H) → Fin k :=
      Quotient.lift (fun a => ek.toFun (Quotient.mk (leftCosetSetoid H) (a, Group.one)))
        (fun a b hab => by
          congr 1; apply Quotient.sound
          change H.mem (Group.mul (Group.inv a) b, Group.mul (Group.inv Group.one) Group.one)
          rw [Group.inv_one, Group.mul_one]; exact hab)
    have hinj1 : ∀ x y, inj1 x = inj1 y → x = y := by
      intro x y hxy
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      change ek.toFun (Quotient.mk (leftCosetSetoid H) (a, Group.one)) =
             ek.toFun (Quotient.mk (leftCosetSetoid H) (b, Group.one)) at hxy
      have h1 := congrArg ek.invFun hxy
      rw [ek.left_inv, ek.left_inv] at h1
      have h2 := Quotient.exact h1
      apply Quotient.sound
      change H.mem (Group.mul (Group.inv a) b, Group.one)
      change H.mem (Group.mul (Group.inv a) b, Group.mul (Group.inv Group.one) Group.one) at h2
      rw [Group.inv_one, Group.mul_one] at h2
      exact h2
    exact Equiv.card_of_inj_fin (Quotient.mk (leftCosetSetoid (slice1 H)) Group.one) inj1 hinj1
  · let inj2 : LeftCoset (slice2 H) → Fin k :=
      Quotient.lift (fun b => ek.toFun (Quotient.mk (leftCosetSetoid H) (Group.one, b)))
        (fun a b hab => by
          congr 1; apply Quotient.sound
          change H.mem (Group.mul (Group.inv Group.one) Group.one, Group.mul (Group.inv a) b)
          rw [Group.inv_one, Group.mul_one]; exact hab)
    have hinj2 : ∀ x y, inj2 x = inj2 y → x = y := by
      intro x y hxy
      induction x using Quotient.ind with | _ a =>
      induction y using Quotient.ind with | _ b =>
      change ek.toFun (Quotient.mk (leftCosetSetoid H) (Group.one, a)) =
             ek.toFun (Quotient.mk (leftCosetSetoid H) (Group.one, b)) at hxy
      have h1 := congrArg ek.invFun hxy
      rw [ek.left_inv, ek.left_inv] at h1
      have h2 := Quotient.exact h1
      apply Quotient.sound
      change H.mem (Group.one, Group.mul (Group.inv a) b)
      change H.mem (Group.mul (Group.inv Group.one) Group.one, Group.mul (Group.inv a) b) at h2
      rw [Group.inv_one, Group.mul_one] at h2
      exact h2
    exact Equiv.card_of_inj_fin (Quotient.mk (leftCosetSetoid (slice2 H)) Group.one) inj2 hinj2

/-- Bezout splitting for `G₁ × G₂`. -/
theorem subgroup_prod_eq_slices {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) {k : Nat} (hk : HasIndex H k)
    (hcop : ∀ H₁ : Subgroup G₁, (∃ m, 1 ≤ m ∧ HasIndex H₁ m) →
      ∃ d : Nat, 1 ≤ d ∧ (∀ a : G₁, H₁.mem (Group.pow a d)) ∧
        (∀ g₂ : G₂, ∃ M : Nat, 1 ≤ M ∧ Group.pow g₂ M = Group.one ∧ Nat.Coprime M d)) :
    H = prod (slice1 H) (slice2 H) := by
  obtain ⟨⟨m, hm1, _, hm⟩, _⟩ := hasIndex_le_of_inj_coset H hk
  obtain ⟨d, hd1, hpowd, hg2⟩ := hcop (slice1 H) ⟨m, hm1, hm⟩
  apply Subgroup.ext
  intro ⟨a, b⟩
  constructor
  · intro hab
    obtain ⟨M, hM1, hMb, hcopMd⟩ := hg2 b
    have hpowM : H.mem (Group.pow a M, Group.one) := by
      have := H.pow_mem hab M
      rw [prodGroup_pow, hMb] at this
      exact this
    have hpowD : H.mem (Group.pow a d, Group.one) := hpowd a
    let u := (bezout M d).1
    let v := (bezout M d).2
    have hbez : (M : Int) * u + (d : Int) * v = 1 := by
      have h := bezout_spec M d
      have hgcd : Nat.gcd M d = 1 := hcopMd
      rw [hgcd] at h
      exact h
    have hslice1 : (slice1 H).mem a := by
      have hzM : (slice1 H).mem (Group.zpow (Group.pow a M) u) := (slice1 H).zpow_mem hpowM u
      have hzD : (slice1 H).mem (Group.zpow (Group.pow a d) v) := (slice1 H).zpow_mem hpowD v
      have zpow_pow : ∀ (x : G₁) (r : Nat) (z : Int), Group.zpow (Group.pow x r) z = Group.zpow x ((r : Int) * z) := by
        intro x r z
        cases z with
        | ofNat n =>
          simp only [Group.zpow, Int.ofNat_eq_natCast, ← Int.natCast_mul]
          rw [← Group.pow_mul]
        | negSucc n =>
          simp only [Group.zpow]
          rw [← Group.pow_mul]
          cases r with
          | zero =>
            simp only [Nat.zero_mul, Group.pow, Group.inv_one, Int.ofNat_zero, Int.zero_mul]
          | succ r' =>
            have hneg : ((r' + 1 : Nat) : Int) * Int.negSucc n = Int.negSucc ((r' + 1) * (n + 1) - 1) := by
              rw [Int.negSucc_eq, Int.negSucc_eq]
              have hpos : 1 ≤ (r' + 1) * (n + 1) := Nat.mul_pos (Nat.zero_lt_succ r') (Nat.zero_lt_succ n)
              have hmul : ((r' + 1 : Nat) : Int) * -((n : Int) + 1) = -(((r' + 1) * (n + 1) : Nat) : Int) := by
                rw [Int.mul_neg, Int.natCast_mul, Int.natCast_add]; simp
              rw [hmul]; omega
            rw [hneg]
            have hpos : 1 ≤ (r' + 1) * (n + 1) := Nat.mul_pos (Nat.zero_lt_succ r') (Nat.zero_lt_succ n)
            dsimp only
            have : (r' + 1) * (n + 1) - 1 + 1 = (r' + 1) * (n + 1) := by omega
            rw [this]
      have zpow_add : ∀ (x : G₁) (p q : Int), Group.mul (Group.zpow x p) (Group.zpow x q) = Group.zpow x (p + q) := by
        intro x p q
        have pow_mul_inv : ∀ (m n : Nat),
            Group.mul (Group.pow x m) (Group.inv (Group.pow x n)) = Group.zpow x ((m : Int) - (n : Int)) := by
          intro m n
          by_cases hle : n ≤ m
          · have hsub : ((m : Int) - (n : Int)) = Int.ofNat (m - n) := by rw [Int.ofNat_eq_natCast]; omega
            rw [hsub, Group.zpow]
            have hm : m = (m - n) + n := by omega
            have heq : Group.pow x m = Group.mul (Group.pow x (m - n)) (Group.pow x n) := by
              rw [← Group.pow_add, ← hm]
            rw [heq, Group.mul_assoc, Group.mul_inv_cancel, Group.mul_one]
          · have hsub : ((m : Int) - (n : Int)) = Int.negSucc (n - m - 1) := by omega
            rw [hsub, Group.zpow]
            have hn : n = (n - m - 1 + 1) + m := by omega
            have heq : Group.pow x n = Group.mul (Group.pow x (n - m - 1 + 1)) (Group.pow x m) := by
              rw [← Group.pow_add, ← hn]
            rw [heq, Group.mul_inv_rev, ← Group.mul_assoc, Group.mul_inv_cancel, Group.one_mul]
        have inv_mul_pow : ∀ (m n : Nat),
            Group.mul (Group.inv (Group.pow x m)) (Group.pow x n) = Group.zpow x ((n : Int) - (m : Int)) := by
          intro m n
          by_cases hle : m ≤ n
          · have hsub : ((n : Int) - (m : Int)) = Int.ofNat (n - m) := by rw [Int.ofNat_eq_natCast]; omega
            rw [hsub, Group.zpow]
            have hn : n = m + (n - m) := by omega
            have heq : Group.pow x n = Group.mul (Group.pow x m) (Group.pow x (n - m)) := by
              rw [← Group.pow_add, ← hn]
            rw [heq, ← Group.mul_assoc, Group.inv_mul_cancel, Group.one_mul]
          · have hsub : ((n : Int) - (m : Int)) = Int.negSucc (m - n - 1) := by omega
            rw [hsub, Group.zpow]
            have hm : m = n + (m - n - 1 + 1) := by omega
            have heq : Group.pow x m = Group.mul (Group.pow x n) (Group.pow x (m - n - 1 + 1)) := by
              rw [← Group.pow_add, ← hm]
            rw [heq, Group.mul_inv_rev, Group.mul_assoc, Group.inv_mul_cancel, Group.mul_one]
        cases p with
        | ofNat m =>
          cases q with
          | ofNat n =>
            simp only [Group.zpow]
            rw [← Group.pow_add]; rfl
          | negSucc n =>
            simp only [Group.zpow]
            rw [pow_mul_inv m (n + 1)]
            congr 1
        | negSucc m =>
          cases q with
          | ofNat n =>
            simp only [Group.zpow]
            rw [inv_mul_pow (m + 1) n]
            congr 1
          | negSucc n =>
            simp only [Group.zpow]
            rw [← Group.mul_inv_rev, ← Group.pow_add]
            have hadd : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
            rw [hadd]
            change Group.inv (Group.pow x ((n + 1) + (m + 1))) = Group.inv (Group.pow x ((m + n + 1) + 1))
            have hcomm : (n + 1) + (m + 1) = (m + n + 1) + 1 := by omega
            rw [hcomm]
      rw [zpow_pow] at hzM hzD
      have hcomb := (slice1 H).mul_mem hzM hzD
      rw [zpow_add, hbez] at hcomb
      simpa [Group.zpow, Group.pow_one] using hcomb
    have hslice2 : (slice2 H).mem b := by
      have ha1 : H.mem (a, Group.one) := hslice1
      have hinv := H.inv_mem ha1
      have hmul := H.mul_mem hinv hab
      change H.mem (Group.mul (Group.inv a) a, Group.mul (Group.inv Group.one) b) at hmul
      rw [Group.inv_mul_cancel, Group.inv_one, Group.one_mul] at hmul
      exact hmul
    exact ⟨hslice1, hslice2⟩
  · rintro ⟨ha, hb⟩
    have hmul := H.mul_mem ha hb
    change H.mem (Group.mul a Group.one, Group.mul Group.one b) at hmul
    rw [Group.mul_one, Group.one_mul] at hmul
    exact hmul

end Subgroup

/-! ### 3. Problem definitions: `IsInfinite`, `IsResiduallyFinite`, `IsSubgroupCount`, `IsNormalSubgroupCount` -/

def IsInfinite (G : Type u) : Prop :=
  ∀ n : Nat, ∀ f : Fin n → G, ∃ g : G, ∀ i : Fin n, f i ≠ g

def IsResiduallyFinite (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ Group.one →
    ∃ H : Subgroup G, H.IsNormal ∧ (∃ n : Nat, 1 ≤ n ∧ Subgroup.HasIndex H n) ∧ ¬H.mem g

def IsSubgroupCount (G : Type u) [Group G] (k m : Nat) : Prop :=
  Nonempty (Equiv {H : Subgroup G // Subgroup.HasIndexLe H k} (Fin m))

def IsNormalSubgroupCount (G : Type u) [Group G] (k m : Nat) : Prop :=
  Nonempty (Equiv {H : Subgroup G // H.IsNormal ∧ Subgroup.HasIndexLe H k} (Fin m))

/-! ### 4. Endpoint `α = 1`: The infinite cyclic group `ℤ` -/

namespace IntGroup

instance instGroupInt : Group Int where
  mul := Int.add
  one := 0
  inv := Int.neg
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul_cancel := Int.add_left_neg
  mul_inv_cancel := Int.add_right_neg

private def maxAbs : (r : Nat) → (Fin r → Int) → Nat
  | 0, _ => 0
  | r + 1, g => max (maxAbs r (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (g ⟨r, Nat.lt_succ_self r⟩).natAbs

private theorem le_maxAbs : ∀ (r : Nat) (g : Fin r → Int) (i : Fin r), (g i).natAbs ≤ maxAbs r g
  | 0, _, i => Fin.elim0 i
  | r + 1, g, i => by
    unfold maxAbs
    by_cases hi : i.val < r
    · exact Nat.le_trans (le_maxAbs r (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hi⟩) (Nat.le_max_left _ _)
    · have heq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := i.isLt; simp only; omega)
      rw [heq]; exact Nat.le_max_right _ _

theorem isInfinite_int : IsInfinite Int := by
  intro n f
  refine ⟨((maxAbs n f + 1 : Nat) : Int), fun i heq => ?_⟩
  have h1 := le_maxAbs n f i
  rw [heq] at h1
  have h2 : (((maxAbs n f + 1 : Nat) : Int)).natAbs = maxAbs n f + 1 := Int.natAbs_natCast _
  omega

/-- The subgroup `dℤ` of `Int`. -/
def mulSubgroup (d : Nat) : Subgroup Int where
  mem x := (d : Int) ∣ x
  one_mem := Int.dvd_zero _
  mul_mem ha hb := Int.dvd_add ha hb
  inv_mem ha := Int.dvd_neg.mpr ha

theorem mulSubgroup_isNormal (d : Nat) : (mulSubgroup d).IsNormal := by
  intro g h hh
  change (d : Int) ∣ (g + h + -g)
  have : g + h + -g = h := by omega
  rw [this]; exact hh

theorem mulSubgroup_hasIndex (d : Nat) (hd : 1 ≤ d) : Subgroup.HasIndex (mulSubgroup d) d := by
  refine ⟨{
    toFun := Quotient.lift (fun x => ⟨(x % (d : Int)).toNat, by
      have hd0 : (0 : Int) < d := by omega
      have h1 := Int.emod_nonneg x (by omega : (d : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos x hd0
      omega⟩) (fun a b hab => by
        change (d : Int) ∣ (-a + b) at hab
        ext; simp only
        obtain ⟨k, hk⟩ := hab
        have hba : b = a + (d : Int) * k := by omega
        rw [hba, Int.add_mul_emod_self_left])
    invFun := fun i => Quotient.mk (Subgroup.leftCosetSetoid (mulSubgroup d)) (i.val : Int)
    left_inv := fun q => by
      induction q using Quotient.ind with | _ x =>
      apply Quotient.sound
      change (d : Int) ∣ (-((x % (d : Int)).toNat : Int) + x)
      have h1 := Int.emod_nonneg x (by omega : (d : Int) ≠ 0)
      have he : ((x % (d : Int)).toNat : Int) = x % (d : Int) := by omega
      rw [he]
      refine ⟨x / (d : Int), ?_⟩
      have := Int.mul_ediv_add_emod x (d : Int)
      omega
    right_inv := fun i => by
      ext; change ((i.val : Int) % (d : Int)).toNat = i.val
      have hi := i.isLt
      have hmod : ((i.val : Int) % (d : Int)) = (i.val : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]; omega
  }⟩

theorem isResiduallyFinite_int : IsResiduallyFinite Int := by
  intro g hg
  let d := g.natAbs + 1
  have hd : 1 ≤ d := by omega
  refine ⟨mulSubgroup d, mulSubgroup_isNormal d, ⟨d, hd, mulSubgroup_hasIndex d hd⟩, ?_⟩
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have h1 : g.natAbs = d * k.natAbs := by
    have := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul] using this
  cases hk0 : k.natAbs with
  | zero =>
    rw [hk0, Nat.mul_zero] at h1
    exact hg (Int.natAbs_eq_zero.mp h1)
  | succ k' =>
    rw [hk0] at h1
    have : d * (k' + 1) ≥ d := Nat.le_mul_of_pos_right d (Nat.zero_lt_succ k')
    omega

private theorem zpow_int_eq_mul (a b : Int) : Group.zpow a b = a * b := by
  have pow_int : ∀ (k : Nat), Group.pow a k = a * (k : Int) := by
    intro k
    induction k with
    | zero => simp [Group.pow]; rfl
    | succ k ih =>
      change Group.pow a k + a = a * ((k + 1 : Nat) : Int)
      rw [ih, Int.natCast_add, Int.mul_add]; simp
  cases b with
  | ofNat k => exact pow_int k
  | negSucc k =>
    change -(Group.pow a (k + 1)) = a * Int.negSucc k
    rw [pow_int (k + 1), Int.negSucc_eq, Int.mul_neg, Int.natCast_add]; simp

private theorem exists_least_nat (P : Nat → Prop) (h : ∃ n : Nat, 1 ≤ n ∧ P n) :
    ∃ m : Nat, 1 ≤ m ∧ P m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬P r := by
  obtain ⟨n₀, hn₀1, hn₀⟩ := h
  have aux : ∀ (B : Nat), (∃ n : Nat, n ≤ B ∧ 1 ≤ n ∧ P n) →
      ∃ m : Nat, 1 ≤ m ∧ P m ∧ ∀ r : Nat, 1 ≤ r → r < m → ¬P r := by
    intro B
    induction B with
    | zero => rintro ⟨n, hle, h1, _⟩; omega
    | succ B ih =>
      rintro ⟨n, hle, h1, hn⟩
      by_cases hexB : ∃ n' : Nat, n' ≤ B ∧ 1 ≤ n' ∧ P n'
      · exact ih hexB
      · refine ⟨B + 1, by omega, ?_, fun r hr1 hrlt hrm => hexB ⟨r, by omega, hr1, hrm⟩⟩
        have heq : n = B + 1 := Classical.byContradiction fun hne => hexB ⟨n, by omega, h1, hn⟩
        rwa [← heq]
  exact aux n₀ ⟨n₀, Nat.le_refl n₀, hn₀1, hn₀⟩

/-- Every subgroup `H ≤ ℤ` of index `d ≥ 1` equals `dℤ`. -/
theorem subgroup_int_eq_mul (H : Subgroup Int) {d : Nat} (_hd : 1 ≤ d) (hidx : Subgroup.HasIndex H d) :
    H = mulSubgroup d := by
  obtain ⟨e⟩ := hidx
  have hex_pos : ∃ n : Nat, 1 ≤ n ∧ H.mem (n : Int) := by
    have hnot_inj : ¬(∀ i j : Fin (d + 1),
        e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (i.val : Int)) =
        e.toFun (Quotient.mk (Subgroup.leftCosetSetoid H) (j.val : Int)) → i = j) := by
      intro hinj
      have := Equiv.le_of_inj_fin _ hinj
      omega
    have hex_pair : ∃ i j : Fin (d + 1), i ≠ j ∧
        Quotient.mk (Subgroup.leftCosetSetoid H) (i.val : Int) =
        Quotient.mk (Subgroup.leftCosetSetoid H) (j.val : Int) :=
      Classical.byContradiction fun h => by
        apply hnot_inj
        intro i j heq
        exact Classical.byContradiction fun hne => by
          apply h
          refine ⟨i, j, hne, ?_⟩
          have := congrArg e.invFun heq
          rwa [e.left_inv, e.left_inv] at this
    obtain ⟨i, j, hne, hq⟩ := hex_pair
    have hrel : H.mem (-(i.val : Int) + (j.val : Int)) := Quotient.exact hq
    by_cases hlt : i.val < j.val
    · refine ⟨j.val - i.val, by omega, ?_⟩
      have heq : ((j.val - i.val : Nat) : Int) = -(i.val : Int) + (j.val : Int) := by omega
      rw [heq]; exact hrel
    · have hne' : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
      refine ⟨i.val - j.val, by omega, ?_⟩
      have hinv := H.inv_mem hrel
      have heq : ((i.val - j.val : Nat) : Int) = -(-(i.val : Int) + (j.val : Int)) := by omega
      rw [heq]; exact hinv
  obtain ⟨m, hm1, hm_mem, hm_min⟩ := exists_least_nat (fun n => H.mem (n : Int)) hex_pos
  have hEqm : H = mulSubgroup m := by
    apply Subgroup.ext
    intro x
    constructor
    · intro hx
      change (m : Int) ∣ x
      have hm0 : (0 : Int) < m := by omega
      have hr0 := Int.emod_nonneg x (by omega : (m : Int) ≠ 0)
      have hrl := Int.emod_lt_of_pos x hm0
      have hq_mem : H.mem ((m : Int) * (x / (m : Int))) := by
        rw [← zpow_int_eq_mul]
        exact H.zpow_mem hm_mem (x / (m : Int))
      have hrem_mem : H.mem (x % (m : Int)) := by
        have hsum := H.mul_mem hx (H.inv_mem hq_mem)
        have heq : x + -((m : Int) * (x / (m : Int))) = x % (m : Int) := by
          have := Int.mul_ediv_add_emod x (m : Int)
          omega
        rw [← heq]; exact hsum
      have hrem0 : x % (m : Int) = 0 := Classical.byContradiction fun hne => by
        have hrpos : 1 ≤ (x % (m : Int)).toNat := by omega
        have hrlt' : (x % (m : Int)).toNat < m := by omega
        have he : ((x % (m : Int)).toNat : Int) = x % (m : Int) := by omega
        exact hm_min _ hrpos hrlt' (by rw [he]; exact hrem_mem)
      exact Int.dvd_of_emod_eq_zero hrem0
    · rintro ⟨k, rfl⟩
      rw [← zpow_int_eq_mul]
      exact H.zpow_mem hm_mem k
  have hdm : d = m := Subgroup.hasIndex_unique ⟨e⟩ (hEqm ▸ mulSubgroup_hasIndex m hm1)
  rw [hEqm, hdm]

theorem subgroupCount_int (k : Nat) : IsSubgroupCount Int k k := by
  refine ⟨{
    toFun := fun ⟨H, hH⟩ =>
      let d := Classical.choose hH
      have hd := Classical.choose_spec hH
      ⟨d - 1, by omega⟩
    invFun := fun i =>
      ⟨mulSubgroup (i.val + 1), ⟨i.val + 1, by omega, by omega, mulSubgroup_hasIndex (i.val + 1) (by omega)⟩⟩
    left_inv := fun ⟨H, hH⟩ => by
      apply Subtype.ext
      dsimp only
      have hd := Classical.choose_spec hH
      have hsub : Classical.choose hH - 1 + 1 = Classical.choose hH := by omega
      rw [hsub]
      exact (subgroup_int_eq_mul H hd.1 hd.2.2).symm
    right_inv := fun i => by
      ext; dsimp only
      let hH : Subgroup.HasIndexLe (mulSubgroup (i.val + 1)) k :=
        ⟨i.val + 1, by omega, by omega, mulSubgroup_hasIndex (i.val + 1) (by omega)⟩
      have hd := Classical.choose_spec hH
      have heq := Subgroup.hasIndex_unique hd.2.2 (mulSubgroup_hasIndex (i.val + 1) (by omega))
      omega
  }⟩

theorem normalSubgroupCount_int (k : Nat) : IsNormalSubgroupCount Int k k := by
  obtain ⟨e⟩ := subgroupCount_int k
  have all_normal : ∀ H : Subgroup Int, H.IsNormal := fun H g h hh => by
    change H.mem (g + h + -g)
    have : g + h + -g = h := by omega
    rw [this]; exact hh
  refine ⟨{
    toFun := fun ⟨H, _, hH⟩ => e.toFun ⟨H, hH⟩
    invFun := fun i => let p := e.invFun i; ⟨p.1, all_normal p.1, p.2⟩
    left_inv := fun ⟨H, _, hH⟩ => by
      apply Subtype.ext
      change (e.invFun (e.toFun ⟨H, hH⟩)).val = H
      rw [e.left_inv]
    right_inv := fun i => e.right_inv i
  }⟩

/-- Endpoint `α = 1` of MO 512552, realized by `G = ℤ`. -/
theorem case_one :
    ∃ (G : Type) (_ : Group G),
      IsInfinite G ∧ IsResiduallyFinite G ∧
      ∃ (N S : Nat → Nat),
        (∀ k : Nat, 1 ≤ k →
          IsSubgroupCount G k (S k) ∧ IsNormalSubgroupCount G k (N k) ∧ 1 ≤ S k) ∧
        Real.TendstoRat (fun k => QRat.ofNat (N k) / QRat.ofNat (S k)) Real.one := by
  refine ⟨Int, instGroupInt, isInfinite_int, isResiduallyFinite_int, fun k => k, fun k => k,
    fun k hk => ⟨subgroupCount_int k, normalSubgroupCount_int k, hk⟩, ?_⟩
  intro ε hε
  refine ⟨1, fun k hk => ?_⟩
  dsimp only
  have hkpos : (0 : QRat) < QRat.ofNat k := QRat.ofNat_pos hk
  have h1 : QRat.ofNat k / QRat.ofNat k = 1 := QRat.div_self (QRat.ne_zero_of_pos hkpos)
  rw [h1]
  have hc := Real.tendstoRat_const (1 : QRat) ε hε
  obtain ⟨K, hK⟩ := hc
  exact hK K (Nat.le_refl K)

end IntGroup

end MO512552
