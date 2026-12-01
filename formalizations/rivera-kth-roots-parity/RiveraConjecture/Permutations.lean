import RiveraConjecture.Main

/-!
# Symmetric Group Definition of `T_k(c)` and Equivalence with `T_rec k c`

This module defines the symmetric group `Perm c` on `Fin c`, the sign homomorphism
`sgn : Perm c → Int`, the finite enumeration `allPerms c : List (Perm c)`, and
Rivera's original group-theoretic signed sum (arXiv:2611.38356v1, Section 1):
  `T_perm k c = ∑_{π ∈ S_c, π^k = id} sgn(π)`.

We prove `T_perm_eq_T_rec : T_perm k c = T_rec k c` by decomposing each permutation
in `S_{n+1}` into the cycle containing `0` and the induced permutation on the remaining
elements, and deduce Rivera's Conjecture 1.4 (`rivera_conjecture_1_4`) directly for `T_perm`.
-/

namespace RiveraConjecture

theorem my_dif_pos {c : Prop} [Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by
  split
  · rfl
  · contradiction

theorem my_dif_neg {c : Prop} [Decidable c] {α : Type} {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by
  split
  · contradiction
  · rfl

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have ha_not : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact ha_not (heq ▸ List.getElem_mem (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact ha_not (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih ht_nd (by simp at hi; omega) (by simp at hj; omega) heq
        omega

theorem idxOf_getElem_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : Nat) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact nodup_getElem_inj hnd hlt hi (List.getElem_idxOf hlt)

theorem idxOf_append_ge {α : Type} [DecidableEq α] {l1 l2 : List α} {x : α} (hx : x ∉ l1) :
    (l1 ++ l2).idxOf x = l1.length + l2.idxOf x := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    have hxa : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    rw [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hxa]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih hxt, List.length_cons]; omega

theorem nodup_of_getElem_inj {α : Type} {l : List α}
    (hinj : ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun i j hi hj heq => by
      have := hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) heq
      omega)⟩
    intro hat
    rcases List.getElem_of_mem hat with ⟨j, hj, rfl⟩
    have := hinj 0 (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) rfl
    omega

/-! ### 1. List Sum, Product, and Permutation Helpers -/

def listSumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + listSumInt l f

def prodInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 1
  | a :: l, f => f a * prodInt l f

theorem listSumInt_nil {α : Type} (f : α → Int) : listSumInt [] f = 0 := rfl
theorem listSumInt_cons {α : Type} (a : α) (l : List α) (f : α → Int) :
    listSumInt (a :: l) f = f a + listSumInt l f := rfl

theorem listSumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    listSumInt (l1 ++ l2) f = listSumInt l1 f + listSumInt l2 f := by
  induction l1 with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih, Int.add_assoc]

theorem listSumInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : listSumInt l f = listSumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [listSumInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem listSumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listSumInt (l.map g) f = listSumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [listSumInt, ih]

theorem listSumInt_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    listSumInt (l.flatMap g) f = listSumInt l (fun x => listSumInt (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, listSumInt, listSumInt_append, ih]

theorem listSumInt_const {α : Type} (l : List α) (c : Int) :
    listSumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih =>
    simp only [listSumInt, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]

theorem listSumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt l (fun x => c * f x) = c * listSumInt l f := by
  induction l with
  | nil => simp [listSumInt]
  | cons a t ih => simp [listSumInt, ih, Int.mul_add]

theorem listSumInt_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    listSumInt (l.filter p) f = listSumInt l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, listSumInt]
    cases h : p a <;> simp [listSumInt, ih]

theorem listSumInt_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    listSumInt l1 f = listSumInt l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listSumInt, ih]
  | swap x y l =>
    simp only [listSumInt]
    rw [← Int.add_assoc, Int.add_comm (f y) (f x), Int.add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prodInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    prodInt (l1 ++ l2) f = prodInt l1 f * prodInt l2 f := by
  induction l1 with
  | nil => simp [prodInt]
  | cons a t ih => simp [prodInt, ih, Int.mul_assoc]

theorem prodInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : prodInt l f = prodInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem prodInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    prodInt (l.map g) f = prodInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [prodInt, ih]

theorem prodInt_mul {α : Type} (l : List α) (f g : α → Int) :
    prodInt l (fun x => f x * g x) = prodInt l f * prodInt l g := by
  induction l with
  | nil => simp [prodInt]
  | cons a t ih =>
    simp only [prodInt, ih]
    rw [Int.mul_assoc (f a), Int.mul_left_comm (g a) (prodInt t f), ← Int.mul_assoc]

theorem prodInt_one {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, f x = 1) :
    prodInt l f = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [prodInt, h a (List.mem_cons_self ..), Int.one_mul]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem prodInt_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    prodInt l1 f = prodInt l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [prodInt, ih]
  | swap x y l =>
    simp only [prodInt]
    rw [← Int.mul_assoc, Int.mul_comm (f y) (f x), Int.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_of_nodup_of_mem_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact List.Perm.nil
    | cons b t =>
      have : b ∈ ([] : List α) := (hmem b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t ih =>
    have ha_not_t : a ∉ t := (List.nodup_cons.mp h1).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h1).2
    have ha_l2 : a ∈ l2 := (hmem a).mp (List.mem_cons_self ..)
    have hsplit : ∃ pre post, l2 = pre ++ a :: post := List.append_of_mem ha_l2
    rcases hsplit with ⟨pre, post, rfl⟩
    have hperm_a : (a :: (pre ++ post)).Perm (pre ++ a :: post) := List.perm_middle.symm
    have hnd_rest : (pre ++ post).Nodup := by
      have hnd_cons : (a :: (pre ++ post)).Nodup := hperm_a.nodup_iff.mpr h2
      exact (List.nodup_cons.mp hnd_cons).2
    have ha_not_rest : a ∉ pre ++ post := by
      have hnd_cons : (a :: (pre ++ post)).Nodup := hperm_a.nodup_iff.mpr h2
      exact (List.nodup_cons.mp hnd_cons).1
    have ht_perm : t.Perm (pre ++ post) := by
      apply ih ht_nd hnd_rest
      intro x
      constructor
      · intro hxt
        have hne : x ≠ a := fun h => ha_not_t (h ▸ hxt)
        have hxl2 : x ∈ pre ++ a :: post := (hmem x).mp (List.mem_cons_of_mem _ hxt)
        have := hperm_a.mem_iff.mpr hxl2
        rcases List.mem_cons.mp this with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
      · intro hxrest
        have hne : x ≠ a := fun h => ha_not_rest (h ▸ hxrest)
        have hxl2 : x ∈ pre ++ a :: post := hperm_a.mem_iff.mp (List.mem_cons_of_mem _ hxrest)
        rcases List.mem_cons.mp ((hmem x).mpr hxl2) with rfl | hxt
        · exact absurd rfl hne
        · exact hxt
    exact (List.Perm.cons a ht_perm).trans hperm_a

theorem nodup_flatMap_of_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons]
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hl).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
            ih ht_nd (fun x hx => hf x (List.mem_cons_of_mem _ hx))
              (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy),
            ?_⟩
    intro y hya z hzt heq
    subst heq
    rw [List.mem_flatMap] at hzt
    rcases hzt with ⟨b, hbt, hyb⟩
    have hne : a ≠ b := fun h => ha_not_t (h ▸ hbt)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hbt) hne y hya hyb

theorem nodup_map_of_inj {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons]
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hl).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hl).2
    refine ⟨?_, ih ht_nd (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hbt, hfab⟩
    have heq : b = a := hinj b (List.mem_cons_of_mem _ hbt) a (List.mem_cons_self ..) hfab
    exact ha_not_t (heq ▸ hbt)

/-! ### 2. Symmetric Group `Perm n` -/

/-- A permutation of `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

theorem ext {n : Nat} {σ τ : Perm n} (h : ∀ x, σ.toFun x = τ.toFun x) : σ = τ := by
  cases σ with | mk f1 g1 l1 r1 =>
  cases τ with | mk f2 g2 l2 r2 =>
  have hf : f1 = f2 := funext h
  subst hf
  have hg : g1 = g2 := funext (fun x => by
    have h1 := r1 x
    have h2 := l2 (g1 x)
    rw [h1] at h2
    exact h2.symm)
  subst hg
  rfl

instance instDecidableEq (n : Nat) : DecidableEq (Perm n) := fun σ τ =>
  if h : (List.finRange n).all (fun x => decide (σ.toFun x = τ.toFun x)) = true then
    isTrue (Perm.ext (fun x => by
      have hx : x ∈ List.finRange n := List.mem_finRange x
      have h2 := List.all_eq_true.mp h x hx
      exact of_decide_eq_true h2))
  else
    isFalse (fun heq => by
      apply h
      rw [List.all_eq_true]
      intro x _
      rw [heq]; exact decide_eq_true rfl)

theorem toFun_inj {n : Nat} (σ : Perm n) {x y : Fin n} (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact this

def id (n : Nat) : Perm n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def comp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun x := σ.toFun (τ.toFun x)
  invFun x := τ.invFun (σ.invFun x)
  left_inv x := by rw [σ.left_inv, τ.left_inv]
  right_inv x := by rw [τ.right_inv, σ.right_inv]

def inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

def pow {n : Nat} (σ : Perm n) : Nat → Perm n
  | 0 => Perm.id n
  | k + 1 => σ.comp (σ.pow k)

theorem pow_toFun {n : Nat} (σ : Perm n) (k : Nat) (x : Fin n) :
    (σ.pow k).toFun x = iter σ.toFun k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change σ.toFun ((σ.pow k).toFun x) = σ.toFun (iter σ.toFun k x)
    rw [ih]

theorem comp_assoc {n : Nat} (α β γ : Perm n) :
    (α.comp β).comp γ = α.comp (β.comp γ) := Perm.ext (fun _ => rfl)

theorem id_comp {n : Nat} (σ : Perm n) : (Perm.id n).comp σ = σ := Perm.ext (fun _ => rfl)
theorem comp_id {n : Nat} (σ : Perm n) : σ.comp (Perm.id n) = σ := Perm.ext (fun _ => rfl)
theorem comp_inv {n : Nat} (σ : Perm n) : σ.comp σ.inv = Perm.id n :=
  Perm.ext (fun x => σ.right_inv x)
theorem inv_comp {n : Nat} (σ : Perm n) : σ.inv.comp σ = Perm.id n :=
  Perm.ext (fun x => σ.left_inv x)

theorem pow_comp_of_comm {n : Nat} {σ τ : Perm n} (hcomm : σ.comp τ = τ.comp σ) (k : Nat) :
    (σ.comp τ).pow k = (σ.pow k).comp (τ.pow k) := by
  induction k with
  | zero => exact (id_comp (Perm.id n)).symm
  | succ k ih =>
    change (σ.comp τ).comp ((σ.comp τ).pow k) = (σ.comp (σ.pow k)).comp (τ.comp (τ.pow k))
    rw [ih]
    have hτpow : ∀ m, τ.comp (σ.pow m) = (σ.pow m).comp τ := by
      intro m
      induction m with
      | zero => simp [pow, id_comp, comp_id]
      | succ m ihm =>
        change τ.comp (σ.comp (σ.pow m)) = (σ.comp (σ.pow m)).comp τ
        rw [← comp_assoc, ← hcomm, comp_assoc, ihm, ← comp_assoc]
    rw [comp_assoc σ τ, ← comp_assoc τ (σ.pow k), hτpow k, comp_assoc (σ.pow k) τ, ← comp_assoc σ]

/-- Transposition swapping `a` and `b`. -/
def swap {n : Nat} (a b : Fin n) : Perm n where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases ha : x = a
    · subst ha; simp
    · by_cases hb : x = b
      · subst hb; simp
      · simp [ha, hb]
  right_inv x := by
    by_cases ha : x = a
    · subst ha; simp
    · by_cases hb : x = b
      · subst hb; simp
      · simp [ha, hb]

theorem swap_self {n : Nat} (a : Fin n) : swap a a = Perm.id n := by
  apply Perm.ext; intro x; unfold swap Perm.id; dsimp only
  by_cases h : x = a <;> simp [h]

theorem swap_comm {n : Nat} (a b : Fin n) : swap a b = swap b a := by
  apply Perm.ext; intro x; unfold swap; dsimp only
  by_cases ha : x = a
  · subst ha; by_cases hab : x = b <;> simp [hab]
  · by_cases hb : x = b <;> simp [ha, hb]

end Perm

/-! ### 3. Sign Homomorphism `sgn : Perm n → Int` -/

def orderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange n).filterMap (fun j =>
      if i.val < j.val then some (i, j) else none))

theorem mem_orderedPairs {n : Nat} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1.val < p.2.val := by
  unfold orderedPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hp⟩
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨j, _, hif⟩
    by_cases h : i.val < j.val
    · rw [my_if_pos h] at hif; cases hif; exact h
    · rw [my_if_neg h] at hif; cases hif
  · intro hlt
    refine ⟨p.1, List.mem_finRange p.1, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨p.2, List.mem_finRange p.2, ?_⟩
    rw [my_if_pos hlt]

theorem orderedPairs_nodup (n : Nat) : (orderedPairs n).Nodup := by
  unfold orderedPairs
  apply nodup_flatMap_of_disjoint (List.nodup_finRange n)
  · intro i _
    suffices haux : ∀ (l : List (Fin n)), l.Nodup →
        (l.filterMap (fun j => if i.val < j.val then some (i, j) else none)).Nodup from
      haux (List.finRange n) (List.nodup_finRange n)
    intro l hnd
    induction l with
    | nil => simp
    | cons j t ih =>
      have hj_not_t : j ∉ t := (List.nodup_cons.mp hnd).1
      have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.filterMap_cons]
      by_cases h : i.val < j.val
      · rw [my_if_pos h, List.nodup_cons]
        refine ⟨?_, ih ht_nd⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨j', hj't, hif⟩
        by_cases h' : i.val < j'.val
        · rw [my_if_pos h'] at hif; cases hif; exact hj_not_t hj't
        · rw [my_if_neg h'] at hif; cases hif
      · rw [my_if_neg h]; exact ih ht_nd
  · intro i1 _ i2 _ hne p hp1 hp2
    rw [List.mem_filterMap] at hp1 hp2
    rcases hp1 with ⟨j1, _, hif1⟩
    rcases hp2 with ⟨j2, _, hif2⟩
    by_cases h1 : i1.val < j1.val
    · rw [my_if_pos h1] at hif1; cases hif1
      by_cases h2 : i2.val < j2.val
      · rw [my_if_pos h2] at hif2; cases hif2; exact hne rfl
      · rw [my_if_neg h2] at hif2; cases hif2
    · rw [my_if_neg h1] at hif1; cases hif1

def pairSign {n : Nat} (a b : Fin n) : Int :=
  if a.val < b.val then 1 else -1

/-- Sign of a permutation `π ∈ S_n`: `(-1)^(number of inversions of π)`. -/
def sgn {n : Nat} (π : Perm n) : Int :=
  prodInt (orderedPairs n) (fun p => pairSign (π.toFun p.1) (π.toFun p.2))

theorem sgn_id (n : Nat) : sgn (Perm.id n) = 1 := by
  unfold sgn
  apply prodInt_one
  intro p hp
  have hlt := mem_orderedPairs.mp hp
  unfold pairSign Perm.id; dsimp only
  rw [my_if_pos hlt]

theorem sgn_mul_self {n : Nat} (π : Perm n) : sgn π * sgn π = 1 := by
  unfold sgn
  rw [← prodInt_mul]
  apply prodInt_one
  intro p _
  unfold pairSign
  by_cases h : (π.toFun p.1).val < (π.toFun p.2).val
  · rw [my_if_pos h]; rfl
  · rw [my_if_neg h]; rfl

theorem sgn_comp {n : Nat} (σ τ : Perm n) : sgn (σ.comp τ) = sgn σ * sgn τ := by
  let uPair : Fin n → Fin n → Fin n × Fin n := fun a b =>
    if a.val < b.val then (a, b) else (b, a)
  let mapPair : Fin n × Fin n → Fin n × Fin n := fun p => uPair (τ.toFun p.1) (τ.toFun p.2)
  have hmap_mem : ∀ p ∈ orderedPairs n, mapPair p ∈ orderedPairs n := by
    intro p hp
    have hlt := mem_orderedPairs.mp hp
    have hne : τ.toFun p.1 ≠ τ.toFun p.2 := fun h => by
      have := τ.toFun_inj h; omega
    have hval_ne : (τ.toFun p.1).val ≠ (τ.toFun p.2).val := fun h => hne (Fin.ext h)
    rw [mem_orderedPairs]
    dsimp only [mapPair, uPair]
    by_cases h : (τ.toFun p.1).val < (τ.toFun p.2).val
    · rw [my_if_pos h]; exact h
    · rw [my_if_neg h]; dsimp only; omega
  have hmap_inj : ∀ p ∈ orderedPairs n, ∀ q ∈ orderedPairs n, mapPair p = mapPair q → p = q := by
    intro p hp q hq heq
    have hpl := mem_orderedPairs.mp hp
    have hql := mem_orderedPairs.mp hq
    dsimp only [mapPair, uPair] at heq
    by_cases h1 : (τ.toFun p.1).val < (τ.toFun p.2).val <;>
    by_cases h2 : (τ.toFun q.1).val < (τ.toFun q.2).val
    · rw [my_if_pos h1, my_if_pos h2] at heq
      have e1 := τ.toFun_inj (congrArg Prod.fst heq)
      have e2 := τ.toFun_inj (congrArg Prod.snd heq)
      exact Prod.ext e1 e2
    · rw [my_if_pos h1, my_if_neg h2] at heq
      have e1 := τ.toFun_inj (congrArg Prod.fst heq)
      have e2 := τ.toFun_inj (congrArg Prod.snd heq)
      rw [e1, e2] at hpl; omega
    · rw [my_if_neg h1, my_if_pos h2] at heq
      have e1 := τ.toFun_inj (congrArg Prod.fst heq)
      have e2 := τ.toFun_inj (congrArg Prod.snd heq)
      rw [← e1, ← e2] at hql; omega
    · rw [my_if_neg h1, my_if_neg h2] at heq
      have e1 := τ.toFun_inj (congrArg Prod.fst heq)
      have e2 := τ.toFun_inj (congrArg Prod.snd heq)
      exact Prod.ext e2 e1
  have hmap_perm : ((orderedPairs n).map mapPair).Perm (orderedPairs n) := by
    apply perm_of_nodup_of_mem_iff
    · exact nodup_map_of_inj (orderedPairs_nodup n) hmap_inj
    · exact orderedPairs_nodup n
    · intro q
      constructor
      · intro hq
        rw [List.mem_map] at hq
        rcases hq with ⟨p, hp, rfl⟩
        exact hmap_mem p hp
      · intro hq
        have hql := mem_orderedPairs.mp hq
        let p := uPair (τ.invFun q.1) (τ.invFun q.2)
        have hne_inv : τ.invFun q.1 ≠ τ.invFun q.2 := fun h => by
          have := congrArg τ.toFun h; rw [τ.right_inv, τ.right_inv] at this; omega
        have hval_ne : (τ.invFun q.1).val ≠ (τ.invFun q.2).val := fun h => hne_inv (Fin.ext h)
        have hp_mem : p ∈ orderedPairs n := by
          rw [mem_orderedPairs]; dsimp only [p, uPair]
          by_cases h : (τ.invFun q.1).val < (τ.invFun q.2).val
          · rw [my_if_pos h]; exact h
          · rw [my_if_neg h]; dsimp only; omega
        rw [List.mem_map]
        refine ⟨p, hp_mem, ?_⟩
        dsimp only [mapPair, p, uPair]
        by_cases h : (τ.invFun q.1).val < (τ.invFun q.2).val
        · rw [my_if_pos h]; dsimp only; rw [τ.right_inv, τ.right_inv, my_if_pos hql]
        · rw [my_if_neg h]; dsimp only; rw [τ.right_inv, τ.right_inv]
          have hnot : ¬ (q.2.val < q.1.val) := by omega
          rw [my_if_neg hnot]
  have hσ : sgn σ = prodInt (orderedPairs n) (fun p => pairSign (σ.toFun (mapPair p).1) (σ.toFun (mapPair p).2)) := by
    unfold sgn
    rw [← prodInt_perm hmap_perm, prodInt_map]
  rw [hσ]
  unfold sgn
  rw [← prodInt_mul]
  apply prodInt_congr
  intro p hp
  have hlt := mem_orderedPairs.mp hp
  have hne : τ.toFun p.1 ≠ τ.toFun p.2 := fun h => by have := τ.toFun_inj h; omega
  have hneσ : σ.toFun (τ.toFun p.1) ≠ σ.toFun (τ.toFun p.2) := fun h => hne (σ.toFun_inj h)
  have hval_neσ : (σ.toFun (τ.toFun p.1)).val ≠ (σ.toFun (τ.toFun p.2)).val := fun h => hneσ (Fin.ext h)
  dsimp only [Perm.comp, mapPair, uPair]
  unfold pairSign
  by_cases hτ : (τ.toFun p.1).val < (τ.toFun p.2).val
  · rw [my_if_pos hτ, my_if_pos hτ]; dsimp only; rw [Int.mul_one]
  · rw [my_if_neg hτ, my_if_neg hτ]; dsimp only
    by_cases hσlt : (σ.toFun (τ.toFun p.1)).val < (σ.toFun (τ.toFun p.2)).val
    · have hnot : ¬ ((σ.toFun (τ.toFun p.2)).val < (σ.toFun (τ.toFun p.1)).val) := by omega
      rw [my_if_pos hσlt, my_if_neg hnot]; rfl
    · have hgt : (σ.toFun (τ.toFun p.2)).val < (σ.toFun (τ.toFun p.1)).val := by omega
      rw [my_if_neg hσlt, my_if_pos hgt]; rfl

theorem sgn_inv {n : Nat} (π : Perm n) : sgn π.inv = sgn π := by
  have h := sgn_comp π π.inv
  rw [Perm.comp_inv, sgn_id] at h
  have h2 := sgn_mul_self π
  have : sgn π * (sgn π * sgn π.inv) = sgn π * 1 := congrArg (sgn π * ·) h.symm
  rw [← Int.mul_assoc, h2, Int.one_mul, Int.mul_one] at this
  exact this

theorem sgn_conj {n : Nat} (α β : Perm n) : sgn (α.comp (β.comp α.inv)) = sgn β := by
  rw [sgn_comp, sgn_comp, sgn_inv, Int.mul_left_comm, sgn_mul_self, Int.mul_one]

/-- The sign of a transposition `swap a b` (with `a ≠ b`) is `-1`. -/
theorem sgn_swap {n : Nat} {a b : Fin n} (hab : a ≠ b) : sgn (Perm.swap a b) = -1 := by
  -- Without loss of generality assume a.val < b.val
  suffices hlt_case : ∀ (x y : Fin n), x.val < y.val → sgn (Perm.swap x y) = -1 by
    by_cases h : a.val < b.val
    · exact hlt_case a b h
    · have hgt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun heq => hab (Fin.ext heq)
        omega
      rw [Perm.swap_comm]; exact hlt_case b a hgt
  intro x y hxy
  -- Partition orderedPairs n into:
  --   1. {(x, y)}: contributes -1
  --   2. pairs (x, z) and (z, y) for x < z < y: each paired together contributes (-1)*(-1) = 1
  --   3. all other pairs: contribute 1
  -- Actually even simpler: pair every (x, z) with (z, y) for x < z < y?
  -- Better: directly split off (x, y) and count inversions for z ∈ (x, y)!
  -- For any z with x < z < y:
  --   pairSign (swap x y x) (swap x y z) = pairSign y z = -1
  --   pairSign (swap x y z) (swap x y y) = pairSign z x = -1
  -- Wait: for z < x: pairSign z y = 1, pairSign z x = 1.
  -- For z > y: pairSign y z = 1, pairSign x z = 1.
  -- So the ONLY pairs with pairSign = -1 are (x, y) and, for each z ∈ (x, y), BOTH (x, z) and (z, y)!
  let negPairs : List (Fin n × Fin n) :=
    (x, y) :: ((List.finRange n).filter (fun z => decide (x.val < z.val ∧ z.val < y.val))).flatMap
      (fun z => [(x, z), (z, y)])
  let posPairs : List (Fin n × Fin n) :=
    (orderedPairs n).filter (fun p => !decide (p ∈ negPairs))
  have hneg_sub : ∀ p ∈ negPairs, p ∈ orderedPairs n := by
    intro p hp
    rw [mem_orderedPairs]
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hxy
    · rw [List.mem_flatMap] at hrest
      rcases hrest with ⟨z, hz, hpz⟩
      rw [List.mem_filter] at hz
      have hcond := of_decide_eq_true hz.2
      rcases List.mem_cons.mp hpz with rfl | hpz2
      · exact hcond.1
      · rcases List.mem_cons.mp hpz2 with rfl | hnil
        · exact hcond.2
        · cases hnil
  have hneg_nd : negPairs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨z, hz, hpz⟩
      rw [List.mem_filter] at hz
      have hcond := of_decide_eq_true hz.2
      rcases List.mem_cons.mp hpz with heq | hpz2
      · have := congrArg Prod.snd heq; dsimp only at this; omega
      · rcases List.mem_cons.mp hpz2 with heq | hnil
        · have := congrArg Prod.fst heq; dsimp only at this; omega
        · cases hnil
    · apply nodup_flatMap_of_disjoint ((List.nodup_finRange n).filter _)
      · intro z hz
        rw [List.mem_filter] at hz
        have hcond := of_decide_eq_true hz.2
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, by simp, List.nodup_nil⟩
        intro hmem
        rcases List.mem_cons.mp hmem with heq | hnil
        · have := congrArg Prod.fst heq; dsimp only at this; omega
        · cases hnil
      · intro z1 hz1 z2 hz2 hne p hp1 hp2
        rw [List.mem_filter] at hz1 hz2
        have hc1 := of_decide_eq_true hz1.2
        have hc2 := of_decide_eq_true hz2.2
        rcases List.mem_cons.mp hp1 with rfl | hp1'
        · rcases List.mem_cons.mp hp2 with heq | hp2'
          · exact hne (congrArg Prod.snd heq)
          · rcases List.mem_cons.mp hp2' with heq | hnil
            · have := congrArg Prod.fst heq; dsimp only at this; omega
            · cases hnil
        · rcases List.mem_cons.mp hp1' with rfl | hnil
          · rcases List.mem_cons.mp hp2 with heq | hp2'
            · have := congrArg Prod.fst heq; dsimp only at this; omega
            · rcases List.mem_cons.mp hp2' with heq | hnil2
              · exact hne (congrArg Prod.fst heq)
              · cases hnil2
          · cases hnil
  have hall_perm : (orderedPairs n).Perm (negPairs ++ posPairs) := by
    apply perm_of_nodup_of_mem_iff (orderedPairs_nodup n)
    · rw [List.nodup_append]
      refine ⟨hneg_nd, (orderedPairs_nodup n).filter _, ?_⟩
      intro p hp q hq heq
      subst heq
      rw [List.mem_filter] at hq
      have h1 : decide (p ∈ negPairs) = true := decide_eq_true hp
      rw [h1] at hq; simp at hq
    · intro p
      rw [List.mem_append, List.mem_filter]
      constructor
      · intro hp
        by_cases hn : p ∈ negPairs
        · exact Or.inl hn
        · exact Or.inr ⟨hp, by simp [hn]⟩
      · rintro (hn | ⟨hp, _⟩)
        · exact hneg_sub p hn
        · exact hp
  unfold sgn
  rw [prodInt_perm hall_perm, prodInt_append]
  have hpos_one : prodInt posPairs (fun p => pairSign ((Perm.swap x y).toFun p.1) ((Perm.swap x y).toFun p.2)) = 1 := by
    apply prodInt_one
    intro p hp
    rw [List.mem_filter] at hp
    have hlt := mem_orderedPairs.mp hp.1
    have hnotneg : p ∉ negPairs := by
      intro hmem
      have : decide (p ∈ negPairs) = true := decide_eq_true hmem
      rw [this] at hp; simp at hp
    unfold pairSign Perm.swap; dsimp only
    have hne_xy : x ≠ y := fun h => by subst h; omega
    rcases p with ⟨p1, p2⟩
    dsimp only at hlt hnotneg ⊢
    by_cases h1x : p1 = x
    · subst h1x
      have h2ne_y : p2 ≠ y := fun h => hnotneg (by rw [h]; exact List.mem_cons_self ..)
      have h2gt_y : y.val < p2.val := by
        by_cases hlt2 : p2.val < y.val
        · exfalso; apply hnotneg
          apply List.mem_cons_of_mem
          rw [List.mem_flatMap]
          exact ⟨p2, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hlt, hlt2⟩⟩, List.mem_cons_self ..⟩
        · have hne2 : p2.val ≠ y.val := fun h => h2ne_y (Fin.ext h)
          omega
      have h2ne_x : p2 ≠ p1 := fun h => by rw [h] at hlt; omega
      simp [h2ne_x, h2ne_y, h2gt_y]
    · by_cases h1y : p1 = y
      · subst h1y
        have h2ne_x : p2 ≠ x := fun h => by rw [h] at hlt; omega
        have h2ne_y : p2 ≠ p1 := fun h => by rw [h] at hlt; omega
        have hlt_x2 : x.val < p2.val := by omega
        simp [hne_xy.symm, h2ne_x, h2ne_y, hlt_x2]
      · by_cases h2x : p2 = x
        · subst h2x
          have hlt_1y : p1.val < y.val := by omega
          simp [h1x, h1y, hlt_1y]
        · by_cases h2y : p2 = y
          · subst h2y
            have h1lt_x : p1.val < x.val := by
              by_cases hgt1 : x.val < p1.val
              · exfalso; apply hnotneg
                apply List.mem_cons_of_mem
                rw [List.mem_flatMap]
                exact ⟨p1, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hgt1, hlt⟩⟩,
                       List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
              · have hne1 : p1.val ≠ x.val := fun h => h1x (Fin.ext h)
                omega
            simp [h1x, h1y, hne_xy.symm, h1lt_x]
          · simp [h1x, h1y, h2x, h2y, hlt]
  rw [hpos_one, Int.mul_one]
  dsimp only [negPairs, prodInt]
  have hxy_val : pairSign ((Perm.swap x y).toFun x) ((Perm.swap x y).toFun y) = -1 := by
    unfold pairSign Perm.swap; dsimp only
    have hne : y ≠ x := fun h => by rw [h] at hxy; omega
    have hnot : ¬ (y.val < x.val) := by omega
    simp [hne, hnot]
  rw [hxy_val]
  have hrest_one : ∀ (zs : List (Fin n)), (∀ z ∈ zs, x.val < z.val ∧ z.val < y.val) →
      prodInt (zs.flatMap (fun z => [(x, z), (z, y)]))
        (fun p => pairSign ((Perm.swap x y).toFun p.1) ((Perm.swap x y).toFun p.2)) = 1 := by
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons z t ih =>
      rw [List.flatMap_cons, prodInt_append]
      have hz := hzs z (List.mem_cons_self ..)
      have hzx : z ≠ x := fun h => by rw [h] at hz; omega
      have hzy : z ≠ y := fun h => by rw [h] at hz; omega
      have hyx : y ≠ x := fun h => by rw [h] at hxy; omega
      have hpair : prodInt [(x, z), (z, y)]
          (fun p => pairSign ((Perm.swap x y).toFun p.1) ((Perm.swap x y).toFun p.2)) = 1 := by
        change pairSign ((Perm.swap x y).toFun x) ((Perm.swap x y).toFun z) *
               (pairSign ((Perm.swap x y).toFun z) ((Perm.swap x y).toFun y) * 1) = 1
        unfold pairSign Perm.swap; dsimp only
        have h1 : ¬ (y.val < z.val) := by omega
        have h2 : ¬ (z.val < x.val) := by omega
        simp [hzx, hzy, hyx, h1, h2]
      rw [hpair, Int.one_mul]
      exact ih (fun w hw => hzs w (List.mem_cons_of_mem _ hw))
  rw [hrest_one _ (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2), Int.mul_one]

/-! ### 4. Complete Enumeration `allPerms c` of `S_c` and `T_perm k c` -/

/-- Lift a permutation of `Fin n` to `Fin (n + 1)` by fixing `0` and shifting `i + 1`. -/
def Perm.liftSucc {n : Nat} (π : Perm n) : Perm (n + 1) where
  toFun x := if h : x.val = 0 then ⟨0, Nat.succ_pos n⟩ else (π.toFun ⟨x.val - 1, by omega⟩).succ
  invFun x := if h : x.val = 0 then ⟨0, Nat.succ_pos n⟩ else (π.invFun ⟨x.val - 1, by omega⟩).succ
  left_inv x := by
    by_cases h : x.val = 0
    · simp [h]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]
      have hne : ((π.toFun ⟨x.val - 1, by omega⟩).succ).val ≠ 0 := Nat.succ_ne_zero _
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(π.toFun ⟨x.val - 1, by omega⟩).succ.val - 1, by omega⟩ : Fin n) = π.toFun ⟨x.val - 1, by omega⟩ := by
        apply Fin.ext; simp [Fin.succ]
      rw [hsub, π.left_inv]
      apply Fin.ext; simp only [Fin.val_succ]; omega
  right_inv x := by
    by_cases h : x.val = 0
    · simp [h]; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]
      have hne : ((π.invFun ⟨x.val - 1, by omega⟩).succ).val ≠ 0 := Nat.succ_ne_zero _
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(π.invFun ⟨x.val - 1, by omega⟩).succ.val - 1, by omega⟩ : Fin n) = π.invFun ⟨x.val - 1, by omega⟩ := by
        apply Fin.ext; simp [Fin.succ]
      rw [hsub, π.right_inv]
      apply Fin.ext; simp only [Fin.val_succ]; omega

/-- Explicit complete enumeration of all `c!` permutations in `S_c`. -/
def allPerms : (c : Nat) → List (Perm c)
  | 0 => [Perm.id 0]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap (fun j =>
      (allPerms n).map (fun π => (Perm.swap ⟨0, Nat.succ_pos n⟩ j).comp π.liftSucc))

theorem allPerms_nodup (c : Nat) : (allPerms c).Nodup := by
  induction c with
  | zero => simp [allPerms]
  | succ n ih =>
    unfold allPerms
    apply nodup_flatMap_of_disjoint (List.nodup_finRange (n + 1))
    · intro j _
      apply nodup_map_of_inj ih
      intro π1 _ π2 _ heq
      apply Perm.ext; intro x
      have h0 := congrArg (fun (σ : Perm (n + 1)) => σ.toFun x.succ) heq
      dsimp only [Perm.comp] at h0
      have h1 := (Perm.swap ⟨0, Nat.succ_pos n⟩ j).toFun_inj h0
      unfold Perm.liftSucc at h1; dsimp only at h1
      have hne : x.succ.val ≠ 0 := Nat.succ_ne_zero _
      simp only [hne, ↓reduceDIte] at h1
      have hsub : (⟨x.succ.val - 1, by omega⟩ : Fin n) = x := Fin.ext (by simp [Fin.succ])
      rw [hsub] at h1
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h1))
    · intro j1 _ j2 _ hne σ h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨π1, _, rfl⟩
      rcases h2 with ⟨π2, _, heq⟩
      have h0 := congrArg (fun (τ : Perm (n + 1)) => τ.toFun ⟨0, Nat.succ_pos n⟩) heq
      dsimp only [Perm.comp, Perm.liftSucc, Perm.swap] at h0
      simp only [↓reduceDIte, ↓reduceIte] at h0
      exact hne h0.symm

theorem mem_allPerms (c : Nat) (σ : Perm c) : σ ∈ allPerms c := by
  induction c with
  | zero =>
    unfold allPerms
    rw [List.mem_singleton]
    exact Perm.ext (fun x => Fin.elim0 x)
  | succ n ih =>
    unfold allPerms
    rw [List.mem_flatMap]
    let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
    let j := σ.toFun z0
    let τ := (Perm.swap z0 j).comp σ
    have hτ0 : τ.toFun z0 = z0 := by
      dsimp only [τ, Perm.comp, Perm.swap, j]
      by_cases h : σ.toFun z0 = z0
      · rw [h]; simp
      · simp [h]
    have hτ0_inv : τ.invFun z0 = z0 := by
      have := congrArg τ.invFun hτ0
      rw [τ.left_inv] at this; exact this.symm
    let π : Perm n := {
      toFun := fun x => ⟨(τ.toFun x.succ).val - 1, by
        have hne : τ.toFun x.succ ≠ z0 := fun h => by
          have := τ.toFun_inj (h.trans hτ0.symm)
          have hval := congrArg Fin.val this
          simp [Fin.succ, z0] at hval
        have hv : (τ.toFun x.succ).val ≠ 0 := fun h => hne (Fin.ext h)
        have hlt := (τ.toFun x.succ).isLt; omega⟩
      invFun := fun x => ⟨(τ.invFun x.succ).val - 1, by
        have hne : τ.invFun x.succ ≠ z0 := fun h => by
          have := congrArg τ.toFun h
          rw [τ.right_inv, hτ0] at this
          have hval := congrArg Fin.val this
          simp [Fin.succ, z0] at hval
        have hv : (τ.invFun x.succ).val ≠ 0 := fun h => hne (Fin.ext h)
        have hlt := (τ.invFun x.succ).isLt; omega⟩
      left_inv := fun x => by
        have hne : τ.toFun x.succ ≠ z0 := fun h => by
          have := τ.toFun_inj (h.trans hτ0.symm)
          have hval := congrArg Fin.val this
          simp [Fin.succ, z0] at hval
        have hv : (τ.toFun x.succ).val ≠ 0 := fun h => hne (Fin.ext h)
        have hlt := (τ.toFun x.succ).isLt
        have hsucc : (⟨(τ.toFun x.succ).val - 1, by omega⟩ : Fin n).succ = τ.toFun x.succ := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        apply Fin.ext; dsimp only; rw [hsucc, τ.left_inv]; simp [Fin.succ]
      right_inv := fun x => by
        have hne : τ.invFun x.succ ≠ z0 := fun h => by
          have := congrArg τ.toFun h
          rw [τ.right_inv, hτ0] at this
          have hval := congrArg Fin.val this
          simp [Fin.succ, z0] at hval
        have hv : (τ.invFun x.succ).val ≠ 0 := fun h => hne (Fin.ext h)
        have hlt := (τ.invFun x.succ).isLt
        have hsucc : (⟨(τ.invFun x.succ).val - 1, by omega⟩ : Fin n).succ = τ.invFun x.succ := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        apply Fin.ext; dsimp only; rw [hsucc, τ.right_inv]; simp [Fin.succ]
    }
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_map]
    refine ⟨π, ih π, ?_⟩
    have hlift : π.liftSucc = τ := by
      apply Perm.ext; intro x
      unfold Perm.liftSucc; dsimp only
      by_cases hx : x.val = 0
      · simp only [hx, ↓reduceDIte]
        have hx0 : x = z0 := Fin.ext hx
        rw [hx0, hτ0]
      · simp only [hx, ↓reduceDIte]
        have hxs : (⟨x.val - 1, by omega⟩ : Fin n).succ = x := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        dsimp only [π]
        apply Fin.ext; simp only [Fin.succ]
        have hxs' : (⟨x.val - 1 + 1, by omega⟩ : Fin (n + 1)) = x := Fin.ext (by dsimp only; omega)
        rw [hxs']
        have hne : τ.toFun x ≠ z0 := fun h => by
          have := τ.toFun_inj (h.trans hτ0.symm)
          exact hx (congrArg Fin.val this)
        have hv : (τ.toFun x).val ≠ 0 := fun h => hne (Fin.ext h)
        omega
    rw [hlift]
    change (Perm.swap z0 j).comp ((Perm.swap z0 j).comp σ) = σ
    rw [← Perm.comp_assoc]
    have hsw2 : (Perm.swap z0 j).comp (Perm.swap z0 j) = Perm.id (n + 1) :=
      Perm.ext (fun x => (Perm.swap z0 j).left_inv x)
    rw [hsw2, Perm.id_comp]

/-- Rivera's signed count of `k`-th roots of the identity in `S_c`:
    `T_perm k c = ∑_{π ∈ S_c, π^k = id} sgn(π)`. -/
def T_perm (k c : Nat) : Int :=
  listSumInt ((allPerms c).filter (fun π => decide (π.pow k = Perm.id c))) sgn

/-! ### 5. Cycle-of-0 Decomposition and Proof of `T_perm k c = T_rec k c` -/

/-- Ordered `m`-tuples of distinct elements drawn from `pool`. -/
def orderedTuples {α : Type} [DecidableEq α] : (pool : List α) → (m : Nat) → List (List α)
  | _, 0 => [[]]
  | pool, m + 1 =>
    pool.flatMap (fun a =>
      (orderedTuples (pool.filter (fun x => decide (x ≠ a))) m).map (fun rest => a :: rest))

theorem mem_orderedTuples {α : Type} [DecidableEq α] (pool : List α) (m : Nat) (L : List α) :
    L ∈ orderedTuples pool m ↔ L.length = m ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ pool) := by
  induction m generalizing pool L with
  | zero =>
    unfold orderedTuples
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, List.nodup_nil, fun _ h => by cases h⟩
    · rintro ⟨hlen, _, _⟩; cases L with | nil => rfl | cons _ _ => simp at hlen
  | succ m ih =>
    unfold orderedTuples
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨a, hap, hL⟩
      rw [List.mem_map] at hL
      rcases hL with ⟨rest, hrest, rfl⟩
      have hr := (ih _ rest).mp hrest
      refine ⟨by simp [hr.1], List.nodup_cons.mpr ⟨?_, hr.2.1⟩, ?_⟩
      · intro ha_in
        have hmem := hr.2.2 a ha_in
        rw [List.mem_filter] at hmem
        simp at hmem
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hap
        · exact (List.mem_filter.mp (hr.2.2 x hxr)).1
    · rintro ⟨hlen, hnd, hsub⟩
      cases L with
      | nil => simp at hlen
      | cons a rest =>
        have ha_pool : a ∈ pool := hsub a (List.mem_cons_self ..)
        have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
        refine ⟨a, ha_pool, ?_⟩
        rw [List.mem_map]
        refine ⟨rest, (ih _ rest).mpr ⟨by simp at hlen; exact hlen, hrest_nd, ?_⟩, rfl⟩
        intro x hxr
        rw [List.mem_filter]
        exact ⟨hsub x (List.mem_cons_of_mem _ hxr), decide_eq_true (fun h => ha_not_rest (h ▸ hxr))⟩

theorem orderedTuples_nodup {α : Type} [DecidableEq α] (pool : List α) (hp : pool.Nodup) (m : Nat) :
    (orderedTuples pool m).Nodup := by
  induction m generalizing pool with
  | zero => simp [orderedTuples]
  | succ m ih =>
    unfold orderedTuples
    apply nodup_flatMap_of_disjoint hp
    · intro a _
      apply nodup_map_of_inj (ih _ (hp.filter _))
      intro l1 _ l2 _ heq; cases heq; rfl
    · intro a _ b _ hne L h1 h2
      rw [List.mem_map] at h1 h2
      rcases h1 with ⟨r1, _, rfl⟩
      rcases h2 with ⟨r2, _, heq⟩
      cases heq; exact hne rfl

theorem orderedTuples_length {α : Type} [DecidableEq α] (pool : List α) (hp : pool.Nodup) (m : Nat)
    (hm : m ≤ pool.length) :
    (orderedTuples pool m).length * fact (pool.length - m) = fact pool.length := by
  induction m generalizing pool with
  | zero => simp [orderedTuples]
  | succ m ih =>
    unfold orderedTuples
    have hlen_each : ∀ a ∈ pool,
        ((orderedTuples (pool.filter (fun x => decide (x ≠ a))) m).map (fun rest => a :: rest)).length *
          fact (pool.length - (m + 1)) = fact (pool.length - 1) := by
      intro a ha
      rw [List.length_map]
      have hflt_len : (pool.filter (fun x => decide (x ≠ a))).length = pool.length - 1 := by
        have hsplit := List.append_of_mem ha
        rcases hsplit with ⟨pre, post, rfl⟩
        have hperm : (a :: (pre ++ post)).Perm (pre ++ a :: post) := List.perm_middle.symm
        have ha_not : a ∉ pre ++ post := (List.nodup_cons.mp (hperm.nodup_iff.mpr hp)).1
        have hflt_perm := hperm.filter (fun x => decide (x ≠ a))
        rw [← hflt_perm.length_eq]
        rw [List.filter_cons]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hall : (pre ++ post).filter (fun x => decide (x ≠ a)) = pre ++ post := by
          rw [List.filter_eq_self]
          intro x hx; exact decide_eq_true (fun h => ha_not (h ▸ hx))
        rw [hall]; simp [List.length_append]
      have hrec := ih (pool.filter (fun x => decide (x ≠ a))) (hp.filter _) (by omega)
      rw [hflt_len] at hrec
      have hsub : pool.length - 1 - m = pool.length - (m + 1) := by omega
      rw [hsub] at hrec
      exact hrec
    have hsum_len : ∀ (l : List α), (∀ a ∈ l,
        ((orderedTuples (pool.filter (fun x => decide (x ≠ a))) m).map (fun rest => a :: rest)).length *
          fact (pool.length - (m + 1)) = fact (pool.length - 1)) →
        (l.flatMap (fun a => (orderedTuples (pool.filter (fun x => decide (x ≠ a))) m).map (fun rest => a :: rest))).length *
          fact (pool.length - (m + 1)) = l.length * fact (pool.length - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.flatMap_cons, List.length_append, Nat.add_mul, hl a (List.mem_cons_self ..),
            iht (fun x hx => hl x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hsum_len pool hlen_each]
    cases hpl : pool.length with
    | zero => omega
    | succ k => simp [fact]

/-- Build the cycle `(0 → a_1 → ... → a_m → 0)` in `Perm (n + 1)` by composing swaps:
    `cyclePerm [a_1, ..., a_m] = (swap 0 a_m) ∘ ... ∘ (swap 0 a_1)`. -/
def cyclePerm {n : Nat} : List (Fin (n + 1)) → Perm (n + 1)
  | [] => Perm.id (n + 1)
  | a :: rest => (cyclePerm rest).comp (Perm.swap ⟨0, Nat.succ_pos n⟩ a)

/-- Actually, let's check what `(cyclePerm [a, b])` does:
    `cyclePerm [a, b] = (swap 0 b) ∘ (swap 0 a)`:
      `0 ↦ a ↦ a`
      `a ↦ 0 ↦ b`
      `b ↦ b ↦ 0`
    YES! `cyclePerm [a_1, ..., a_m]` literally maps:
      `0 ↦ a_1 ↦ a_2 ↦ ... ↦ a_m ↦ 0`, and fixes every element outside `0 :: L`! -/
theorem cyclePerm_fixes {n : Nat} (L : List (Fin (n + 1))) (x : Fin (n + 1))
    (hx0 : x ≠ ⟨0, Nat.succ_pos n⟩) (hxL : x ∉ L) :
    (cyclePerm L).toFun x = x := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    have hxa : x ≠ a := fun h => hxL (h ▸ List.mem_cons_self ..)
    have hxr : x ∉ rest := fun h => hxL (List.mem_cons_of_mem _ h)
    dsimp only [cyclePerm, Perm.comp, Perm.swap]
    rw [my_if_neg hx0, my_if_neg hxa, ih hxr]

theorem cyclePerm_action {n : Nat} (L : List (Fin (n + 1)))
    (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup) :
    ∀ (i : Nat) (hi : i < (⟨0, Nat.succ_pos n⟩ :: L).length),
      (cyclePerm L).toFun ((⟨0, Nat.succ_pos n⟩ :: L)[i]'hi) =
        (⟨0, Nat.succ_pos n⟩ :: L)[(i + 1) % (⟨0, Nat.succ_pos n⟩ :: L).length]'(Nat.mod_lt _ (Nat.succ_pos _)) := by
  induction L with
  | nil =>
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0; simp [cyclePerm, Perm.id]
  | cons a rest ih =>
    have h0_not : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ a :: rest := (List.nodup_cons.mp hnd).1
    have ha_not : a ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd_rest : (⟨0, Nat.succ_pos n⟩ :: rest).Nodup :=
      List.nodup_cons.mpr ⟨fun h => h0_not (List.mem_cons_of_mem _ h),
                           (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    have h0a : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ a := fun h => h0_not (h ▸ List.mem_cons_self ..)
    have ih' := ih hnd_rest
    intro i hi
    dsimp only [cyclePerm, Perm.comp]
    match i with
    | 0 =>
      -- cyc[0] = 0 -> swap 0 a gives a -> cyclePerm rest fixes a!
      dsimp only [List.getElem_cons_zero, Perm.swap]
      simp only [↓reduceIte]
      rw [cyclePerm_fixes rest a h0a.symm ha_not]
      have hmod : (0 + 1) % (rest.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      change a = (⟨0, Nat.succ_pos n⟩ :: a :: rest)[(0 + 1) % (rest.length + 2)]'_
      simp only [hmod, List.getElem_cons_succ, List.getElem_cons_zero]
    | 1 =>
      -- cyc[1] = a -> swap 0 a gives 0 -> cyclePerm rest maps 0 to (0::rest)[1 % (rest.length+1)]
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, Perm.swap]
      simp only [h0a.symm, ↓reduceIte]
      have hstep := ih' 0 (Nat.succ_pos _)
      dsimp only [List.getElem_cons_zero] at hstep
      rw [hstep]
      cases rest with
      | nil => simp
      | cons b rest' =>
        have h1 : 1 % (rest'.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : 2 % (rest'.length + 3) = 2 := Nat.mod_eq_of_lt (by omega)
        simp [h1, h2]
    | j + 2 =>
      -- cyc[j+2] = rest[j] ≠ 0, ≠ a -> swap 0 a fixes it -> cyclePerm rest maps (0::rest)[j+1] to (0::rest)[(j+2) % (rest.length+1)]
      have hj : j < rest.length := by simp at hi; omega
      have hmem : rest[j]'hj ∈ rest := List.getElem_mem hj
      have hne0 : rest[j]'hj ≠ ⟨0, Nat.succ_pos n⟩ := fun h => h0_not (List.mem_cons_of_mem _ (h ▸ hmem))
      have hnea : rest[j]'hj ≠ a := fun h => ha_not (h ▸ hmem)
      dsimp only [List.getElem_cons_succ, Perm.swap]
      simp only [hne0, hnea, ↓reduceIte]
      have hstep := ih' (j + 1) (by simp; omega)
      dsimp only [List.getElem_cons_succ] at hstep
      rw [hstep]
      by_cases hlast : j + 1 = rest.length
      · have h1 : (j + 1 + 1) % (rest.length + 1) = 0 := by rw [hlast]; exact Nat.mod_self _
        have h2 : (j + 2 + 1) % (rest.length + 2) = 0 := by
          have : j + 2 + 1 = rest.length + 2 := by omega
          rw [this]; exact Nat.mod_self _
        simp [h1, h2]
      · have h1 : (j + 1 + 1) % (rest.length + 1) = j + 2 := Nat.mod_eq_of_lt (by omega)
        have h2 : (j + 2 + 1) % (rest.length + 2) = j + 3 := Nat.mod_eq_of_lt (by omega)
        simp [h1, h2]

theorem sgn_cyclePerm {n : Nat} (L : List (Fin (n + 1)))
    (h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ L) :
    sgn (cyclePerm L) = signInt L.length := by
  induction L with
  | nil => exact sgn_id (n + 1)
  | cons a rest ih =>
    have h0a : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ≠ a := fun h => h0 (h ▸ List.mem_cons_self ..)
    have h0r : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ rest := fun h => h0 (List.mem_cons_of_mem _ h)
    unfold cyclePerm
    rw [sgn_comp, ih h0r, sgn_swap h0a]
    simp only [List.length_cons]
    unfold signInt
    by_cases h : rest.length % 2 = 0
    · have h2 : ¬ ((rest.length + 1) % 2 = 0) := by omega
      rw [my_if_pos h, my_if_neg h2]; rfl
    · have h2 : (rest.length + 1) % 2 = 0 := by omega
      rw [my_if_neg h, my_if_pos h2]; rfl

theorem cyclePerm_pow_action {n : Nat} (L : List (Fin (n + 1)))
    (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup) (k : Nat) :
    let cyc := ⟨0, Nat.succ_pos n⟩ :: L
    ∀ (i : Nat) (hi : i < cyc.length),
      ((cyclePerm L).pow k).toFun (cyc[i]'hi) = cyc[(i + k) % cyc.length]'(Nat.mod_lt _ (by simp [cyc])) := by
  intro cyc
  induction k with
  | zero =>
    intro i hi
    simp only [Perm.pow, Perm.id, Nat.add_zero, Nat.mod_eq_of_lt hi]
  | succ k ih =>
    intro i hi
    change (cyclePerm L).toFun (((cyclePerm L).pow k).toFun (cyc[i]'hi)) = _
    rw [ih i hi, cyclePerm_action L hnd ((i + k) % cyc.length) (Nat.mod_lt _ (by simp [cyc]))]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem cyclePerm_pow_eq_id_iff {n : Nat} (L : List (Fin (n + 1)))
    (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup) (k : Nat) :
    (cyclePerm L).pow k = Perm.id (n + 1) ↔ (L.length + 1) ∣ k := by
  let cyc := ⟨0, Nat.succ_pos n⟩ :: L
  have hlen : cyc.length = L.length + 1 := rfl
  constructor
  · intro heq
    have h0 := congrArg (fun (σ : Perm (n + 1)) => σ.toFun ⟨0, Nat.succ_pos n⟩) heq
    have hact := cyclePerm_pow_action L hnd k 0 (Nat.succ_pos _)
    dsimp only [List.getElem_cons_zero, Nat.zero_add] at hact
    rw [hact] at h0
    -- cyc[k % cyc.length] = cyc[0], so by Nodup, k % cyc.length = 0!
    have hidx : k % cyc.length = 0 := by
      have hlt : k % cyc.length < cyc.length := Nat.mod_lt _ (by simp [cyc])
      have h0eq : cyc[k % cyc.length]'hlt = cyc[0]'(Nat.succ_pos _) := by simpa [cyc, Perm.id] using h0
      exact nodup_getElem_inj hnd hlt (Nat.succ_pos _) h0eq
    exact Nat.dvd_of_mod_eq_zero (by rw [← hlen]; exact hidx)
  · intro hdvd
    apply Perm.ext; intro x
    by_cases hmem : x ∈ cyc
    · rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
      rw [cyclePerm_pow_action L hnd k i hi]
      have hmod : (i + k) % cyc.length = i := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, ← hlen, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      change cyc[(i + k) % cyc.length]'_ = cyc[i]'hi
      simp [hmod]
    · have hx0 : x ≠ ⟨0, Nat.succ_pos n⟩ := fun h => hmem (h ▸ List.mem_cons_self ..)
      have hxL : x ∉ L := fun h => hmem (List.mem_cons_of_mem _ h)
      rw [Perm.pow_toFun]
      have hfix : ∀ m, iter (cyclePerm L).toFun m x = x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => change (cyclePerm L).toFun (iter (cyclePerm L).toFun m x) = x; rw [ihm, cyclePerm_fixes L x hx0 hxL]
      exact hfix k

/-- Pad a permutation `π' : Perm m` on the right with identity on `m .. m + g - 1`. -/
def Perm.padRight {m g : Nat} (π' : Perm m) : Perm (m + g) where
  toFun x := if h : x.val < m then ⟨(π'.toFun ⟨x.val, h⟩).val, by omega⟩ else x
  invFun x := if h : x.val < m then ⟨(π'.invFun ⟨x.val, h⟩).val, by omega⟩ else x
  left_inv x := by
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte]
      have h2 : (π'.toFun ⟨x.val, h⟩).val < m := (π'.toFun ⟨x.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; rw [π'.left_inv]
    · simp [h]
  right_inv x := by
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte]
      have h2 : (π'.invFun ⟨x.val, h⟩).val < m := (π'.invFun ⟨x.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; rw [π'.right_inv]
    · simp [h]

theorem sgn_padRight {m g : Nat} (π' : Perm m) : sgn (π'.padRight (g := g)) = sgn π' := by
  let emb : Fin m × Fin m → Fin (m + g) × Fin (m + g) :=
    fun p => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let inPairs := (orderedPairs m).map emb
  let outPairs := (orderedPairs (m + g)).filter (fun p => !decide (p.2.val < m))
  have hperm : (orderedPairs (m + g)).Perm (inPairs ++ outPairs) := by
    apply perm_of_nodup_of_mem_iff (orderedPairs_nodup (m + g))
    · rw [List.nodup_append]
      refine ⟨nodup_map_of_inj (orderedPairs_nodup m) (fun a _ b _ h => by
        exact Prod.ext (Fin.ext (congrArg (fun x => x.1.val) h)) (Fin.ext (congrArg (fun x => x.2.val) h))),
        (orderedPairs_nodup (m + g)).filter _, ?_⟩
      intro p hp q hq heq; subst heq
      rw [List.mem_map] at hp; rcases hp with ⟨r, _, rfl⟩
      rw [List.mem_filter] at hq
      have hr2 : r.2.val < m := r.2.isLt
      simp [emb, hr2] at hq
    · intro p
      rw [List.mem_append, List.mem_map, List.mem_filter]
      constructor
      · intro hp
        have hlt := mem_orderedPairs.mp hp
        by_cases h2 : p.2.val < m
        · left
          refine ⟨(⟨p.1.val, by omega⟩, ⟨p.2.val, h2⟩), mem_orderedPairs.mpr hlt, rfl⟩
        · right; exact ⟨hp, by simp [h2]⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨hp, _⟩)
        · exact mem_orderedPairs.mpr (by dsimp only [emb]; exact mem_orderedPairs.mp hr)
        · exact hp
  unfold sgn
  rw [prodInt_perm hperm, prodInt_append]
  have hout : prodInt outPairs (fun p => pairSign ((π'.padRight (g := g)).toFun p.1) ((π'.padRight (g := g)).toFun p.2)) = 1 := by
    apply prodInt_one
    intro p hp
    rw [List.mem_filter] at hp
    have hlt := mem_orderedPairs.mp hp.1
    have hge : ¬ (p.2.val < m) := by
      intro h; simp [h] at hp
    unfold pairSign Perm.padRight; dsimp only
    simp only [hge, ↓reduceDIte]
    by_cases h1 : p.1.val < m
    · simp only [h1, ↓reduceDIte]
      have hlt2 : (π'.toFun ⟨p.1.val, h1⟩).val < p.2.val := by
        have := (π'.toFun ⟨p.1.val, h1⟩).isLt; omega
      rw [my_if_pos hlt2]
    · simp only [h1, ↓reduceDIte, my_if_pos hlt]
  rw [hout, Int.mul_one, prodInt_map]
  apply prodInt_congr
  intro p _
  unfold pairSign Perm.padRight; dsimp only [emb]
  simp only [Fin.isLt, ↓reduceDIte]

/-- Build a permutation `α : Perm n` from a `Nodup` list `L : List (Fin n)` of length `n`
    mapping `i ↦ L[i]`. -/
def permOfList {n : Nat} (L : List (Fin n)) (hlen : L.length = n) (hnd : L.Nodup) : Perm n :=
  have hall : ∀ x : Fin n, x ∈ L := by
    intro x
    have hsub : L.Perm (List.finRange n) := by
      -- Since L.Nodup, every element of L is in finRange n, and L.length = (finRange n).length
      have hsub1 : ∀ y ∈ L, y ∈ List.finRange n := fun y _ => List.mem_finRange y
      -- If some z ∈ finRange n were not in L, L would have length < n (by sublist/filter)
      -- Wait: prove via List.Sublist/Perm: filter (· ∈ L) (finRange n) is Perm of L!
      let flt := (List.finRange n).filter (fun y => decide (y ∈ L))
      have hflt_perm : flt.Perm L := by
        apply perm_of_nodup_of_mem_iff ((List.nodup_finRange n).filter _) hnd
        intro y; simp [List.mem_finRange]
      have hflt_len : flt.length = (List.finRange n).length := by
        rw [hflt_perm.length_eq, hlen, List.length_finRange]
      have hall_flt : flt = List.finRange n := by
        -- If filter p l has same length as l, then filter p l = l!
        have haux : ∀ (l : List (Fin n)) (p : Fin n → Bool), (l.filter p).length = l.length → l.filter p = l := by
          intro l p
          induction l with
          | nil => intro _; rfl
          | cons a t ih =>
            intro h
            rw [List.filter_cons] at h ⊢
            cases hpa : p a
            · simp only [hpa, Bool.false_eq_true, ↓reduceIte] at h
              have hle := List.length_filter_le p t
              simp only [List.length_cons] at h; omega
            · simp only [hpa, ↓reduceIte, List.length_cons] at h ⊢
              rw [ih (by omega)]
        exact haux _ _ hflt_len
      rw [← hall_flt]; exact hflt_perm.symm
    exact hsub.mem_iff.mpr (List.mem_finRange x)
  { toFun := fun i => L[i.val]'(by omega)
    invFun := fun x =>
      let idx := L.idxOf x
      have hlt : idx < L.length := List.idxOf_lt_length_of_mem (hall x)
      ⟨idx, by omega⟩
    left_inv := fun i => by
      apply Fin.ext; dsimp only
      exact idxOf_getElem_nodup hnd i.val (by omega)
    right_inv := fun x => by
      dsimp only
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall x)) }

/-- Given a `Nodup` list `L` of length `g - 1` not containing `0`, build the canonical permutation
    `α_L : Perm (n + 1)` that maps `0 .. (n + 1 - g - 1)` to `remList` (in order) and
    `(n + 1 - g) .. n` to `0 :: L` (in order). -/
def complementList {n : Nat} (L : List (Fin (n + 1))) : List (Fin (n + 1)) :=
  (List.finRange (n + 1)).filter (fun x => !decide (x ∈ (⟨0, Nat.succ_pos n⟩ :: L)))

theorem mem_complementList {n : Nat} {L : List (Fin (n + 1))} {x : Fin (n + 1)} :
    x ∈ complementList L ↔ x ∉ (⟨0, Nat.succ_pos n⟩ :: L) := by
  unfold complementList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩ hc
    rw [decide_eq_true hc] at h; cases h
  · intro hc
    exact ⟨List.mem_finRange x, by rw [decide_eq_false hc]; rfl⟩

theorem complementList_length {n : Nat} (L : List (Fin (n + 1)))
    (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup) :
    (complementList L).length + (L.length + 1) = n + 1 := by
  let cyc := ⟨0, Nat.succ_pos n⟩ :: L
  have hperm : (List.finRange (n + 1)).Perm (complementList L ++ cyc) := by
    apply perm_of_nodup_of_mem_iff (List.nodup_finRange (n + 1))
    · rw [List.nodup_append]
      refine ⟨(List.nodup_finRange (n + 1)).filter _, hnd, ?_⟩
      intro x hx y hy heq; subst heq
      unfold complementList at hx; rw [List.mem_filter] at hx
      have : decide (x ∈ cyc) = true := decide_eq_true hy; rw [this] at hx; simp at hx
    · intro x
      rw [List.mem_append, mem_complementList]
      constructor
      · intro _
        by_cases hc : x ∈ cyc
        · exact Or.inr hc
        · exact Or.inl hc
      · intro _; exact List.mem_finRange x
  have hlen := hperm.length_eq
  rw [List.length_finRange, List.length_append] at hlen
  exact hlen.symm

/-- Extend `π' : Perm (n + 1 - (L.length + 1))` to `Perm (n + 1)` acting on `complementList L`
    and fixing `0 :: L`. -/
def extPerm {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) : Perm (n + 1) :=
  let cyc := ⟨0, Nat.succ_pos n⟩ :: L
  let rem := complementList L
  have hsum : rem.length + cyc.length = n + 1 := complementList_length L hnd
  have hcyc_len : cyc.length = L.length + 1 := rfl
  have hrem_len : rem.length = n + 1 - (L.length + 1) := by omega
  have hfull_len : (rem ++ cyc).length = n + 1 := by rw [List.length_append]; exact hsum
  have hfull_nd : (rem ++ cyc).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange (n + 1)).filter _, hnd, ?_⟩
    intro x hx y hy heq; subst heq
    unfold rem complementList at hx; rw [List.mem_filter] at hx; have : decide (x ∈ cyc) = true := decide_eq_true hy; rw [this] at hx; simp at hx
  let α : Perm (n + 1) := permOfList (rem ++ cyc) hfull_len hfull_nd
  let m := n + 1 - (L.length + 1)
  have hmg : m + (L.length + 1) = n + 1 := by dsimp only [m]; omega
  let pad : Perm (n + 1) := hmg ▸ (π'.padRight (g := L.length + 1))
  α.comp (pad.comp α.inv)

theorem sgn_extPerm {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) :
    sgn (extPerm L hnd π') = sgn π' := by
  unfold extPerm
  rw [sgn_conj]
  have hmg : (n + 1 - (L.length + 1)) + (L.length + 1) = n + 1 := by
    have := complementList_length L hnd; omega
  have hcast : ∀ (k1 k2 : Nat) (h : k1 = k2) (σ : Perm k1), sgn (h ▸ σ) = sgn σ := by
    intro k1 k2 h σ; subst h; rfl
  rw [hcast _ _ hmg, sgn_padRight]

theorem extPerm_fixes_cyc {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) (x : Fin (n + 1)) (hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)) :
    (extPerm L hnd π').toFun x = x := by
  unfold extPerm
  dsimp only [Perm.comp, Perm.inv, permOfList]
  let cyc := ⟨0, Nat.succ_pos n⟩ :: L
  let rem := complementList L
  have hsum : rem.length + cyc.length = n + 1 := complementList_length L hnd
  have hcyc_len : cyc.length = L.length + 1 := rfl
  have hrem_len : rem.length = n + 1 - (L.length + 1) := by omega
  have hmg : (n + 1 - (L.length + 1)) + (L.length + 1) = n + 1 := by omega
  have hx_not_rem : x ∉ rem := by
    intro hmem; unfold rem complementList at hmem; rw [List.mem_filter] at hmem; have : decide (x ∈ cyc) = true := decide_eq_true hx; rw [this] at hmem; simp at hmem
  have hidx_ge : (rem ++ cyc).idxOf x ≥ n + 1 - (L.length + 1) := by
    rw [idxOf_append_ge hx_not_rem]; omega
  have hpad_fix : ∀ (k1 k2 : Nat) (h : k1 = k2) (σ : Perm k1) (y : Fin k2),
      σ.toFun (h.symm ▸ y) = h.symm ▸ y → (h ▸ σ).toFun y = y := by
    intro k1 k2 h σ y hy; subst h; exact hy
  have hidx_lt : (rem ++ cyc).idxOf x < n + 1 := by
    have hmem_app : x ∈ rem ++ cyc := List.mem_append_right rem hx
    have := List.idxOf_lt_length_of_mem hmem_app
    rw [List.length_append] at this; omega
  have hfix_idx : (hmg ▸ π'.padRight (g := L.length + 1)).toFun ⟨(rem ++ cyc).idxOf x, hidx_lt⟩ =
      ⟨(rem ++ cyc).idxOf x, hidx_lt⟩ := by
    apply hpad_fix
    unfold Perm.padRight; dsimp only
    have hnotlt : ¬ ((rem ++ cyc).idxOf x < n + 1 - (L.length + 1)) := by omega
    have hval : (hmg.symm ▸ (⟨(rem ++ cyc).idxOf x, hidx_lt⟩ : Fin (n + 1))).val = (rem ++ cyc).idxOf x := by
      have : ∀ (a b : Nat) (he : a = b) (z : Fin b), (he.symm ▸ z).val = z.val := by
        intro a b he z; subst he; rfl
      exact this _ _ hmg _
    simp only [hval, hnotlt, ↓reduceDIte]
  rw [hfix_idx]
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_append_right rem hx))

theorem extPerm_maps_rem {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) (u : Fin (n + 1 - (L.length + 1))) :
    have hrem_len : (complementList L).length = n + 1 - (L.length + 1) := by
      have := complementList_length L hnd; omega
    (extPerm L hnd π').toFun ((complementList L)[u.val]'(by omega)) =
      (complementList L)[(π'.toFun u).val]'(by omega) := by
  intro hrem_len
  unfold extPerm
  dsimp only [Perm.comp, Perm.inv, permOfList]
  let cyc := ⟨0, Nat.succ_pos n⟩ :: L
  let rem := complementList L
  have hsum : rem.length + cyc.length = n + 1 := complementList_length L hnd
  have hcyc_len : cyc.length = L.length + 1 := rfl
  have hmg : (n + 1 - (L.length + 1)) + (L.length + 1) = n + 1 := by omega
  have hfull_nd : (rem ++ cyc).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange (n + 1)).filter _, hnd, ?_⟩
    intro x hx y hy heq; subst heq
    unfold rem complementList at hx; rw [List.mem_filter] at hx; have : decide (x ∈ cyc) = true := decide_eq_true hy; rw [this] at hx; simp at hx
  have hget_app : (rem ++ cyc)[u.val]'(by rw [List.length_append]; omega) = rem[u.val]'(by omega) :=
    List.getElem_append_left (by omega)
  have hidx_eq : (rem ++ cyc).idxOf (rem[u.val]'(by omega)) = u.val := by
    rw [← hget_app]
    exact idxOf_getElem_nodup hfull_nd u.val (by rw [List.length_append]; omega)
  have hpad_act : ∀ (k1 k2 : Nat) (h : k1 = k2) (σ : Perm k1) (y z : Fin k2),
      σ.toFun (h.symm ▸ y) = h.symm ▸ z → (h ▸ σ).toFun y = z := by
    intro k1 k2 h σ y z hy; subst h; exact hy
  have hidx_lt : (rem ++ cyc).idxOf (rem[u.val]'(by omega)) < n + 1 := by rw [hidx_eq]; omega
  have hstep : (hmg ▸ π'.padRight (g := L.length + 1)).toFun
      ⟨(rem ++ cyc).idxOf (rem[u.val]'(by omega)), hidx_lt⟩ = ⟨(π'.toFun u).val, by omega⟩ := by
    apply hpad_act
    unfold Perm.padRight; dsimp only
    have hval : ∀ (a b : Nat) (he : a = b) (z : Fin b), (he.symm ▸ z).val = z.val := by
      intro a b he z; subst he; rfl
    have hv1 : (hmg.symm ▸ (⟨(rem ++ cyc).idxOf (rem[u.val]'(by omega)), hidx_lt⟩ : Fin (n + 1))).val = u.val := by
      rw [hval _ _ hmg]; exact hidx_eq
    simp only [hv1, u.isLt, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    conv => rhs; rw [hval _ _ hmg]
  rw [hstep]
  have hlt_rem : (π'.toFun u).val < rem.length := by have := (π'.toFun u).isLt; omega
  exact List.getElem_append_left hlt_rem

theorem extPerm_comm_cyclePerm {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) :
    (cyclePerm L).comp (extPerm L hnd π') = (extPerm L hnd π').comp (cyclePerm L) := by
  apply Perm.ext; intro x
  dsimp only [Perm.comp]
  by_cases hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)
  · rw [extPerm_fixes_cyc L hnd π' x hx]
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    rw [cyclePerm_action L hnd i hi]
    have hmem2 : (⟨0, Nat.succ_pos n⟩ :: L)[(i + 1) % (⟨0, Nat.succ_pos n⟩ :: L).length]'(Nat.mod_lt _ (Nat.succ_pos _)) ∈ (⟨0, Nat.succ_pos n⟩ :: L) :=
      List.getElem_mem _
    exact (extPerm_fixes_cyc L hnd π' _ hmem2).symm
  · have hx0 : x ≠ ⟨0, Nat.succ_pos n⟩ := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxL : x ∉ L := fun h => hx (List.mem_cons_of_mem _ h)
    rw [cyclePerm_fixes L x hx0 hxL]
    have hxrem : x ∈ complementList L := mem_complementList.mpr hx
    rcases List.getElem_of_mem hxrem with ⟨u, hu, rfl⟩
    have hrem_len : (complementList L).length = n + 1 - (L.length + 1) := by
      have := complementList_length L hnd; omega
    have hmap := extPerm_maps_rem L hnd π' ⟨u, by omega⟩
    rw [hmap]
    have hmem_rem : (complementList L)[(π'.toFun ⟨u, by omega⟩).val]'(by omega) ∈ complementList L :=
      List.getElem_mem _
    have hnot_cyc : (complementList L)[(π'.toFun ⟨u, by omega⟩).val]'(by omega) ∉ (⟨0, Nat.succ_pos n⟩ :: L) := by
      exact mem_complementList.mp hmem_rem
    exact cyclePerm_fixes L _ (fun h => hnot_cyc (h ▸ List.mem_cons_self ..))
            (fun h => hnot_cyc (List.mem_cons_of_mem _ h))

theorem extPerm_pow {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) (k : Nat) :
    (extPerm L hnd π').pow k = extPerm L hnd (π'.pow k) := by
  have hrem_len : (complementList L).length = n + 1 - (L.length + 1) := by
    have := complementList_length L hnd; omega
  induction k with
  | zero =>
    apply Perm.ext; intro x
    by_cases hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)
    · exact (extPerm_fixes_cyc L hnd (Perm.id _) x hx).symm
    · have hxrem : x ∈ complementList L := mem_complementList.mpr hx
      rcases List.getElem_of_mem hxrem with ⟨u, hu, rfl⟩
      exact (extPerm_maps_rem L hnd (Perm.id _) ⟨u, by omega⟩).symm
  | succ k ih =>
    apply Perm.ext; intro x
    change (extPerm L hnd π').toFun (((extPerm L hnd π').pow k).toFun x) = _
    rw [ih]
    by_cases hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)
    · rw [extPerm_fixes_cyc L hnd _ x hx, extPerm_fixes_cyc L hnd _ x hx, extPerm_fixes_cyc L hnd _ x hx]
    · have hxrem : x ∈ complementList L := mem_complementList.mpr hx
      rcases List.getElem_of_mem hxrem with ⟨u, hu, rfl⟩
      rw [extPerm_maps_rem L hnd (π'.pow k) ⟨u, by omega⟩,
          extPerm_maps_rem L hnd π' ((π'.pow k).toFun ⟨u, by omega⟩),
          extPerm_maps_rem L hnd (π'.pow (k + 1)) ⟨u, by omega⟩]
      rfl

theorem assemble_pow_eq_id_iff {n : Nat} (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
    (π' : Perm (n + 1 - (L.length + 1))) (k : Nat) :
    ((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1) ↔
    (L.length + 1) ∣ k ∧ π'.pow k = Perm.id (n + 1 - (L.length + 1)) := by
  have hrem_len : (complementList L).length = n + 1 - (L.length + 1) := by
    have := complementList_length L hnd; omega
  rw [Perm.pow_comp_of_comm (extPerm_comm_cyclePerm L hnd π'), extPerm_pow]
  constructor
  · intro heq
    constructor
    · rw [← cyclePerm_pow_eq_id_iff L hnd k]
      apply Perm.ext; intro x
      by_cases hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)
      · have h1 := congrArg (fun (σ : Perm (n + 1)) => σ.toFun x) heq
        dsimp only [Perm.comp, Perm.id] at h1
        rw [extPerm_fixes_cyc L hnd _ x hx] at h1
        exact h1
      · have hx0 : x ≠ ⟨0, Nat.succ_pos n⟩ := fun h => hx (h ▸ List.mem_cons_self ..)
        have hxL : x ∉ L := fun h => hx (List.mem_cons_of_mem _ h)
        rw [Perm.pow_toFun]
        have hfix : ∀ m, iter (cyclePerm L).toFun m x = x := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm => change (cyclePerm L).toFun (iter (cyclePerm L).toFun m x) = x; rw [ihm, cyclePerm_fixes L x hx0 hxL]
        exact hfix k
    · apply Perm.ext; intro u
      have h1 := congrArg (fun (σ : Perm (n + 1)) => σ.toFun ((complementList L)[u.val]'(by omega))) heq
      dsimp only [Perm.comp, Perm.id] at h1
      rw [extPerm_maps_rem L hnd (π'.pow k) u] at h1
      have hmem_rem : (complementList L)[((π'.pow k).toFun u).val]'(by omega) ∈ complementList L := List.getElem_mem _
      have hnot_cyc : (complementList L)[((π'.pow k).toFun u).val]'(by omega) ∉ (⟨0, Nat.succ_pos n⟩ :: L) := by
        exact mem_complementList.mp hmem_rem
      have hfix : ∀ m, iter (cyclePerm L).toFun m ((complementList L)[((π'.pow k).toFun u).val]'(by omega)) =
                       (complementList L)[((π'.pow k).toFun u).val]'(by omega) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          change (cyclePerm L).toFun (iter (cyclePerm L).toFun m _) = _
          rw [ihm]
          exact cyclePerm_fixes L _ (fun h => hnot_cyc (h ▸ List.mem_cons_self ..))
                  (fun h => hnot_cyc (List.mem_cons_of_mem _ h))
      rw [Perm.pow_toFun, hfix k] at h1
      have hnd_rem : (complementList L).Nodup := (List.nodup_finRange (n + 1)).filter _
      exact Fin.ext (nodup_getElem_inj hnd_rem _ _ h1)
  · rintro ⟨hdvd, hπ'⟩
    rw [(cyclePerm_pow_eq_id_iff L hnd k).mpr hdvd, Perm.id_comp, hπ']
    apply Perm.ext; intro x
    by_cases hx : x ∈ (⟨0, Nat.succ_pos n⟩ :: L)
    · exact extPerm_fixes_cyc L hnd (Perm.id _) x hx
    · have hxrem : x ∈ complementList L := mem_complementList.mpr hx
      rcases List.getElem_of_mem hxrem with ⟨u, hu, rfl⟩
      exact extPerm_maps_rem L hnd (Perm.id _) ⟨u, by omega⟩

/-- Orbit list of `0` under `σ : Perm (n + 1)` excluding `0` itself: `[σ(0), σ²(0), ..., σ^{g-1}(0)]`. -/
def orbitRestAux {n : Nat} (σ : Perm (n + 1)) (cur : Fin (n + 1)) : Nat → List (Fin (n + 1))
  | 0 => []
  | fuel + 1 =>
    if cur = ⟨0, Nat.succ_pos n⟩ then []
    else cur :: orbitRestAux σ (σ.toFun cur) fuel

theorem orbit_decomp {n : Nat} (σ : Perm (n + 1)) :
    ∃ (L : List (Fin (n + 1))) (hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup)
      (π' : Perm (n + 1 - (L.length + 1))),
      σ = (cyclePerm L).comp (extPerm L hnd π') := by
  let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  -- Find the least g ≥ 1 such that σ^[g] z0 = z0 (by pigeonhole on Fin (n + 1), g ≤ n + 1)
  have hex_ret : ∃ g, 1 ≤ g ∧ g ≤ n + 1 ∧ iter σ.toFun g z0 = z0 := by
    -- Consider the list of n + 2 iterates [z0, σ(z0), ..., σ^{n+1}(z0)]
    let iters := (List.range (n + 2)).map (fun i => iter σ.toFun i z0)
    have hnot_nd : ¬ iters.Nodup := by
      intro hnd
      have hflt : ((List.finRange (n + 1)).filter (fun y => decide (y ∈ iters))).Perm iters := by
        apply perm_of_nodup_of_mem_iff ((List.nodup_finRange (n + 1)).filter _) hnd
        intro y; simp [List.mem_finRange]
      have hle := List.length_filter_le (fun y => decide (y ∈ iters)) (List.finRange (n + 1))
      rw [hflt.length_eq, List.length_finRange] at hle
      simp [iters] at hle
    -- From ¬ iters.Nodup, extract i < j < n + 2 with σ^[i] z0 = σ^[j] z0
    have hdup : ∀ (l : List (Fin (n + 1))), ¬ l.Nodup →
        ∃ i j, i < j ∧ ∃ (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj := by
      intro l
      induction l with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons a t ih =>
        intro h
        by_cases hat : a ∈ t
        · rcases List.getElem_of_mem hat with ⟨j, hj, rfl⟩
          exact ⟨0, j + 1, Nat.succ_pos j, Nat.succ_pos _, Nat.succ_lt_succ hj, rfl⟩
        · have ht : ¬ t.Nodup := fun htnd => h (List.nodup_cons.mpr ⟨hat, htnd⟩)
          rcases ih ht with ⟨i, j, hij, hi, hj, heq⟩
          exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, heq⟩
    rcases hdup iters hnot_nd with ⟨i, j, hij, hi, hj, heq⟩
    simp only [iters, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj heq
    -- Cancel σ^[i] from σ^[i] z0 = σ^[j] z0 using injectivity of σ!
    have hcancel : ∀ a b, iter σ.toFun a z0 = iter σ.toFun (a + b) z0 → iter σ.toFun b z0 = z0 := by
      intro a b
      induction a with
      | zero => intro h; rw [Nat.zero_add] at h; exact h.symm
      | succ a iha =>
        intro h
        rw [Nat.succ_add] at h
        exact iha (σ.toFun_inj h)
    have hjeq : j = i + (j - i) := by omega
    rw [hjeq] at heq
    exact ⟨j - i, by omega, by omega, hcancel i (j - i) heq⟩
  -- Pick the MINIMUM g ≥ 1 with σ^[g] z0 = z0
  have hmin : ∃ g, 1 ≤ g ∧ g ≤ n + 1 ∧ iter σ.toFun g z0 = z0 ∧
      ∀ d, 1 ≤ d → d < g → iter σ.toFun d z0 ≠ z0 := by
    rcases hex_ret with ⟨g0, hg1, hg2, hgeq⟩
    suffices haux : ∀ m, (∃ g, 1 ≤ g ∧ g ≤ m ∧ iter σ.toFun g z0 = z0) →
        ∃ g, 1 ≤ g ∧ g ≤ m ∧ iter σ.toFun g z0 = z0 ∧ ∀ d, 1 ≤ d → d < g → iter σ.toFun d z0 ≠ z0 by
      exact haux (n + 1) ⟨g0, hg1, hg2, hgeq⟩
    intro m
    induction m with
    | zero => rintro ⟨g, hg1, hg2, _⟩; omega
    | succ m ihm =>
      rintro ⟨g, hg1, hg2, hgeq⟩
      by_cases hex : ∃ g', 1 ≤ g' ∧ g' ≤ m ∧ iter σ.toFun g' z0 = z0
      · rcases ihm hex with ⟨g', h1, h2, h3, h4⟩
        exact ⟨g', h1, by omega, h3, h4⟩
      · have hg_eq : g = m + 1 := by
          by_cases hlt : g ≤ m
          · exact absurd ⟨g, hg1, hlt, hgeq⟩ hex
          · omega
        subst hg_eq
        refine ⟨m + 1, hg1, Nat.le_refl _, hgeq, ?_⟩
        intro d hd1 hd2 hdeq
        exact hex ⟨d, hd1, by omega, hdeq⟩
  rcases hmin with ⟨g, hg1, hg2, hg_ret, hg_min⟩
  let L : List (Fin (n + 1)) := (List.range (g - 1)).map (fun i => iter σ.toFun (i + 1) z0)
  have hL_len : L.length = g - 1 := by simp [L]
  have hcyc_get : ∀ (i : Nat) (hi : i < (z0 :: L).length),
      (z0 :: L)[i]'hi = iter σ.toFun i z0 := by
    intro i hi
    cases i with
    | zero => rfl
    | succ j => simp [L]
  have hnd : (z0 :: L).Nodup := by
    apply nodup_of_getElem_inj
    intro i j hi hj heq
    rw [hcyc_get i hi, hcyc_get j hj] at heq
    have hlen_cyc : (z0 :: L).length = g := by simp [L]; omega
    by_cases hlt : i < j
    · exfalso
      have hcancel : ∀ a b, iter σ.toFun a z0 = iter σ.toFun (a + b) z0 → iter σ.toFun b z0 = z0 := by
        intro a b; induction a with
        | zero => intro h; rw [Nat.zero_add] at h; exact h.symm
        | succ a iha =>
          intro h; rw [Nat.succ_add] at h
          exact iha (σ.toFun_inj h)
      have hj_eq : j = i + (j - i) := by omega
      rw [hj_eq] at heq
      exact hg_min (j - i) (by omega) (by omega) (hcancel i (j - i) heq)
    · by_cases hgt : j < i
      · exfalso
        have hcancel : ∀ a b, iter σ.toFun a z0 = iter σ.toFun (a + b) z0 → iter σ.toFun b z0 = z0 := by
          intro a b; induction a with
          | zero => intro h; rw [Nat.zero_add] at h; exact h.symm
          | succ a iha =>
            intro h; rw [Nat.succ_add] at h
            exact iha (σ.toFun_inj h)
        have hi_eq : i = j + (i - j) := by omega
        rw [hi_eq] at heq
        exact hg_min (i - j) (by omega) (by omega) (hcancel j (i - j) heq.symm)
      · omega
  -- Show σ agrees with cyclePerm L on z0 :: L, and maps complementList L bijectively to complementList L!
  have hσ_cyc : ∀ x ∈ (z0 :: L), σ.toFun x = (cyclePerm L).toFun x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    rw [cyclePerm_action L hnd i hi, hcyc_get i hi, hcyc_get ((i + 1) % (z0 :: L).length) _]
    have hlen_cyc : (z0 :: L).length = g := by simp [L]; omega
    by_cases hlast : i + 1 = g
    · have hmod : (i + 1) % (z0 :: L).length = 0 := by rw [hlen_cyc, hlast]; exact Nat.mod_self g
      rw [hmod]
      change iter σ.toFun (i + 1) z0 = z0
      rw [hlast]; exact hg_ret
    · have hmod : (i + 1) % (z0 :: L).length = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; rfl
  have hσ_inv_cyc : ∀ x ∈ (z0 :: L), σ.invFun x ∈ (z0 :: L) := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hlen_cyc : (z0 :: L).length = g := by simp [L]; omega
    let prev := if i = 0 then g - 1 else i - 1
    have hprev_lt : prev < (z0 :: L).length := by dsimp only [prev]; by_cases h : i = 0 <;> simp [h] <;> omega
    have hstep : σ.toFun ((z0 :: L)[prev]'hprev_lt) = (z0 :: L)[i]'hi := by
      rw [hσ_cyc _ (List.getElem_mem hprev_lt), cyclePerm_action L hnd prev hprev_lt]
      congr 1
      dsimp only [prev]
      by_cases h0 : i = 0
      · subst h0; simp only [↓reduceIte]
        have : g - 1 + 1 = (z0 :: L).length := by omega
        rw [this]; exact Nat.mod_self _
      · simp only [h0, ↓reduceIte]
        have : i - 1 + 1 = i := by omega
        rw [this, Nat.mod_eq_of_lt hi]
    have hinveq : σ.invFun ((z0 :: L)[i]'hi) = (z0 :: L)[prev]'hprev_lt := by
      have := congrArg σ.invFun hstep
      rw [σ.left_inv] at this; exact this.symm
    rw [hinveq]; exact List.getElem_mem hprev_lt
  have hrem_len : (complementList L).length = n + 1 - (L.length + 1) := by
    have := complementList_length L hnd; omega
  have hnd_rem : (complementList L).Nodup := (List.nodup_finRange (n + 1)).filter _
  have hσ_rem : ∀ x ∈ complementList L, σ.toFun x ∈ complementList L := by
    intro x hx
    rw [mem_complementList] at hx ⊢
    intro hc
    have h1 := hσ_inv_cyc (σ.toFun x) hc
    rw [σ.left_inv] at h1
    exact hx h1
  have hσ_inv_rem : ∀ x ∈ complementList L, σ.invFun x ∈ complementList L := by
    intro x hx
    rw [mem_complementList] at hx ⊢
    intro hc
    have h1 := hσ_cyc (σ.invFun x) hc
    rw [σ.right_inv] at h1
    have h2 : (cyclePerm L).toFun (σ.invFun x) ∈ (z0 :: L) := by
      rcases List.getElem_of_mem hc with ⟨i, hi, heq⟩
      rw [← heq, cyclePerm_action L hnd i hi]; exact List.getElem_mem _
    rw [← h1] at h2
    exact hx h2
  let π' : Perm (n + 1 - (L.length + 1)) := {
    toFun := fun u =>
      let y := σ.toFun ((complementList L)[u.val]'(by omega))
      have hy : y ∈ complementList L := hσ_rem _ (List.getElem_mem _)
      ⟨(complementList L).idxOf y, by have := List.idxOf_lt_length_of_mem hy; omega⟩
    invFun := fun u =>
      let y := σ.invFun ((complementList L)[u.val]'(by omega))
      have hy : y ∈ complementList L := hσ_inv_rem _ (List.getElem_mem _)
      ⟨(complementList L).idxOf y, by have := List.idxOf_lt_length_of_mem hy; omega⟩
    left_inv := fun u => by
      apply Fin.ext; dsimp only
      have hy : σ.toFun ((complementList L)[u.val]'(by omega)) ∈ complementList L := hσ_rem _ (List.getElem_mem _)
      rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hy), σ.left_inv]
      exact idxOf_getElem_nodup hnd_rem u.val (by omega)
    right_inv := fun u => by
      apply Fin.ext; dsimp only
      have hy : σ.invFun ((complementList L)[u.val]'(by omega)) ∈ complementList L := hσ_inv_rem _ (List.getElem_mem _)
      rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hy), σ.right_inv]
      exact idxOf_getElem_nodup hnd_rem u.val (by omega)
  }
  refine ⟨L, hnd, π', ?_⟩
  apply Perm.ext; intro x
  dsimp only [Perm.comp]
  by_cases hx : x ∈ (z0 :: L)
  · rw [extPerm_fixes_cyc L hnd π' x hx]
    exact hσ_cyc x hx
  · have hxrem : x ∈ complementList L := mem_complementList.mpr hx
    rcases List.getElem_of_mem hxrem with ⟨u, hu, rfl⟩
    rw [extPerm_maps_rem L hnd π' ⟨u, by omega⟩]
    dsimp only [π']
    have hy : σ.toFun ((complementList L)[u]'hu) ∈ complementList L := hσ_rem _ (List.getElem_mem hu)
    rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)]
    have hnot_cyc : σ.toFun ((complementList L)[u]'hu) ∉ (⟨0, Nat.succ_pos n⟩ :: L) :=
      mem_complementList.mp hy
    exact (cyclePerm_fixes L _ (fun h => hnot_cyc (h ▸ List.mem_cons_self ..))
            (fun h => hnot_cyc (List.mem_cons_of_mem _ h))).symm

/-- Uniqueness of `(L, π')` from `assemble L hnd π'`. -/
theorem assemble_inj {n : Nat}
    {L1 L2 : List (Fin (n + 1))}
    {hnd1 : (⟨0, Nat.succ_pos n⟩ :: L1).Nodup}
    {hnd2 : (⟨0, Nat.succ_pos n⟩ :: L2).Nodup}
    {π1 : Perm (n + 1 - (L1.length + 1))}
    {π2 : Perm (n + 1 - (L2.length + 1))}
    (heq : (cyclePerm L1).comp (extPerm L1 hnd1 π1) = (cyclePerm L2).comp (extPerm L2 hnd2 π2)) :
    L1 = L2 ∧ ∀ (hL : L1 = L2), (hL ▸ π1) = π2 := by
  let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have hiter : ∀ (L : List (Fin (n + 1))) (hnd : (z0 :: L).Nodup)
      (π' : Perm (n + 1 - (L.length + 1))) (m : Nat),
      (((cyclePerm L).comp (extPerm L hnd π')).pow m).toFun z0 =
        (z0 :: L)[m % (L.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _)) := by
    intro L hnd π' m
    rw [Perm.pow_comp_of_comm (extPerm_comm_cyclePerm L hnd π'), extPerm_pow]
    dsimp only [Perm.comp]
    rw [extPerm_fixes_cyc L hnd _ z0 (List.mem_cons_self ..)]
    have hact := cyclePerm_pow_action L hnd m 0 (Nat.succ_pos _)
    simpa only [List.getElem_cons_zero, Nat.zero_add, List.length_cons] using hact
  have hlen_eq : L1.length = L2.length := by
    have hlt_contra : ∀ (La Lb : List (Fin (n + 1)))
        (hnda : (z0 :: La).Nodup) (hndb : (z0 :: Lb).Nodup)
        (πa : Perm (n + 1 - (La.length + 1))) (πb : Perm (n + 1 - (Lb.length + 1))),
        (cyclePerm La).comp (extPerm La hnda πa) = (cyclePerm Lb).comp (extPerm Lb hndb πb) →
        La.length < Lb.length → False := by
      intro La Lb hnda hndb πa πb h he
      have h1 := congrArg (fun (σ : Perm (n + 1)) => (σ.pow (La.length + 1)).toFun z0) h
      rw [hiter La hnda πa (La.length + 1), hiter Lb hndb πb (La.length + 1)] at h1
      have hma : (La.length + 1) % (La.length + 1) = 0 := Nat.mod_self _
      have hmb : (La.length + 1) % (Lb.length + 1) = La.length + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hma, hmb, List.getElem_cons_zero] at h1
      have h0eq : (z0 :: Lb)[0]'(Nat.succ_pos _) = (z0 :: Lb)[La.length + 1]'(by simp; omega) := h1
      have hinj := nodup_getElem_inj hndb _ _ h0eq
      omega
    by_cases h1 : L1.length < L2.length
    · exact absurd h1 (fun h => hlt_contra L1 L2 hnd1 hnd2 π1 π2 heq h)
    · by_cases h2 : L2.length < L1.length
      · exact absurd h2 (fun h => hlt_contra L2 L1 hnd2 hnd1 π2 π1 heq.symm h)
      · omega
  have hL_eq : L1 = L2 := by
    apply List.ext_getElem hlen_eq
    intro i hi1 hi2
    have h1 := congrArg (fun (σ : Perm (n + 1)) => (σ.pow (i + 1)).toFun z0) heq
    rw [hiter L1 hnd1 π1 (i + 1), hiter L2 hnd2 π2 (i + 1)] at h1
    have hm1 : (i + 1) % (L1.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (i + 1) % (L2.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm1, hm2, List.getElem_cons_succ] at h1
    exact h1
  refine ⟨hL_eq, ?_⟩
  intro hL; subst hL
  -- Now L1 = L2, so cyclePerm L1 cancels on the left, leaving extPerm L1 π1 = extPerm L1 π2!
  have hext : extPerm L1 hnd1 π1 = extPerm L1 hnd2 π2 := by
    have := congrArg (fun σ => (cyclePerm L1).inv.comp σ) heq
    rw [← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp, ← Perm.comp_assoc, Perm.inv_comp, Perm.id_comp] at this
    exact this
  apply Perm.ext; intro u
  have hrem_len : (complementList L1).length = n + 1 - (L1.length + 1) := by
    have := complementList_length L1 hnd1; omega
  have hnd_rem : (complementList L1).Nodup := (List.nodup_finRange (n + 1)).filter _
  have h1 := congrArg (fun (σ : Perm (n + 1)) => σ.toFun ((complementList L1)[u.val]'(by omega))) hext
  rw [extPerm_maps_rem L1 hnd1 π1 u, extPerm_maps_rem L1 hnd2 π2 u] at h1
  exact Fin.ext (nodup_getElem_inj hnd_rem _ _ h1)

/-- Main Bridge Theorem: Rivera's symmetric-group sum `T_perm k c` equals `T_rec k c`
    for all `k, c : Nat`. -/
theorem T_perm_eq_T_rec (k c : Nat) : T_perm k c = T_rec k c := by
  -- Strong induction on c
  suffices hstrong : ∀ N, ∀ c ≤ N, T_perm k c = T_rec k c from hstrong c c (Nat.le_refl c)
  intro N
  induction N with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    unfold T_perm allPerms T_rec
    have hid : (Perm.id 0).pow k = Perm.id 0 := Perm.ext (fun x => Fin.elim0 x)
    simp [hid, listSumInt, sgn_id]
  | succ n ih =>
    intro c hc
    by_cases hcn : c ≤ n
    · exact ih c hcn
    · have hceq : c = n + 1 := by omega
      subst hceq
      -- Build the cycle-of-0 enumeration of Perm (n + 1)
      let pool : List (Fin (n + 1)) := (List.finRange (n + 1)).filter (fun x => decide (x ≠ ⟨0, Nat.succ_pos n⟩))
      have hpool_nd : pool.Nodup := (List.nodup_finRange (n + 1)).filter _
      have hpool_len : pool.length = n := by
        have hperm : (⟨0, Nat.succ_pos n⟩ :: pool).Perm (List.finRange (n + 1)) := by
          apply perm_of_nodup_of_mem_iff
          · rw [List.nodup_cons]; refine ⟨?_, hpool_nd⟩
            intro hmem; rw [List.mem_filter] at hmem; simp at hmem
          · exact List.nodup_finRange (n + 1)
          · intro x
            rw [List.mem_cons, List.mem_filter]
            constructor
            · intro _; exact List.mem_finRange x
            · intro hx
              by_cases h : x = ⟨0, Nat.succ_pos n⟩
              · exact Or.inl h
              · exact Or.inr ⟨hx, decide_eq_true h⟩
        have hlen := hperm.length_eq
        rw [List.length_cons, List.length_finRange] at hlen; omega
      let cycEnum : List (Perm (n + 1)) :=
        (List.range (n + 1)).flatMap (fun g0 =>
          (orderedTuples pool g0).flatMap (fun L =>
            if hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup then
              (allPerms (n + 1 - (L.length + 1))).map (fun π' => (cyclePerm L).comp (extPerm L hnd π'))
            else []))
      have hcyc_nd : cycEnum.Nodup := by
        apply nodup_flatMap_of_disjoint (@List.nodup_range (n + 1))
        · intro g0 _
          apply nodup_flatMap_of_disjoint (orderedTuples_nodup pool hpool_nd g0)
          · intro L _
            by_cases hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup
            · rw [my_dif_pos hnd]
              apply nodup_map_of_inj (allPerms_nodup _)
              intro π1 _ π2 _ heq
              exact (assemble_inj heq).2 rfl
            · rw [my_dif_neg hnd]; exact List.nodup_nil
          · intro L1 hL1 L2 hL2 hne σ h1 h2
            by_cases hnd1 : (⟨0, Nat.succ_pos n⟩ :: L1).Nodup
            · rw [my_dif_pos hnd1, List.mem_map] at h1
              rcases h1 with ⟨π1, _, rfl⟩
              by_cases hnd2 : (⟨0, Nat.succ_pos n⟩ :: L2).Nodup
              · rw [my_dif_pos hnd2, List.mem_map] at h2
                rcases h2 with ⟨π2, _, heq⟩
                exact hne (assemble_inj heq).1.symm
              · rw [my_dif_neg hnd2] at h2; cases h2
            · rw [my_dif_neg hnd1] at h1; cases h1
        · intro g1 _ g2 _ hne σ h1 h2
          rw [List.mem_flatMap] at h1 h2
          rcases h1 with ⟨L1, hL1, hσ1⟩
          rcases h2 with ⟨L2, hL2, hσ2⟩
          have hl1 := ((mem_orderedTuples pool g1 L1).mp hL1).1
          have hl2 := ((mem_orderedTuples pool g2 L2).mp hL2).1
          by_cases hnd1 : (⟨0, Nat.succ_pos n⟩ :: L1).Nodup
          · rw [my_dif_pos hnd1, List.mem_map] at hσ1
            rcases hσ1 with ⟨π1, _, rfl⟩
            by_cases hnd2 : (⟨0, Nat.succ_pos n⟩ :: L2).Nodup
            · rw [my_dif_pos hnd2, List.mem_map] at hσ2
              rcases hσ2 with ⟨π2, _, heq⟩
              have hLeq := (assemble_inj heq).1
              rw [hLeq] at hl2; omega
            · rw [my_dif_neg hnd2] at hσ2; cases hσ2
          · rw [my_dif_neg hnd1] at hσ1; cases hσ1
      have hcyc_mem : ∀ σ : Perm (n + 1), σ ∈ cycEnum := by
        intro σ
        rcases orbit_decomp σ with ⟨L, hnd, π', rfl⟩
        have hsum := complementList_length L hnd
        have hL_le : L.length < n + 1 := by omega
        rw [List.mem_flatMap]
        refine ⟨L.length, List.mem_range.mpr hL_le, ?_⟩
        rw [List.mem_flatMap]
        have hL_in : L ∈ orderedTuples pool L.length := by
          rw [mem_orderedTuples]
          refine ⟨rfl, (List.nodup_cons.mp hnd).2, ?_⟩
          intro x hx
          rw [List.mem_filter]
          refine ⟨List.mem_finRange x, decide_eq_true (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx))⟩
        refine ⟨L, hL_in, ?_⟩
        rw [my_dif_pos hnd, List.mem_map]
        exact ⟨π', mem_allPerms _ π', rfl⟩
      have hperm_all : (allPerms (n + 1)).Perm cycEnum :=
        perm_of_nodup_of_mem_iff (allPerms_nodup (n + 1)) hcyc_nd
          (fun σ => ⟨fun _ => hcyc_mem σ, fun _ => mem_allPerms (n + 1) σ⟩)
      unfold T_perm
      rw [listSumInt_filter, listSumInt_perm hperm_all]
      -- Expand listSumInt over cycEnum!
      dsimp only [cycEnum]
      rw [listSumInt_flatMap]
      have hinner : ∀ g0 ∈ List.range (n + 1),
          listSumInt ((orderedTuples pool g0).flatMap (fun L =>
            if hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup then
              (allPerms (n + 1 - (L.length + 1))).map (fun π' => (cyclePerm L).comp (extPerm L hnd π'))
            else []))
            (fun π => if decide (π.pow k = Perm.id (n + 1)) then sgn π else 0) =
          if (g0 + 1) ∣ k then
            signInt g0 * ((fact n / fact (n + 1 - (g0 + 1)) : Nat) : Int) * T_rec k (n + 1 - (g0 + 1))
          else 0 := by
        intro g0 hg0
        have hg0_le : g0 ≤ n := by have := List.mem_range.mp hg0; omega
        rw [listSumInt_flatMap]
        have heachL : ∀ L ∈ orderedTuples pool g0,
            listSumInt (if hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup then
              (allPerms (n + 1 - (L.length + 1))).map (fun π' => (cyclePerm L).comp (extPerm L hnd π'))
            else [])
              (fun π => if decide (π.pow k = Perm.id (n + 1)) then sgn π else 0) =
            if (g0 + 1) ∣ k then signInt g0 * T_rec k (n + 1 - (g0 + 1)) else 0 := by
          intro L hL
          have hL_spec := (mem_orderedTuples pool g0 L).mp hL
          have h0_not : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ L := fun h => by
            have := hL_spec.2.2 _ h; rw [List.mem_filter] at this; simp at this
          have hnd : (⟨0, Nat.succ_pos n⟩ :: L).Nodup := List.nodup_cons.mpr ⟨h0_not, hL_spec.2.1⟩
          rw [my_dif_pos hnd, listSumInt_map]
          have hLlen : L.length = g0 := hL_spec.1
          by_cases hdvd : (g0 + 1) ∣ k
          · rw [my_if_pos hdvd]
            have hcongr : listSumInt (allPerms (n + 1 - (L.length + 1)))
                (fun π' => if decide (((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1))
                           then sgn ((cyclePerm L).comp (extPerm L hnd π')) else 0) =
                listSumInt (allPerms (n + 1 - (L.length + 1)))
                (fun π' => signInt g0 * (if decide (π'.pow k = Perm.id (n + 1 - (L.length + 1))) then sgn π' else 0)) := by
              apply listSumInt_congr
              intro π' _
              have hiff := assemble_pow_eq_id_iff L hnd π' k
              have hdvd' : L.length + 1 ∣ k := hLlen ▸ hdvd
              by_cases hπ' : π'.pow k = Perm.id (n + 1 - (L.length + 1))
              · have hboth : ((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1) :=
                  hiff.mpr ⟨hdvd', hπ'⟩
                simp only [hboth, hπ', decide_true, ↓reduceIte]
                rw [sgn_comp, sgn_cyclePerm L h0_not, sgn_extPerm]
                exact congrArg (· * sgn π') (congrArg signInt hLlen)
              · have hnot : ¬ (((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1)) :=
                  fun h => hπ' (hiff.mp h).2
                simp [hnot, hπ']
            rw [hcongr, listSumInt_mul_left, ← listSumInt_filter]
            change signInt g0 * T_perm k (n + 1 - (L.length + 1)) = _
            rw [hLlen, ih (n + 1 - (g0 + 1)) (by omega)]
          · rw [my_if_neg hdvd]
            have hzero : listSumInt (allPerms (n + 1 - (L.length + 1)))
                (fun π' => if decide (((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1))
                           then sgn ((cyclePerm L).comp (extPerm L hnd π')) else 0) =
                listSumInt (allPerms (n + 1 - (L.length + 1))) (fun _ => 0) := by
              apply listSumInt_congr
              intro π' _
              have hiff := assemble_pow_eq_id_iff L hnd π' k
              have hnot : ¬ (((cyclePerm L).comp (extPerm L hnd π')).pow k = Perm.id (n + 1)) :=
                fun h => hdvd (hLlen ▸ (hiff.mp h).1)
              simp [hnot]
            rw [hzero, listSumInt_const, Int.mul_zero]
        rw [listSumInt_congr heachL, listSumInt_const]
        have hlen_eq : (orderedTuples pool g0).length = fact n / fact (n + 1 - (g0 + 1)) := by
          have h1 := orderedTuples_length pool hpool_nd g0 (by omega)
          rw [hpool_len] at h1
          have hsub : n - g0 = n + 1 - (g0 + 1) := by omega
          rw [hsub] at h1
          rw [← h1, Nat.mul_div_cancel _ (fact_pos _)]
        rw [hlen_eq]
        by_cases hdvd : (g0 + 1) ∣ k
        · rw [my_if_pos hdvd, my_if_pos hdvd]
          rw [← Int.mul_assoc, Int.mul_comm (((fact n / fact (n + 1 - (g0 + 1)) : Nat) : Int)) (signInt g0)]
        · rw [my_if_neg hdvd, my_if_neg hdvd, Int.mul_zero]
      rw [listSumInt_congr hinner, T_rec_succ]
      have hrange_sumUpTo : ∀ M (f : Nat → Int),
          listSumInt (List.range M) (fun i => f (i + 1)) = sumUpTo M f := by
        intro M f
        induction M with
        | zero => rfl
        | succ m ihm =>
          rw [List.range_succ, listSumInt_append, ihm, listSumInt, listSumInt, Int.add_zero]
          rfl
      rw [← hrange_sumUpTo]
      apply listSumInt_congr
      intro g0 hg0
      have hg0_le : g0 ≤ n := by have := List.mem_range.mp hg0; omega
      simp only [Nat.add_sub_cancel]
      have hff : fact n / fact (n + 1 - (g0 + 1)) = fallingFact n g0 := by
        have h1 := fallingFact_mul_fact n (g0 + 1) (Nat.succ_pos g0) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        rw [← h1, Nat.mul_div_cancel _ (fact_pos _)]
      rw [hff]

/-- **Rivera's Conjecture 1.4 (arXiv:2611.38356v1, Conjecture 1.4)**:
    For every even integer `k ≥ 2` and integer `c ≥ 2`, if the signed count of `k`-th
    roots of the identity in the symmetric group `S_c` vanishes (`T_perm k c = 0`),
    then `c * (c - 1) ∣ k`. -/
theorem rivera_conjecture_1_4 {k c : Nat} (hk_pos : k > 0) (hk_even : 2 ∣ k) (hc : c ≥ 2)
    (hzero : T_perm k c = 0) : c * (c - 1) ∣ k := by
  rw [T_perm_eq_T_rec] at hzero
  exact rivera_conjecture_1_4_rec hk_pos hk_even hc hzero

end RiveraConjecture
