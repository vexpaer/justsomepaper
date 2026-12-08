import MO513798.Basic
import MO513798.RedWord
import MO513798.OrbitCount
import MO513798.PairingGraph
import MO513798.BubbleOrbit
import MO513798.PlanarBraid

namespace MO513798

/-!
# Euclidean Plane Geometric Bridge (MO 513798)

Formalizes:
1. An abstract ordered field `OrdField F` (covering `ℝ`, `ℚ`, etc.) and non-vertical
   lines `y = m_i x + b_i` in `F²` in general position (distinct slopes, distinct
   pairwise intersection `x`-coordinates).
2. Construction of the sweep-order word `sweepWord` from the sorted intersection
   `x`-coordinates, with a complete proof of `IsReducedFor (revList n) sweepWord`.
3. A 1D non-overlapping matching theorem: along any line `l`, any fixed-point-free
   matching of the `n - 1` crossings whose open intervals do not overlap must equal
   `adjPairs` (consecutive pairing).
4. Proof that any `SimplePolygon` on the `C(n, 2)` intersection vertices induces
   `orbitCount (pairingPerm n sweepWord) = 2`.
-/

class OrdField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → F
  lt : F → F → Prop
  decLt : DecidableRel lt
  decEq : DecidableEq F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  sub_self : ∀ a, sub a a = zero
  add_sub_cancel : ∀ a b, add (sub a b) b = a
  sub_eq_iff : ∀ a b c, sub a b = c ↔ a = add c b
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_sub_left : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  div_mul_cancel : ∀ a b, b ≠ zero → mul (div a b) b = a
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_right : ∀ a b c, lt a b → lt (add a c) (add b c)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero c → lt a b → lt (mul c a) (mul c b)

instance (priority := 100) instDecLtOrdField {F : Type} [OF : OrdField F] : DecidableRel OF.lt :=
  OF.decLt

instance (priority := 100) instDecEqOrdField {F : Type} [OF : OrdField F] : DecidableEq F :=
  OF.decEq

section OrdFieldLemmas

variable {F : Type} [OF : OrdField F]

theorem of_lt_asymm {a b : F} (h : OF.lt a b) : ¬ OF.lt b a :=
  fun hba => OF.lt_irrefl a (OF.lt_trans a b a h hba)

theorem of_ne_of_lt {a b : F} (h : OF.lt a b) : a ≠ b :=
  fun heq => OF.lt_irrefl a (heq ▸ h)

theorem of_zero_add (a : F) : OF.add OF.zero a = a := by
  rw [OF.add_comm, OF.add_zero]

theorem of_add_lt_add_left {a b : F} (c : F) (h : OF.lt a b) : OF.lt (OF.add c a) (OF.add c b) := by
  rw [OF.add_comm c a, OF.add_comm c b]
  exact OF.add_lt_add_right a b c h

theorem of_sub_pos_iff (a b : F) : OF.lt OF.zero (OF.sub b a) ↔ OF.lt a b := by
  constructor
  · intro h
    have h1 := OF.add_lt_add_right OF.zero (OF.sub b a) a h
    rw [of_zero_add, OF.add_sub_cancel] at h1
    exact h1
  · intro h
    rcases OF.lt_trichotomy OF.zero (OF.sub b a) with hlt | heq | hgt
    · exact hlt
    · exfalso
      have hba : OF.sub b a = OF.zero := heq.symm
      rw [OF.sub_eq_iff, of_zero_add] at hba
      exact OF.lt_irrefl a (hba ▸ h)
    · exfalso
      have h1 := OF.add_lt_add_right (OF.sub b a) OF.zero a hgt
      rw [OF.add_sub_cancel, of_zero_add] at h1
      exact of_lt_asymm h h1

theorem of_lt_iff_sub_pos (a b : F) : OF.lt a b ↔ OF.lt OF.zero (OF.sub b a) :=
  (of_sub_pos_iff a b).symm

theorem of_zero_lt_two : OF.lt OF.zero (OF.add OF.one OF.one) :=
  OF.lt_trans OF.zero OF.one (OF.add OF.one OF.one) OF.zero_lt_one
    (by have := of_add_lt_add_left OF.one OF.zero_lt_one; rwa [OF.add_zero] at this)

theorem of_lt_add_one (a : F) : OF.lt a (OF.add a OF.one) := by
  have h := of_add_lt_add_left a OF.zero_lt_one
  rwa [OF.add_zero] at h

theorem of_sub_one_lt (a : F) : OF.lt (OF.sub a OF.one) a := by
  have h := of_lt_add_one (OF.sub a OF.one)
  rwa [OF.add_sub_cancel] at h

theorem of_midpoint_between {a b : F} (h : OF.lt a b) :
    let mid := OF.div (OF.add a b) (OF.add OF.one OF.one)
    OF.lt a mid ∧ OF.lt mid b := by
  let two := OF.add OF.one OF.one
  have htwo_pos : OF.lt OF.zero two := of_zero_lt_two
  have htwo_ne : two ≠ OF.zero := (of_ne_of_lt htwo_pos).symm
  have hmul_two : ∀ x : F, OF.mul two x = OF.add x x := fun x => by
    dsimp [two]; rw [OF.mul_comm, OF.left_distrib, OF.mul_one]
  have hmid_mul : OF.mul two (OF.div (OF.add a b) two) = OF.add a b := by
    rw [OF.mul_comm]; exact OF.div_mul_cancel (OF.add a b) two htwo_ne
  have hlt1 : OF.lt (OF.mul two a) (OF.mul two (OF.div (OF.add a b) two)) := by
    rw [hmul_two, hmid_mul]; exact of_add_lt_add_left a h
  have hlt2 : OF.lt (OF.mul two (OF.div (OF.add a b) two)) (OF.mul two b) := by
    rw [hmid_mul, hmul_two]; exact OF.add_lt_add_right a b b h
  have cancel_lt : ∀ x y : F, OF.lt (OF.mul two x) (OF.mul two y) → OF.lt x y := by
    intro x y hxy
    rcases OF.lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact absurd hxy (OF.lt_irrefl _)
    · exact absurd (OF.mul_lt_mul_of_pos_left y x two htwo_pos hgt) (of_lt_asymm hxy)
  exact ⟨cancel_lt _ _ hlt1, cancel_lt _ _ hlt2⟩

def evalLine (m b x : F) : F := OF.add (OF.mul m x) b

def interX (m1 b1 m2 b2 : F) : F := OF.div (OF.sub b1 b2) (OF.sub m2 m1)

theorem of_sub_add_sub (a b c : F) : OF.add (OF.sub a b) (OF.sub b c) = OF.sub a c := by
  symm
  rw [OF.sub_eq_iff, OF.add_assoc, OF.add_sub_cancel, OF.add_sub_cancel]

theorem evalLine_sub_eq (m1 b1 m2 b2 x : F) (hm : OF.lt m1 m2) :
    OF.sub (evalLine m1 b1 x) (evalLine m2 b2 x) =
      OF.mul (OF.sub m2 m1) (OF.sub (interX m1 b1 m2 b2) x) := by
  have hm_pos : OF.lt OF.zero (OF.sub m2 m1) := (of_sub_pos_iff m1 m2).mpr hm
  have hm_ne : OF.sub m2 m1 ≠ OF.zero := (of_ne_of_lt hm_pos).symm
  have hdiv : OF.mul (OF.sub m2 m1) (interX m1 b1 m2 b2) = OF.sub b1 b2 := by
    rw [OF.mul_comm]; exact OF.div_mul_cancel (OF.sub b1 b2) (OF.sub m2 m1) hm_ne
  rw [OF.mul_sub_left, hdiv, OF.sub_eq_iff]
  dsimp [evalLine]
  have hmul : OF.add (OF.mul (OF.sub m2 m1) x) (OF.mul m1 x) = OF.mul m2 x := by
    rw [OF.mul_comm (OF.sub m2 m1) x, OF.mul_comm m1 x, OF.mul_comm m2 x]
    rw [OF.mul_sub_left, OF.add_sub_cancel]
  have h1 : OF.add (OF.sub (OF.sub b1 b2) (OF.mul (OF.sub m2 m1) x)) (OF.add (OF.mul m2 x) b2) =
      OF.add (OF.mul m1 x) b1 := by
    rw [← hmul, OF.add_assoc (OF.mul (OF.sub m2 m1) x) (OF.mul m1 x) b2]
    rw [← OF.add_assoc (OF.sub (OF.sub b1 b2) (OF.mul (OF.sub m2 m1) x))
          (OF.mul (OF.sub m2 m1) x) (OF.add (OF.mul m1 x) b2)]
    rw [OF.add_sub_cancel, OF.add_comm (OF.mul m1 x) b2, ← OF.add_assoc, OF.add_sub_cancel,
        OF.add_comm b1 (OF.mul m1 x)]
  exact h1.symm

theorem evalLine_gt_iff {m1 b1 m2 b2 x : F} (hm : OF.lt m1 m2) :
    OF.lt (evalLine m2 b2 x) (evalLine m1 b1 x) ↔ OF.lt x (interX m1 b1 m2 b2) := by
  rw [of_lt_iff_sub_pos, evalLine_sub_eq m1 b1 m2 b2 x hm, of_lt_iff_sub_pos x]
  have hm_pos : OF.lt OF.zero (OF.sub m2 m1) := (of_sub_pos_iff m1 m2).mpr hm
  constructor
  · intro h
    rcases OF.lt_trichotomy OF.zero (OF.sub (interX m1 b1 m2 b2) x) with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [← heq, OF.mul_zero] at h; exact OF.lt_irrefl _ h
    · exfalso
      have hneg : OF.lt (OF.mul (OF.sub m2 m1) (OF.sub (interX m1 b1 m2 b2) x)) OF.zero := by
        have := OF.mul_lt_mul_of_pos_left _ _ _ hm_pos hgt
        rwa [OF.mul_zero] at this
      exact of_lt_asymm hneg h
  · intro h
    have := OF.mul_lt_mul_of_pos_left _ _ _ hm_pos h
    rwa [OF.mul_zero] at this

theorem evalLine_lt_iff {m1 b1 m2 b2 x : F} (hm : OF.lt m1 m2) :
    OF.lt (evalLine m1 b1 x) (evalLine m2 b2 x) ↔ OF.lt (interX m1 b1 m2 b2) x := by
  rw [of_lt_iff_sub_pos (evalLine m1 b1 x), of_lt_iff_sub_pos (interX m1 b1 m2 b2)]
  have hm_pos : OF.lt OF.zero (OF.sub m2 m1) := (of_sub_pos_iff m1 m2).mpr hm
  have hsub_opp : ∀ p q : F, OF.add (OF.sub p q) (OF.sub q p) = OF.zero := by
    intro p q; rw [of_sub_add_sub, OF.sub_self]
  have hmul_opp : OF.sub (evalLine m2 b2 x) (evalLine m1 b1 x) =
      OF.mul (OF.sub m2 m1) (OF.sub x (interX m1 b1 m2 b2)) := by
    have h1 := evalLine_sub_eq m1 b1 m2 b2 x hm
    have hsum1 : OF.add (OF.sub (evalLine m1 b1 x) (evalLine m2 b2 x))
        (OF.sub (evalLine m2 b2 x) (evalLine m1 b1 x)) = OF.zero := hsub_opp _ _
    have hsum2 : OF.add (OF.mul (OF.sub m2 m1) (OF.sub (interX m1 b1 m2 b2) x))
        (OF.mul (OF.sub m2 m1) (OF.sub x (interX m1 b1 m2 b2))) = OF.zero := by
      rw [← OF.left_distrib, hsub_opp, OF.mul_zero]
    rw [h1] at hsum1
    have hsub_eq : ∀ a b : F, OF.add a b = OF.zero → b = OF.sub OF.zero a := by
      intro a b hab; symm; rw [OF.sub_eq_iff, OF.add_comm]; exact hab.symm
    exact (hsub_eq _ _ hsum1).trans (hsub_eq _ _ hsum2).symm
  rw [hmul_opp]
  constructor
  · intro h
    rcases OF.lt_trichotomy OF.zero (OF.sub x (interX m1 b1 m2 b2)) with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [← heq, OF.mul_zero] at h; exact OF.lt_irrefl _ h
    · exfalso
      have hneg : OF.lt (OF.mul (OF.sub m2 m1) (OF.sub x (interX m1 b1 m2 b2))) OF.zero := by
        have := OF.mul_lt_mul_of_pos_left _ _ _ hm_pos hgt
        rwa [OF.mul_zero] at this
      exact of_lt_asymm hneg h
  · intro h
    have := OF.mul_lt_mul_of_pos_left _ _ _ hm_pos h
    rwa [OF.mul_zero] at this

end OrdFieldLemmas

/-!
## 2. Euclidean Line Arrangement and Sweep-Order Word
-/

structure EuclideanLineArrangement (F : Type) [OF : OrdField F] (n : Nat) where
  slope : Fin n → F
  intercept : Fin n → F
  slope_strict_mono : ∀ i j : Fin n, i.val < j.val → OF.lt (slope i) (slope j)
  crossX_distinct : ∀ i1 j1 i2 j2 : Fin n,
    i1.val < j1.val → i2.val < j2.val → (i1, j1) ≠ (i2, j2) →
    interX (slope i1) (intercept i1) (slope j1) (intercept j1) ≠
      interX (slope i2) (intercept i2) (slope j2) (intercept j2)

theorem nodup_flatMap_of {α β : Type} (f : α → List β) (xs : List α)
    (hnd : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hnd.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy), ?_⟩
    intro z hz1 z2 hz2 heq
    subst heq
    rw [List.mem_flatMap] at hz2
    rcases hz2 with ⟨y, hy, hzy⟩
    have hay : a ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hdisj a List.mem_cons_self y (List.mem_cons_of_mem _ hy) hay z hz1 hzy

def allCrossPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (i.val < j.val))).map (fun j => (i, j))

theorem mem_allCrossPairs_iff (n : Nat) (p : Fin n × Fin n) :
    p ∈ allCrossPairs n ↔ p.1.val < p.2.val := by
  dsimp [allCrossPairs]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hp⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [List.mem_filter] at hj
    exact decide_eq_true_eq.mp hj.2
  · intro hlt
    refine ⟨p.1, List.mem_finRange p.1, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, List.mem_filter.mpr ⟨List.mem_finRange p.2, decide_eq_true_eq.mpr hlt⟩, rfl⟩

theorem allCrossPairs_nodup (n : Nat) : (allCrossPairs n).Nodup := by
  dsimp [allCrossPairs]
  apply nodup_flatMap_of _ _ (List.nodup_finRange n)
  · intro i _
    exact nodup_map_on _ (nodup_filter _ (List.nodup_finRange n)) (fun a _ b _ h => congrArg Prod.snd h)
  · intro a _ b _ hab z hz1 hz2
    rw [List.mem_map] at hz1 hz2
    rcases hz1 with ⟨j1, _, rfl⟩
    rcases hz2 with ⟨j2, _, h⟩
    exact hab (congrArg Prod.fst h).symm

theorem allCrossPairs_length (n : Nat) : (allCrossPairs n).length = n * (n - 1) / 2 := by
  induction n with
  | zero => dsimp [allCrossPairs]; rfl
  | succ k ihk =>
    let rhs := (allCrossPairs k).map (fun q => (q.1.castSucc, q.2.castSucc)) ++
      (List.finRange k).map (fun i => (i.castSucc, ⟨k, Nat.lt_succ_self k⟩))
    have hset1 : ∀ p ∈ allCrossPairs (k + 1), p ∈ rhs := by
      intro p hp
      rw [mem_allCrossPairs_iff] at hp
      by_cases hpk : p.2.val = k
      · rw [List.mem_append]; right; rw [List.mem_map]
        refine ⟨⟨p.1.val, by omega⟩, List.mem_finRange _, ?_⟩
        ext <;> simp [hpk]
      · rw [List.mem_append]; left; rw [List.mem_map]
        refine ⟨(⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩), ?_, ?_⟩
        · rw [mem_allCrossPairs_iff]; exact hp
        · ext <;> rfl
    have hset2 : ∀ p ∈ rhs, p ∈ allCrossPairs (k + 1) := by
      intro p hp
      rw [mem_allCrossPairs_iff]
      rw [List.mem_append] at hp
      rcases hp with hp1 | hp2
      · rw [List.mem_map] at hp1; rcases hp1 with ⟨q, hq, rfl⟩
        rw [mem_allCrossPairs_iff] at hq; exact hq
      · rw [List.mem_map] at hp2; rcases hp2 with ⟨i, _, rfl⟩
        exact i.isLt
    have hnd2 : rhs.Nodup := by
      dsimp [rhs]
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_on _ (allCrossPairs_nodup k) (fun a _ b _ h => by
          ext
          · exact congrArg (fun p => p.1.val) h
          · exact congrArg (fun p => p.2.val) h)
      · exact nodup_map_on _ (List.nodup_finRange k) (fun a _ b _ h => by
          ext; exact congrArg (fun p => p.1.val) h)
      · intro p hp1 q hp2 heq
        rw [List.mem_map] at hp1 hp2
        rcases hp1 with ⟨a, _, rfl⟩
        rcases hp2 with ⟨i, _, rfl⟩
        have := congrArg (fun z => z.2.val) heq
        dsimp [Fin.castSucc] at this
        omega
    have hle1 : (allCrossPairs (k + 1)).length ≤ rhs.length :=
      nodup_length_le_of_subset (allCrossPairs_nodup (k + 1)) hset1
    have hle2 : rhs.length ≤ (allCrossPairs (k + 1)).length :=
      nodup_length_le_of_subset hnd2 hset2
    have hlen : (allCrossPairs (k + 1)).length = rhs.length := Nat.le_antisymm hle1 hle2
    rw [hlen]
    dsimp [rhs]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange, ihk]
    rw [tri_succ k]

def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

theorem insertBy_perm {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    List.Perm (insertBy lt x xs) (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    dsimp [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (lt : α → α → Bool) (xs : List α) :
    List.Perm (sortBy lt xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    dsimp [sortBy]
    exact (insertBy_perm lt x (sortBy lt xs)).trans (List.Perm.cons x ih)

theorem insertBy_sorted {α : Type} (lt : α → α → Bool)
    (hlt_tot : ∀ a b, lt a b = false → lt b a = true ∨ a = b)
    (hlt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (x : α) (xs : List α) (hxs : List.Pairwise (fun a b => lt a b = true ∨ a = b) xs) :
    List.Pairwise (fun a b => lt a b = true ∨ a = b) (insertBy lt x xs) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | cons y ys ih =>
    dsimp [insertBy]
    cases hxy : lt x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨?_, ih hxs.2⟩
      intro z hz
      have hmem := (insertBy_perm lt x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with hzx | hzy
      · subst hzx
        rcases hlt_tot z y hxy with hyz | rfl
        · exact Or.inl hyz
        · exact Or.inr rfl
      · exact hxs.1 z hzy
    · simp only [↓reduceIte]
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨?_, List.Pairwise.cons hxs.1 hxs.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzy | hzy
      · subst hzy; exact Or.inl hxy
      · rcases hxs.1 z hzy with hyz | hzy_eq
        · exact Or.inl (hlt_trans x y z hxy hyz)
        · subst hzy_eq; exact Or.inl hxy

theorem sortBy_sorted {α : Type} (lt : α → α → Bool)
    (hlt_tot : ∀ a b, lt a b = false → lt b a = true ∨ a = b)
    (hlt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (xs : List α) :
    List.Pairwise (fun a b => lt a b = true ∨ a = b) (sortBy lt xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertBy_sorted lt hlt_tot hlt_trans x (sortBy lt xs) ih

def crossX {F : Type} [OF : OrdField F] {n : Nat}
    (A : EuclideanLineArrangement F n) (p : Fin n × Fin n) : F :=
  interX (A.slope p.1) (A.intercept p.1) (A.slope p.2) (A.intercept p.2)

def sortedCrossings {F : Type} [OF : OrdField F] {n : Nat}
    (A : EuclideanLineArrangement F n) : List (Fin n × Fin n) :=
  sortBy (fun p q => decide (OF.lt (crossX A p) (crossX A q))) (allCrossPairs n)

/-!
## 2B. Sweep-Order Word Construction and `IsReducedFor` Proof
-/

section SweepWord

variable {F : Type} [OF : OrdField F]

theorem pairwise_getElem {α : Type} {R : α → α → Prop} :
    ∀ {xs : List α}, List.Pairwise R xs →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length), i < j → R (xs[i]'hi) (xs[j]'hj)
  | [], _, i, _, hi, _, _ => by simp at hi
  | _ :: xs, hp, i, j, hi, hj, hij => by
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact hp.1 _ (List.getElem_mem _)
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact pairwise_getElem hp.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem insertBy_sorted_le {α : Type} (f : α → F) (x : α) (xs : List α)
    (hxs : List.Pairwise (fun a b => ¬ OF.lt (f b) (f a)) xs) :
    List.Pairwise (fun a b => ¬ OF.lt (f b) (f a))
      (insertBy (fun a b => decide (OF.lt (f a) (f b))) x xs) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | cons y ys ih =>
    dsimp [insertBy]
    by_cases hxy : OF.lt (f x) (f y)
    · have hd : decide (OF.lt (f x) (f y)) = true := decide_eq_true hxy
      simp only [hd, ↓reduceIte]
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨?_, List.Pairwise.cons hxs.1 hxs.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzy | hzy
      · subst hzy; exact of_lt_asymm hxy
      · intro hzx
        exact hxs.1 z hzy (OF.lt_trans _ _ _ hzx hxy)
    · have hd : decide (OF.lt (f x) (f y)) = false := decide_eq_false hxy
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rw [List.pairwise_cons] at hxs ⊢
      refine ⟨?_, ih hxs.2⟩
      intro z hz
      have hmem := (insertBy_perm (fun a b => decide (OF.lt (f a) (f b))) x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hmem with hzx | hzy
      · subst hzx; exact hxy
      · exact hxs.1 z hzy

theorem sortBy_sorted_le {α : Type} (f : α → F) (xs : List α) :
    List.Pairwise (fun a b => ¬ OF.lt (f b) (f a))
      (sortBy (fun a b => decide (OF.lt (f a) (f b))) xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertBy_sorted_le f x (sortBy _ xs) ih

theorem sortedCrossings_perm {n : Nat} (A : EuclideanLineArrangement F n) :
    List.Perm (sortedCrossings A) (allCrossPairs n) :=
  sortBy_perm _ _

theorem sortedCrossings_length {n : Nat} (A : EuclideanLineArrangement F n) :
    (sortedCrossings A).length = n * (n - 1) / 2 := by
  rw [(sortedCrossings_perm A).length_eq, allCrossPairs_length]

theorem sortedCrossings_nodup {n : Nat} (A : EuclideanLineArrangement F n) :
    (sortedCrossings A).Nodup :=
  (sortedCrossings_perm A).nodup_iff.mpr (allCrossPairs_nodup n)

theorem mem_sortedCrossings_lt {n : Nat} (A : EuclideanLineArrangement F n)
    {p : Fin n × Fin n} (hp : p ∈ sortedCrossings A) : p.1.val < p.2.val :=
  (mem_allCrossPairs_iff n p).mp ((sortedCrossings_perm A).mem_iff.mp hp)

theorem sortedCrossings_strict_mono {n : Nat} (A : EuclideanLineArrangement F n)
    {i j : Nat} (hi : i < (sortedCrossings A).length) (hj : j < (sortedCrossings A).length)
    (hij : i < j) :
    OF.lt (crossX A ((sortedCrossings A)[i]'hi)) (crossX A ((sortedCrossings A)[j]'hj)) := by
  have hp : List.Pairwise (fun a b => ¬ OF.lt (crossX A b) (crossX A a)) (sortedCrossings A) :=
    sortBy_sorted_le (crossX A) (allCrossPairs n)
  have hle : ¬ OF.lt (crossX A ((sortedCrossings A)[j]'hj)) (crossX A ((sortedCrossings A)[i]'hi)) :=
    pairwise_getElem hp hi hj hij
  have hne_pair : (sortedCrossings A)[i]'hi ≠ (sortedCrossings A)[j]'hj :=
    nodup_getElem_ne (sortedCrossings_nodup A) hi hj (by omega)
  have hi_lt := mem_sortedCrossings_lt A (List.getElem_mem hi)
  have hj_lt := mem_sortedCrossings_lt A (List.getElem_mem hj)
  have hne_x : crossX A ((sortedCrossings A)[i]'hi) ≠ crossX A ((sortedCrossings A)[j]'hj) :=
    A.crossX_distinct _ _ _ _ hi_lt hj_lt hne_pair
  rcases OF.lt_trichotomy (crossX A ((sortedCrossings A)[i]'hi)) (crossX A ((sortedCrossings A)[j]'hj)) with
    hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne_x
  · exact absurd hgt hle

def sampleX {n : Nat} (A : EuclideanLineArrangement F n) (t : Nat) : F :=
  let xs := sortedCrossings A
  if h0 : xs.length = 0 then OF.zero
  else if ht0 : t = 0 then OF.sub (crossX A (xs[0]'(by omega))) OF.one
  else if htl : t < xs.length then
    OF.div (OF.add (crossX A (xs[t - 1]'(by omega))) (crossX A (xs[t]'htl))) (OF.add OF.one OF.one)
  else OF.add (crossX A (xs[xs.length - 1]'(by omega))) OF.one

theorem sampleX_zero_lt {n : Nat} (A : EuclideanLineArrangement F n)
    {i : Nat} (hi : i < (sortedCrossings A).length) :
    OF.lt (sampleX A 0) (crossX A ((sortedCrossings A)[i]'hi)) := by
  have hne0 : (sortedCrossings A).length ≠ 0 := by omega
  dsimp [sampleX]
  simp only [hne0, ↓reduceDIte]
  have h1 : OF.lt (OF.sub (crossX A ((sortedCrossings A)[0]'(by omega))) OF.one)
      (crossX A ((sortedCrossings A)[0]'(by omega))) := of_sub_one_lt _
  by_cases hi0 : i = 0
  · subst hi0; exact h1
  · exact OF.lt_trans _ _ _ h1 (sortedCrossings_strict_mono A (by omega) hi (by omega))

theorem lt_sampleX_end {n : Nat} (A : EuclideanLineArrangement F n)
    {i : Nat} (hi : i < (sortedCrossings A).length) :
    OF.lt (crossX A ((sortedCrossings A)[i]'hi)) (sampleX A (sortedCrossings A).length) := by
  have hne0 : (sortedCrossings A).length ≠ 0 := by omega
  have hnlt : ¬ ((sortedCrossings A).length < (sortedCrossings A).length) := by omega
  dsimp [sampleX]
  simp only [hne0, hnlt, ↓reduceDIte]
  have h1 : OF.lt (crossX A ((sortedCrossings A)[(sortedCrossings A).length - 1]'(by omega)))
      (OF.add (crossX A ((sortedCrossings A)[(sortedCrossings A).length - 1]'(by omega))) OF.one) :=
    of_lt_add_one _
  by_cases hil : i = (sortedCrossings A).length - 1
  · subst hil; exact h1
  · exact OF.lt_trans _ _ _ (sortedCrossings_strict_mono A hi (by omega) (by omega)) h1

theorem sampleX_step_lt {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t < (sortedCrossings A).length) :
    OF.lt (sampleX A t) (crossX A ((sortedCrossings A)[t]'ht)) ∧
    OF.lt (crossX A ((sortedCrossings A)[t]'ht)) (sampleX A (t + 1)) := by
  have hne0 : (sortedCrossings A).length ≠ 0 := by omega
  constructor
  · by_cases ht0 : t = 0
    · subst ht0; exact sampleX_zero_lt A ht
    · dsimp [sampleX]
      simp only [hne0, ht0, ht, ↓reduceDIte]
      have hlt := sortedCrossings_strict_mono A (by omega : t - 1 < (sortedCrossings A).length) ht (by omega)
      exact (of_midpoint_between hlt).2
  · by_cases htl : t + 1 < (sortedCrossings A).length
    · dsimp [sampleX]
      simp only [hne0, htl, ↓reduceDIte]
      have hlt := sortedCrossings_strict_mono A ht htl (by omega)
      simpa [Nat.add_sub_cancel] using (of_midpoint_between hlt).1
    · have heq : t + 1 = (sortedCrossings A).length := by omega
      rw [heq]
      exact lt_sampleX_end A ht

theorem sampleX_step_other {n : Nat} (A : EuclideanLineArrangement F n)
    {t s : Nat} (ht : t < (sortedCrossings A).length) (hs : s < (sortedCrossings A).length)
    (hst : s ≠ t) :
    (s < t → OF.lt (crossX A ((sortedCrossings A)[s]'hs)) (sampleX A t) ∧
             OF.lt (crossX A ((sortedCrossings A)[s]'hs)) (sampleX A (t + 1))) ∧
    (t < s → OF.lt (sampleX A t) (crossX A ((sortedCrossings A)[s]'hs)) ∧
             OF.lt (sampleX A (t + 1)) (crossX A ((sortedCrossings A)[s]'hs))) := by
  have hne0 : (sortedCrossings A).length ≠ 0 := by omega
  constructor
  · intro hst_lt
    have ht0 : t ≠ 0 := by omega
    have hst_mid : OF.lt (crossX A ((sortedCrossings A)[t - 1]'(by omega))) (sampleX A t) := by
      dsimp [sampleX]
      simp only [hne0, ht0, ht, ↓reduceDIte]
      have hlt := sortedCrossings_strict_mono A (by omega : t - 1 < (sortedCrossings A).length) ht (by omega)
      exact (of_midpoint_between hlt).1
    have hs_le : OF.lt (crossX A ((sortedCrossings A)[s]'hs)) (sampleX A t) := by
      by_cases hseq : s = t - 1
      · subst hseq; exact hst_mid
      · exact OF.lt_trans _ _ _ (sortedCrossings_strict_mono A hs (by omega) (by omega)) hst_mid
    have hs_next : OF.lt (crossX A ((sortedCrossings A)[s]'hs)) (sampleX A (t + 1)) :=
      OF.lt_trans _ _ _ (sortedCrossings_strict_mono A hs ht hst_lt) (sampleX_step_lt A ht).2
    exact ⟨hs_le, hs_next⟩
  · intro hts_lt
    have htl : t + 1 < (sortedCrossings A).length := by omega
    have hmid_next : OF.lt (sampleX A (t + 1)) (crossX A ((sortedCrossings A)[t + 1]'htl)) := by
      dsimp [sampleX]
      simp only [hne0, htl, ↓reduceDIte]
      have hlt := sortedCrossings_strict_mono A ht htl (by omega)
      simpa [Nat.add_sub_cancel] using (of_midpoint_between hlt).2
    have hs_next : OF.lt (sampleX A (t + 1)) (crossX A ((sortedCrossings A)[s]'hs)) := by
      by_cases hseq : s = t + 1
      · subst hseq; exact hmid_next
      · exact OF.lt_trans _ _ _ hmid_next (sortedCrossings_strict_mono A htl hs (by omega))
    have hs_cur : OF.lt (sampleX A t) (crossX A ((sortedCrossings A)[s]'hs)) :=
      OF.lt_trans _ _ _ (sampleX_step_lt A ht).1 (sortedCrossings_strict_mono A ht hs hts_lt)
    exact ⟨hs_cur, hs_next⟩

theorem sampleX_ne_crossX {n : Nat} (A : EuclideanLineArrangement F n)
    {t s : Nat} (ht : t ≤ (sortedCrossings A).length) (hs : s < (sortedCrossings A).length) :
    sampleX A t ≠ crossX A ((sortedCrossings A)[s]'hs) := by
  by_cases hte : t = (sortedCrossings A).length
  · subst hte; exact (of_ne_of_lt (lt_sampleX_end A hs)).symm
  · have ht' : t < (sortedCrossings A).length := by omega
    by_cases hst : s = t
    · subst hst; exact of_ne_of_lt (sampleX_step_lt A ht').1
    · rcases Nat.lt_trichotomy s t with h1 | h2 | h3
      · exact (of_ne_of_lt ((sampleX_step_other A ht' hs hst).1 h1).1).symm
      · exact absurd h2 hst
      · exact of_ne_of_lt ((sampleX_step_other A ht' hs hst).2 h3).1

def evalNat {n : Nat} (A : EuclideanLineArrangement F n) (x : F) (i : Nat) : F :=
  if h : i < n then evalLine (A.slope ⟨i, h⟩) (A.intercept ⟨i, h⟩) x else OF.zero

theorem evalNat_distinct_at_sampleX {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t ≤ (sortedCrossings A).length)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    evalNat A (sampleX A t) i ≠ evalNat A (sampleX A t) j := by
  have hpair : ∀ (a b : Fin n), a.val < b.val →
      evalLine (A.slope a) (A.intercept a) (sampleX A t) ≠
        evalLine (A.slope b) (A.intercept b) (sampleX A t) := by
    intro a b hab heq
    have hmem : (a, b) ∈ sortedCrossings A :=
      (sortedCrossings_perm A).mem_iff.mpr ((mem_allCrossPairs_iff n (a, b)).mpr hab)
    rcases List.mem_iff_getElem.mp hmem with ⟨s, hs, hsq⟩
    have hne := sampleX_ne_crossX A ht hs
    rw [hsq] at hne
    rcases OF.lt_trichotomy (sampleX A t) (crossX A (a, b)) with hlt | heq' | hgt
    · have := (evalLine_gt_iff (A.slope_strict_mono a b hab)).mpr hlt
      exact absurd heq (of_ne_of_lt this).symm
    · exact hne heq'
    · have := (evalLine_lt_iff (A.slope_strict_mono a b hab)).mpr hgt
      exact absurd heq (of_ne_of_lt this)
  dsimp [evalNat]
  simp only [hi, hj, ↓reduceDIte]
  by_cases hlt : i < j
  · exact hpair ⟨i, hi⟩ ⟨j, hj⟩ hlt
  · have hji : j < i := by omega
    exact (hpair ⟨j, hj⟩ ⟨i, hi⟩ hji).symm

def permAt {n : Nat} (A : EuclideanLineArrangement F n) (x : F) : List Nat :=
  sortBy (fun i j => decide (OF.lt (evalNat A x i) (evalNat A x j))) (List.range n)

theorem permAt_perm {n : Nat} (A : EuclideanLineArrangement F n) (x : F) :
    List.Perm (permAt A x) (List.range n) :=
  sortBy_perm _ _

theorem permAt_nodup {n : Nat} (A : EuclideanLineArrangement F n) (x : F) :
    (permAt A x).Nodup :=
  (permAt_perm A x).nodup_iff.mpr List.nodup_range

theorem permAt_length {n : Nat} (A : EuclideanLineArrangement F n) (x : F) :
    (permAt A x).length = n := by
  rw [(permAt_perm A x).length_eq, List.length_range]

theorem permAt_mem_lt {n : Nat} (A : EuclideanLineArrangement F n) (x : F)
    {i : Nat} (hi : i ∈ permAt A x) : i < n :=
  List.mem_range.mp ((permAt_perm A x).mem_iff.mp hi)

theorem permAt_strict_sorted {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t ≤ (sortedCrossings A).length)
    {p q : Nat} (hp : p < (permAt A (sampleX A t)).length)
    (hq : q < (permAt A (sampleX A t)).length) (hpq : p < q) :
    OF.lt (evalNat A (sampleX A t) ((permAt A (sampleX A t))[p]'hp))
          (evalNat A (sampleX A t) ((permAt A (sampleX A t))[q]'hq)) := by
  have hpw := sortBy_sorted_le (evalNat A (sampleX A t)) (List.range n)
  have hle : ¬ OF.lt (evalNat A (sampleX A t) ((permAt A (sampleX A t))[q]'hq))
      (evalNat A (sampleX A t) ((permAt A (sampleX A t))[p]'hp)) :=
    pairwise_getElem hpw hp hq hpq
  have hne_idx : (permAt A (sampleX A t))[p]'hp ≠ (permAt A (sampleX A t))[q]'hq :=
    nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp hq (by omega)
  have hpi := permAt_mem_lt A (sampleX A t) (List.getElem_mem hp)
  have hqi := permAt_mem_lt A (sampleX A t) (List.getElem_mem hq)
  have hne_val := evalNat_distinct_at_sampleX A ht hpi hqi hne_idx
  rcases OF.lt_trichotomy (evalNat A (sampleX A t) ((permAt A (sampleX A t))[p]'hp))
      (evalNat A (sampleX A t) ((permAt A (sampleX A t))[q]'hq)) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne_val
  · exact absurd hgt hle

theorem list_eq_of_strict_sorted_perm {α : Type} (f : α → F) :
    ∀ (L1 L2 : List α), List.Perm L1 L2 →
      (∀ (p q : Nat) (hp : p < L1.length) (hq : q < L1.length), p < q → OF.lt (f (L1[p]'hp)) (f (L1[q]'hq))) →
      (∀ (p q : Nat) (hp : p < L2.length) (hq : q < L2.length), p < q → OF.lt (f (L2[p]'hp)) (f (L2[q]'hq))) →
      L1 = L2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | x :: xs, y :: ys, hperm, h1, h2 => by
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := hperm.mem_iff.mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := hperm.symm.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp hx_in with rfl | hxs
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hys
        · rfl
        · rcases List.mem_iff_getElem.mp hxs with ⟨i, hi, hxi⟩
          rcases List.mem_iff_getElem.mp hys with ⟨j, hj, hyj⟩
          have hlt1 : OF.lt (f x) (f y) := by
            have := h1 0 (j + 1) (by simp) (by simp; omega) (by omega)
            simpa [hyj] using this
          have hlt2 : OF.lt (f y) (f x) := by
            have := h2 0 (i + 1) (by simp) (by simp; omega) (by omega)
            simpa [hxi] using this
          exact absurd hlt2 (of_lt_asymm hlt1)
    subst hxy
    congr 1
    apply list_eq_of_strict_sorted_perm f xs ys ((List.perm_cons x).mp hperm)
    · intro p q hp hq hpq
      exact h1 (p + 1) (q + 1) (by simp; omega) (by simp; omega) (by omega)
    · intro p q hp hq hpq
      exact h2 (p + 1) (q + 1) (by simp; omega) (by simp; omega) (by omega)

theorem permAt_zero {n : Nat} (A : EuclideanLineArrangement F n) :
    permAt A (sampleX A 0) = revList n := by
  symm
  apply list_eq_of_strict_sorted_perm (evalNat A (sampleX A 0))
  · exact (List.reverse_perm (List.range n)).trans (permAt_perm A (sampleX A 0)).symm
  · intro p q hp hq hpq
    have hp_lt : (revList n)[p]'hp < n := revList_mem_lt n _ (List.getElem_mem hp)
    have hq_lt : (revList n)[q]'hq < n := revList_mem_lt n _ (List.getElem_mem hq)
    have hgt : (revList n)[q]'hq < (revList n)[p]'hp := by
      dsimp [revList] at hp hq ⊢
      rw [List.length_reverse, List.length_range] at hp hq
      rw [List.getElem_reverse, List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    let a : Fin n := ⟨(revList n)[q]'hq, hq_lt⟩
    let b : Fin n := ⟨(revList n)[p]'hp, hp_lt⟩
    have hmem : (a, b) ∈ sortedCrossings A :=
      (sortedCrossings_perm A).mem_iff.mpr ((mem_allCrossPairs_iff n (a, b)).mpr hgt)
    rcases List.mem_iff_getElem.mp hmem with ⟨s, hs, hsq⟩
    have hx := sampleX_zero_lt A hs
    rw [hsq] at hx
    dsimp [evalNat]
    simp only [hp_lt, hq_lt, ↓reduceDIte]
    exact (evalLine_gt_iff (A.slope_strict_mono a b hgt)).mpr hx
  · intro p q hp hq hpq
    exact permAt_strict_sorted A (Nat.zero_le _) hp hq hpq

theorem permAt_end {n : Nat} (A : EuclideanLineArrangement F n) :
    permAt A (sampleX A (sortedCrossings A).length) = List.range n := by
  symm
  apply list_eq_of_strict_sorted_perm (evalNat A (sampleX A (sortedCrossings A).length))
  · exact (permAt_perm A _).symm
  · intro p q hp hq hpq
    rw [List.length_range] at hp hq
    simp only [List.getElem_range]
    let a : Fin n := ⟨p, hp⟩
    let b : Fin n := ⟨q, hq⟩
    have hmem : (a, b) ∈ sortedCrossings A :=
      (sortedCrossings_perm A).mem_iff.mpr ((mem_allCrossPairs_iff n (a, b)).mpr hpq)
    rcases List.mem_iff_getElem.mp hmem with ⟨s, hs, hsq⟩
    have hx := lt_sampleX_end A hs
    rw [hsq] at hx
    dsimp [evalNat]
    simp only [hp, hq, ↓reduceDIte]
    exact (evalLine_lt_iff (A.slope_strict_mono a b hpq)).mpr hx
  · intro p q hp hq hpq
    exact permAt_strict_sorted A (Nat.le_refl _) hp hq hpq

theorem evalNat_order_eq_other {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t < (sortedCrossings A).length)
    {u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hne_pair : ∀ (a b : Fin n), (sortedCrossings A)[t]'ht = (a, b) →
      ¬ ((u = a.val ∧ v = b.val) ∨ (u = b.val ∧ v = a.val))) :
    OF.lt (evalNat A (sampleX A t) u) (evalNat A (sampleX A t) v) ↔
      OF.lt (evalNat A (sampleX A (t + 1)) u) (evalNat A (sampleX A (t + 1)) v) := by
  have haux : ∀ (a b : Fin n), a.val < b.val →
      (sortedCrossings A)[t]'ht ≠ (a, b) →
      (OF.lt (evalNat A (sampleX A t) a.val) (evalNat A (sampleX A t) b.val) ↔
        OF.lt (evalNat A (sampleX A (t + 1)) a.val) (evalNat A (sampleX A (t + 1)) b.val)) ∧
      (OF.lt (evalNat A (sampleX A t) b.val) (evalNat A (sampleX A t) a.val) ↔
        OF.lt (evalNat A (sampleX A (t + 1)) b.val) (evalNat A (sampleX A (t + 1)) a.val)) := by
    intro a b hab hne_ab
    have hmem : (a, b) ∈ sortedCrossings A :=
      (sortedCrossings_perm A).mem_iff.mpr ((mem_allCrossPairs_iff n (a, b)).mpr hab)
    rcases List.mem_iff_getElem.mp hmem with ⟨s, hs, hsq⟩
    have hst : s ≠ t := by intro h; subst h; exact hne_ab hsq
    simp only [evalNat, a.isLt, b.isLt, ↓reduceDIte]
    rw [evalLine_lt_iff (A.slope_strict_mono a b hab), evalLine_lt_iff (A.slope_strict_mono a b hab)]
    rw [evalLine_gt_iff (A.slope_strict_mono a b hab), evalLine_gt_iff (A.slope_strict_mono a b hab)]
    rcases Nat.lt_trichotomy s t with h1 | h2 | h3
    · have hlt := (sampleX_step_other A ht hs hst).1 h1
      rw [hsq] at hlt
      constructor
      · constructor
        · intro _; exact hlt.2
        · intro _; exact hlt.1
      · constructor <;> intro h
        · exact absurd (OF.lt_trans _ _ _ hlt.1 h) (OF.lt_irrefl _)
        · exact absurd (OF.lt_trans _ _ _ hlt.2 h) (OF.lt_irrefl _)
    · exact absurd h2 hst
    · have hlt := (sampleX_step_other A ht hs hst).2 h3
      rw [hsq] at hlt
      constructor
      · constructor <;> intro h
        · exact absurd (OF.lt_trans _ _ _ h hlt.1) (OF.lt_irrefl _)
        · exact absurd (OF.lt_trans _ _ _ h hlt.2) (OF.lt_irrefl _)
      · constructor
        · intro _; exact hlt.2
        · intro _; exact hlt.1
  by_cases huv_lt : u < v
  · exact (haux ⟨u, hu⟩ ⟨v, hv⟩ huv_lt (fun heq => hne_pair ⟨u, hu⟩ ⟨v, hv⟩ heq (Or.inl ⟨rfl, rfl⟩))).1
  · have hvu_lt : v < u := by omega
    exact (haux ⟨v, hv⟩ ⟨u, hu⟩ hvu_lt (fun heq => hne_pair ⟨v, hv⟩ ⟨u, hu⟩ heq (Or.inr ⟨rfl, rfl⟩))).2

theorem swapAdj_perm (k : Nat) : ∀ (xs : List Nat), List.Perm (swapAdj k xs) xs
  | [] => by cases k <;> exact List.Perm.refl _
  | [a] => by cases k <;> exact List.Perm.refl _
  | a :: b :: rest => by
    cases k with
    | zero => exact List.Perm.swap a b rest
    | succ k =>
      dsimp [swapAdj]
      exact List.Perm.cons a (swapAdj_perm k (b :: rest))

theorem permAt_step_adj {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t < (sortedCrossings A).length) :
    ∃ k, ∃ (_ : k + 1 < n),
      (permAt A (sampleX A t))[k]'(by rw [permAt_length]; omega) = ((sortedCrossings A)[t]'ht).2.val ∧
      (permAt A (sampleX A t))[k + 1]'(by rw [permAt_length]; omega) = ((sortedCrossings A)[t]'ht).1.val ∧
      permAt A (sampleX A (t + 1)) = swapAdj k (permAt A (sampleX A t)) := by
  let L := permAt A (sampleX A t)
  have hlenL : (permAt A (sampleX A t)).length = n := permAt_length A (sampleX A t)
  have hlenL' : L.length = n := hlenL
  let a := ((sortedCrossings A)[t]'ht).1
  let b := ((sortedCrossings A)[t]'ht).2
  have hab : a.val < b.val := mem_sortedCrossings_lt A (List.getElem_mem ht)
  have ha_mem : a.val ∈ L := (permAt_perm A (sampleX A t)).mem_iff.mpr (List.mem_range.mpr a.isLt)
  have hb_mem : b.val ∈ L := (permAt_perm A (sampleX A t)).mem_iff.mpr (List.mem_range.mpr b.isLt)
  rcases List.mem_iff_getElem.mp ha_mem with ⟨ia, hia, hLa⟩
  rcases List.mem_iff_getElem.mp hb_mem with ⟨ib, hib, hLb⟩
  have hlt_cur : OF.lt (evalNat A (sampleX A t) b.val) (evalNat A (sampleX A t) a.val) := by
    simp only [evalNat, a.isLt, b.isLt, ↓reduceDIte]
    exact (evalLine_gt_iff (A.slope_strict_mono a b hab)).mpr (sampleX_step_lt A ht).1
  have hlt_next : OF.lt (evalNat A (sampleX A (t + 1)) a.val) (evalNat A (sampleX A (t + 1)) b.val) := by
    simp only [evalNat, a.isLt, b.isLt, ↓reduceDIte]
    exact (evalLine_lt_iff (A.slope_strict_mono a b hab)).mpr (sampleX_step_lt A ht).2
  have hib_lt_ia : ib < ia := by
    by_cases hle : ia ≤ ib
    · by_cases heq : ia = ib
      · exfalso; subst heq; rw [hLb] at hLa; omega
      · exfalso
        have h1 := permAt_strict_sorted A (Nat.le_of_lt ht) hia hib (by omega)
        rw [hLa, hLb] at h1
        exact of_lt_asymm hlt_cur h1
    · omega
  have hia_eq : ia = ib + 1 := by
    by_cases hgt : ib + 1 < ia
    · exfalso
      have hm : ib + 1 < L.length := by omega
      let z := L[ib + 1]'hm
      have hz_lt : z < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hm)
      have hzb : z ≠ b.val := by
        intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hm hib (by omega)
        exact this (h.trans hLb.symm)
      have hza : z ≠ a.val := by
        intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hm hia (by omega)
        exact this (h.trans hLa.symm)
      have h1 : OF.lt (evalNat A (sampleX A t) b.val) (evalNat A (sampleX A t) z) := by
        have := permAt_strict_sorted A (Nat.le_of_lt ht) hib hm (by omega)
        rwa [hLb] at this
      have h2 : OF.lt (evalNat A (sampleX A t) z) (evalNat A (sampleX A t) a.val) := by
        have := permAt_strict_sorted A (Nat.le_of_lt ht) hm hia hgt
        rwa [hLa] at this
      have h1' : OF.lt (evalNat A (sampleX A (t + 1)) b.val) (evalNat A (sampleX A (t + 1)) z) :=
        (evalNat_order_eq_other A ht b.isLt hz_lt hzb.symm (fun p q hpq hor => by
          have : (p, q) = (a, b) := hpq.symm
          injection this with hp' hq'
          rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hzb (h2.trans (congrArg Fin.val hq'))
          · exact hza (h2.trans (congrArg Fin.val hp')))).mp h1
      have h2' : OF.lt (evalNat A (sampleX A (t + 1)) z) (evalNat A (sampleX A (t + 1)) a.val) :=
        (evalNat_order_eq_other A ht hz_lt a.isLt hza (fun p q hpq hor => by
          have : (p, q) = (a, b) := hpq.symm
          injection this with hp' hq'
          rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hza (h1.trans (congrArg Fin.val hp'))
          · exact hzb (h1.trans (congrArg Fin.val hq')))).mp h2
      exact of_lt_asymm hlt_next (OF.lt_trans _ _ _ h1' h2')
    · omega
  have hk_lt : ib + 1 < n := by rw [← hia_eq]; omega
  refine ⟨ib, hk_lt, hLb, ?_, ?_⟩
  · have hia' : ib + 1 < L.length := by rw [hia_eq] at hia; exact hia
    have : L[ib + 1]'hia' = L[ia]'hia := by congr 1; exact hia_eq.symm
    rw [this, hLa]
  · apply list_eq_of_strict_sorted_perm (evalNat A (sampleX A (t + 1)))
    · exact (permAt_perm A (sampleX A (t + 1))).trans ((permAt_perm A (sampleX A t)).symm.trans (swapAdj_perm ib L).symm)
    · intro p q hp hq hpq
      exact permAt_strict_sorted A (by omega : t + 1 ≤ (sortedCrossings A).length) hp hq hpq
    · intro p q hp hq hpq
      have hsw_len : (swapAdj ib (permAt A (sampleX A t))).length = n := by
        rw [swapAdj_length, permAt_length]
      have hp' : p < L.length := by rw [hlenL']; omega
      have hq' : q < L.length := by rw [hlenL']; omega
      have hsw_p : (swapAdj ib L)[p]'hp =
          if p = ib then L[ib + 1]'(by omega) else if p = ib + 1 then L[ib]'hib else L[p]'hp' := by
        by_cases hp1 : p = ib
        · have heq : (swapAdj ib L)[p]'hp = (swapAdj ib L)[ib]'(by rw [swapAdj_length, hlenL']; omega) := by congr 1
          rw [heq, swapAdj_getElem_k ib L (by omega)]
          simp [hp1]
        · by_cases hp2 : p = ib + 1
          · have heq : (swapAdj ib L)[p]'hp = (swapAdj ib L)[ib + 1]'(by rw [swapAdj_length, hlenL']; omega) := by congr 1
            rw [heq, swapAdj_getElem_k1 ib L (by omega)]
            simp [hp2]
          · rw [swapAdj_getElem_of_ne ib p L hp' hp1 hp2]
            simp [hp1, hp2]
      have hsw_q : (swapAdj ib L)[q]'hq =
          if q = ib then L[ib + 1]'(by omega) else if q = ib + 1 then L[ib]'hib else L[q]'hq' := by
        by_cases hq1 : q = ib
        · have heq : (swapAdj ib L)[q]'hq = (swapAdj ib L)[ib]'(by rw [swapAdj_length, hlenL']; omega) := by congr 1
          rw [heq, swapAdj_getElem_k ib L (by omega)]
          simp [hq1]
        · by_cases hq2 : q = ib + 1
          · have heq : (swapAdj ib L)[q]'hq = (swapAdj ib L)[ib + 1]'(by rw [swapAdj_length, hlenL']; omega) := by congr 1
            rw [heq, swapAdj_getElem_k1 ib L (by omega)]
            simp [hq2]
          · rw [swapAdj_getElem_of_ne ib q L hq' hq1 hq2]
            simp [hq1, hq2]
      rw [hsw_p, hsw_q]
      have hL_ib1 : L[ib + 1]'(by omega) = a.val := by
        have : L[ib + 1]'(by omega) = L[ia]'hia := by congr 1; exact hia_eq.symm
        rw [this, hLa]
      by_cases hp1 : p = ib <;> by_cases hq2 : q = ib + 1
      · simp only [hp1, hq2, ↓reduceIte, show ib + 1 ≠ ib by omega]
        rw [hL_ib1, hLb]
        exact hlt_next
      · have hq1 : q ≠ ib := by omega
        simp only [hp1, hq1, hq2, ↓reduceIte]
        have hlt_orig : OF.lt (evalNat A (sampleX A t) (L[ib + 1]'(by omega)))
            (evalNat A (sampleX A t) (L[q]'hq')) :=
          permAt_strict_sorted A (Nat.le_of_lt ht) (by omega) hq' (by omega)
        have hqa : L[q]'hq' ≠ a.val := by
          intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hq' hia (by omega)
          exact this (h.trans hLa.symm)
        have hqb : L[q]'hq' ≠ b.val := by
          intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hq' hib (by omega)
          exact this (h.trans hLb.symm)
        have hq_lt : L[q]'hq' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hq')
        rw [hL_ib1] at hlt_orig ⊢
        exact (evalNat_order_eq_other A ht a.isLt hq_lt hqa.symm (fun p' q' hpq' hor => by
          have : (p', q') = (a, b) := hpq'.symm
          injection this with hp'' hq''
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hqb (h2.trans (congrArg Fin.val hq''))
          · exact hqa (h2.trans (congrArg Fin.val hp'')))).mp hlt_orig
      · have hp2 : p ≠ ib + 1 := by omega
        simp only [hp1, hp2, hq2, show ib + 1 ≠ ib by omega, ↓reduceIte]
        have hlt_orig : OF.lt (evalNat A (sampleX A t) (L[p]'hp'))
            (evalNat A (sampleX A t) (L[ib]'hib)) :=
          permAt_strict_sorted A (Nat.le_of_lt ht) hp' hib (by omega)
        have hpa : L[p]'hp' ≠ a.val := by
          intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hia (by omega)
          exact this (h.trans hLa.symm)
        have hpb : L[p]'hp' ≠ b.val := by
          intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hib (by omega)
          exact this (h.trans hLb.symm)
        have hp_lt : L[p]'hp' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hp')
        rw [hLb] at hlt_orig ⊢
        exact (evalNat_order_eq_other A ht hp_lt b.isLt hpb (fun p' q' hpq' hor => by
          have : (p', q') = (a, b) := hpq'.symm
          injection this with hp'' hq''
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hpa (h1.trans (congrArg Fin.val hp''))
          · exact hpb (h1.trans (congrArg Fin.val hq'')))).mp hlt_orig
      · by_cases hp2 : p = ib + 1
        · have hq1 : q ≠ ib := by omega
          simp only [hp2, hq1, hq2, show ib + 1 ≠ ib by omega, ↓reduceIte]
          have hlt_orig : OF.lt (evalNat A (sampleX A t) (L[ib]'hib))
              (evalNat A (sampleX A t) (L[q]'hq')) :=
            permAt_strict_sorted A (Nat.le_of_lt ht) hib hq' (by omega)
          have hqa : L[q]'hq' ≠ a.val := by
            intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hq' hia (by omega)
            exact this (h.trans hLa.symm)
          have hqb : L[q]'hq' ≠ b.val := by
            intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hq' hib (by omega)
            exact this (h.trans hLb.symm)
          have hq_lt : L[q]'hq' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hq')
          rw [hLb] at hlt_orig ⊢
          exact (evalNat_order_eq_other A ht b.isLt hq_lt hqb.symm (fun p' q' hpq' hor => by
            have : (p', q') = (a, b) := hpq'.symm
            injection this with hp'' hq''
            rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hqb (h2.trans (congrArg Fin.val hq''))
            · exact hqa (h2.trans (congrArg Fin.val hp'')))).mp hlt_orig
        · by_cases hq1 : q = ib
          · simp only [hp1, hp2, hq1, ↓reduceIte]
            have hlt_orig : OF.lt (evalNat A (sampleX A t) (L[p]'hp'))
                (evalNat A (sampleX A t) (L[ib + 1]'(by omega))) :=
              permAt_strict_sorted A (Nat.le_of_lt ht) hp' (by omega) (by omega)
            have hpa : L[p]'hp' ≠ a.val := by
              intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hia (by omega)
              exact this (h.trans hLa.symm)
            have hpb : L[p]'hp' ≠ b.val := by
              intro h; have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hib (by omega)
              exact this (h.trans hLb.symm)
            have hp_lt : L[p]'hp' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hp')
            rw [hL_ib1] at hlt_orig ⊢
            exact (evalNat_order_eq_other A ht hp_lt a.isLt hpa (fun p' q' hpq' hor => by
              have : (p', q') = (a, b) := hpq'.symm
              injection this with hp'' hq''
              rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hpa (h1.trans (congrArg Fin.val hp''))
              · exact hpb (h1.trans (congrArg Fin.val hq'')))).mp hlt_orig
          · simp only [hp1, hp2, hq1, hq2, ↓reduceIte]
            have hlt_orig : OF.lt (evalNat A (sampleX A t) (L[p]'hp'))
                (evalNat A (sampleX A t) (L[q]'hq')) :=
              permAt_strict_sorted A (Nat.le_of_lt ht) hp' hq' hpq
            have hp_lt : L[p]'hp' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hp')
            have hq_lt : L[q]'hq' < n := permAt_mem_lt A (sampleX A t) (List.getElem_mem hq')
            have hpq_ne : L[p]'hp' ≠ L[q]'hq' := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hq' (by omega)
            have hnot_ab : ¬ ((L[p]'hp' = a.val ∧ L[q]'hq' = b.val) ∨ (L[p]'hp' = b.val ∧ L[q]'hq' = a.val)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hq' hib (by omega)
                exact this (h2.trans hLb.symm)
              · have := nodup_getElem_ne (permAt_nodup A (sampleX A t)) hp' hib (by omega)
                exact this (h1.trans hLb.symm)
            exact (evalNat_order_eq_other A ht hp_lt hq_lt hpq_ne (fun p' q' hpq' hor => by
              have : (p', q') = (a, b) := hpq'.symm
              injection this with hp'' hq''
              rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hnot_ab (Or.inl ⟨h1.trans (congrArg Fin.val hp''), h2.trans (congrArg Fin.val hq'')⟩)
              · exact hnot_ab (Or.inr ⟨h1.trans (congrArg Fin.val hq''), h2.trans (congrArg Fin.val hp'')⟩))).mp hlt_orig

noncomputable def stepIdx {n : Nat} (A : EuclideanLineArrangement F n) (t : Nat) : Nat :=
  if ht : t < (sortedCrossings A).length then
    Classical.choose (permAt_step_adj A ht)
  else 0

theorem stepIdx_lt {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t < (sortedCrossings A).length) :
    stepIdx A t + 1 < n := by
  dsimp [stepIdx]; simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (permAt_step_adj A ht)).1

theorem stepIdx_spec {n : Nat} (A : EuclideanLineArrangement F n)
    {t : Nat} (ht : t < (sortedCrossings A).length) :
    (permAt A (sampleX A t))[stepIdx A t]'(by rw [permAt_length]; have := stepIdx_lt A ht; omega) = ((sortedCrossings A)[t]'ht).2.val ∧
    (permAt A (sampleX A t))[stepIdx A t + 1]'(by rw [permAt_length]; have := stepIdx_lt A ht; omega) = ((sortedCrossings A)[t]'ht).1.val ∧
    permAt A (sampleX A (t + 1)) = swapAdj (stepIdx A t) (permAt A (sampleX A t)) := by
  dsimp [stepIdx]
  simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (permAt_step_adj A ht)).2

noncomputable def sweepWord {n : Nat} (A : EuclideanLineArrangement F n) : List Nat :=
  (List.range (sortedCrossings A).length).map (stepIdx A)

theorem sweepWord_isReducedFor {n : Nat} (A : EuclideanLineArrangement F n) :
    IsReducedFor (revList n) (sweepWord A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [revList_length]
    suffices h : ∀ s ≤ (sortedCrossings A).length, ValidWord n ((List.range s).map (stepIdx A)) from
      h _ (Nat.le_refl _)
    intro s hs
    induction s with
    | zero => trivial
    | succ s ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hvw : ∀ u v : List Nat, ValidWord n u → ValidWord n v → ValidWord n (u ++ v) := by
        intro u v hu hv
        induction u with
        | nil => exact hv
        | cons x xs ihu => exact ⟨hu.1, ihu hu.2⟩
      exact hvw _ _ (ih (by omega)) ⟨(stepIdx_lt A (by omega : s < (sortedCrossings A).length)), trivial⟩
  · rw [revList_length]
    suffices h : ∀ s ≤ (sortedCrossings A).length,
        applySwaps ((List.range s).map (stepIdx A)) (permAt A (sampleX A 0)) = permAt A (sampleX A s) by
      have h1 := h (sortedCrossings A).length (Nat.le_refl _)
      rw [permAt_zero A, permAt_end A] at h1
      exact h1
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, applySwaps_append]
      rw [ih (by omega)]
      dsimp [applySwaps]
      exact (stepIdx_spec A (by omega : s < (sortedCrossings A).length)).2.2.symm
  · dsimp [sweepWord]
    rw [List.length_map, List.length_range, sortedCrossings_length A, invCount_revList n]

end SweepWord

/-!
## 3. 1D Non-Overlapping Matching Theorem
-/

theorem nonoverlapping_matching_eq_adjPairs (m : Nat) (μ : Fin (2 * m) → Fin (2 * m))
    (hfp : ∀ i, μ i ≠ i)
    (hinvol : ∀ i, μ (μ i) = i)
    (hnonov : ∀ i j : Fin (2 * m), i ≠ j → j ≠ μ i →
      ¬ (min i.val (μ i).val < max j.val (μ j).val ∧ min j.val (μ j).val < max i.val (μ i).val)) :
    ∀ i : Fin (2 * m), (μ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  have hpair : ∀ t : Nat, ∀ (_ht : 2 * t + 1 < 2 * m),
      (μ ⟨2 * t, by omega⟩).val = 2 * t + 1 ∧ (μ ⟨2 * t + 1, by omega⟩).val = 2 * t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      let i : Fin (2 * m) := ⟨2 * t, by omega⟩
      let j : Fin (2 * m) := ⟨2 * t + 1, ht⟩
      have hge : ∀ k : Fin (2 * m), 2 * t ≤ k.val → 2 * t ≤ (μ k).val := by
        intro k hk
        by_cases hle : 2 * t ≤ (μ k).val
        · exact hle
        · exfalso
          have hlt : (μ k).val < 2 * t := by omega
          let s := (μ k).val / 2
          have hs : 2 * s + 1 < 2 * m := by omega
          have ihs := ih s (by omega) hs
          have hk_eq : k = μ (μ k) := (hinvol k).symm
          have hval : (μ (μ k)).val < 2 * t := by
            by_cases heven : (μ k).val % 2 = 0
            · have hmu : μ k = ⟨2 * s, by omega⟩ := Fin.ext (by dsimp [s]; omega)
              rw [hmu, ihs.1]; omega
            · have hmu : μ k = ⟨2 * s + 1, hs⟩ := Fin.ext (by dsimp [s]; omega)
              rw [hmu, ihs.2]; omega
          rw [← hk_eq] at hval
          omega
      have hi_ge : 2 * t + 1 ≤ (μ i).val := by
        have h1 := hge i (by dsimp [i]; omega)
        have hne : μ i ≠ i := hfp i
        have hne' : (μ i).val ≠ 2 * t := fun h => hne (Fin.ext h)
        omega
      have hi_eq : (μ i).val = 2 * t + 1 := by
        by_cases hgt : 2 * t + 1 < (μ i).val
        · exfalso
          have hj_ge1 : 2 * t ≤ (μ j).val := hge j (by dsimp [j]; omega)
          have hj_ne_j : (μ j).val ≠ 2 * t + 1 := fun h => hfp j (Fin.ext h)
          have hj_ne_i : (μ j).val ≠ 2 * t := by
            intro h
            have h1 : μ j = i := Fin.ext h
            have h2 : j = μ i := by rw [← h1, hinvol]
            have h3 := congrArg Fin.val h2
            dsimp [j] at h3
            omega
          have hj_ge2 : 2 * t + 2 ≤ (μ j).val := by omega
          have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
          have hj_nmu : j ≠ μ i := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
          have hnov := hnonov i j hij hj_nmu
          have hi_val : i.val = 2 * t := rfl
          have hj_val : j.val = 2 * t + 1 := rfl
          have h1 : min i.val (μ i).val = i.val := Nat.min_eq_left (by omega)
          have h2 : max i.val (μ i).val = (μ i).val := Nat.max_eq_right (by omega)
          have h3 : min j.val (μ j).val = j.val := Nat.min_eq_left (by omega)
          have h4 : max j.val (μ j).val = (μ j).val := Nat.max_eq_right (by omega)
          apply hnov
          rw [h1, h2, h3, h4]
          omega
        · omega
      have hj_eq : (μ j).val = 2 * t := by
        have h1 : μ i = j := Fin.ext hi_eq
        rw [← h1, hinvol]
      exact ⟨hi_eq, hj_eq⟩
  intro i
  let t := i.val / 2
  have ht : 2 * t + 1 < 2 * m := by omega
  have hpt := hpair t ht
  by_cases heven : i.val % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hi_eq : i = ⟨2 * t, by omega⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hi_eq, hpt.1]
  · simp only [heven, ↓reduceIte]
    have hi_eq : i = ⟨2 * t + 1, ht⟩ := Fin.ext (by dsimp [t]; omega)
    rw [hi_eq, hpt.2]
    omega

/-!
## 4. `lineHalfEdges` Along `sweepWord` and `SimplePolygon` -> `orbitCount = 2`
-/

section LineHalfEdgesSweep

variable {F : Type} [OF : OrdField F]

def lineCrossingHalfEdge (n l : Nat) (hl : l < n) (p : Fin n × Fin n) :
    Option (Fin (n * (n - 1))) :=
  if hne : p.1.val ≠ p.2.val then
    if h1 : p.1.val = l then some (halfEdgeOf n l p.2.val hl p.2.isLt (h1 ▸ hne))
    else if h2 : p.2.val = l then some (halfEdgeOf n l p.1.val hl p.1.isLt (h2 ▸ hne.symm))
    else none
  else none

theorem lineHalfEdgesAux_drop_eq {n l : Nat} (A : EuclideanLineArrangement F n) (hl : l < n) :
    ∀ d s : Nat, s + d = (sortedCrossings A).length →
      lineHalfEdgesAux n l ((List.drop s (List.range (sortedCrossings A).length)).map (stepIdx A))
          (permAt A (sampleX A s)) =
        (List.drop s (sortedCrossings A)).filterMap (lineCrossingHalfEdge n l hl)
  | 0, s, hs => by
    have hs_ge : (sortedCrossings A).length ≤ s := by omega
    rw [List.drop_eq_nil_of_le (by rw [List.length_range]; exact hs_ge)]
    rw [List.drop_eq_nil_of_le hs_ge]
    rfl
  | d + 1, s, hs => by
    have hs_lt : s < (sortedCrossings A).length := by omega
    have hdrop_rng : List.drop s (List.range (sortedCrossings A).length) =
        s :: List.drop (s + 1) (List.range (sortedCrossings A).length) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact hs_lt)]
      simp [List.getElem_range]
    have hdrop_sc : List.drop s (sortedCrossings A) =
        (sortedCrossings A)[s]'hs_lt :: List.drop (s + 1) (sortedCrossings A) :=
      List.drop_eq_getElem_cons hs_lt
    rw [hdrop_rng, List.map_cons, hdrop_sc, List.filterMap_cons]
    dsimp [lineHalfEdgesAux]
    have hspec := stepIdx_spec A hs_lt
    have hk_lt := stepIdx_lt A hs_lt
    have hlen_pa : (permAt A (sampleX A s)).length = n := permAt_length A (sampleX A s)
    have hhk : stepIdx A s + 1 < (permAt A (sampleX A s)).length := by rw [hlen_pa]; exact hk_lt
    simp only [hhk, ↓reduceDIte]
    rw [hspec.1, hspec.2.1, ← hspec.2.2]
    have ih := lineHalfEdgesAux_drop_eq A hl d (s + 1) (by omega)
    let a := ((sortedCrossings A)[s]'hs_lt).1
    let b := ((sortedCrossings A)[s]'hs_lt).2
    have hab : a.val < b.val := mem_sortedCrossings_lt A (List.getElem_mem hs_lt)
    have hne : a.val ≠ b.val := by omega
    by_cases hal : a.val = l
    · have hbl : b.val ≠ l := by omega
      have hst : stepHalfEdge n l b.val a.val =
          some (halfEdgeOf n l b.val hl b.isLt (hal ▸ hne)) :=
        stepHalfEdge_right b.isLt a.isLt hne.symm hbl hal
      have hlc : lineCrossingHalfEdge n l hl (a, b) =
          some (halfEdgeOf n l b.val hl b.isLt (hal ▸ hne)) := by
        dsimp [lineCrossingHalfEdge]; simp [hal, hbl.symm]
      rw [hst, hlc, ih]
    · by_cases hbl : b.val = l
      · have hst : stepHalfEdge n l b.val a.val =
            some (halfEdgeOf n l a.val hl a.isLt (hbl ▸ hne.symm)) :=
          stepHalfEdge_left b.isLt a.isLt hne.symm hbl
        have hlc : lineCrossingHalfEdge n l hl (a, b) =
            some (halfEdgeOf n l a.val hl a.isLt (hbl ▸ hne.symm)) := by
          dsimp [lineCrossingHalfEdge]; simp [hal, hbl]
        rw [hst, hlc, ih]
      · have hst : stepHalfEdge n l b.val a.val = none := stepHalfEdge_none hbl hal
        have hlc : lineCrossingHalfEdge n l hl (a, b) = none := by
          dsimp [lineCrossingHalfEdge]; simp [hal, hbl]
        rw [hst, hlc, ih]

theorem lineHalfEdges_sweepWord_eq {n l : Nat} (A : EuclideanLineArrangement F n) (hl : l < n) :
    lineHalfEdges n l (sweepWord A) =
      (sortedCrossings A).filterMap (lineCrossingHalfEdge n l hl) := by
  dsimp [lineHalfEdges, sweepWord]
  rw [← permAt_zero A]
  have h := lineHalfEdgesAux_drop_eq A hl (sortedCrossings A).length 0 (by omega)
  simpa using h

end LineHalfEdgesSweep

/-!
## 5. `SimplePolygon` and `orbitCount (pairingPerm n (sweepWord A)) = 2`
-/

section SimplePolygonBridge

variable {F : Type} [OF : OrdField F]

def minF (a b : F) : F := if OF.lt a b then a else b
def maxF (a b : F) : F := if OF.lt a b then b else a

def vX {n : Nat} (A : EuclideanLineArrangement F n) (v : Fin (sortedCrossings A).length) : F :=
  crossX A ((sortedCrossings A)[v.val]'v.isLt)

theorem vX_lt_iff {n : Nat} (A : EuclideanLineArrangement F n)
    (u v : Fin (sortedCrossings A).length) :
    OF.lt (vX A u) (vX A v) ↔ u.val < v.val := by
  dsimp [vX]
  constructor
  · intro h
    by_cases huv : u.val < v.val
    · exact huv
    · by_cases heq : u.val = v.val
      · exfalso; have : u = v := Fin.ext heq; subst this; exact OF.lt_irrefl _ h
      · exfalso
        have hlt := sortedCrossings_strict_mono A v.isLt u.isLt (by omega)
        exact of_lt_asymm h hlt
  · intro huv
    exact sortedCrossings_strict_mono A u.isLt v.isLt huv

theorem minF_vX {n : Nat} (A : EuclideanLineArrangement F n)
    (u v : Fin (sortedCrossings A).length) :
    minF (vX A u) (vX A v) = if u.val < v.val then vX A u else vX A v := by
  dsimp [minF]
  by_cases huv : u.val < v.val
  · have hlt := (vX_lt_iff A u v).mpr huv
    simp [huv, hlt]
  · have hnlt : ¬ OF.lt (vX A u) (vX A v) := fun h => huv ((vX_lt_iff A u v).mp h)
    simp [huv, hnlt]

theorem maxF_vX {n : Nat} (A : EuclideanLineArrangement F n)
    (u v : Fin (sortedCrossings A).length) :
    maxF (vX A u) (vX A v) = if u.val < v.val then vX A v else vX A u := by
  dsimp [maxF]
  by_cases huv : u.val < v.val
  · have hlt := (vX_lt_iff A u v).mpr huv
    simp [huv, hlt]
  · have hnlt : ¬ OF.lt (vX A u) (vX A v) := fun h => huv ((vX_lt_iff A u v).mp h)
    simp [huv, hnlt]

structure SimplePolygon {n : Nat} (A : EuclideanLineArrangement F n) where
  tour : Fin (sortedCrossings A).length → Fin (sortedCrossings A).length
  tourInv : Fin (sortedCrossings A).length → Fin (sortedCrossings A).length
  tour_left_inv : ∀ v, tourInv (tour v) = v
  tour_right_inv : ∀ v, tour (tourInv v) = v
  tour_single_cycle : orbitCount tour = 1
  edgeLine : Fin (sortedCrossings A).length → Fin n
  edgeLine_mem_start : ∀ v,
    edgeLine v = ((sortedCrossings A)[v.val]'v.isLt).1 ∨
    edgeLine v = ((sortedCrossings A)[v.val]'v.isLt).2
  edgeLine_mem_end : ∀ v,
    edgeLine v = ((sortedCrossings A)[(tour v).val]'(tour v).isLt).1 ∨
    edgeLine v = ((sortedCrossings A)[(tour v).val]'(tour v).isLt).2
  turn_at_vertex : ∀ v, edgeLine (tourInv v) ≠ edgeLine v
  non_overlapping : ∀ u v, u ≠ v → edgeLine u = edgeLine v →
    ¬ (OF.lt (minF (vX A u) (vX A (tour u))) (maxF (vX A v) (vX A (tour v))) ∧
       OF.lt (minF (vX A v) (vX A (tour v))) (maxF (vX A u) (vX A (tour u))))

theorem SimplePolygon.tour_ne_self {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) : P.tour v ≠ v := by
  intro h
  have h1 : P.tourInv v = v := (congrArg P.tourInv h).symm.trans (P.tour_left_inv v)
  exact P.turn_at_vertex v (by rw [h1])

theorem SimplePolygon.tourInv_ne_self {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) : P.tourInv v ≠ v := by
  intro h
  exact P.turn_at_vertex v (by rw [h])

def SimplePolygon.hOut {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) : Fin (n * (n - 1)) :=
  halfEdgeOf n (P.edgeLine v).val (P.edgeLine (P.tourInv v)).val
    (P.edgeLine v).isLt (P.edgeLine (P.tourInv v)).isLt
    (fun h => (P.turn_at_vertex v) (Fin.ext h).symm)

def SimplePolygon.hIn {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) : Fin (n * (n - 1)) :=
  halfEdgeOf n (P.edgeLine (P.tourInv v)).val (P.edgeLine v).val
    (P.edgeLine (P.tourInv v)).isLt (P.edgeLine v).isLt
    (fun h => (P.turn_at_vertex v) (Fin.ext h))

theorem SimplePolygon.ivert_hIn {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    ivertFin n (P.hIn v) = P.hOut v :=
  ivertFin_halfEdgeOf n _ _ _ _ _

theorem SimplePolygon.ivert_hOut {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    ivertFin n (P.hOut v) = P.hIn v :=
  ivertFin_halfEdgeOf n _ _ _ _ _

theorem SimplePolygon.vertex_lines_eq {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    (P.edgeLine v = ((sortedCrossings A)[v.val]'v.isLt).1 ∧
     P.edgeLine (P.tourInv v) = ((sortedCrossings A)[v.val]'v.isLt).2) ∨
    (P.edgeLine v = ((sortedCrossings A)[v.val]'v.isLt).2 ∧
     P.edgeLine (P.tourInv v) = ((sortedCrossings A)[v.val]'v.isLt).1) := by
  have h1 := P.edgeLine_mem_start v
  have h2 := P.edgeLine_mem_end (P.tourInv v)
  rw [P.tour_right_inv] at h2
  have hne := P.turn_at_vertex v
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h2.trans h1.symm) hne

theorem SimplePolygon.crossing_eq_of_lines {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) {u v : Fin (sortedCrossings A).length}
    (h1 : (P.edgeLine u = P.edgeLine v ∧ P.edgeLine (P.tourInv u) = P.edgeLine (P.tourInv v)) ∨
          (P.edgeLine u = P.edgeLine (P.tourInv v) ∧ P.edgeLine (P.tourInv u) = P.edgeLine v)) :
    u = v := by
  have hu := P.vertex_lines_eq u
  have hv := P.vertex_lines_eq v
  have hlt_u := mem_sortedCrossings_lt A (List.getElem_mem u.isLt)
  have hlt_v := mem_sortedCrossings_lt A (List.getElem_mem v.isLt)
  have hpair_eq : (sortedCrossings A)[u.val]'u.isLt = (sortedCrossings A)[v.val]'v.isLt := by
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (hu1.symm.trans (ha.trans hv1)) (hu2.symm.trans (hb.trans hv2))
    · exfalso
      have e1 := congrArg Fin.val (hu1.symm.trans (ha.trans hv2))
      have e2 := congrArg Fin.val (hu2.symm.trans (hb.trans hv1))
      omega
    · exfalso
      have e1 := congrArg Fin.val (hu1.symm.trans (ha.trans hv1))
      have e2 := congrArg Fin.val (hu2.symm.trans (hb.trans hv2))
      omega
    · exact Prod.ext (hu1.symm.trans (ha.trans hv2)) (hu2.symm.trans (hb.trans hv1))
    · exfalso
      have e1 := congrArg Fin.val (hu1.symm.trans (ha.trans hv1))
      have e2 := congrArg Fin.val (hu2.symm.trans (hb.trans hv2))
      omega
    · exact Prod.ext (hu2.symm.trans (hb.trans hv1)) (hu1.symm.trans (ha.trans hv2))
    · exact Prod.ext (hu2.symm.trans (hb.trans hv2)) (hu1.symm.trans (ha.trans hv1))
    · exfalso
      have e1 := congrArg Fin.val (hu1.symm.trans (ha.trans hv2))
      have e2 := congrArg Fin.val (hu2.symm.trans (hb.trans hv1))
      omega
  have hnd := sortedCrossings_nodup A
  by_cases huv : u.val = v.val
  · exact Fin.ext huv
  · exact absurd hpair_eq (nodup_getElem_ne hnd u.isLt v.isLt huv)

theorem SimplePolygon.hIn_inj {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) {u v : Fin (sortedCrossings A).length}
    (heq : P.hIn u = P.hIn v) : u = v := by
  have ⟨h1, h2⟩ := halfEdgeOf_inj heq
  exact P.crossing_eq_of_lines (Or.inl ⟨Fin.ext h2, Fin.ext h1⟩)

theorem SimplePolygon.hOut_inj {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) {u v : Fin (sortedCrossings A).length}
    (heq : P.hOut u = P.hOut v) : u = v := by
  have ⟨h1, h2⟩ := halfEdgeOf_inj heq
  exact P.crossing_eq_of_lines (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)

theorem SimplePolygon.hIn_ne_hOut {n : Nat} {A : EuclideanLineArrangement F n}
    (P : SimplePolygon A) (u v : Fin (sortedCrossings A).length) :
    P.hIn u ≠ P.hOut v := by
  intro heq
  have ⟨h1, h2⟩ := halfEdgeOf_inj heq
  have huv := P.crossing_eq_of_lines (Or.inr ⟨Fin.ext h2, Fin.ext h1⟩)
  subst huv
  exact P.turn_at_vertex u (Fin.ext h1)

def lineVertices {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n) :
    List (Fin (sortedCrossings A).length) :=
  (List.finRange (sortedCrossings A).length).filter (fun v =>
    decide (l = ((sortedCrossings A)[v.val]'v.isLt).1 ∨ l = ((sortedCrossings A)[v.val]'v.isLt).2))

theorem lineVertices_nodup {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n) :
    (lineVertices A l).Nodup :=
  nodup_filter _ (List.nodup_finRange _)

theorem mem_lineVertices_iff {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n)
    (v : Fin (sortedCrossings A).length) :
    v ∈ lineVertices A l ↔
      l = ((sortedCrossings A)[v.val]'v.isLt).1 ∨ l = ((sortedCrossings A)[v.val]'v.isLt).2 := by
  dsimp [lineVertices]
  rw [List.mem_filter]
  simp [List.mem_finRange]

theorem lineVertices_strict_mono {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n)
    {i j : Nat} (hi : i < (lineVertices A l).length) (hj : j < (lineVertices A l).length)
    (hij : i < j) :
    ((lineVertices A l)[i]'hi).val < ((lineVertices A l)[j]'hj).val := by
  have hpw : List.Pairwise (fun (u v : Fin (sortedCrossings A).length) => u.val < v.val)
      (List.finRange (sortedCrossings A).length) := by
    have : ∀ k, List.Pairwise (fun (u v : Fin k) => u.val < v.val) (List.finRange k) := by
      intro k
      induction k with
      | zero => exact List.Pairwise.nil
      | succ k ih =>
        rw [List.finRange_succ, List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨y, _, rfl⟩
          exact Nat.zero_lt_succ _
        · exact List.Pairwise.map Fin.succ (fun {a b} h => by simp [Fin.succ]; exact h) ih
    exact this _
  have hpw_filt : List.Pairwise (fun (u v : Fin (sortedCrossings A).length) => u.val < v.val)
      (lineVertices A l) :=
    List.Pairwise.filter _ hpw
  exact pairwise_getElem hpw_filt hi hj hij

def lineVertexHalfEdge {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n)
    (v : Fin (sortedCrossings A).length) : Option (Fin (n * (n - 1))) :=
  lineCrossingHalfEdge n l.val l.isLt ((sortedCrossings A)[v.val]'v.isLt)

theorem lineVertices_map_eq {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n) :
    (lineVertices A l).filterMap (lineVertexHalfEdge A l) = lineHalfEdges n l.val (sweepWord A) := by
  rw [lineHalfEdges_sweepWord_eq A l.isLt]
  have hsc : sortedCrossings A =
      (List.finRange (sortedCrossings A).length).map (fun v => (sortedCrossings A)[v.val]'v.isLt) := by
    apply List.ext_getElem
    · simp [List.length_finRange]
    · intro i h1 h2
      simp [List.getElem_finRange]
  conv => rhs; rw [hsc]
  dsimp [lineVertices, lineVertexHalfEdge]
  induction (List.finRange (sortedCrossings A).length) with
  | nil => rfl
  | cons v vs ih =>
    dsimp [List.filter, List.map]
    by_cases hv : l = ((sortedCrossings A)[v.val]'v.isLt).1 ∨ l = ((sortedCrossings A)[v.val]'v.isLt).2
    · have hdec : decide (l = ((sortedCrossings A)[v.val]'v.isLt).1 ∨ l = ((sortedCrossings A)[v.val]'v.isLt).2) = true :=
        decide_eq_true hv
      simp only [hdec, List.filterMap_cons]
      have hlt := mem_sortedCrossings_lt A (List.getElem_mem v.isLt)
      have hne : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val := by omega
      rcases hv with hv1 | hv2
      · have heq : ((sortedCrossings A)[v.val]'v.isLt).1.val = l.val := congrArg Fin.val hv1.symm
        dsimp [lineVertexHalfEdge, lineCrossingHalfEdge]
        rw [dite_eq_left hne, dite_eq_left heq]
        dsimp only []
        rw [ih]
      · by_cases hv1 : ((sortedCrossings A)[v.val]'v.isLt).1.val = l.val
        · dsimp [lineVertexHalfEdge, lineCrossingHalfEdge]
          rw [dite_eq_left hne, dite_eq_left hv1]
          dsimp only []
          rw [ih]
        · have heq : ((sortedCrossings A)[v.val]'v.isLt).2.val = l.val := congrArg Fin.val hv2.symm
          dsimp [lineVertexHalfEdge, lineCrossingHalfEdge]
          rw [dite_eq_left hne, dite_eq_right hv1, dite_eq_left heq]
          dsimp only []
          rw [ih]
    · have hdec : decide (l = ((sortedCrossings A)[v.val]'v.isLt).1 ∨ l = ((sortedCrossings A)[v.val]'v.isLt).2) = false :=
        decide_eq_false hv
      simp only [hdec, List.filterMap_cons]
      have hne1 : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ l.val := fun h => hv (Or.inl (Fin.ext h.symm))
      have hne2 : ((sortedCrossings A)[v.val]'v.isLt).2.val ≠ l.val := fun h => hv (Or.inr (Fin.ext h.symm))
      have hnone : lineCrossingHalfEdge n l.val l.isLt ((sortedCrossings A)[v.val]'v.isLt) = none := by
        dsimp [lineCrossingHalfEdge]
        by_cases hne : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val
        · simp [hne, hne1, hne2]
        · simp [hne]
      rw [hnone, ih]

theorem lineVertices_length {n : Nat} (A : EuclideanLineArrangement F n) (l : Fin n) :
    (lineVertices A l).length = n - 1 := by
  have h1 : (lineVertices A l).filterMap (lineVertexHalfEdge A l) = lineHalfEdges n l.val (sweepWord A) :=
    lineVertices_map_eq A l
  have hlen1 : ((lineVertices A l).filterMap (lineVertexHalfEdge A l)).length = (lineVertices A l).length := by
    have hall : ∀ v ∈ lineVertices A l, (lineVertexHalfEdge A l v).isSome = true := by
      intro v hv
      rw [mem_lineVertices_iff] at hv
      have hlt := mem_sortedCrossings_lt A (List.getElem_mem v.isLt)
      have hne : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val := by omega
      dsimp [lineVertexHalfEdge, lineCrossingHalfEdge]
      rcases hv with hv1 | hv2
      · have heq : ((sortedCrossings A)[v.val]'v.isLt).1.val = l.val := congrArg Fin.val hv1.symm
        have hne_l : l.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val := by omega
        simp [heq, hne_l]
      · by_cases hv1 : ((sortedCrossings A)[v.val]'v.isLt).1.val = l.val
        · have hne_l : l.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val := by omega
          simp [hv1, hne_l]
        · have heq : ((sortedCrossings A)[v.val]'v.isLt).2.val = l.val := congrArg Fin.val hv2.symm
          simp [hv1, heq]
    suffices h : ∀ (ws : List (Fin (sortedCrossings A).length)),
        (∀ w ∈ ws, (lineVertexHalfEdge A l w).isSome = true) →
        (ws.filterMap (lineVertexHalfEdge A l)).length = ws.length from
      h (lineVertices A l) hall
    intro ws hws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hw := hws w List.mem_cons_self
      cases hopt : lineVertexHalfEdge A l w with
      | none => rw [hopt] at hw; simp at hw
      | some e =>
        dsimp [List.filterMap]
        rw [hopt]
        dsimp [List.length]
        rw [ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))]
  rw [← hlen1, h1]
  exact lineHalfEdges_length n l.val (sweepWord A) l.isLt (sweepWord_isReducedFor A)

theorem SimplePolygon.iline_hOut_eq_hIn_tour {n : Nat} {A : EuclideanLineArrangement F n}
    (hodd : n % 2 = 1) (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    ilineFin n (sweepWord A) (P.hOut v) = P.hIn (P.tour v) := by
  let l := P.edgeLine v
  let m := (n - 1) / 2
  have hm_eq : 2 * m = n - 1 := by omega
  have hlen_lv : (lineVertices A l).length = 2 * m := by
    rw [lineVertices_length A l, hm_eq]
  let partnerV : Fin (sortedCrossings A).length → Fin (sortedCrossings A).length :=
    fun w => if P.edgeLine w = l then P.tour w else P.tourInv w
  have hpartner_mem : ∀ w ∈ lineVertices A l, partnerV w ∈ lineVertices A l := by
    intro w hw
    dsimp [partnerV]
    by_cases hwl : P.edgeLine w = l
    · simp only [hwl, ↓reduceIte]
      rw [mem_lineVertices_iff]
      rw [← hwl]
      exact P.edgeLine_mem_end w
    · simp only [hwl, ↓reduceIte]
      rw [mem_lineVertices_iff] at hw ⊢
      have hw_lines := P.vertex_lines_eq w
      have hinv_l : P.edgeLine (P.tourInv w) = l := by
        rcases hw_lines with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hw with h1 | h2
        · exact absurd (ha.trans h1.symm) hwl
        · exact hb.trans h2.symm
        · exact hb.trans h1.symm
        · exact absurd (ha.trans h2.symm) hwl
      rw [← hinv_l]
      exact P.edgeLine_mem_start (P.tourInv w)
  have hpartner_invol : ∀ w ∈ lineVertices A l, partnerV (partnerV w) = w := by
    intro w hw
    dsimp [partnerV]
    by_cases hwl : P.edgeLine w = l
    · simp only [hwl, ↓reduceIte]
      have hne : P.edgeLine (P.tour w) ≠ l := by
        intro h
        have h1 := P.turn_at_vertex (P.tour w)
        rw [P.tour_left_inv, hwl, h] at h1
        exact h1 rfl
      simp only [hne, ↓reduceIte]
      exact P.tour_left_inv w
    · simp only [hwl, ↓reduceIte]
      have hw_lines := P.vertex_lines_eq w
      rw [mem_lineVertices_iff] at hw
      have hinv_l : P.edgeLine (P.tourInv w) = l := by
        rcases hw_lines with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hw with h1 | h2
        · exact absurd (ha.trans h1.symm) hwl
        · exact hb.trans h2.symm
        · exact hb.trans h1.symm
        · exact absurd (ha.trans h2.symm) hwl
      simp only [hinv_l, ↓reduceIte]
      exact P.tour_right_inv w
  have hpartner_ne : ∀ w ∈ lineVertices A l, partnerV w ≠ w := by
    intro w _
    dsimp [partnerV]
    split
    · exact P.tour_ne_self w
    · exact P.tourInv_ne_self w
  have hm_pos : 0 < 2 * m := by
    rw [← hlen_lv, lineVertices_length A l]
    have hv_lt : v.val < n * (n - 1) / 2 := by rw [← sortedCrossings_length A]; exact v.isLt
    cases n with
    | zero => simp at hv_lt
    | succ k => cases k with | zero => simp at hv_lt | succ k => omega
  let getIdx : Fin (sortedCrossings A).length → Fin (2 * m) := fun w =>
    if hw : w ∈ lineVertices A l then
      ⟨Classical.choose (List.mem_iff_getElem.mp hw), by
        rw [← hlen_lv]; exact (Classical.choose_spec (List.mem_iff_getElem.mp hw)).1⟩
    else ⟨0, hm_pos⟩
  have hgetIdx_spec : ∀ w (hw : w ∈ lineVertices A l),
      (lineVertices A l)[(getIdx w).val]'(by rw [hlen_lv]; exact (getIdx w).isLt) = w := by
    intro w hw
    dsimp [getIdx]
    simp only [hw, ↓reduceDIte]
    exact (Classical.choose_spec (List.mem_iff_getElem.mp hw)).2
  have hgetIdx_getElem : ∀ i : Fin (2 * m),
      getIdx ((lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt)) = i := by
    intro i
    have hmem : (lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt) ∈ lineVertices A l :=
      List.getElem_mem _
    have h1 := hgetIdx_spec _ hmem
    by_cases heq : (getIdx ((lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt))).val = i.val
    · exact Fin.ext heq
    · exact absurd h1 (nodup_getElem_ne (lineVertices_nodup A l) _ (by rw [hlen_lv]; exact i.isLt) heq)
  let μ : Fin (2 * m) → Fin (2 * m) := fun i =>
    getIdx (partnerV ((lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt)))
  have hfp : ∀ i, μ i ≠ i := by
    intro i heq
    have hw_mem : (lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt) ∈ lineVertices A l :=
      List.getElem_mem _
    have h1 := hgetIdx_spec _ (hpartner_mem _ hw_mem)
    dsimp [μ] at heq
    rw [heq] at h1
    exact hpartner_ne _ hw_mem h1.symm
  have hinvol : ∀ i, μ (μ i) = i := by
    intro i
    have hw_mem : (lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt) ∈ lineVertices A l :=
      List.getElem_mem _
    dsimp [μ]
    rw [hgetIdx_spec _ (hpartner_mem _ hw_mem)]
    rw [hpartner_invol _ hw_mem]
    exact hgetIdx_getElem i
  have hnonov : ∀ i j : Fin (2 * m), i ≠ j → j ≠ μ i →
      ¬ (min i.val (μ i).val < max j.val (μ j).val ∧ min j.val (μ j).val < max i.val (μ i).val) := by
    intro i j hij hj_nmu ⟨hnov1, hnov2⟩
    let wi := (lineVertices A l)[i.val]'(by rw [hlen_lv]; exact i.isLt)
    let wj := (lineVertices A l)[j.val]'(by rw [hlen_lv]; exact j.isLt)
    have hwi_mem : wi ∈ lineVertices A l := List.getElem_mem _
    have hwj_mem : wj ∈ lineVertices A l := List.getElem_mem _
    have hpi_eq : (lineVertices A l)[(μ i).val]'(by rw [hlen_lv]; exact (μ i).isLt) = partnerV wi :=
      hgetIdx_spec _ (hpartner_mem _ hwi_mem)
    have hpj_eq : (lineVertices A l)[(μ j).val]'(by rw [hlen_lv]; exact (μ j).isLt) = partnerV wj :=
      hgetIdx_spec _ (hpartner_mem _ hwj_mem)
    let ui : Fin (sortedCrossings A).length := if P.edgeLine wi = l then wi else P.tourInv wi
    let uj : Fin (sortedCrossings A).length := if P.edgeLine wj = l then wj else P.tourInv wj
    have hui_line : P.edgeLine ui = l := by
      dsimp [ui]
      by_cases h : P.edgeLine wi = l
      · simp [h]
      · simp [h]
        have hwl := P.vertex_lines_eq wi
        rw [mem_lineVertices_iff] at hwi_mem
        rcases hwl with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hwi_mem with h1 | h2
        · exact absurd (ha.trans h1.symm) h
        · exact hb.trans h2.symm
        · exact hb.trans h1.symm
        · exact absurd (ha.trans h2.symm) h
    have huj_line : P.edgeLine uj = l := by
      dsimp [uj]
      by_cases h : P.edgeLine wj = l
      · simp [h]
      · simp [h]
        have hwl := P.vertex_lines_eq wj
        rw [mem_lineVertices_iff] at hwj_mem
        rcases hwl with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hwj_mem with h1 | h2
        · exact absurd (ha.trans h1.symm) h
        · exact hb.trans h2.symm
        · exact hb.trans h1.symm
        · exact absurd (ha.trans h2.symm) h
    have hui_ne_uj : ui ≠ uj := by
      intro heq
      have hpair_wi : (ui = wi ∧ P.tour ui = partnerV wi) ∨ (ui = partnerV wi ∧ P.tour ui = wi) := by
        dsimp [ui, partnerV]
        by_cases h : P.edgeLine wi = l
        · simp [h]
        · simp [h, P.tour_right_inv]
      have hpair_wj : (uj = wj ∧ P.tour uj = partnerV wj) ∨ (uj = partnerV wj ∧ P.tour uj = wj) := by
        dsimp [uj, partnerV]
        by_cases h : P.edgeLine wj = l
        · simp [h]
        · simp [h, P.tour_right_inv]
      rw [← heq] at hpair_wj
      rcases hpair_wi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair_wj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have : wi = wj := h1.symm.trans h3
        have : i = j := by
          rw [← hgetIdx_getElem i, ← hgetIdx_getElem j]
          exact congrArg getIdx this
        exact hij this
      · have : partnerV wi = wj := by rw [← h2, h4]
        have : μ i = j := by
          dsimp [μ]; rw [this]; exact hgetIdx_getElem j
        exact hj_nmu this.symm
      · have : partnerV wi = wj := by rw [← h1, h3]
        have : μ i = j := by
          dsimp [μ]; rw [this]; exact hgetIdx_getElem j
        exact hj_nmu this.symm
      · have : wi = wj := h2.symm.trans h4
        have : i = j := by
          rw [← hgetIdx_getElem i, ← hgetIdx_getElem j]
          exact congrArg getIdx this
        exact hij this
    have hidx_lt_vX : ∀ a b : Fin (2 * m), a.val < b.val →
        OF.lt (vX A ((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)))
              (vX A ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt))) := by
      intro a b hab
      rw [vX_lt_iff]
      exact lineVertices_strict_mono A l (by rw [hlen_lv]; exact a.isLt) (by rw [hlen_lv]; exact b.isLt) hab
    have hidx_minmax : ∀ a b : Fin (2 * m),
        minF (vX A ((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)))
             (vX A ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt))) =
          vX A ((lineVertices A l)[min a.val b.val]'(by rw [hlen_lv]; omega)) ∧
        maxF (vX A ((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)))
             (vX A ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt))) =
          vX A ((lineVertices A l)[max a.val b.val]'(by rw [hlen_lv]; omega)) := by
      intro a b
      rw [minF_vX, maxF_vX]
      by_cases hab : a.val < b.val
      · have hv_lt : ((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)).val <
                     ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt)).val :=
          lineVertices_strict_mono A l _ _ hab
        exact ⟨by simp only [hv_lt, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hab)],
               by simp only [hv_lt, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hab)]⟩
      · by_cases heq : a.val = b.val
        · have : a = b := Fin.ext heq; subst this
          exact ⟨by simp, by simp⟩
        · have hba : b.val < a.val := by omega
          have hv_gt : ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt)).val <
                       ((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)).val :=
            lineVertices_strict_mono A l _ _ hba
          have hnlt : ¬ (((lineVertices A l)[a.val]'(by rw [hlen_lv]; exact a.isLt)).val <
                         ((lineVertices A l)[b.val]'(by rw [hlen_lv]; exact b.isLt)).val) := by omega
          exact ⟨by simp only [hnlt, ↓reduceIte, Nat.min_eq_right (Nat.le_of_lt hba)],
                 by simp only [hnlt, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt hba)]⟩
    have hpi_mm := hidx_minmax i (μ i)
    have hpj_mm := hidx_minmax j (μ j)
    rw [hpi_eq] at hpi_mm
    rw [hpj_eq] at hpj_mm
    have hui_mm : minF (vX A ui) (vX A (P.tour ui)) = minF (vX A wi) (vX A (partnerV wi)) ∧
                  maxF (vX A ui) (vX A (P.tour ui)) = maxF (vX A wi) (vX A (partnerV wi)) := by
      dsimp [ui, partnerV]
      by_cases h : P.edgeLine wi = l
      · simp [h]
      · simp only [h, ↓reduceIte, P.tour_right_inv]
        constructor
        · dsimp [minF]
          by_cases h1 : OF.lt (vX A (P.tourInv wi)) (vX A wi)
          · have h2 : ¬ OF.lt (vX A wi) (vX A (P.tourInv wi)) := of_lt_asymm h1
            simp [h1, h2]
          · rcases OF.lt_trichotomy (vX A wi) (vX A (P.tourInv wi)) with h2 | heq | h2
            · simp [h1, h2]
            · simp [heq]
            · exact absurd h2 h1
        · dsimp [maxF]
          by_cases h1 : OF.lt (vX A (P.tourInv wi)) (vX A wi)
          · have h2 : ¬ OF.lt (vX A wi) (vX A (P.tourInv wi)) := of_lt_asymm h1
            simp [h1, h2]
          · rcases OF.lt_trichotomy (vX A wi) (vX A (P.tourInv wi)) with h2 | heq | h2
            · simp [h1, h2]
            · simp [heq]
            · exact absurd h2 h1
    have huj_mm : minF (vX A uj) (vX A (P.tour uj)) = minF (vX A wj) (vX A (partnerV wj)) ∧
                  maxF (vX A uj) (vX A (P.tour uj)) = maxF (vX A wj) (vX A (partnerV wj)) := by
      dsimp [uj, partnerV]
      by_cases h : P.edgeLine wj = l
      · simp [h]
      · simp only [h, ↓reduceIte, P.tour_right_inv]
        constructor
        · dsimp [minF]
          by_cases h1 : OF.lt (vX A (P.tourInv wj)) (vX A wj)
          · have h2 : ¬ OF.lt (vX A wj) (vX A (P.tourInv wj)) := of_lt_asymm h1
            simp [h1, h2]
          · rcases OF.lt_trichotomy (vX A wj) (vX A (P.tourInv wj)) with h2 | heq | h2
            · simp [h1, h2]
            · simp [heq]
            · exact absurd h2 h1
        · dsimp [maxF]
          by_cases h1 : OF.lt (vX A (P.tourInv wj)) (vX A wj)
          · have h2 : ¬ OF.lt (vX A wj) (vX A (P.tourInv wj)) := of_lt_asymm h1
            simp [h1, h2]
          · rcases OF.lt_trichotomy (vX A wj) (vX A (P.tourInv wj)) with h2 | heq | h2
            · simp [h1, h2]
            · simp [heq]
            · exact absurd h2 h1
    apply P.non_overlapping ui uj hui_ne_uj (hui_line.trans huj_line.symm)
    rw [hui_mm.1, hui_mm.2, huj_mm.1, huj_mm.2, hpi_mm.1, hpi_mm.2, hpj_mm.1, hpj_mm.2]
    exact ⟨hidx_lt_vX ⟨min i.val (μ i).val, by omega⟩ ⟨max j.val (μ j).val, by omega⟩ hnov1,
           hidx_lt_vX ⟨min j.val (μ j).val, by omega⟩ ⟨max i.val (μ i).val, by omega⟩ hnov2⟩
  have hμ := nonoverlapping_matching_eq_adjPairs m μ hfp hinvol hnonov
  have hv_mem : v ∈ lineVertices A l := by
    rw [mem_lineVertices_iff]; exact P.edgeLine_mem_start v
  let iv := getIdx v
  have hiv_spec : (lineVertices A l)[iv.val]'(by rw [hlen_lv]; exact iv.isLt) = v :=
    hgetIdx_spec v hv_mem
  have hmu_iv : (lineVertices A l)[(μ iv).val]'(by rw [hlen_lv]; exact (μ iv).isLt) = P.tour v := by
    have hpv_mem : partnerV ((lineVertices A l)[iv.val]'(by rw [hlen_lv]; exact iv.isLt)) ∈ lineVertices A l :=
      hpartner_mem _ (List.getElem_mem _)
    have h1 := hgetIdx_spec _ hpv_mem
    dsimp [μ] at h1 ⊢
    rw [h1, hiv_spec]
    dsimp [partnerV]; simp [l]
  have hmap_elem : ∀ k (hk1 : k < (lineVertices A l).length) (hk2 : k < (lineHalfEdges n l.val (sweepWord A)).length),
      lineVertexHalfEdge A l ((lineVertices A l)[k]'hk1) = some ((lineHalfEdges n l.val (sweepWord A))[k]'hk2) := by
    have hmap := lineVertices_map_eq A l
    have hall : ∀ w ∈ lineVertices A l, ∃ e, lineVertexHalfEdge A l w = some e := by
      intro w hw
      rw [mem_lineVertices_iff] at hw
      have hlt := mem_sortedCrossings_lt A (List.getElem_mem w.isLt)
      have hne : ((sortedCrossings A)[w.val]'w.isLt).1.val ≠ ((sortedCrossings A)[w.val]'w.isLt).2.val := by omega
      dsimp [lineVertexHalfEdge, lineCrossingHalfEdge]
      rcases hw with hw1 | hw2
      · have heq : ((sortedCrossings A)[w.val]'w.isLt).1.val = l.val := congrArg Fin.val hw1.symm
        exact ⟨_, by rw [dite_eq_left hne, dite_eq_left heq]⟩
      · by_cases hv1 : ((sortedCrossings A)[w.val]'w.isLt).1.val = l.val
        · exact ⟨_, by rw [dite_eq_left hne, dite_eq_left hv1]⟩
        · have heq : ((sortedCrossings A)[w.val]'w.isLt).2.val = l.val := congrArg Fin.val hw2.symm
          exact ⟨_, by rw [dite_eq_left hne, dite_eq_right hv1, dite_eq_left heq]⟩
    suffices h : ∀ (ws : List (Fin (sortedCrossings A).length))
        (hws : ∀ w ∈ ws, ∃ e, lineVertexHalfEdge A l w = some e)
        k (hk1 : k < ws.length) (hk2 : k < (ws.filterMap (lineVertexHalfEdge A l)).length),
        lineVertexHalfEdge A l (ws[k]'hk1) = some ((ws.filterMap (lineVertexHalfEdge A l))[k]'hk2) by
      intro k hk1 hk2
      have hk2' : k < ((lineVertices A l).filterMap (lineVertexHalfEdge A l)).length := by
        rwa [hmap]
      have := h (lineVertices A l) hall k hk1 hk2'
      simpa [hmap] using this
    intro ws hws k hk1 hk2
    induction ws generalizing k with
    | nil => simp at hk1
    | cons w ws ih =>
      rcases hws w List.mem_cons_self with ⟨e, he⟩
      cases k with
      | zero => simp [List.filterMap, he]
      | succ k =>
        simp only [List.filterMap, he, List.getElem_cons_succ]
        exact ih (fun x hx => hws x (List.mem_cons_of_mem _ hx)) k (by simp at hk1; omega) (by simp [List.filterMap, he] at hk2; omega)
  have hv_he : lineVertexHalfEdge A l v = some (P.hOut v) := by
    have hv_l := P.vertex_lines_eq v
    have hlt := mem_sortedCrossings_lt A (List.getElem_mem v.isLt)
    have hne : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ ((sortedCrossings A)[v.val]'v.isLt).2.val := by omega
    dsimp [lineVertexHalfEdge, lineCrossingHalfEdge, SimplePolygon.hOut]
    rcases hv_l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq1 : ((sortedCrossings A)[v.val]'v.isLt).1.val = l.val := congrArg Fin.val h1.symm
      rw [dite_eq_left hne, dite_eq_left heq1]
      exact congrArg some (halfEdgeOf_congr rfl (congrArg Fin.val h2.symm))
    · have hne1 : ((sortedCrossings A)[v.val]'v.isLt).1.val ≠ l.val := by
        intro h; have := congrArg Fin.val h1; omega
      have heq2 : ((sortedCrossings A)[v.val]'v.isLt).2.val = l.val := congrArg Fin.val h1.symm
      rw [dite_eq_left hne, dite_eq_right hne1, dite_eq_left heq2]
      exact congrArg some (halfEdgeOf_congr rfl (congrArg Fin.val h2.symm))
  have htv_he : lineVertexHalfEdge A l (P.tour v) = some (P.hIn (P.tour v)) := by
    have htv_l := P.vertex_lines_eq (P.tour v)
    have hlt := mem_sortedCrossings_lt A (List.getElem_mem (P.tour v).isLt)
    have hne : ((sortedCrossings A)[(P.tour v).val]'(P.tour v).isLt).1.val ≠
               ((sortedCrossings A)[(P.tour v).val]'(P.tour v).isLt).2.val := by omega
    have hinv_l : P.edgeLine (P.tourInv (P.tour v)) = l := by rw [P.tour_left_inv]
    dsimp [lineVertexHalfEdge, lineCrossingHalfEdge, SimplePolygon.hIn]
    rcases htv_l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne1 : ((sortedCrossings A)[(P.tour v).val]'(P.tour v).isLt).1.val ≠ l.val := by
        intro h; rw [← hinv_l] at h; have := congrArg Fin.val h2; omega
      have heq2 : ((sortedCrossings A)[(P.tour v).val]'(P.tour v).isLt).2.val = l.val :=
        (congrArg Fin.val h2.symm).trans (congrArg Fin.val hinv_l)
      rw [dite_eq_left hne, dite_eq_right hne1, dite_eq_left heq2]
      exact congrArg some (halfEdgeOf_congr (congrArg Fin.val hinv_l.symm) (congrArg Fin.val h1.symm))
    · have heq1 : ((sortedCrossings A)[(P.tour v).val]'(P.tour v).isLt).1.val = l.val :=
        (congrArg Fin.val h2.symm).trans (congrArg Fin.val hinv_l)
      rw [dite_eq_left hne, dite_eq_left heq1]
      exact congrArg some (halfEdgeOf_congr (congrArg Fin.val hinv_l.symm) (congrArg Fin.val h1.symm))
  have hadj : (P.hOut v, P.hIn (P.tour v)) ∈ adjPairs (lineHalfEdges n l.val (sweepWord A)) := by
    rw [adjPairs_mem_iff]
    have hlen_lh : (lineHalfEdges n l.val (sweepWord A)).length = 2 * m := by
      rw [lineHalfEdges_length n l.val (sweepWord A) l.isLt (sweepWord_isReducedFor A), hm_eq]
    have hmu_eq := hμ iv
    by_cases heven : iv.val % 2 = 0
    · simp only [heven, ↓reduceIte] at hmu_eq
      refine ⟨iv.val / 2, by rw [hlen_lh]; omega, Or.inl ⟨?_, ?_⟩⟩
      · have h1 := hmap_elem iv.val (by rw [hlen_lv]; exact iv.isLt) (by rw [hlen_lh]; exact iv.isLt)
        rw [hiv_spec, hv_he] at h1
        have h1' := Option.some.inj h1
        have h2r : 2 * (iv.val / 2) = iv.val := by omega
        simpa [h2r] using h1'.symm
      · have h2 := hmap_elem (μ iv).val (by rw [hlen_lv]; exact (μ iv).isLt) (by rw [hlen_lh]; exact (μ iv).isLt)
        rw [hmu_iv, htv_he] at h2
        have h2' := Option.some.inj h2
        have h2r : 2 * (iv.val / 2) + 1 = (μ iv).val := by omega
        simpa [h2r] using h2'.symm
    · simp only [heven, ↓reduceIte] at hmu_eq
      refine ⟨(iv.val - 1) / 2, by rw [hlen_lh]; omega, Or.inr ⟨?_, ?_⟩⟩
      · have h2 := hmap_elem (μ iv).val (by rw [hlen_lv]; exact (μ iv).isLt) (by rw [hlen_lh]; exact (μ iv).isLt)
        rw [hmu_iv, htv_he] at h2
        have h2' := Option.some.inj h2
        have h2r : 2 * ((iv.val - 1) / 2) = (μ iv).val := by omega
        simpa [h2r] using h2'.symm
      · have h1 := hmap_elem iv.val (by rw [hlen_lv]; exact iv.isLt) (by rw [hlen_lh]; exact iv.isLt)
        rw [hiv_spec, hv_he] at h1
        have h1' := Option.some.inj h1
        have h2r : 2 * ((iv.val - 1) / 2) + 1 = iv.val := by omega
        simpa [h2r] using h1'.symm
  have hmem_all : (P.hOut v, P.hIn (P.tour v)) ∈ allLinePairs n (sweepWord A) :=
    (allLinePairs_mem_iff n (sweepWord A) (P.hOut v) (P.hIn (P.tour v))).mpr ⟨l.val, l.isLt, hadj⟩
  exact ilineFin_eq_of_mem n (sweepWord A) (sweepWord_isReducedFor A) (P.hOut v) (P.hIn (P.tour v)) hmem_all

theorem SimplePolygon.iline_hIn_eq_hOut_tourInv {n : Nat} {A : EuclideanLineArrangement F n}
    (hodd : n % 2 = 1) (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    ilineFin n (sweepWord A) (P.hIn v) = P.hOut (P.tourInv v) := by
  have h1 := P.iline_hOut_eq_hIn_tour hodd (P.tourInv v)
  rw [P.tour_right_inv] at h1
  have hinvol := ilineFin_invol n hodd (sweepWord A) (sweepWord_isReducedFor A) (P.hOut (P.tourInv v))
  rw [h1] at hinvol
  exact hinvol

theorem SimplePolygon.pairingPerm_hIn {n : Nat} {A : EuclideanLineArrangement F n}
    (hodd : n % 2 = 1) (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    pairingPerm n (sweepWord A) (P.hIn v) = P.hIn (P.tour v) := by
  dsimp [pairingPerm]
  rw [P.ivert_hIn v]
  exact P.iline_hOut_eq_hIn_tour hodd v

theorem SimplePolygon.pairingPerm_hOut {n : Nat} {A : EuclideanLineArrangement F n}
    (hodd : n % 2 = 1) (P : SimplePolygon A) (v : Fin (sortedCrossings A).length) :
    pairingPerm n (sweepWord A) (P.hOut v) = P.hOut (P.tourInv v) := by
  dsimp [pairingPerm]
  rw [P.ivert_hOut v]
  exact P.iline_hIn_eq_hOut_tourInv hodd v

theorem orbit_all_of_orbitCount_eq_one {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (_h2 : ∀ x, π (πInv x) = x)
    (hc : orbitCount π = 1) (u v : Fin M) :
    ∃ k, iterFun π k u = v := by
  let mins := (List.finRange M).filter (isMinInOrbit π)
  have hlen : mins.length = 1 := hc
  rcases List.length_eq_one_iff.mp hlen with ⟨m0, hm0⟩
  have hmem_m0 : ∀ x : Fin M, isMinInOrbit π x = true → x = m0 := by
    intro x hx
    have : x ∈ mins := List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩
    rw [hm0, List.mem_singleton] at this
    exact this
  rcases orbit_min_exists_unique π πInv h1 u with ⟨mu, hmu, _⟩
  rcases orbit_min_exists_unique π πInv h1 v with ⟨mv, hmv, _⟩
  have hmu_eq : mu = m0 := hmem_m0 mu hmu.1
  have hmv_eq : mv = m0 := hmem_m0 mv hmv.1
  rw [hmu_eq] at hmu
  rw [hmv_eq] at hmv
  rcases hmu.2 with ⟨ku, hku⟩
  rcases hmv.2 with ⟨kv, hkv⟩
  rcases iterFun_orbit_symm π πInv h1 v m0 kv hkv with ⟨kv', hkv'⟩
  refine ⟨kv' + ku, ?_⟩
  rw [iterFun_add_eq, hku, hkv']

theorem length_filter_ne_lt {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α), x ∈ xs → (xs.filter (fun z => decide (z ≠ x))).length < xs.length
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · rw [List.filter_cons_of_neg (by simp)]
      have hle : (ys.filter (fun z => decide (z ≠ x))).length ≤ ys.length := List.length_filter_le _ _
      exact Nat.lt_succ_of_le hle
    · by_cases hxy : y ≠ x
      · rw [List.filter_cons_of_pos (by simp [hxy]), List.length_cons, List.length_cons]
        have := length_filter_ne_lt ys x hmem
        omega
      · rw [List.filter_cons_of_neg (by simp [hxy])]
        have hle : (ys.filter (fun z => decide (z ≠ x))).length ≤ ys.length := List.length_filter_le _ _
        exact Nat.lt_succ_of_le hle

theorem simplePolygon_orbitCount_eq_two {n : Nat} {A : EuclideanLineArrangement F n}
    (hodd : n % 2 = 1) (P : SimplePolygon A) :
    orbitCount (pairingPerm n (sweepWord A)) = 2 := by
  let N := (sortedCrossings A).length
  let π := pairingPerm n (sweepWord A)
  have hN : 2 * N = n * (n - 1) := by
    dsimp [N]
    rw [sortedCrossings_length A]
    have heven : (n * (n - 1)) % 2 = 0 := by
      have : (n - 1) % 2 = 0 := by omega
      rw [Nat.mul_mod, this]; simp
    omega
  let allHE := (List.finRange N).map P.hIn ++ (List.finRange N).map P.hOut
  have hall_nd : allHE.Nodup := by
    dsimp [allHE]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on P.hIn (List.nodup_finRange N) (fun a _ b _ h => P.hIn_inj h)
    · exact nodup_map_on P.hOut (List.nodup_finRange N) (fun a _ b _ h => P.hOut_inj h)
    · intro x hx y hy heq
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      exact P.hIn_ne_hOut u v heq
  have hall_len : allHE.length = n * (n - 1) := by
    dsimp [allHE]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega
  have hall_cover : ∀ x : Fin (n * (n - 1)), x ∈ allHE := by
    intro x
    by_cases hmem : x ∈ allHE
    · exact hmem
    · exfalso
      have hsub : ∀ y ∈ allHE, y ∈ (List.finRange (n * (n - 1))).filter (fun z => decide (z ≠ x)) := by
        intro y hy
        rw [List.mem_filter]
        refine ⟨List.mem_finRange y, decide_eq_true (fun hyx => hmem (hyx ▸ hy))⟩
      have hle := nodup_length_le_of_subset hall_nd hsub
      have hfilt_lt := length_filter_ne_lt (List.finRange (n * (n - 1))) x (List.mem_finRange x)
      rw [hall_len] at hle; rw [List.length_finRange] at hfilt_lt
      omega
  have hcover : ∀ x : Fin (n * (n - 1)), (∃ u, P.hIn u = x) ∨ (∃ v, P.hOut v = x) := by
    intro x
    have hx := hall_cover x
    dsimp [allHE] at hx
    rw [List.mem_append] at hx
    rcases hx with h1 | h2
    · left; rw [List.mem_map] at h1; rcases h1 with ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
    · right; rw [List.mem_map] at h2; rcases h2 with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  have hiter_in : ∀ k u, iterFun π k (P.hIn u) = P.hIn (iterFun P.tour k u) := by
    intro k u
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      dsimp [iterFun, π]
      rw [ih, P.pairingPerm_hIn hodd]
  have hiter_out : ∀ k v, iterFun π k (P.hOut v) = P.hOut (iterFun P.tourInv k v) := by
    intro k v
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      dsimp [iterFun, π]
      rw [ih, P.pairingPerm_hOut hodd]
  rcases pairingPerm_invol_bij n hodd (sweepWord A) (sweepWord_isReducedFor A) with ⟨πInv, hπ_inv⟩
  have htour_all : ∀ u v, ∃ k, iterFun P.tour k u = v :=
    orbit_all_of_orbitCount_eq_one P.tour P.tourInv P.tour_left_inv P.tour_right_inv P.tour_single_cycle
  have htourInv_all : ∀ u v, ∃ k, iterFun P.tourInv k u = v := by
    intro u v
    rcases htour_all v u with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hinv_k : ∀ k x, iterFun P.tourInv k (iterFun P.tour k x) = x := by
      intro k x
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [iterFun_succ_inner]; dsimp [iterFun]; rw [P.tour_left_inv, ih]
    rw [← hk, hinv_k]
  have hN_pos : 0 < N := by
    by_cases h0 : 0 < N
    · exact h0
    · exfalso
      have hN0 : N = 0 := by omega
      have hc := P.tour_single_cycle
      dsimp [orbitCount] at hc
      have hnil : List.finRange N = [] := List.length_eq_zero_iff.mp (by rw [List.length_finRange, hN0])
      rw [hnil] at hc; simp at hc
  let u0 : Fin N := ⟨0, hN_pos⟩
  rcases orbit_min_exists_unique π πInv hπ_inv (P.hIn u0) with ⟨mIn, hmIn_spec, hmIn_uniq⟩
  rcases orbit_min_exists_unique π πInv hπ_inv (P.hOut u0) with ⟨mOut, hmOut_spec, hmOut_uniq⟩
  have hmIn_in : ∃ u, P.hIn u = mIn := by
    rcases hmIn_spec.2 with ⟨k, hk⟩
    rw [hiter_in] at hk
    exact ⟨_, hk⟩
  have hmOut_out : ∃ v, P.hOut v = mOut := by
    rcases hmOut_spec.2 with ⟨k, hk⟩
    rw [hiter_out] at hk
    exact ⟨_, hk⟩
  have hm_ne : mIn ≠ mOut := by
    rcases hmIn_in with ⟨u, rfl⟩
    rcases hmOut_out with ⟨v, rfl⟩
    exact P.hIn_ne_hOut u v
  have hmin_iff : ∀ x : Fin (n * (n - 1)), isMinInOrbit π x = true ↔ x = mIn ∨ x = mOut := by
    intro x
    constructor
    · intro hx
      rcases hcover x with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · left
        rcases htour_all u0 u with ⟨k0, hk0⟩
        have hk0' : iterFun π k0 (P.hIn u0) = P.hIn u := by rw [hiter_in, hk0]
        exact hmIn_uniq (P.hIn u) ⟨hx, k0, hk0'⟩
      · right
        rcases htourInv_all u0 v with ⟨k0, hk0⟩
        have hk0' : iterFun π k0 (P.hOut u0) = P.hOut v := by rw [hiter_out, hk0]
        exact hmOut_uniq (P.hOut v) ⟨hx, k0, hk0'⟩
    · rintro (rfl | rfl)
      · exact hmIn_spec.1
      · exact hmOut_spec.1
  have hnd1 : ((List.finRange (n * (n - 1))).filter (isMinInOrbit π)).Nodup :=
    nodup_filter _ (List.nodup_finRange _)
  have hnd2 : ([mIn, mOut] : List (Fin (n * (n - 1)))).Nodup := by
    simp [hm_ne]
  have hsub1 : ∀ x ∈ (List.finRange (n * (n - 1))).filter (isMinInOrbit π), x ∈ [mIn, mOut] := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases (hmin_iff x).mp hx.2 with rfl | rfl <;> simp
  have hsub2 : ∀ x ∈ [mIn, mOut], x ∈ (List.finRange (n * (n - 1))).filter (isMinInOrbit π) := by
    intro x hx
    rw [List.mem_filter]
    exact ⟨List.mem_finRange x, (hmin_iff x).mpr (by simpa using hx)⟩
  have hle1 := nodup_length_le_of_subset hnd1 hsub1
  have hle2 := nodup_length_le_of_subset hnd2 hsub2
  dsimp [orbitCount]
  exact Nat.le_antisymm (by simpa using hle1) (by simpa using hle2)

end SimplePolygonBridge

end MO513798
