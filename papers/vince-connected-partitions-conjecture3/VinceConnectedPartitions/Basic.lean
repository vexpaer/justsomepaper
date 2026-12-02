/-
  VinceConnectedPartitions/Basic.lean
  Core definitions of finite simple undirected graphs, connected vertex
  partitions (represented canonically by minimum-element representative maps),
  the connected partition number P(G), and list-product / counting utilities.
  Pure Lean 4.36.0, zero external dependencies.
-/

namespace VinceConnectedPartitions

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ v : Fin n, adj v v = false

namespace SimpleGraph

variable {n : Nat}

/-- Degree of vertex `v` in `G`. -/
def deg (G : SimpleGraph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u)).length

/-- Number of neighbors of `v` lying inside the subset `R : Fin n → Bool`. -/
def degInR (G : SimpleGraph n) (R : Fin n → Bool) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => G.adj v u && R u)).length

/-- `G` has minimum degree at least `d`. -/
def HasMinDeg (G : SimpleGraph n) (d : Nat) : Prop :=
  ∀ v : Fin n, d ≤ G.deg v

end SimpleGraph

/-- Reachability between `u` and `v` inside the block `{x | rep x = r}` of `G`. -/
inductive ReachableInBlock {n : Nat} (G : SimpleGraph n) (rep : Fin n → Fin n)
    (r : Fin n) : Fin n → Fin n → Prop where
  | refl {u : Fin n} : rep u = r → ReachableInBlock G rep r u u
  | step {u w v : Fin n} :
      ReachableInBlock G rep r u w →
      G.adj w v = true →
      rep v = r →
      ReachableInBlock G rep r u v

/-- A connected partition of `G`, represented canonically by the function `rep : Fin n → Fin n`
    mapping each vertex to the minimum vertex in its block.
    Two set partitions of `Fin n` are equal if and only if their canonical maps `rep` are equal. -/
def IsConnectedPartition {n : Nat} (G : SimpleGraph n) (rep : Fin n → Fin n) : Prop :=
  (∀ v : Fin n, rep (rep v) = rep v) ∧
  (∀ v : Fin n, (rep v).val ≤ v.val) ∧
  (∀ u v : Fin n, rep u = rep v → ReachableInBlock G rep (rep u) u v)

/-! ### List product utilities -/

/-- Product of a list of natural numbers. -/
def natProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * natProd xs

@[simp] theorem natProd_nil : natProd [] = 1 := rfl
@[simp] theorem natProd_cons (x : Nat) (xs : List Nat) :
    natProd (x :: xs) = x * natProd xs := rfl

theorem natProd_append (l1 l2 : List Nat) :
    natProd (l1 ++ l2) = natProd l1 * natProd l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, natProd_cons, ih, Nat.mul_assoc]

theorem natProd_map_const {α : Type} (l : List α) (c : Nat) :
    natProd (l.map (fun _ => c)) = c ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, natProd_cons, List.length_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem natProd_map_mul {α : Type} (l : List α) (f g : α → Nat) :
    natProd (l.map (fun x => f x * g x)) = natProd (l.map f) * natProd (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, natProd_cons, ih]
    have h : f x * g x * (natProd (xs.map f) * natProd (xs.map g)) =
        f x * natProd (xs.map f) * (g x * natProd (xs.map g)) := by
      calc f x * g x * (natProd (xs.map f) * natProd (xs.map g))
          = f x * (g x * (natProd (xs.map f) * natProd (xs.map g))) := by rw [Nat.mul_assoc]
        _ = f x * (natProd (xs.map f) * (g x * natProd (xs.map g))) := by
            rw [Nat.mul_left_comm (g x)]
        _ = f x * natProd (xs.map f) * (g x * natProd (xs.map g)) := by rw [Nat.mul_assoc]
    exact h

theorem natProd_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    natProd (l.map f) ≤ natProd (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, natProd_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem natProd_map_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    natProd (l.map f) = natProd (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, natProd_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem natProd_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → Nat) :
    natProd (la.map (fun a => natProd (lb.map (fun b => F a b)))) =
    natProd (lb.map (fun b => natProd (la.map (fun a => F a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, natProd_nil]
    rw [natProd_map_const, Nat.one_pow]
  | cons a as ih =>
    simp only [List.map_cons, natProd_cons]
    rw [ih, ← natProd_map_mul]

theorem natProd_filter_mul_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    natProd ((l.filter p).map f) * natProd ((l.filter (fun x => !p x)).map f) =
    natProd (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.map_cons, natProd_cons]
      rw [Nat.mul_assoc, ih]
    | false =>
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.map_cons, natProd_cons]
      rw [Nat.mul_left_comm, ih]

/-- If `T : α → α` is an involution on a `Nodup` list `l` (preserving membership),
    then `natProd (l.map (f ∘ T)) = natProd (l.map f)`. -/
theorem natProd_map_bijection {α : Type} (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Nat) :
    natProd (l1.map f) = natProd (l2.map f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l2 := (hmem x).mp (by simp)
    -- Split l2 at x
    have hsplit : ∃ a b, l2 = a ++ x :: b := List.append_of_mem hx2
    rcases hsplit with ⟨a, b, rfl⟩
    have hab_nd : (a ++ b).Nodup := by
      rw [List.nodup_append] at h2 ⊢
      rcases h2 with ⟨ha, hxb, hdisj⟩
      rw [List.nodup_cons] at hxb
      exact ⟨ha, hxb.2, fun u hu v hv => hdisj u hu v (by simp [hv])⟩
    have hx_not_ab : x ∉ a ++ b := by
      rw [List.nodup_append] at h2
      rcases h2 with ⟨_, hxb, hdisj⟩
      rw [List.nodup_cons] at hxb
      intro h
      rw [List.mem_append] at h
      rcases h with ha | hb
      · exact hdisj x ha x (by simp) rfl
      · exact hxb.1 hb
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ a ++ b := by
      intro y
      have hy := hmem y
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      constructor
      · intro hys
        have hne : y ≠ x := fun h => h1.1 (h ▸ hys)
        rcases hy.mp (Or.inr hys) with ha | (rfl | hb)
        · exact Or.inl ha
        · exact absurd rfl hne
        · exact Or.inr hb
      · intro hab
        have hne : y ≠ x := fun h => hx_not_ab (by rw [← h, List.mem_append]; exact hab)
        have hor : y ∈ a ∨ y = x ∨ y ∈ b := by
          rcases hab with ha | hb
          · exact Or.inl ha
          · exact Or.inr (Or.inr hb)
        rcases hy.mpr hor with rfl | hys
        · exact absurd rfl hne
        · exact hys
    simp only [List.map_cons, natProd_cons, List.map_append, natProd_append]
    rw [ih (a ++ b) h1.2 hab_nd hmem']
    simp only [List.map_append, natProd_append]
    rw [Nat.mul_left_comm]

theorem nodup_map_of_injOn {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun u hu v hv => hinj u (by simp [hu]) v (by simp [hv]))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have := hinj y (by simp [hy]) x (by simp) hfy
    subst this
    exact hnd.1 hy

/-- If `l1` is `Nodup` and every element of `l1` lies in `l2`, then `l1.length ≤ l2.length`. -/
theorem length_le_of_nodup_subset {α : Type} {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx2 : x ∈ l2 := hsub x (by simp)
    rcases List.append_of_mem hx2 with ⟨a, b, rfl⟩
    have hsub' : ∀ y ∈ xs, y ∈ a ++ b := by
      intro y hy
      have hy2 := hsub y (by simp [hy])
      simp only [List.mem_append, List.mem_cons] at hy2 ⊢
      rcases hy2 with ha | (rfl | hb)
      · exact Or.inl ha
      · exact absurd hy hnd.1
      · exact Or.inr hb
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

/-! ### Enumeration of finite functions `Fin n → β` with prescribed fiber lists -/

/-- Enumerates all functions `f : Fin n → β` such that `f i ∈ choices i` for `i < m`
    and `f i = default_f i` for `i ≥ m`. -/
def enumFuncsAux {n : Nat} {β : Type} (choices : Fin n → List β) (default_f : Fin n → β) :
    (m : Nat) → m ≤ n → List (Fin n → β)
  | 0, _ => [default_f]
  | m + 1, hm =>
    let prev := enumFuncsAux choices default_f m (by omega)
    let idx : Fin n := ⟨m, hm⟩
    (choices idx).flatMap (fun b =>
      prev.map (fun f => fun x => if x = idx then b else f x))

theorem enumFuncsAux_length {n : Nat} {β : Type} (choices : Fin n → List β)
    (default_f : Fin n → β) (m : Nat) (hm : m ≤ n) :
    (enumFuncsAux choices default_f m hm).length =
    natProd ((List.range m).map (fun i =>
      if hi : i < n then (choices ⟨i, hi⟩).length else 1)) := by
  induction m with
  | zero => simp [enumFuncsAux]
  | succ m ih =>
    simp only [enumFuncsAux, List.length_flatMap, List.range_succ, List.map_append,
      natProd_append, List.map_cons, List.map_nil, natProd_cons, natProd_nil, Nat.mul_one]
    have hmap : ((choices ⟨m, hm⟩).map (fun b =>
        ((enumFuncsAux choices default_f m (by omega)).map
          (fun f x => if x = ⟨m, hm⟩ then b else f x)).length)) =
        (choices ⟨m, hm⟩).map (fun _ => (enumFuncsAux choices default_f m (by omega)).length) := by
      apply List.map_congr_left
      intro b _
      simp
    have hsum : ∀ (l : List β) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
      intro l c
      induction l with
      | nil => simp
      | cons _ xs ihl => simp [ihl, Nat.succ_mul, Nat.add_comm]
    have hlt : m < n := by omega
    rw [hmap, hsum, ih (by omega)]; simp only [hlt, ↓reduceDIte]; rw [Nat.mul_comm]

theorem enumFuncsAux_mem {n : Nat} {β : Type} (choices : Fin n → List β)
    (default_f : Fin n → β) (m : Nat) (hm : m ≤ n) (f : Fin n → β) :
    f ∈ enumFuncsAux choices default_f m hm ↔
      (∀ i : Fin n, i.val < m → f i ∈ choices i) ∧
      (∀ i : Fin n, m ≤ i.val → f i = default_f i) := by
  induction m generalizing f with
  | zero =>
    simp only [enumFuncsAux, List.mem_singleton]
    constructor
    · intro hf; subst hf; exact ⟨fun i hi => by omega, fun _ _ => rfl⟩
    · intro ⟨_, h2⟩; funext i; exact h2 i (by omega)
  | succ m ih =>
    simp only [enumFuncsAux, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, hb, g, hg, rfl⟩
      rw [ih (by omega)] at hg
      constructor
      · intro i hi
        by_cases him : i.val = m
        · have heq : i = ⟨m, hm⟩ := Fin.ext him
          subst heq; simpa using hb
        · have hne : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
          simp only [hne, ↓reduceIte]
          exact hg.1 i (by omega)
      · intro i hi
        have hne : i ≠ ⟨m, hm⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte]
        exact hg.2 i (by omega)
    · intro ⟨h1, h2⟩
      let idx : Fin n := ⟨m, hm⟩
      let g : Fin n → β := fun x => if x = idx then default_f x else f x
      refine ⟨f idx, h1 idx (by simp [idx]), g, ?_, ?_⟩
      · rw [ih (by omega)]
        constructor
        · intro i hi
          have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
          simp only [g, hne, ↓reduceIte]
          exact h1 i (by omega)
        · intro i hi
          by_cases hix : i = idx
          · simp [g, hix]
          · simp only [g, hix, ↓reduceIte]
            have : m + 1 ≤ i.val := by
              have hne : i.val ≠ m := fun h => hix (Fin.ext h)
              omega
            exact h2 i this
      · funext x
        by_cases h : x = idx
        · subst h; simp [idx]
        · simp [g, idx, h]

theorem enumFuncsAux_nodup {n : Nat} {β : Type} (choices : Fin n → List β)
    (hch : ∀ i, (choices i).Nodup) (default_f : Fin n → β) (m : Nat) (hm : m ≤ n) :
    (enumFuncsAux choices default_f m hm).Nodup := by
  induction m with
  | zero => simp [enumFuncsAux]
  | succ m ih =>
    simp only [enumFuncsAux]
    have hprev := ih (by omega)
    let idx : Fin n := ⟨m, hm⟩
    have hnd_idx := hch idx
    -- Helper: flatMap over Nodup list with pairwise disjoint Nodup fibers is Nodup
    have hflat : ∀ (l : List β), l.Nodup →
        (l.flatMap (fun b => (enumFuncsAux choices default_f m (by omega)).map
          (fun f x => if x = idx then b else f x))).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons b bs ihb =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihb hl.2, ?_⟩
        · apply nodup_map_of_injOn hprev
          intro f1 hf1 f2 hf2 hfeq
          rw [enumFuncsAux_mem] at hf1 hf2
          funext x
          by_cases hxi : x = idx
          · subst hxi
            rw [hf1.2 idx (by simp [idx]), hf2.2 idx (by simp [idx])]
          · have hx := congrFun hfeq x
            simpa [hxi] using hx
        · intro f hf g hg hfg
          subst hfg
          rw [List.mem_map] at hf
          rw [List.mem_flatMap] at hg
          rcases hf with ⟨f1, _, rfl⟩
          rcases hg with ⟨b', hb', hmem_g⟩
          rw [List.mem_map] at hmem_g
          rcases hmem_g with ⟨g1, _, hge⟩
          have heval := congrFun hge idx
          simp at heval
          exact hl.1 (heval ▸ hb')
    exact hflat (choices idx) hnd_idx

/-- Complete duplicate-free list of all functions `Fin n → Fin n` (when `n ≥ 1`). -/
def allEndoFuncs (n : Nat) (hn : 1 ≤ n) : List (Fin n → Fin n) :=
  enumFuncsAux (fun _ => List.finRange n) (fun _ => ⟨0, hn⟩) n (Nat.le_refl n)

theorem allEndoFuncs_nodup (n : Nat) (hn : 1 ≤ n) : (allEndoFuncs n hn).Nodup :=
  enumFuncsAux_nodup _ (fun _ => List.nodup_finRange n) _ n (Nat.le_refl n)

theorem allEndoFuncs_mem (n : Nat) (hn : 1 ≤ n) (f : Fin n → Fin n) :
    f ∈ allEndoFuncs n hn := by
  unfold allEndoFuncs
  rw [enumFuncsAux_mem]
  exact ⟨fun i _ => List.mem_finRange (f i), fun i hi => absurd hi (Nat.not_le_of_lt i.isLt)⟩

/-- Complete duplicate-free list of all connected partitions of `G` (for `n ≥ 1`). -/
noncomputable def connPartitions {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) :
    List (Fin n → Fin n) :=
  (allEndoFuncs n hn).filter (fun rep => @decide (IsConnectedPartition G rep) (Classical.propDecidable _))

/-- The connected partition number `P(G)` of a graph `G` of order `n ≥ 1` (Vince 2017). -/
noncomputable def connPartCount {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) : Nat :=
  (connPartitions hn G).length

theorem mem_connPartitions {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n) (rep : Fin n → Fin n) :
    rep ∈ connPartitions hn G ↔ IsConnectedPartition G rep := by
  unfold connPartitions
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hd⟩
    exact @of_decide_eq_true _ (Classical.propDecidable _) hd
  · intro h
    exact ⟨allEndoFuncs_mem n hn rep, @decide_eq_true _ (Classical.propDecidable _) h⟩

/-- Any injective map from a `Nodup` list `L` into connected partitions of `G`
    yields `L.length ≤ P(G)`. -/
theorem card_le_connPartCount_of_inj {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph n)
    {α : Type} (L : List α) (hnd : L.Nodup) (ι : α → (Fin n → Fin n))
    (hinj : ∀ x ∈ L, ∀ y ∈ L, ι x = ι y → x = y)
    (hvalid : ∀ x ∈ L, IsConnectedPartition G (ι x)) :
    L.length ≤ connPartCount hn G := by
  have hmap_nd : (L.map ι).Nodup := nodup_map_of_injOn hnd hinj
  have hsub : ∀ rep ∈ L.map ι, rep ∈ connPartitions hn G := by
    intro rep hrep
    rw [List.mem_map] at hrep
    rcases hrep with ⟨x, hx, rfl⟩
    exact (mem_connPartitions hn G (ι x)).mpr (hvalid x hx)
  have hle := length_le_of_nodup_subset hmap_nd hsub
  simpa [connPartCount] using hle

end VinceConnectedPartitions
