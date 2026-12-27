/-
Conjecture384b.Basic: Core graph definitions, triangle counts, 2-domination, and
elementary counting lemmas over `Fin n` in pure Lean 4 (`Init`-only).
-/
namespace Conjecture384b
/-- A finite simple graph on `n` vertices `Fin n`. -/
structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false
namespace SGraph
/-- Predicate-based vertex counting on `Fin n`. -/
def countV (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p
theorem countV_le (n : Nat) (p : Fin n → Bool) : countV n p ≤ n := by
  unfold countV
  calc (List.finRange n).countP p ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange
theorem countV_mono {n : Nat} {p q : Fin n → Bool}
    (h : ∀ v, p v = true → q v = true) : countV n p ≤ countV n q := by
  unfold countV
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp <;> omega
    | true =>
      have hqx : q x = true := h x hp
      simp [hqx]
      omega
theorem countV_add_compl (n : Nat) (p : Fin n → Bool) :
    countV n p + countV n (fun v => !p v) = n := by
  unfold countV
  have hlen : (List.finRange n).length = n := List.length_finRange
  suffices ∀ l : List (Fin n), l.countP p + l.countP (fun v => !p v) = l.length by
    rw [this (List.finRange n), hlen]
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem countV_split (n : Nat) (p q : Fin n → Bool) :
    countV n p = countV n (fun v => p v && q v) + countV n (fun v => p v && !q v) := by
  unfold countV
  suffices ∀ l : List (Fin n),
      l.countP p = l.countP (fun v => p v && q v) + l.countP (fun v => p v && !q v) from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega
theorem countV_pos_of_exists {n : Nat} {p : Fin n → Bool} (h : ∃ v, p v = true) :
    0 < countV n p := by
  unfold countV
  obtain ⟨v, hv⟩ := h
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  rw [List.countP_pos_iff]
  exact ⟨v, hmem, hv⟩
theorem exists_of_countV_pos {n : Nat} {p : Fin n → Bool} (h : 0 < countV n p) :
    ∃ v, p v = true := by
  unfold countV at h
  rw [List.countP_pos_iff] at h
  obtain ⟨v, _, hv⟩ := h
  exact ⟨v, hv⟩
/-- Sum of `f` over `Fin n`. -/
def sumV (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum
theorem sumV_le_sumV {n : Nat} {f g : Fin n → Nat} (h : ∀ v, f v ≤ g v) :
    sumV n f ≤ sumV n g := by
  unfold sumV
  suffices ∀ l : List (Fin n), (l.map f).sum ≤ (l.map g).sum from this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x
    omega
theorem sumV_bool_eq_countV (n : Nat) (p : Fin n → Bool) :
    sumV n (fun v => if p v then 1 else 0) = countV n p := by
  unfold sumV countV
  suffices ∀ l : List (Fin n),
      (l.map (fun v => if p v then 1 else 0)).sum = l.countP p from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    cases p x <;> simp <;> omega
theorem countV_le_one_of_unique {n : Nat} {p : Fin n → Bool}
    (h : ∀ u v, p u = true → p v = true → u = v) : countV n p ≤ 1 := by
  unfold countV
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup →
      (∀ u v, u ∈ l → v ∈ l → p u = true → p v = true → u = v) →
      l.countP p ≤ 1 from
    this (List.finRange n) hnd (fun u v _ _ hu hv => h u v hu hv)
  intro l hnd hu
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    cases hpx : p x with
    | false =>
      simp
      exact ih hnd.2 (fun u v hum hvm => hu u v (List.mem_cons_of_mem x hum) (List.mem_cons_of_mem x hvm))
    | true =>
      have hzero : xs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hym hpy
        have heq := hu x y (List.mem_cons_self) (List.mem_cons_of_mem x hym) hpx hpy
        subst heq
        exact hnd.1 hym
      simp [hzero]
/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SGraph n) (v : Fin n) : Nat :=
  countV n (fun u => G.adj v u)
/-- Number of neighbors of `v` in `S`. -/
def degIn {n : Nat} (G : SGraph n) (v : Fin n) (S : Fin n → Bool) : Nat :=
  countV n (fun u => G.adj v u && S u)
theorem deg_split {n : Nat} (G : SGraph n) (v : Fin n) (S : Fin n → Bool) :
    G.deg v = G.degIn v S + G.degIn v (fun u => !S u) := by
  unfold deg degIn
  exact countV_split n (fun u => G.adj v u) S
/-- Number of triangles containing `v`. -/
def triCount {n : Nat} (G : SGraph n) (v : Fin n) : Nat :=
  sumV n (fun u => countV n (fun w => decide (u.val < w.val) && G.adj v u && G.adj v w && G.adj u w))
/-- Reachability in at most `k` steps. -/
def WalkLe {n : Nat} (G : SGraph n) : Nat → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => u = v ∨ ∃ w, G.adj u w = true ∧ WalkLe G k w v
/-- Connectedness of `G`. -/
def Connected {n : Nat} (G : SGraph n) : Prop :=
  ∀ u v : Fin n, ∃ k, G.WalkLe k u v
/-- `D : Fin n → Bool` is a 2-dominating set of `G`. -/
def IsTwoDom {n : Nat} (G : SGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D v = false → 2 ≤ G.degIn v D
/-- Upper bound `gamma2(G) ≤ m` witnessed by an explicit 2-dominating set of size ≤ m. -/
def Gamma2Le {n : Nat} (G : SGraph n) (m : Nat) : Prop :=
  ∃ D : Fin n → Bool, G.IsTwoDom D ∧ countV n D ≤ m
/-- Number of distinct triangle counts `|{triCount G v : v ∈ Fin n}|`,
    computed as the number of `k < n * n` hit by `triCount G`. -/
def numDistinctTri {n : Nat} (G : SGraph n) : Nat :=
  countV (n * n) (fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val)))
end SGraph
end Conjecture384b