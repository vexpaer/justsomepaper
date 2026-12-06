module
@[expose] public section

/-
  Pseudograph/Basic.lean

  Core definitions for finite simple graphs, finite pseudographs (allowing
  loops and parallel edges, with each loop contributing 2 to vertex degree),
  proper even factors (Czap 2026 Problem 5.1), proper odd factors (Czap 2026
  Problem 5.2), general parity (g, f)-factors, and 1-factors.
-/

namespace Pseudograph

/-! ## Finite Counting & Summation Helpers over `List.finRange` -/

/-- Count elements of `Fin N` satisfying a boolean predicate `p`. -/
def countFin {N : Nat} (p : Fin N → Bool) : Nat :=
  ((List.finRange N).filter p).length

/-- Sum of `f : Fin N → Nat` over all elements of `Fin N`. -/
def sumFin {N : Nat} (f : Fin N → Nat) : Nat :=
  ((List.finRange N).map f).sum

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp; omega

theorem sum_map_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp [hx, hxs]

theorem sum_map_ite_one {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]
    omega

theorem sumFin_add {N : Nat} (f g : Fin N → Nat) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  sum_map_add (List.finRange N) f g

theorem sumFin_le {N : Nat} (f g : Fin N → Nat) (h : ∀ x, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  sum_map_le (List.finRange N) f g (fun x _ => h x)

theorem sumFin_eq {N : Nat} (f g : Fin N → Nat) (h : ∀ x, f x = g x) :
    sumFin f = sumFin g :=
  sum_map_eq (List.finRange N) f g (fun x _ => h x)

theorem countFin_eq_sumFin {N : Nat} (p : Fin N → Bool) :
    countFin p = sumFin (fun x => if p x then 1 else 0) :=
  (sum_map_ite_one (List.finRange N) p).symm

theorem countFin_le_of_imp {N : Nat} (p q : Fin N → Bool)
    (h : ∀ x, p x = true → q x = true) :
    countFin p ≤ countFin q := by
  rw [countFin_eq_sumFin, countFin_eq_sumFin]
  apply sumFin_le
  intro x
  cases hp : p x
  · simp
  · simp [h x hp]

theorem countFin_add_not {N : Nat} (p : Fin N → Bool) :
    countFin p + countFin (fun x => !p x) = N := by
  rw [countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
  have h1 : sumFin (fun x : Fin N => (if p x then 1 else 0) + (if (!p x) then 1 else 0)) =
      sumFin (fun _ : Fin N => 1) := by
    apply sumFin_eq; intro x; cases p x <;> simp
  rw [h1]
  unfold sumFin
  have hlen : (List.finRange N).length = N := List.length_finRange
  have hsum1 : ∀ (l : List (Fin N)), (l.map (fun _ => 1)).sum = l.length := by
    intro l; induction l with
    | nil => simp
    | cons _ xs ih => simp [ih]; omega
  rw [hsum1, hlen]

theorem sumFin_swap {M N : Nat} (f : Fin M → Fin N → Nat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  unfold sumFin
  have h : ∀ (l1 : List (Fin M)) (l2 : List (Fin N)),
      (l1.map (fun i => (l2.map (fun j => f i j)).sum)).sum =
      (l2.map (fun j => (l1.map (fun i => f i j)).sum)).sum := by
    intro l1 l2
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction l2 with
      | nil => simp
      | cons _ ys ih2 => rw [List.map_cons, List.sum_cons, ← ih2]; rfl
    | cons x xs ih1 =>
      simp only [List.map_cons, List.sum_cons, ih1]
      rw [← sum_map_add]
  exact h (List.finRange M) (List.finRange N)

theorem sumFin_mod2 {N : Nat} (f g : Fin N → Nat) (h : ∀ x, f x % 2 = g x % 2) :
    sumFin f % 2 = sumFin g % 2 := by
  unfold sumFin
  have hl : ∀ (l : List (Fin N)), (l.map f).sum % 2 = (l.map g).sum % 2 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := h x
      omega
  exact hl (List.finRange N)

theorem countFin_le_of_inj {M N : Nat} (p : Fin M → Bool) (q : Fin N → Bool)
    (φ : Fin M → Fin N)
    (hmem : ∀ x, p x = true → q (φ x) = true)
    (hinj : ∀ x y, p x = true → p y = true → φ x = φ y → x = y) :
    countFin p ≤ countFin q := by
  unfold countFin
  have hnodup : ((List.finRange M).filter p).Nodup :=
    (List.nodup_finRange M).filter p
  have hmap_nodup : (((List.finRange M).filter p).map φ).Nodup := by
    have hnd_map : ∀ (l : List (Fin M)), l.Nodup → (∀ x ∈ l, p x = true) → (l.map φ).Nodup := by
      intro l hnd' hp'
      induction l with
      | nil => simp
      | cons a as ih =>
        have hnd_c := List.nodup_cons.mp hnd'
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_c.2 (fun z hz => hp' z (by simp [hz]))⟩
        intro hmem_m
        rcases List.mem_map.mp hmem_m with ⟨b, hb, hba⟩
        have heq := hinj b a (hp' b (by simp [hb])) (hp' a (by simp)) hba
        subst heq; exact hnd_c.1 hb
    exact hnd_map _ hnodup (fun x hx => (List.mem_filter.mp hx).2)
  have hsub : ∀ y ∈ (((List.finRange M).filter p).map φ), y ∈ (List.finRange N).filter q := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    simp only [List.mem_filter] at hx ⊢
    exact ⟨List.mem_finRange _, hmem x hx.2⟩
  -- Use standard sublist-free counting via `List.Sublist` or induction on `l1`:
  have haux : ∀ (l1 : List (Fin N)) (l2 : List (Fin N)),
      l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
    intro l1
    induction l1 with
    | nil => intro _ _ _; simp
    | cons a as ih =>
      intro l2 hnd hsub'
      have hnd_cons := List.nodup_cons.mp hnd
      have ha_mem : a ∈ l2 := hsub' a (by simp)
      have hsub_erase : ∀ z ∈ as, z ∈ l2.erase a := by
        intro z hz
        have hne : z ≠ a := fun h => hnd_cons.1 (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr (hsub' z (by simp [hz]))
      have hle_er := ih (l2.erase a) hnd_cons.2 hsub_erase
      have hlen_er : (l2.erase a).length + 1 = l2.length := by
        rw [List.length_erase_of_mem ha_mem]
        have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
        omega
      simp; omega
  have := haux (((List.finRange M).filter p).map φ) ((List.finRange N).filter q) hmap_nodup hsub
  simpa [List.length_map] using this

theorem countFin_eq_of_bij {M N : Nat} (p : Fin M → Bool) (q : Fin N → Bool)
    (φ : Fin M → Fin N) (ψ : Fin N → Fin M)
    (h1 : ∀ x, p x = true → q (φ x) = true ∧ ψ (φ x) = x)
    (h2 : ∀ y, q y = true → p (ψ y) = true ∧ φ (ψ y) = y) :
    countFin p = countFin q := by
  have hle1 : countFin p ≤ countFin q :=
    countFin_le_of_inj p q φ (fun x hx => (h1 x hx).1)
      (fun x y hx hy hxy => by rw [← (h1 x hx).2, ← (h1 y hy).2, hxy])
  have hle2 : countFin q ≤ countFin p :=
    countFin_le_of_inj q p ψ (fun y hy => (h2 y hy).1)
      (fun x y hx hy hxy => by rw [← (h2 x hx).2, ← (h2 y hy).2, hxy])
  omega

/-! ## Finite Simple Graphs and 1-Factors -/

/-- A finite simple graph on vertex set `Fin N`. -/
structure SimpleGraph (N : Nat) where
  adj : Fin N → Fin N → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- A 1-factor (perfect matching) of a simple graph `G` represented as a
    fixed-point-free adjacency-respecting involution `m : Fin N → Fin N`. -/
def IsOneFactor {N : Nat} (G : SimpleGraph N) (m : Fin N → Fin N) : Prop :=
  ∀ u : Fin N, m (m u) = u ∧ G.adj u (m u) = true

def HasOneFactor {N : Nat} (G : SimpleGraph N) : Prop :=
  ∃ m, IsOneFactor G m

theorem IsOneFactor.ne_self {N : Nat} {G : SimpleGraph N} {m : Fin N → Fin N}
    (hm : IsOneFactor G m) (u : Fin N) : m u ≠ u := by
  intro h
  have hadj := (hm u).2
  rw [h, G.loopless] at hadj
  cases hadj

theorem IsOneFactor.inj {N : Nat} {G : SimpleGraph N} {m : Fin N → Fin N}
    (hm : IsOneFactor G m) {u v : Fin N} (h : m u = m v) : u = v := by
  have := congrArg m h
  rw [(hm u).1, (hm v).1] at this
  exact this

/-! ## Finite Pseudographs (with Loops and Parallel Edges) -/

/-- A finite pseudograph on `V` vertices and `E` edges.
    Each edge `e : Fin E` has endpoints `u e` and `v e`; if `u e = v e`, `e` is
    a loop and contributes `2` to the degree of `u e`, matching Czap (2026). -/
structure Pseudograph (V E : Nat) where
  u : Fin E → Fin V
  v : Fin E → Fin V

/-- Incidence contribution of edge `e` to vertex `x` (`2` if `e` is a loop at `x`,
    `1` if `e` is a non-loop incident to `x`, `0` otherwise). -/
def Pseudograph.edgeContrib {V E : Nat} (G : Pseudograph V E) (x : Fin V) (e : Fin E) : Nat :=
  (if G.u e = x then 1 else 0) + (if G.v e = x then 1 else 0)

/-- Degree of vertex `x` in the pseudograph `G` (loops counted twice). -/
def Pseudograph.degG {V E : Nat} (G : Pseudograph V E) (x : Fin V) : Nat :=
  sumFin (G.edgeContrib x)

/-- Degree of vertex `x` in the spanning subgraph `H : Fin E → Bool` of `G`. -/
def Pseudograph.degH {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) (x : Fin V) : Nat :=
  sumFin (fun e => if H e then G.edgeContrib x e else 0)

theorem Pseudograph.degH_le_degG {V E : Nat} (G : Pseudograph V E)
    (H : Fin E → Bool) (x : Fin V) : G.degH H x ≤ G.degG x := by
  apply sumFin_le
  intro e
  cases H e <;> simp

/-- Handshaking identity for any spanning subgraph `H` of a pseudograph `G`:
    `∑_x deg_H(x) = 2 |E(H)|`. -/
theorem Pseudograph.sum_degH {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) :
    sumFin (G.degH H) = 2 * countFin H := by
  unfold degH
  rw [sumFin_swap, countFin_eq_sumFin]
  have h2 : 2 * sumFin (fun e => if H e then 1 else 0) =
      sumFin (fun e => if H e then 2 else 0) := by
    have := sumFin_add (fun e => if H e then 1 else 0) (fun e => if H e then 1 else 0)
    rw [show 2 * sumFin (fun e => if H e then 1 else 0) =
        sumFin (fun e => if H e then 1 else 0) + sumFin (fun e => if H e then 1 else 0) by omega]
    rw [← this]
    apply sumFin_eq; intro e; cases H e <;> simp
  rw [h2]
  apply sumFin_eq
  intro e
  cases H e
  · simp [sumFin]
    have h0 : ∀ (l : List (Fin V)), (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ xs ih => simp [ih]
    exact h0 (List.finRange V)
  · simp only [↓reduceIte, edgeContrib]
    rw [sumFin_add]
    have hsingle : ∀ a : Fin V, sumFin (fun x : Fin V => if a = x then 1 else 0) = 1 := by
      intro a
      have heq_f : sumFin (fun x : Fin V => if a = x then 1 else 0) =
          countFin (fun x : Fin V => decide (a = x)) := by
        rw [countFin_eq_sumFin]; apply sumFin_eq; intro x; by_cases h : a = x <;> simp [h]
      rw [heq_f]
      unfold countFin
      have hnd := List.nodup_finRange V
      have hmem := List.mem_finRange a
      have hfilt : ∀ (l : List (Fin V)), l.Nodup → a ∈ l →
          (l.filter (fun x => decide (a = x))).length = 1 := by
        intro l hnd' hmem'
        induction l with
        | nil => cases hmem'
        | cons b bs ih =>
          have hnd_c := List.nodup_cons.mp hnd'
          by_cases hab : a = b
          · subst hab
            simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
            have hnil : bs.filter (fun x => decide (a = x)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro z hz
              simp only [decide_eq_true_eq]
              intro hza; subst hza; exact hnd_c.1 hz
            rw [hnil]; rfl
          · have hmem_bs : a ∈ bs := by
              cases hmem' with
              | head => exact absurd rfl hab
              | tail _ h => exact h
            simp only [List.filter_cons, decide_eq_false hab, Bool.false_eq_true, ↓reduceIte]
            exact ih hnd_c.2 hmem_bs
      have h1 := hfilt (List.finRange V) hnd hmem
      simpa using h1
    rw [hsingle (G.u e), hsingle (G.v e)]

/-! ## Verbatim Factor Definitions (Czap 2026, Problems 5.1 & 5.2) -/

/-- An even factor `H` of a pseudograph `G` is a spanning subgraph in which every
    vertex has positive even degree (`deg_H(v) ≥ 2` and `deg_H(v)` even). -/
def IsEvenFactor {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) : Prop :=
  ∀ x : Fin V, 2 ≤ G.degH H x ∧ G.degH H x % 2 = 0

/-- **Czap (2026) Problem 5.1 target**: an even factor `H` with `deg_H(v) < deg_G(v)`
    for every vertex `v`. -/
def IsProperEvenFactor {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) : Prop :=
  IsEvenFactor G H ∧ ∀ x : Fin V, G.degH H x < G.degG x

/-- An odd factor `H` of a pseudograph `G` is a spanning subgraph in which every
    vertex has odd degree (`deg_H(v)` odd, hence `≥ 1`). -/
def IsOddFactor {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) : Prop :=
  ∀ x : Fin V, G.degH H x % 2 = 1

/-- **Czap (2026) Problem 5.2 target**: an odd factor `H` with `deg_H(v) < deg_G(v)`
    for every vertex `v`. -/
def IsProperOddFactor {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) : Prop :=
  IsOddFactor G H ∧ ∀ x : Fin V, G.degH H x < G.degG x

/-- General parity `(g, f)`-factor of a pseudograph `G`. -/
def IsParityFactor {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (H : Fin E → Bool) : Prop :=
  ∀ x : Fin V, g x ≤ G.degH H x ∧ G.degH H x ≤ f x ∧ G.degH H x % 2 = f x % 2

/-- Exact equivalence between proper even factors (Problem 5.1) and parity `(g, f)`-factors
    with `g(v) = 2` and `f(v) = 2 * ((deg_G(v) - 1) / 2)`. -/
theorem isProperEvenFactor_iff_parity {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) :
    IsProperEvenFactor G H ↔
    (∀ x : Fin V, 3 ≤ G.degG x) ∧
    IsParityFactor G (fun _ => 2) (fun x => 2 * ((G.degG x - 1) / 2)) H := by
  constructor
  · rintro ⟨heven, hlt⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have ⟨h2, _⟩ := heven x; have := hlt x; omega
    · have ⟨h2, hpar⟩ := heven x; have := hlt x; dsimp only; omega
  · rintro ⟨hmin, hpf⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have ⟨h1, _, hpar⟩ := hpf x; dsimp only at h1 hpar; omega
    · have ⟨_, h2, _⟩ := hpf x; dsimp only at h2; have := hmin x; omega

/-- Exact equivalence between proper odd factors (Problem 5.2) and parity `(g, f)`-factors
    with `g(v) = 1` and `f(v) = 2 * (deg_G(v) / 2) - 1`. -/
theorem isProperOddFactor_iff_parity {V E : Nat} (G : Pseudograph V E) (H : Fin E → Bool) :
    IsProperOddFactor G H ↔
    (∀ x : Fin V, 2 ≤ G.degG x) ∧
    IsParityFactor G (fun _ => 1) (fun x => 2 * (G.degG x / 2) - 1) H := by
  constructor
  · rintro ⟨hodd, hlt⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have h1 := hodd x; have := hlt x; omega
    · have h1 := hodd x; have := hlt x; dsimp only; omega
  · rintro ⟨hmin, hpf⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have ⟨_, _, hpar⟩ := hpf x; dsimp only at hpar; have := hmin x; omega
    · have ⟨_, h2, _⟩ := hpf x; dsimp only at h2; have := hmin x; omega

end Pseudograph
