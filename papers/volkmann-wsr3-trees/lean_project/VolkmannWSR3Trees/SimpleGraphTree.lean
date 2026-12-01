import VolkmannWSR3Trees.RootedTree

/-!
# Finite Undirected Trees (`SimpleGraph n`) and Bridge to `LTree`

We formalize standard finite simple undirected graphs on `Fin n`, define
weak signed Roman 3-dominating functions (WSR3DF) and signed Roman 3-dominating
functions (SR3DF), define trees as connected acyclic graphs, and prove the
exact rooting bridge to `LTree`, establishing Volkmann's Conjecture (2021):
  `∀ G : SimpleGraph n, n ≥ 2 → IsTree G → IsWSR3DF G f → 5 * graphWeight f ≥ 4 * n + 7`.
-/

namespace VolkmannWSR3

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false

/-- Sum of an integer function over a list. -/
def sumInt {α : Type} (g : α → Int) : List α → Int
  | [] => 0
  | x :: xs => g x + sumInt g xs

theorem sumInt_append {α : Type} (g : α → Int) (l₁ l₂ : List α) :
    sumInt g (l₁ ++ l₂) = sumInt g l₁ + sumInt g l₂ := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih]; omega

theorem sumInt_erase {α : Type} [BEq α] [LawfulBEq α] (g : α → Int) {x : α} {l : List α}
    (hx : x ∈ l) : g x + sumInt g (l.erase x) = sumInt g l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase, sumInt]
    · have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, sumInt]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hxy
        · exact h
      have := ih hx'
      omega

theorem nodup_length_le_of_subset {α : Type} [BEq α] [LawfulBEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hyx).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hlen_ih := ih hnd.2 hsub'
    have herase : (l₂.erase x).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

theorem nodup_fin_length_le {n : Nat} {l : List (Fin n)} (hnd : l.Nodup) : l.length ≤ n := by
  have h := nodup_length_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa [List.length_finRange] using h

theorem nodup_equiv_length_and_sum {α : Type} [BEq α] [LawfulBEq α] (g : α → Int)
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length ∧ sumInt g l₁ = sumInt g l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [sumInt]
    | cons y ys =>
      have hy : y ∈ ([] : List α) := (heq y).mpr (List.mem_cons_self ..)
      cases hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd₁
    have hx₂ : x ∈ l₂ := (heq x).mp (List.mem_cons_self ..)
    have hnd₂' : (l₂.erase x).Nodup := hnd₂.erase x
    have heq' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      constructor
      · intro hy
        have hyx : y ≠ x := fun h => hnd₁.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr ((heq y).mp (List.mem_cons_of_mem x hy))
      · intro hy
        by_cases hyx : y = x
        · subst hyx
          exact absurd hy (List.Nodup.not_mem_erase hnd₂)
        · have hy₂ : y ∈ l₂ := (List.mem_erase_of_ne hyx).mp hy
          rcases List.mem_cons.mp ((heq y).mpr hy₂) with rfl | h
          · exact absurd rfl hyx
          · exact h
    rcases ih hnd₁.2 hnd₂' heq' with ⟨hlen, hsum⟩
    have herase_len : (l₂.erase x).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hx₂]
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx₂
      omega
    have herase_sum := sumInt_erase g hx₂
    constructor
    · simp only [List.length_cons]; omega
    · simp only [sumInt]; omega

theorem nodup_reverse_of {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.reverse_cons, List.nodup_append]
    refine ⟨ih h.2, by simp, ?_⟩
    intro a ha b hb heq
    rcases List.mem_singleton.mp hb with rfl
    subst heq
    exact h.1 (List.mem_reverse.mp ha)

/-- Open neighborhood of `v` as a list of vertices in `Fin n`. -/
def neighbors {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun u => G.adj v u)

/-- Closed neighborhood sum `f(N[v]) = f(v) + ∑_{u ∈ N(v)} f(u)`. -/
def closedNbrSum {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) (v : Fin n) : Int :=
  (f v).val + sumInt (fun u => (f u).val) (neighbors G v)

/-- Total weight `ω(f) = ∑_{v ∈ V(G)} f(v)`. -/
def graphWeight {n : Nat} (f : Fin n → Label) : Int :=
  sumInt (fun v => (f v).val) (List.finRange n)

/-- A weak signed Roman 3-dominating function (WSR3DF) on `G`. -/
def IsWSR3DF {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) : Prop :=
  ∀ v : Fin n, closedNbrSum G f v ≥ 3

/-- A signed Roman 3-dominating function (SR3DF) on `G`:
    a WSR3DF in which every vertex labeled `-1` has a neighbor labeled `2`. -/
def IsSR3DF {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) : Prop :=
  IsWSR3DF G f ∧ ∀ v : Fin n, f v = .neg → ∃ u : Fin n, G.adj v u = true ∧ f u = .two

/-- Consecutive vertices in a list are adjacent in `G`. -/
def IsEdgeChain {n : Nat} (G : SimpleGraph n) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => G.adj u v = true ∧ IsEdgeChain G (v :: rest)

/-- A walk from `u` to `v` in `G`. -/
def IsWalk {n : Nat} (G : SimpleGraph n) (u v : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ IsEdgeChain G p

/-- A simple path from `u` to `v` in `G` (no repeated vertices). -/
def IsSimplePath {n : Nat} (G : SimpleGraph n) (u v : Fin n) (p : List (Fin n)) : Prop :=
  p.Nodup ∧ IsWalk G u v p

/-- A simple cycle of length `≥ 3` in `G`. -/
def IsSimpleCycle {n : Nat} (G : SimpleGraph n) (p : List (Fin n)) : Prop :=
  p.length ≥ 3 ∧ p.Nodup ∧ IsEdgeChain G p ∧
    ∃ u v, p.head? = some u ∧ p.getLast? = some v ∧ G.adj v u = true

/-- Connectivity of `G`. -/
def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∃ p, IsWalk G u v p

/-- Acyclicity of `G`: no simple cycle of length `≥ 3`. -/
def Acyclic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ p, ¬ IsSimpleCycle G p

/-- Standard graph-theoretic definition of a finite tree: connected and acyclic. -/
def IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  Connected G ∧ Acyclic G

/-! ### Edge-chain and path lemmas -/

theorem isEdgeChain_tail {n : Nat} {G : SimpleGraph n} {x : Fin n} {xs : List (Fin n)}
    (h : IsEdgeChain G (x :: xs)) : IsEdgeChain G xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

theorem isEdgeChain_append {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)} {a b : Fin n}
    (hp : IsEdgeChain G p) (hq : IsEdgeChain G q)
    (hlast : p.getLast? = some a) (hhead : q.head? = some b) (hadj : G.adj a b = true) :
    IsEdgeChain G (p ++ q) := by
  induction p with
  | nil => simp at hlast
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp at hlast
      subst hlast
      cases q with
      | nil => simp at hhead
      | cons y ys =>
        simp at hhead
        subst hhead
        exact ⟨hadj, hq⟩
    | cons y ys =>
      simp only [List.cons_append]
      refine ⟨hp.1, ih hp.2 ?_⟩
      simpa using hlast

theorem isEdgeChain_reverse {n : Nat} {G : SimpleGraph n} {p : List (Fin n)}
    (hp : IsEdgeChain G p) : IsEdgeChain G p.reverse := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => simp [IsEdgeChain]
    | cons y ys =>
      have h1 : IsEdgeChain G (y :: ys).reverse := ih hp.2
      have hlast : (y :: ys).reverse.getLast? = some y := by
        simp [List.getLast?_reverse]
      rw [List.reverse_cons]
      exact isEdgeChain_append h1 (by simp [IsEdgeChain]) hlast rfl (by rw [G.symm]; exact hp.1)

theorem isEdgeChain_left {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)}
    (h : IsEdgeChain G (p ++ q)) : IsEdgeChain G p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem isEdgeChain_right {n : Nat} {G : SimpleGraph n} {p q : List (Fin n)}
    (h : IsEdgeChain G (p ++ q)) : IsEdgeChain G q := by
  induction p with
  | nil => simpa using h
  | cons x xs ih => exact ih (isEdgeChain_tail h)

theorem getLast?_append_cons {α : Type} (l₁ : List α) (x : α) (l₂ : List α) :
    (l₁ ++ x :: l₂).getLast? = (x :: l₂).getLast? := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp [List.getLast?]
    | cons b bs => simpa [List.getLast?] using ih

theorem find_dup_split {α : Type} {p : List α} (hnd : ¬ p.Nodup) :
    ∃ x p₁ p₂ p₃, p = p₁ ++ x :: p₂ ++ x :: p₃ := by
  induction p with
  | nil => exact absurd List.nodup_nil hnd
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : a ∈ as
    · rcases List.append_of_mem ha with ⟨s₁, s₂, rfl⟩
      exact ⟨a, [], s₁, s₂, by simp⟩
    · have hnd' : ¬ as.Nodup := fun h => hnd ⟨ha, h⟩
      rcases ih hnd' with ⟨x, p₁, p₂, p₃, rfl⟩
      exact ⟨x, a :: p₁, p₂, p₃, by simp⟩

/-- Every walk from `u` to `v` can be shortened to a simple (`Nodup`) path from `u` to `v`. -/
theorem walk_to_simplePath {n : Nat} {G : SimpleGraph n} {u v : Fin n} {p : List (Fin n)}
    (hw : IsWalk G u v p) : ∃ q, IsSimplePath G u v q := by
  suffices h : ∀ k (p : List (Fin n)), p.length ≤ k → IsWalk G u v p → ∃ q, IsSimplePath G u v q by
    exact h p.length p (Nat.le_refl _) hw
  intro k
  induction k with
  | zero =>
    intro p hlen hw
    cases p with
    | nil => simp [IsWalk] at hw
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hlen hw
    by_cases hnd : p.Nodup
    · exact ⟨p, hnd, hw⟩
    · rcases find_dup_split hnd with ⟨x, p₁, p₂, p₃, rfl⟩
      let p' := p₁ ++ x :: p₃
      have hlen' : p'.length ≤ k := by
        simp only [p', List.length_append, List.length_cons] at hlen ⊢
        omega
      have hhead' : p'.head? = some u := by
        cases p₁ with
        | nil => simpa [p'] using hw.1
        | cons a as => simpa [p'] using hw.1
      have hlast' : p'.getLast? = some v := by
        have h1 : (p₁ ++ x :: p₂ ++ x :: p₃).getLast? = (x :: p₃).getLast? := by
          simpa [List.append_assoc] using getLast?_append_cons (p₁ ++ x :: p₂) x p₃
        have h2 : (p₁ ++ x :: p₃).getLast? = (x :: p₃).getLast? :=
          getLast?_append_cons p₁ x p₃
        rw [h2, ← h1]
        exact hw.2.1
      have hchain' : IsEdgeChain G p' := by
        have hc := hw.2.2
        have hleft : IsEdgeChain G (p₁ ++ [x]) := by
          have heq : p₁ ++ x :: p₂ ++ x :: p₃ = (p₁ ++ [x]) ++ (p₂ ++ x :: p₃) := by
            simp [List.append_assoc]
          rw [heq] at hc
          exact isEdgeChain_left hc
        have hright : IsEdgeChain G (x :: p₃) := by
          have heq : p₁ ++ x :: p₂ ++ x :: p₃ = (p₁ ++ x :: p₂) ++ (x :: p₃) := by
            simp [List.append_assoc]
          rw [heq] at hc
          exact isEdgeChain_right hc
        cases p₁ with
        | nil => simpa [p'] using hright
        | cons a as =>
          cases p₃ with
          | nil => simpa [p'] using hleft
          | cons y ys =>
            have hx_adj : G.adj x y = true := hright.1
            have hlast_l : (a :: as ++ [x]).getLast? = some x := by
              simpa [List.cons_append] using getLast?_append_cons (a :: as) x []
            have := isEdgeChain_append hleft (isEdgeChain_tail hright) hlast_l rfl hx_adj
            simpa [p', List.append_assoc] using this
      exact ih p' hlen' ⟨hhead', hlast', hchain'⟩

/-- Find the first element of `p₁` that also belongs to `p₂`. -/
theorem first_intersection {α : Type} [DecidableEq α] {p₁ p₂ : List α}
    (hex : ∃ x, x ∈ p₁ ∧ x ∈ p₂) :
    ∃ z a₁ b₁, p₁ = a₁ ++ z :: b₁ ∧ z ∈ p₂ ∧ (∀ y ∈ a₁, y ∉ p₂) := by
  induction p₁ with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons h t ih =>
    by_cases hh : h ∈ p₂
    · exact ⟨h, [], t, rfl, hh, by simp⟩
    · have hex' : ∃ x, x ∈ t ∧ x ∈ p₂ := by
        rcases hex with ⟨x, hx₁, hx₂⟩
        rcases List.mem_cons.mp hx₁ with rfl | ht
        · exact absurd hx₂ hh
        · exact ⟨x, ht, hx₂⟩
      rcases ih hex' with ⟨z, a₁, b₁, rfl, hz, hdisj⟩
      refine ⟨z, h :: a₁, b₁, rfl, hz, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hh
      · exact hdisj y hy'

/-- In an acyclic graph, two distinct neighbors `w₁ ≠ w₂` of `u` cannot both have simple paths
    avoiding `u` to a common vertex `x`. -/
theorem acyclic_disjoint_branches {n : Nat} {G : SimpleGraph n} (hA : Acyclic G)
    {u w₁ w₂ x : Fin n} (hne : w₁ ≠ w₂)
    (hadj₁ : G.adj u w₁ = true) (hadj₂ : G.adj u w₂ = true)
    {p₁ p₂ : List (Fin n)}
    (hp₁ : IsSimplePath G w₁ x p₁) (hu₁ : u ∉ p₁)
    (hp₂ : IsSimplePath G w₂ x p₂) (hu₂ : u ∉ p₂) : False := by
  have hx₁ : x ∈ p₁ := List.mem_of_getLast? hp₁.2.2.1
  have hx₂ : x ∈ p₂ := List.mem_of_getLast? hp₂.2.2.1
  rcases first_intersection ⟨x, hx₁, hx₂⟩ with ⟨z, a₁, b₁, hp₁_eq, hz₂, hdisj⟩
  rcases List.append_of_mem hz₂ with ⟨a₂, b₂, hp₂_eq⟩
  let C : List (Fin n) := u :: (a₁ ++ z :: a₂.reverse)
  have hlen3 : C.length ≥ 3 := by
    cases a₁ with
    | cons _ _ => simp [C]; omega
    | nil =>
      cases a₂ with
      | cons _ _ => simp [C]
      | nil =>
        have hw₁ : w₁ = z := by
          have h := hp₁.2.1
          rw [hp₁_eq] at h
          simpa using h.symm
        have hw₂ : w₂ = z := by
          have h := hp₂.2.1
          rw [hp₂_eq] at h
          simpa using h.symm
        exact absurd (hw₁.trans hw₂.symm) hne
  have hnd₁ : (a₁ ++ [z]).Nodup := by
    have h := hp₁.1
    rw [hp₁_eq] at h
    have heq : a₁ ++ z :: b₁ = (a₁ ++ [z]) ++ b₁ := by simp [List.append_assoc]
    rw [heq, List.nodup_append] at h
    exact h.1
  have hnd₂ : (a₂ ++ [z]).Nodup := by
    have h := hp₂.1
    rw [hp₂_eq] at h
    have heq : a₂ ++ z :: b₂ = (a₂ ++ [z]) ++ b₂ := by simp [List.append_assoc]
    rw [heq, List.nodup_append] at h
    exact h.1
  have hnd_a₂ : a₂.Nodup := (List.nodup_append.mp hnd₂).1
  have hz_notin_a₂ : z ∉ a₂ := by
    have h := (List.nodup_append.mp hnd₂).2.2
    intro hz
    exact h z hz z (List.mem_cons_self ..) rfl
  have hnd_C : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro huC
      rcases List.mem_append.mp huC with hua₁ | huz
      · exact hu₁ (hp₁_eq ▸ List.mem_append_left _ hua₁)
      · rcases List.mem_cons.mp huz with rfl | hua₂
        · exact hu₁ (hp₁_eq ▸ List.mem_append_right _ (List.mem_cons_self ..))
        · exact hu₂ (hp₂_eq ▸ List.mem_append_left _ (List.mem_reverse.mp hua₂))
    · have h1 : (a₁ ++ [z] ++ a₂.reverse).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd₁, nodup_reverse_of hnd_a₂, ?_⟩
        intro y hy₁ y' hy₂ heq
        subst heq
        have hy₂' : y ∈ a₂ := List.mem_reverse.mp hy₂
        rcases List.mem_append.mp hy₁ with hya₁ | hyz
        · exact hdisj y hya₁ (hp₂_eq ▸ List.mem_append_left _ hy₂')
        · rcases List.mem_singleton.mp hyz with rfl
          exact hz_notin_a₂ hy₂'
      simpa [List.append_assoc] using h1
  have hchain₁ : IsEdgeChain G (a₁ ++ [z]) := by
    have h := hp₁.2.2.2
    rw [hp₁_eq] at h
    have heq : a₁ ++ z :: b₁ = (a₁ ++ [z]) ++ b₁ := by simp [List.append_assoc]
    rw [heq] at h
    exact isEdgeChain_left h
  have hchain₂ : IsEdgeChain G (a₂ ++ [z]) := by
    have h := hp₂.2.2.2
    rw [hp₂_eq] at h
    have heq : a₂ ++ z :: b₂ = (a₂ ++ [z]) ++ b₂ := by simp [List.append_assoc]
    rw [heq] at h
    exact isEdgeChain_left h
  have hchain₂_rev : IsEdgeChain G (z :: a₂.reverse) := by
    have h := isEdgeChain_reverse hchain₂
    simpa [List.reverse_append] using h
  have hchain_mid : IsEdgeChain G (a₁ ++ z :: a₂.reverse) := by
    cases a₁ with
    | nil => simpa using hchain₂_rev
    | cons y ys =>
      have hlast : (y :: ys ++ [z]).getLast? = some z := by
        simpa [List.cons_append] using getLast?_append_cons (y :: ys) z []
      cases ha₂_rev : a₂.reverse with
      | nil => simpa [ha₂_rev] using hchain₁
      | cons r rs =>
        rw [ha₂_rev] at hchain₂_rev
        have hadj_zr : G.adj z r = true := hchain₂_rev.1
        have := isEdgeChain_append hchain₁ (isEdgeChain_tail hchain₂_rev) hlast rfl hadj_zr
        simpa [List.append_assoc] using this
  have hhead_mid : (a₁ ++ z :: a₂.reverse).head? = some w₁ := by
    have h := hp₁.2.1
    rw [hp₁_eq] at h
    cases a₁ with
    | nil => simpa using h
    | cons y ys => simpa using h
  have hchain_C : IsEdgeChain G C := by
    cases hm : a₁ ++ z :: a₂.reverse with
    | nil =>
      rw [hm] at hhead_mid
      simp at hhead_mid
    | cons y ys =>
      rw [hm] at hhead_mid hchain_mid
      simp at hhead_mid
      subst hhead_mid
      show IsEdgeChain G (u :: (a₁ ++ z :: a₂.reverse))
      rw [hm]
      exact ⟨hadj₁, hchain_mid⟩
  have hlast_C : C.getLast? = some w₂ := by
    have h := hp₂.2.1
    rw [hp₂_eq] at h
    have hlast_zrev : (z :: a₂.reverse).getLast? = some w₂ := by
      cases a₂ with
      | nil => simpa using h
      | cons y ys =>
        simp at h
        subst h
        simp [List.reverse_cons]
        simpa using getLast?_append_cons (z :: ys.reverse) y []
    have heqC : C = (u :: a₁) ++ (z :: a₂.reverse) := rfl
    rw [heqC, getLast?_append_cons]
    exact hlast_zrev
  exact hA C ⟨hlen3, hnd_C, hchain_C, u, w₂, rfl, hlast_C, by rw [G.symm]; exact hadj₂⟩

/-! ### Fuel-bounded DFS rooting of a finite tree into `LTree` -/

/-- Children of `u` when traversing away from optional parent `par`. -/
def childrenOf {n : Nat} (G : SimpleGraph n) (u : Fin n) (par : Option (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => G.adj u w && (par != some w))

/-- Build a labeled rooted tree `LTree` by DFS with depth budget `fuel`. -/
def buildLTree {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) :
    Nat → Fin n → Option (Fin n) → LTree
  | 0, u, _ => LTree.node (f u) []
  | fuel + 1, u, par =>
      LTree.node (f u) ((childrenOf G u par).map (fun w => buildLTree G f fuel w (some u)))

/-- Collect the list of vertices visited by `buildLTree`. -/
def collectVerts {n : Nat} (G : SimpleGraph n) :
    Nat → Fin n → Option (Fin n) → List (Fin n)
  | 0, u, _ => [u]
  | fuel + 1, u, par =>
      u :: ((childrenOf G u par).flatMap (fun w => collectVerts G fuel w (some u)))

theorem buildLTree_rootLabel {n : Nat} (G : SimpleGraph n) (f : Fin n → Label)
    (fuel : Nat) (u : Fin n) (par : Option (Fin n)) :
    (buildLTree G f fuel u par).rootLabel = f u := by
  cases fuel <;> rfl

theorem buildLTree_size_eq_collect {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) :
    ∀ fuel u par, (buildLTree G f fuel u par).size = (collectVerts G fuel u par).length := by
  intro fuel
  induction fuel with
  | zero => intro u par; simp [buildLTree, collectVerts, LTree.size, LTree.sizeList]
  | succ fuel ih =>
    intro u par
    simp only [buildLTree, collectVerts, LTree.size, List.length_cons]
    suffices h : ∀ (ws : List (Fin n)),
        LTree.sizeList (ws.map (fun w => buildLTree G f fuel w (some u))) =
        (ws.flatMap (fun w => collectVerts G fuel w (some u))).length by
      rw [h]; omega
    intro ws
    induction ws with
    | nil => simp [LTree.sizeList]
    | cons w rest ihr =>
      simp only [List.map_cons, LTree.sizeList, List.flatMap_cons, List.length_append, ih, ihr]

theorem buildLTree_weight_eq_collect {n : Nat} (G : SimpleGraph n) (f : Fin n → Label) :
    ∀ fuel u par,
      (buildLTree G f fuel u par).weight = sumInt (fun v => (f v).val) (collectVerts G fuel u par) := by
  intro fuel
  induction fuel with
  | zero => intro u par; simp [buildLTree, collectVerts, LTree.weight, LTree.weightList, sumInt]
  | succ fuel ih =>
    intro u par
    simp only [buildLTree, collectVerts, LTree.weight, sumInt]
    suffices h : ∀ (ws : List (Fin n)),
        LTree.weightList (ws.map (fun w => buildLTree G f fuel w (some u))) =
        sumInt (fun v => (f v).val) (ws.flatMap (fun w => collectVerts G fuel w (some u))) by
      rw [h]
    intro ws
    induction ws with
    | nil => simp [LTree.weightList, sumInt]
    | cons w rest ihr =>
      simp only [List.map_cons, LTree.weightList, List.flatMap_cons, sumInt_append, ih, ihr]

theorem mem_childrenOf {n : Nat} {G : SimpleGraph n} {u w : Fin n} {par : Option (Fin n)} :
    w ∈ childrenOf G u par ↔ G.adj u w = true ∧ par ≠ some w := by
  simp [childrenOf, List.mem_filter, List.mem_finRange, Bool.and_eq_true]

theorem childrenOf_nodup {n : Nat} (G : SimpleGraph n) (u : Fin n) (par : Option (Fin n)) :
    (childrenOf G u par).Nodup :=
  (List.nodup_finRange n).filter _

/-- Every vertex in `collectVerts G fuel u par` is reachable from `u` by a simple path
    not passing through `par` (when `G` is acyclic and `par` is adjacent to `u`). -/
theorem mem_collectVerts_to_simplePath {n : Nat} {G : SimpleGraph n} (hA : Acyclic G) :
    ∀ fuel u par x,
      (∀ pv, par = some pv → G.adj pv u = true) →
      x ∈ collectVerts G fuel u par →
      ∃ p, IsSimplePath G u x p ∧ (∀ pv, par = some pv → pv ∉ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u par x hpar hx
    simp [collectVerts] at hx
    rcases hx with rfl
    refine ⟨[x], ⟨by simp, rfl, rfl, trivial⟩, ?_⟩
    intro pv hpv hmem
    rcases List.mem_singleton.mp hmem with rfl
    have hadj := hpar pv hpv
    rw [G.irrefl] at hadj
    cases hadj
  | succ fuel ih =>
    intro u par x hpar hx
    simp only [collectVerts, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨w, hw, hx_w⟩
    · refine ⟨[x], ⟨by simp, rfl, rfl, trivial⟩, ?_⟩
      intro pv hpv hmem
      rcases List.mem_singleton.mp hmem with rfl
      have hadj := hpar pv hpv
      rw [G.irrefl] at hadj
      cases hadj
    · have ⟨hadj_uw, hne_par⟩ := mem_childrenOf.mp hw
      have hpar_w : ∀ pv, some u = some pv → G.adj pv w = true := by
        intro pv h; injection h with h; subst h; exact hadj_uw
      rcases ih w (some u) x hpar_w hx_w with ⟨q, hq, hu_notin_q⟩
      have hu_q : u ∉ q := hu_notin_q u rfl
      have hnd : (u :: q).Nodup := List.nodup_cons.mpr ⟨hu_q, hq.1⟩
      have hchain : IsEdgeChain G (u :: q) := by
        cases q with
        | nil => simp [IsSimplePath, IsWalk] at hq
        | cons y ys =>
          have hy : y = w := by simpa using hq.2.1
          subst hy
          exact ⟨hadj_uw, hq.2.2.2⟩
      have hlast : (u :: q).getLast? = some x := by
        cases q with
        | nil => simp [IsSimplePath, IsWalk] at hq
        | cons y ys => simpa using hq.2.2.1
      refine ⟨u :: q, ⟨hnd, rfl, hlast, hchain⟩, ?_⟩
      intro pv hpv hmem
      have hadj_pvu : G.adj pv u = true := hpar pv hpv
      rcases List.mem_cons.mp hmem with rfl | hpv_q
      · rw [G.irrefl] at hadj_pvu; cases hadj_pvu
      · have hpv_ne_w : pv ≠ w := fun h => hne_par (hpv.trans (congrArg some h))
        rcases List.append_of_mem hpv_q with ⟨q₁, q₂, hq_eq⟩
        have hq₁_path : IsSimplePath G w pv (q₁ ++ [pv]) := by
          have heq : q = (q₁ ++ [pv]) ++ q₂ := by simpa [List.append_assoc] using hq_eq
          have hnd₁ : (q₁ ++ [pv]).Nodup := (List.nodup_append.mp (heq ▸ hq.1)).1
          have hhead₁ : (q₁ ++ [pv]).head? = some w := by
            have hh := hq.2.1
            rw [hq_eq] at hh
            cases q₁ with
            | nil => simpa using hh
            | cons a as => simpa using hh
          have hlast₁ : (q₁ ++ [pv]).getLast? = some pv :=
            getLast?_append_cons q₁ pv []
          have hchain₁ : IsEdgeChain G (q₁ ++ [pv]) := isEdgeChain_left (heq ▸ hq.2.2.2)
          exact ⟨hnd₁, hhead₁, hlast₁, hchain₁⟩
        have hu_notin_q₁ : u ∉ q₁ ++ [pv] := by
          intro h
          have heq : q = (q₁ ++ [pv]) ++ q₂ := by simpa [List.append_assoc] using hq_eq
          exact hu_q (heq ▸ List.mem_append_left _ h)
        have hpv_path : IsSimplePath G pv pv [pv] := ⟨by simp, rfl, rfl, trivial⟩
        have hu_notin_pv : u ∉ [pv] := by
          intro h
          rcases List.mem_singleton.mp h with rfl
          rw [G.irrefl] at hadj_pvu; cases hadj_pvu
        exact acyclic_disjoint_branches hA hpv_ne_w.symm hadj_uw (by rw [G.symm]; exact hadj_pvu)
          hq₁_path hu_notin_q₁ hpv_path hu_notin_pv

/-- Conversely, every vertex reachable by a simple path of length `≤ fuel + 1` avoiding `par`
    belongs to `collectVerts G fuel u par`. -/
theorem simplePath_to_mem_collectVerts {n : Nat} {G : SimpleGraph n} :
    ∀ fuel u par x p,
      IsSimplePath G u x p → p.length ≤ fuel + 1 →
      (∀ pv, par = some pv → pv ∉ p) →
      x ∈ collectVerts G fuel u par := by
  intro fuel
  induction fuel with
  | zero =>
    intro u par x p hp hlen _
    cases p with
    | nil => simp [IsSimplePath, IsWalk] at hp
    | cons a as =>
      cases as with
      | nil =>
        have ha : a = u := by simpa using hp.2.1
        have hx : a = x := by simpa using hp.2.2.1
        rw [← ha, ← hx]
        simp [collectVerts]
      | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro u par x p hp hlen hpar
    cases p with
    | nil => simp [IsSimplePath, IsWalk] at hp
    | cons a as =>
      have ha : a = u := by simpa using hp.2.1
      rw [ha] at hp hlen hpar
      cases as with
      | nil =>
        have hx : u = x := by simpa using hp.2.2.1
        rw [← hx]
        simp [collectVerts]
      | cons w rest =>
        have hadj_uw : G.adj u w = true := hp.2.2.2.1
        have hnd_cons := List.nodup_cons.mp hp.1
        have hne_par : par ≠ some w := by
          intro h
          exact hpar w h (List.mem_cons_of_mem u (List.mem_cons_self ..))
        have hw_child : w ∈ childrenOf G u par := mem_childrenOf.mpr ⟨hadj_uw, hne_par⟩
        have hsub_path : IsSimplePath G w x (w :: rest) :=
          ⟨hnd_cons.2, rfl, by simpa using hp.2.2.1, hp.2.2.2.2⟩
        have hlen' : (w :: rest).length ≤ fuel + 1 := by simp at hlen ⊢; omega
        have hpar' : ∀ pv, some u = some pv → pv ∉ w :: rest := by
          intro pv h; injection h with h; subst h; exact hnd_cons.1
        have hx_sub := ih w (some u) x (w :: rest) hsub_path hlen' hpar'
        simp only [collectVerts, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨w, hw_child, hx_sub⟩

/-- `collectVerts` produces a `Nodup` list in any acyclic graph. -/
theorem collectVerts_nodup {n : Nat} {G : SimpleGraph n} (hA : Acyclic G) :
    ∀ fuel u par,
      (∀ pv, par = some pv → G.adj pv u = true) →
      (collectVerts G fuel u par).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro u par _; simp [collectVerts]
  | succ fuel ih =>
    intro u par hpar
    simp only [collectVerts]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hu_in
      rw [List.mem_flatMap] at hu_in
      rcases hu_in with ⟨w, hw, hu_w⟩
      have ⟨hadj_uw, _⟩ := mem_childrenOf.mp hw
      have hpar_w : ∀ pv, some u = some pv → G.adj pv w = true := by
        intro pv h; injection h with h; subst h; exact hadj_uw
      rcases mem_collectVerts_to_simplePath hA fuel w (some u) u hpar_w hu_w with ⟨p, hp, hu_notin⟩
      exact hu_notin u rfl (List.mem_of_getLast? hp.2.2.1)
    · have hsub_nd : ∀ w ∈ childrenOf G u par, (collectVerts G fuel w (some u)).Nodup := by
        intro w hw
        have ⟨hadj_uw, _⟩ := mem_childrenOf.mp hw
        exact ih w (some u) (fun pv h => by injection h with h; subst h; exact hadj_uw)
      have hdisj : ∀ w₁ ∈ childrenOf G u par, ∀ w₂ ∈ childrenOf G u par, w₁ ≠ w₂ →
          ∀ x, x ∈ collectVerts G fuel w₁ (some u) → x ∉ collectVerts G fuel w₂ (some u) := by
        intro w₁ hw₁ w₂ hw₂ hne x hx₁ hx₂
        have ⟨hadj₁, _⟩ := mem_childrenOf.mp hw₁
        have ⟨hadj₂, _⟩ := mem_childrenOf.mp hw₂
        rcases mem_collectVerts_to_simplePath hA fuel w₁ (some u) x
          (fun pv h => by injection h with h; subst h; exact hadj₁) hx₁ with ⟨p₁, hp₁, hu₁⟩
        rcases mem_collectVerts_to_simplePath hA fuel w₂ (some u) x
          (fun pv h => by injection h with h; subst h; exact hadj₂) hx₂ with ⟨p₂, hp₂, hu₂⟩
        exact acyclic_disjoint_branches hA hne hadj₁ hadj₂ hp₁ (hu₁ u rfl) hp₂ (hu₂ u rfl)
      have hnd_ch := childrenOf_nodup G u par
      generalize hws : childrenOf G u par = ws at hnd_ch hsub_nd hdisj ⊢
      clear hws
      induction ws with
      | nil => simp
      | cons w rest ihr =>
        rw [List.nodup_cons] at hnd_ch
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨hsub_nd w (List.mem_cons_self ..), ?_, ?_⟩
        · exact ihr hnd_ch.2
            (fun y hy => hsub_nd y (List.mem_cons_of_mem w hy))
            (fun y₁ hy₁ y₂ hy₂ => hdisj y₁ (List.mem_cons_of_mem w hy₁) y₂ (List.mem_cons_of_mem w hy₂))
        · intro x hx₁ y hy₂ heq
          subst heq
          rw [List.mem_flatMap] at hy₂
          rcases hy₂ with ⟨w', hw', hx₂⟩
          have hne : w ≠ w' := fun h => hnd_ch.1 (h ▸ hw')
          exact hdisj w (List.mem_cons_self ..) w' (List.mem_cons_of_mem w hw') hne x hx₁ hx₂

/-- Closed-neighborhood sum matches `(f u).val + (f pv).val + childValSum` for non-root `u`. -/
theorem childValSum_childrenOf_some {n : Nat} (G : SimpleGraph n) (f : Fin n → Label)
    (fuel : Nat) (u pv : Fin n) (hadj : G.adj pv u = true) :
    (f pv).val + childValSum ((childrenOf G u (some pv)).map (fun w => buildLTree G f fuel w (some u))) =
    sumInt (fun w => (f w).val) (neighbors G u) := by
  have hmap : ∀ (ws : List (Fin n)),
      childValSum (ws.map (fun w => buildLTree G f fuel w (some u))) = sumInt (fun w => (f w).val) ws := by
    intro ws
    induction ws with
    | nil => simp [childValSum, sumInt]
    | cons w rest ih =>
      simp only [List.map_cons, childValSum, sumInt, buildLTree_rootLabel, ih]
  rw [hmap]
  have hnd₁ : (pv :: childrenOf G u (some pv)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, childrenOf_nodup G u (some pv)⟩
    intro hmem
    exact (mem_childrenOf.mp hmem).2 rfl
  have hnd₂ : (neighbors G u).Nodup := (List.nodup_finRange n).filter _
  have heq : ∀ x, x ∈ pv :: childrenOf G u (some pv) ↔ x ∈ neighbors G u := by
    intro x
    simp only [List.mem_cons, mem_childrenOf, neighbors, List.mem_filter, List.mem_finRange, true_and]
    constructor
    · rintro (rfl | ⟨h, _⟩)
      · rw [G.symm]; exact hadj
      · exact h
    · intro h
      by_cases hxpv : x = pv
      · exact Or.inl hxpv
      · exact Or.inr ⟨h, fun he => hxpv (by injection he with he; exact he.symm)⟩
  have hsum := (nodup_equiv_length_and_sum (fun w => (f w).val) hnd₁ hnd₂ heq).2
  simpa [sumInt] using hsum

/-- Open-neighborhood sum matches `childValSum` at the root (`par = none`). -/
theorem childValSum_childrenOf_none {n : Nat} (G : SimpleGraph n) (f : Fin n → Label)
    (fuel : Nat) (r : Fin n) :
    childValSum ((childrenOf G r none).map (fun w => buildLTree G f fuel w (some r))) =
    sumInt (fun w => (f w).val) (neighbors G r) := by
  have hmap : ∀ (ws : List (Fin n)),
      childValSum (ws.map (fun w => buildLTree G f fuel w (some r))) = sumInt (fun w => (f w).val) ws := by
    intro ws
    induction ws with
    | nil => simp [childValSum, sumInt]
    | cons w rest ih =>
      simp only [List.map_cons, childValSum, sumInt, buildLTree_rootLabel, ih]
  rw [hmap]
  have hch : childrenOf G r none = neighbors G r := by
    unfold childrenOf neighbors
    congr 1
    funext w
    simp
  rw [hch]

/-- Validity of `buildLTree` for every non-root vertex at depth `d` whenever `d + fuel ≥ n`
    and `G` is acyclic. -/
theorem buildLTree_validSubtree {n : Nat} {G : SimpleGraph n} (hA : Acyclic G)
    {f : Fin n → Label} (hf : IsWSR3DF G f) :
    ∀ fuel (r u pv : Fin n) (p : List (Fin n)),
      IsSimplePath G r pv p →
      G.adj pv u = true → u ∉ p →
      p.length + fuel ≥ n →
      ValidSubtree (f pv) (buildLTree G f fuel u (some pv)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r u pv p hp hadj hu_notin hlen
    have hnd : (p ++ [u]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hp.1, by simp, ?_⟩
      intro x hx y hy heq
      rcases List.mem_singleton.mp hy with rfl
      exact hu_notin (heq ▸ hx)
    have hle := nodup_fin_length_le hnd
    simp at hle hlen
    omega
  | succ fuel ih =>
    intro r u pv p hp hadj hu_notin hlen
    simp only [buildLTree, ValidSubtree]
    refine ⟨?_, ?_⟩
    · have hdom := hf u
      unfold closedNbrSum at hdom
      have hsum := childValSum_childrenOf_some G f fuel u pv hadj
      omega
    · have hp' : IsSimplePath G r u (p ++ [u]) := by
        have hnd : (p ++ [u]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hp.1, by simp, ?_⟩
          intro x hx y hy heq
          rcases List.mem_singleton.mp hy with rfl
          exact hu_notin (heq ▸ hx)
        have hhead : (p ++ [u]).head? = some r := by
          cases p with
          | nil => simp [IsSimplePath, IsWalk] at hp
          | cons a as => simpa using hp.2.1
        have hlast : (p ++ [u]).getLast? = some u := getLast?_append_cons p u []
        have hchain : IsEdgeChain G (p ++ [u]) :=
          isEdgeChain_append hp.2.2.2 trivial hp.2.2.1 rfl hadj
        exact ⟨hnd, hhead, hlast, hchain⟩
      have hw_notin : ∀ w ∈ childrenOf G u (some pv), w ∉ p ++ [u] := by
        intro w hw hmem
        have ⟨hadj_uw, hne_pv⟩ := mem_childrenOf.mp hw
        rcases List.mem_append.mp hmem with hw_p | hw_u
        · have hw_ne_pv : w ≠ pv := fun h => hne_pv (congrArg some h.symm)
          rcases List.append_of_mem hw_p with ⟨p₁, p₂, hp_eq⟩
          have hp₂_path : IsSimplePath G pv w (w :: p₂).reverse := by
            have hnd₂ : (w :: p₂).Nodup := (List.nodup_append.mp (hp_eq ▸ hp.1)).2.1
            have hchain₂ : IsEdgeChain G (w :: p₂) := isEdgeChain_right (hp_eq ▸ hp.2.2.2)
            have hhead₂ : (w :: p₂).reverse.head? = some pv := by
              rw [List.head?_reverse]
              have hlast := hp.2.2.1
              rw [hp_eq, getLast?_append_cons] at hlast
              exact hlast
            have hlast₂ : (w :: p₂).reverse.getLast? = some w := by
              simp [List.getLast?_reverse]
            exact ⟨nodup_reverse_of hnd₂, hhead₂, hlast₂, isEdgeChain_reverse hchain₂⟩
          have hu_notin_p₂ : u ∉ (w :: p₂).reverse := by
            intro hu
            exact hu_notin (hp_eq ▸ List.mem_append_right _ (List.mem_reverse.mp hu))
          have hw_path : IsSimplePath G w w [w] := ⟨by simp, rfl, rfl, trivial⟩
          have hu_notin_w : u ∉ [w] := by
            intro hu
            rcases List.mem_singleton.mp hu with rfl
            rw [G.irrefl] at hadj_uw; cases hadj_uw
          exact acyclic_disjoint_branches hA hw_ne_pv.symm (by rw [G.symm]; exact hadj) hadj_uw
            hp₂_path hu_notin_p₂ hw_path hu_notin_w
        · rcases List.mem_singleton.mp hw_u with rfl
          rw [G.irrefl] at hadj_uw; cases hadj_uw
      have hall : ∀ w ∈ childrenOf G u (some pv), ValidSubtree (f u) (buildLTree G f fuel w (some u)) := by
        intro w hw
        have ⟨hadj_uw, _⟩ := mem_childrenOf.mp hw
        exact ih r w u (p ++ [u]) hp' hadj_uw (hw_notin w hw) (by simp; omega)
      generalize hws : childrenOf G u (some pv) = ws at hall ⊢
      clear hws
      induction ws with
      | nil => trivial
      | cons w rest ihr =>
        exact ⟨hall w (List.mem_cons_self ..), ihr (fun y hy => hall y (List.mem_cons_of_mem w hy))⟩

/-- Validity of `buildLTree G f (m + 1) r none` at the root `r` whenever `m + 1 ≥ n`. -/
theorem buildLTree_validRooted {n : Nat} {G : SimpleGraph n} (hA : Acyclic G)
    {f : Fin n → Label} (hf : IsWSR3DF G f) (r : Fin n) (m : Nat) (hm : m + 1 ≥ n) :
    ValidRooted (buildLTree G f (m + 1) r none) := by
  simp only [buildLTree, ValidRooted]
  refine ⟨?_, ?_⟩
  · have hdom := hf r
    unfold closedNbrSum at hdom
    rw [childValSum_childrenOf_none]
    exact hdom
  · have hr_path : IsSimplePath G r r [r] := ⟨by simp, rfl, rfl, trivial⟩
    have hall : ∀ w ∈ childrenOf G r none, ValidSubtree (f r) (buildLTree G f m w (some r)) := by
      intro w hw
      have ⟨hadj_rw, _⟩ := mem_childrenOf.mp hw
      have hw_notin : w ∉ [r] := by
        intro h
        rcases List.mem_singleton.mp h with rfl
        rw [G.irrefl] at hadj_rw; cases hadj_rw
      exact buildLTree_validSubtree hA hf m r w r [r] hr_path hadj_rw hw_notin (by simp; omega)
    generalize hws : childrenOf G r none = ws at hall ⊢
    clear hws
    induction ws with
    | nil => trivial
    | cons w rest ihr =>
      exact ⟨hall w (List.mem_cons_self ..), ihr (fun y hy => hall y (List.mem_cons_of_mem w hy))⟩

/-! ### Main Theorems: Resolution of Volkmann's Conjecture (2021) -/

/-- **Main Theorem (Volkmann's Conjecture, 2021)**:
    For every finite tree `G` of order `n ≥ 2` and every weak signed Roman 3-dominating
    function `f : Fin n → {-1, 1, 2}` on `G`, `5 * ω(f) ≥ 4 * n + 7`
    (equivalently `γ_{wsR}^3(G) ≥ (4n + 7) / 5`). -/
theorem volkmann_wsr3_tree_bound {n : Nat} (hn : n ≥ 2)
    (G : SimpleGraph n) (hT : IsTree G)
    (f : Fin n → Label) (hf : IsWSR3DF G f) :
    5 * graphWeight f ≥ 4 * (n : Int) + 7 := by
  let r : Fin n := ⟨0, by omega⟩
  let t : LTree := buildLTree G f (n + 1) r none
  have hvalid : ValidRooted t := buildLTree_validRooted hT.2 hf r n (by omega)
  have hbound : 5 * t.weight ≥ 4 * (t.size : Int) + 7 := rooted_tree_wsr3_bound t hvalid
  have hnd_cv : (collectVerts G (n + 1) r none).Nodup :=
    collectVerts_nodup hT.2 (n + 1) r none (by intro _ h; cases h)
  have heq_mem : ∀ v : Fin n, v ∈ collectVerts G (n + 1) r none ↔ v ∈ List.finRange n := by
    intro v
    constructor
    · intro _; exact List.mem_finRange v
    · intro _
      rcases hT.1 r v with ⟨walk, hwalk⟩
      rcases walk_to_simplePath hwalk with ⟨p, hp⟩
      have hlen : p.length ≤ (n + 1) + 1 := by
        have := nodup_fin_length_le hp.1
        omega
      exact simplePath_to_mem_collectVerts (n + 1) r none v p hp hlen (by intro _ h; cases h)
  have ⟨hlen_eq, hsum_eq⟩ :=
    nodup_equiv_length_and_sum (fun v => (f v).val) hnd_cv (List.nodup_finRange n) heq_mem
  have hsize : t.size = n := by
    rw [buildLTree_size_eq_collect, hlen_eq, List.length_finRange]
  have hweight : t.weight = graphWeight f := by
    rw [buildLTree_weight_eq_collect, hsum_eq]
    rfl
  rw [hsize, hweight] at hbound
  exact hbound

/-- **Corollary (Signed Roman 3-Domination in Trees)**:
    For every finite tree `G` of order `n ≥ 2` and every signed Roman 3-dominating
    function `f` on `G`, `5 * ω(f) ≥ 4 * n + 7` (improving the known `(3n + 6) / 4` bound). -/
theorem volkmann_sr3_tree_bound {n : Nat} (hn : n ≥ 2)
    (G : SimpleGraph n) (hT : IsTree G)
    (f : Fin n → Label) (hf : IsSR3DF G f) :
    5 * graphWeight f ≥ 4 * (n : Int) + 7 :=
  volkmann_wsr3_tree_bound hn G hT f hf.1

end VolkmannWSR3
