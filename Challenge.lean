module

@[expose] public section

namespace WellIndumatchedGirth11

/-- A finite simple graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

namespace SimpleGraph

variable {n : Nat}

/-- Reachability in `G` defined inductively by single-edge steps. -/
inductive Reachable (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

/-- A graph `G` is connected if every pair of vertices is mutually reachable. -/
def Connected (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

/-- A simple cycle of length `k ≥ 3` in `G`. -/
def IsCycle (G : SimpleGraph n) (k : Nat) (_hk : 3 ≤ k) (v : Fin k → Fin n) : Prop :=
  (∀ i j : Fin k, v i = v j → i = j) ∧
  (∀ i : Fin k, G.adj (v i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true)

/-- `G` has girth `g ≥ 3` if it contains a `g`-cycle and no cycle of length `< g`. -/
def HasGirth (G : SimpleGraph n) (g : Nat) (hg : 3 ≤ g) : Prop :=
  (∃ v : Fin g → Fin n, IsCycle G g hg v) ∧
  (∀ k (hk : 3 ≤ k), k < g → ¬ ∃ v : Fin k → Fin n, IsCycle G k hk v)

/-- Shorthand for girth 11. -/
def HasGirth11 (G : SimpleGraph n) : Prop :=
  HasGirth G 11 (by omega)

/-- Two edges `e₁, e₂` are vertex-disjoint and have no edge between their endpoints. -/
def EdgeDisjointNonAdj (G : SimpleGraph n) (e₁ e₂ : Fin n × Fin n) : Prop :=
  e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧
  G.adj e₁.1 e₂.1 = false ∧ G.adj e₁.1 e₂.2 = false ∧
  G.adj e₁.2 e₂.1 = false ∧ G.adj e₁.2 e₂.2 = false

/-- An induced matching represented as a list of edges. -/
def IsInducedMatching (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  (∀ e ∈ M, G.adj e.1 e.2 = true) ∧ M.Pairwise (EdgeDisjointNonAdj G)

/-- Membership in the closed neighborhood `N[V(M)]` of an edge list `M`. -/
def inClosedNhd (G : SimpleGraph n) (M : List (Fin n × Fin n)) (x : Fin n) : Prop :=
  ∃ e ∈ M, x = e.1 ∨ x = e.2 ∨ G.adj x e.1 = true ∨ G.adj x e.2 = true

/-- An induced matching `M` is inclusion-wise maximal if no edge can be added to `M`. -/
def IsMaximalIM (G : SimpleGraph n) (M : List (Fin n × Fin n)) : Prop :=
  IsInducedMatching G M ∧
  ∀ a b : Fin n, G.adj a b = true → inClosedNhd G M a ∨ inClosedNhd G M b

/-- A graph `G` is well-indumatched if all its maximal induced matchings have equal size. -/
def WellIndumatched (G : SimpleGraph n) : Prop :=
  ∀ M₁ M₂ : List (Fin n × Fin n), IsMaximalIM G M₁ → IsMaximalIM G M₂ → M₁.length = M₂.length

/-- The 11-cycle graph `C₁₁` on vertex set `Fin 11`. -/
def C11 : SimpleGraph 11 where
  adj i j := decide ((j.val + 11 - i.val) % 11 = 1 ∨ (i.val + 11 - j.val) % 11 = 1)
  symm i j := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Or.comm
  loopless i := by
    simp only [decide_eq_false_iff_not]
    omega

/-- Graph isomorphism between `C11` and `G`. -/
def IsIsoToC11 (G : SimpleGraph n) : Prop :=
  n = 11 ∧ ∃ v : Fin 11 → Fin n,
    (∀ i j : Fin 11, v i = v j → i = j) ∧
    (∀ x : Fin n, ∃ i : Fin 11, v i = x) ∧
    (∀ i j : Fin 11, G.adj (v i) (v j) = C11.adj i j)

end SimpleGraph
end WellIndumatchedGirth11

namespace WellIndumatchedGirth11
namespace SimpleGraph

/-- The published Conjecture 4.1, with mathematical priority credited separately. -/
theorem cycle_unique {n : Nat} (G : SimpleGraph n)
    (hconn : Connected G) (hg : HasGirth11 G) (hwi : WellIndumatched G) :
    IsIsoToC11 G := by
  sorry

/-- Complete equivalence, including that C11 itself has the stated properties. -/
theorem characterization {n : Nat} (G : SimpleGraph n) :
    (Connected G ∧ HasGirth11 G ∧ WellIndumatched G) ↔ IsIsoToC11 G := by
  sorry

/-- On connected graphs of exact girth eleven, being well-indumatched is equivalent
to every maximal induced matching having the specific cardinality three. -/
theorem all_maximal_card_three {n : Nat} (G : SimpleGraph n)
    (hconn : Connected G) (hg : HasGirth11 G) :
    WellIndumatched G ↔
      ∀ M : List (Fin n × Fin n), IsMaximalIM G M → M.length = 3 := by
  sorry

end SimpleGraph
end WellIndumatchedGirth11
