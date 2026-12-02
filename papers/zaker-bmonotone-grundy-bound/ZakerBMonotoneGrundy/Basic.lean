namespace ZakerBMonotoneGrundy

/-- A simple undirected graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ v, ¬adj v v

/-- The induced subgraph of `G` on a vertex predicate `S : V → Prop`. -/
def inducedSubgraph {V : Type} (G : SimpleGraph V) (S : V → Prop) :
    SimpleGraph {v : V // S v} where
  adj := fun u v => G.adj u.val v.val
  symm := fun u v h => G.symm u.val v.val h
  loopless := fun v => G.loopless v.val

/-- A proper `k`-coloring of `G`. -/
def IsProperColoring {V : Type} (G : SimpleGraph V) (k : Nat) (col : V → Fin k) : Prop :=
  ∀ u v : V, G.adj u v → col u ≠ col v

/-- A Grundy (First-Fit) `k`-coloring of `G`: a proper `k`-coloring onto `Fin k` such that
    every vertex of color `c` has a neighbor of every lower color `c' < c`, and every color
    in `Fin k` is used. -/
def IsGrundyColoring {V : Type} (G : SimpleGraph V) (k : Nat) (col : V → Fin k) : Prop :=
  IsProperColoring G k col ∧
  (∀ v : V, ∀ c : Fin k, c.val < (col v).val → ∃ u : V, G.adj v u ∧ col u = c) ∧
  (∀ c : Fin k, ∃ v : V, col v = c)

/-- A `b`-coloring (color-dominating coloring) of `G` using `k` colors: a proper `k`-coloring
    such that every color class `c` contains a `b`-vertex adjacent to at least one vertex of
    every other color `c' ≠ c`. -/
def IsBColoring {V : Type} (G : SimpleGraph V) (k : Nat) (col : V → Fin k) : Prop :=
  IsProperColoring G k col ∧
  ∀ c : Fin k, ∃ v : V, col v = c ∧ ∀ c' : Fin k, c' ≠ c → ∃ u : V, G.adj v u ∧ col u = c'

/-- `G` has hereditary `b`-chromatic number at most `p`: every induced subgraph of `G` has
    `b`-chromatic number at most `p`. -/
def HasHereditaryBBound {V : Type} (G : SimpleGraph V) (p : Nat) : Prop :=
  ∀ (S : V → Prop) (k : Nat) (col : {v : V // S v} → Fin k),
    IsBColoring (inducedSubgraph G S) k col → k ≤ p

/-- `G` is `b`-monotone with `b(G) = p` (every induced subgraph `H` of `G` satisfies
    `b(H) ≤ b(G) = p`). -/
def IsBMonotoneWith {V : Type} (G : SimpleGraph V) (p : Nat) : Prop :=
  (∃ col : V → Fin p, IsBColoring G p col) ∧ HasHereditaryBBound G p

end ZakerBMonotoneGrundy
