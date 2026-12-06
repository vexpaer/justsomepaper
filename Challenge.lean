module

@[expose] public section

namespace Pseudograph
open Classical

/-- Count elements of `Fin N` satisfying a boolean predicate `p`. -/
def countFin {N : Nat} (p : Fin N → Bool) : Nat :=
  ((List.finRange N).filter p).length

/-- Sum of `f : Fin N → Nat` over all elements of `Fin N`. -/
def sumFin {N : Nat} (f : Fin N → Nat) : Nat :=
  ((List.finRange N).map f).sum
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

/-- Reachability in `G - (S ∪ T)` for a pseudograph `G`. -/
inductive PReachable {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) :
    Fin V → Fin V → Prop
  | refl {x : Fin V} : S x = false → T x = false → PReachable G S T x x
  | step {x y z : Fin V} : S x = false → T x = false →
      (∃ e : Fin E, (G.u e = x ∧ G.v e = y) ∨ (G.v e = x ∧ G.u e = y)) →
      PReachable G S T y z → PReachable G S T x z
/-- Canonical representative of a connected component of `G - (S ∪ T)`. -/
def isPRep {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Prop :=
  S r = false ∧ T r = false ∧ ∀ y : Fin V, y.val < r.val → ¬ PReachable G S T r y
/-- Number of edges between component of `r` in `G - (S ∪ T)` and `T`. -/
noncomputable def eCT {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Nat :=
  countFin (fun e : Fin E =>
    decide ((PReachable G S T r (G.u e) ∧ T (G.v e) = true) ∨
            (PReachable G S T r (G.v e) ∧ T (G.u e) = true)))

/-- Sum of `f(v)` over all vertices `v` in the component of `r` in `G - (S ∪ T)`. -/
noncomputable def sumFComp {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) (r : Fin V) : Nat :=
  sumFin (fun v : Fin V => if decide (PReachable G S T r v) then f v else 0)

/-- An odd component `C` of `G - (S ∪ T)` with respect to `f`:
    `∑_{v ∈ C} f(v) + e_G(C, T) ≡ 1 (mod 2)`. -/
noncomputable def isOddPComp {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) (r : Fin V) : Prop :=
  isPRep G S T r ∧ (sumFComp G f S T r + eCT G S T r) % 2 = 1

/-- Number `q_G(S, T)` of `f`-odd components of `G - (S ∪ T)`. -/
noncomputable def qCount {V E : Nat} (G : Pseudograph V E) (f : Fin V → Nat)
    (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isOddPComp G f S T r))

/-- Degree of vertex `t` in `G - S` (counting loops at `t` twice when `t ∉ S`). -/
def degGS {V E : Nat} (G : Pseudograph V E) (S : Fin V → Bool) (t : Fin V) : Nat :=
  sumFin (fun e : Fin E =>
    if S (G.u e) = false ∧ S (G.v e) = false then G.edgeContrib t e else 0)

/-- Lovász's parity `(g, f)`-factor condition on a pseudograph `G` (subtraction-free):
    for all disjoint `S, T ⊆ V(G)`,
    `q_G(S, T) + ∑_{t ∈ T} g(t) ≤ ∑_{s ∈ S} f(s) + ∑_{t ∈ T} deg_{G-S}(t)`. -/
def LovaszCondition {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat) : Prop :=
  ∀ S T : Fin V → Bool, (∀ v : Fin V, ¬ (S v = true ∧ T v = true)) →
    qCount G f S T + sumFin (fun t => if T t then g t else 0) ≤
    sumFin (fun s => if S s then f s else 0) + sumFin (fun t => if T t then degGS G S t else 0)

noncomputable def pCompSize {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) (r : Fin V) : Nat :=
  countFin (fun w : Fin V => decide (PReachable G S T r w))

noncomputable def qOddCut {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isPRep G S T r ∧ eCT G S T r % 2 = 1))

noncomputable def qOddOrderCut {V E : Nat} (G : Pseudograph V E) (S T : Fin V → Bool) : Nat :=
  countFin (fun r : Fin V => decide (isPRep G S T r ∧ (pCompSize G S T r + eCT G S T r) % 2 = 1))
end Pseudograph

namespace Pseudograph
open Classical

theorem czap_problem_5_1_iff {V E : Nat} (G : Pseudograph V E) :
    (∃ H : Fin E → Bool, IsProperEvenFactor G H) ↔
    (∀ v : Fin V, 3 ≤ G.degG v) ∧
    ∀ (S T : Fin V → Bool), (∀ v, ¬ (S v = true ∧ T v = true)) →
      sumFin (fun v => if T v then 2 else 0) + qOddCut G S T ≤
      sumFin (fun v => if S v then 2 * ((G.degG v - 1) / 2) else 0) +
      sumFin (fun v => if T v then degGS G S v else 0) := by sorry

theorem czap_problem_5_2_iff {V E : Nat} (G : Pseudograph V E) :
    (∃ H : Fin E → Bool, IsProperOddFactor G H) ↔
    (∀ v : Fin V, 2 ≤ G.degG v) ∧
    ∀ (S T : Fin V → Bool), (∀ v, ¬ (S v = true ∧ T v = true)) →
      sumFin (fun v => if T v then 1 else 0) + qOddOrderCut G S T ≤
      sumFin (fun v => if S v then 2 * (G.degG v / 2) - 1 else 0) +
      sumFin (fun v => if T v then degGS G S v else 0) := by sorry
theorem lovasz_parity_factor_iff {V E : Nat} (G : Pseudograph V E) (g f : Fin V → Nat)
    (hgf : ∀ v, g v ≤ f v ∧ f v ≤ G.degG v ∧ g v % 2 = f v % 2) :
    (∃ H : Fin E → Bool, IsParityFactor G g f H) ↔ LovaszCondition G g f := by sorry

end Pseudograph
