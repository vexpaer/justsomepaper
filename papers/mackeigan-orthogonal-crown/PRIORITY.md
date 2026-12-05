# Priority and prior-work audit

## Mathematical priority

🟡 **Provisional first proof**

The primary source is Kyle MacKeigan, *Orthogonal Colourings of Tensor Graphs*, *Contributions to Discrete Mathematics* 20(2) (2025), 354–362, [journal page](https://cdm.ucalgary.ca/article/view/74490), [arXiv:2009.13576v2](https://arxiv.org/abs/2009.13576). At the end of Section 2, p. 358, MacKeigan explicitly says that the correct orthogonal chromatic number of bipartite double covers remains open and proposes studying the maximal case \(K_n\times K_2\).

Related prior work checked:

- Caro–Yuster, [Orthogonal Colorings of Graphs](https://doi.org/10.37236/1437) (1999): foundational definitions and general bounds; no exact crown-family formula located.
- MacKeigan, [Independent Coverings and Orthogonal Colourings](https://doi.org/10.1016/j.disc.2021.112431) (2021): independent coverings and orthogonal colourings of tree graphs; no exact crown-family formula located.
- MacKeigan (2025), above: explicitly leaves the bipartite-double-cover problem open and singles out \(K_n\times K_2\).
- The existing Cenek crown project concerns second gonality, a different invariant, not orthogonal colouring.

The provisional first contribution is the exact threshold \(N(k)\), the formula for \(\Ochi(K_n\times K_2)\) for every \(n\ge1\), the six-parameter necessary-and-sufficient characterization, and the resulting universal upper bound for every \(G\times K_2\). The general exact-colouring problem for arbitrary \(G\) remains open. Targeted literature and public-code searches found no earlier exact result, but this is not a certification of global priority.

## Lean priority

🟡 **Provisional first formalization**

Targeted GitHub searches for orthogonal colouring, orthogonal coloring, MacKeigan, and crownGraph in Lean sources found no equivalent public formalization. The supplied Lean 4.36.0 bundle reports a successful clean build (12/12 jobs), zero Mathlib dependencies, zero sorry/admit/custom axiom/native_decide, and only core axioms. The repository CI independently rebuilds the project and audits the principal statements with #print axioms.

The Lean-first assessment remains provisional because public code search is not exhaustive. The formalization is included with the mathematical paper in papers/; no duplicate entry is added to formalizations/.

## Admission decision

- Proof first: 🟡 provisional — admit to papers/.
- Lean first: 🟡 provisional — include the Lean source with the paper.
- GitHub location: papers/mackeigan-orthogonal-crown/.
