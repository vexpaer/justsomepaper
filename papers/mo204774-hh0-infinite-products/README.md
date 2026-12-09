# MO 204774 — Exact commutation of zeroth Hochschild homology with infinite products

Original research package supplied on 2026-12-10. Mathematical priority: **provisional (🟡)** for the precise off-finite criterion and explicit finite-dimensional Noetherian counterexample. Lean priority: **provisional (🟡)** for the combined formalization. This is a resolution of degree zero (the degree in the original question), not of all Hochschild homology degrees.

## Results and prior work

- [Original MathOverflow question, 2015-05-05](https://mathoverflow.net/questions/204774/when-does-hochschild-homology-commute-with-infinite-products): already identifies the surjection and the uniform finite-sum obstruction. The iff criterion follows by choosing a diagonal sequence when no bound holds outside a finite set.
- For a family of unital associative rings the comparison is bijective iff the commutator widths are uniformly bounded outside a finite set. The truncated free algebras exhibit failure even for finite-dimensional left/right Noetherian and Artinian algebras.
- The trace-zero two-commutator matrix theorem is **prior**, see Zachary Mesyan, *Commutator rings*, [arXiv:math/0509148 (2005)](https://arxiv.org/abs/math/0509148), [journal article](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/commutator-rings/1A499E46F1CDBA1E8732065BD22D873F). The matrix-product consequence uses commutative base rings. Do not claim priority for that bound.
- Searches of MathOverflow, arXiv, GitHub, mathlib4 and Formal Conjectures found no earlier equivalent combined formalization or exact explicit Noetherian example; priority is provisional. [Lean community discussion](https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Hochschild.20%28co%29homology.html).

## Errata and scope of the original manuscript

The PDF and TeX are retained verbatim as supplied; read them with these corrections.
1. The abstract's implication cw(M_n(R)) ≤ 2 for arbitrary noncommutative R is not justified and is false in general (n=1 already gives R). The trace-zero decomposition holds for arbitrary unital R; the commutator-width bound and product corollary apply to commutative R.
2. The symplectic witness has length exactly m by rank and explicit decomposition. To justify the claim cw(B_m)=m for all elements, any element of the additive commutator subgroup has degree-two alternating coefficient matrix, including in characteristic two (zero diagonal). Alternating-form normal form expresses it as a sum of at most m rank-two wedges, each a commutator. The Lean witness theorems prove the needed lower bound and witness length, not this additional general upper-bound statement.
3. A chain of subspaces has at most dim strict increases, not necessarily stabilization by index dim for a chain with plateaus. Eventual stabilization is enough and is the Lean statement.
4. The manuscript's source attribution is incomplete: credit Mesyan for the prior trace-zero theorem as above.

## Verification

Original package: Lean 4.36.0, Init-only, 6 files / 2,393 lines, supplier reports lake build 14/14, 0 sorry, 0 native_decide; accepted per intake policy. Key packaged statement: MO204774.mo_204774_main, with precise scope documented above. The supplied Python script reports 5/5 suites. Repository CI independently builds and audits the Lean files and runs Python; release creation is gated on CI success.

```sh
unzip mo204774_lean4.zip -d lean
cd lean
lake build
lake env lean MO204774/Main.lean
```
