# Priority and prior-work review — MO 320418

**Mathematics: 🟡 provisional first proof.** The official [MathOverflow 320418 page](https://mathoverflow.net/questions/320418/map-from-coproduct-of-products-to-product-of-coproducts) was checked on 2026-12-06. It contains the original 2019 question and two comments, but no posted answers. Targeted searches covered:

- "relation module" "right-angled Artin group" kernel free resolution;
- "Crowell-Lyndon" "right-angled Artin" relation module;
- "free resolution" "relation module" "right-angled Artin groups";
- "kernel" "F(l)^k" "Z^k" free product;
- the exact MathOverflow identifier and title.

The searches found standard adjacent machinery—Crowell–Lyndon relation-module exact sequences, RAAG/free-group resolutions, graph-product methods, and Koszul resolutions—but no equivalent explicit resolution with degree ranks binom(k,r)(l^r-l), together with the stated class-two kernel and half-class nilpotence results. The contribution is therefore recorded provisionally. The search is targeted, not exhaustive.

**Lean: 🟡 provisional partial formalization.** Public GitHub searches for MO320418, mo-320418, the problem title, and the principal theorem names did not locate an earlier equivalent Lean source. The supplied Lean bundle is new in the checked search scope, but it formalizes only abstract homological lemmas, combinatorial identities, a coordinate-level class-two model, a generic lower-central-filtration lemma, and a matrix Lie-bracket calculation. It does not formalize the actual RAAG relation-module resolution or the class-four group witness. No end-to-end Lean-priority claim is made.

## Prior ingredients credited

- The Crowell–Lyndon exact sequence for relation modules is standard background; see K. S. Brown, Cohomology of Groups, GTM 87, Springer, 1982.
- Free-group and free-abelian subgroup resolutions, tensor-product resolutions, and Koszul complexes are standard tools.
- The original problem statement and motivation belong to Denis T., MathOverflow 320418 (2019).

## Search links

- [MathOverflow 320418](https://mathoverflow.net/questions/320418/map-from-coproduct-of-products-to-product-of-coproducts)
- [GitHub exact identifier search](https://github.com/search?q=%22MO320418%22&type=code)
- [GitHub task slug search](https://github.com/search?q=%22mo-320418%22&type=code)
- [Open Math Agents repository search](https://github.com/lefttosolve2/open-math-agents/search?q=mo-320418)
