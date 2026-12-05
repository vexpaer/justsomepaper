# Priority and prior-work audit

## Mathematical priority

**The general disproof is prior.** Caro and Tuza's Conjecture 1 appeared in *Regular Turán numbers*, *Australasian Journal of Combinatorics* 78(1) (2020), 133–144 ([arXiv:1911.00109](https://arxiv.org/abs/1911.00109)). Cambie, de Joannis de Verclos, and Kang explicitly wrote that the conjecture is false for small n and gave counterexamples from disjoint unions of cliques: *Regular Turán numbers and some Gan–Loh–Sudakov-type problems*, *Journal of Graph Theory* 102(1) (2023), 67–85 ([DOI](https://doi.org/10.1002/jgt.22857)). Their criterion applies to three disjoint copies of K_(g−2) for every odd g ≥ 7, because

`((g−3)(g+2))/2 − 3(g−2) = (g−1)(g−6)/2 > 0`.

Accordingly, this project does **not** claim first disproof of Conjecture 1 or first construction of a counterexample for every odd g ≥ 7.

**Provisional mathematical priority (🟡) is claimed only for these stronger constructions:**

- A (g−3)-regular C_g-free counterexample at order n = 2g−3, improving the known three-clique construction's order 3g−6.
- A construction for every odd n in the interval 3g−8 ≤ n < (g+2)(g−3)/2.
- A 2-edge-connected (g−3)-regular C_g-free counterexample for every odd g ≥ 11.

The cited 2023 paper's explicit small-order discussion gives cycles and disjoint clique unions. Targeted searches of that paper and public literature for the exact n = 2g−3 family, the full odd-order interval, and the punctured-clique ring did not locate these same constructions. This is a provisional priority assessment, not certification of worldwide priority.

## Lean priority

**Provisional Lean priority (🟡).** Targeted public GitHub code searches for `CaroTuzaConjecture1`, `CaroTuza regular Turan`, `ringBlocks CaroTuza`, and `quadratic_window_every_odd_g` returned no matching formalization. No equivalent public Lean development was located in the targeted search.

The supplied Lean 4.36.0 package reports a clean 12/12 build, 59 theorems/lemmas, no `sorry`, no `admit`, no custom axiom declarations, and core Lean axioms only. The repository CI repeats the build and audits the five top-level theorems.

**Formalization scope:** Lean proves the graph-level universal upper-bound proposition corresponding to Conjecture 1 is false and proves the explicit strengthened witness families. It does not separately define `rex(n,F)` as a maximization operator. This does not affect the logical refutation, but it limits the scope of the formalized development.

## Evidence

- Caro–Tuza (2020): https://arxiv.org/abs/1911.00109
- Cambie–de Joannis de Verclos–Kang (2023): https://doi.org/10.1002/jgt.22857
- Public code search: https://github.com/search?q=CaroTuzaConjecture1&type=code
- Public code search: https://github.com/search?q=ringBlocks+CaroTuza&type=code
- Project source and CI: https://github.com/vexpaer/justsomepaper/tree/main/papers/caro-tuza-regular-turan-odd-cycles
