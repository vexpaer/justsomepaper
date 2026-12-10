# Priority and prior-art audit

**Audit date:** 2026-12-11  
**Scope:** complete super edge-magic classification of \(B_n=K_{1,n}\mathbin{\square}K_2\), and the corresponding Lean formalization.

## Mathematical priority

**Finding: provisional first complete proof of the remaining \(n\equiv5\pmod8\) branch.**

1. **Original result and conjecture (2001).** Figueroa-Centeno, Ichishima, and Muntaner-Batle, [*The place of super edge-magic labelings among other classes of labelings*](https://doi.org/10.1016/S0012-365X(00)00314-9), establish the nonexistence cases \(n\equiv1,3,7\pmod8\) and \(n=4\), give small positive cases including \(n=2,5\), and state the even-or-\(5\bmod8\) conjecture. The 2009 paper below independently identifies this as its reference [4].
2. **Even branch (prior).** Yuansheng, Yue, Xirong, Xinhong, and Khandoker Mohammed Mominul Haque, [*Super Edge-Magic Labelings of Book Graphs \(B_n^*\)*](https://combinatorialpress.com/article/ars/Volume%20093/volume-93-paper-42.pdf), *Ars Combinatoria* 93 (2009), 431–438, proves \(B_n\) is super edge-magic for every even \(n\ge6\). The \(n=2\) construction is prior in the 2001 work. This project does not claim novelty for the even branch.
3. **Independent 2021 status check.** Simanihuruk, Kusmayadi, Swita, Romala, and Damanik, [*A Conjecture on Super Edge-Magic Total Labeling of 4-Cycle Books*](https://doi.org/10.1155/2021/8483926), define \(B[(4,m),2]\) as \(m\) four-cycles sharing a common edge, which is isomorphic to \(K_{1,m}\mathbin{\square}K_2\). Their conclusion explicitly says they cannot prove the \(m\equiv5\pmod8\) case and calls the cycle-book conjecture open. Their paper mistakenly claims that the 2009 Ars Combinatoria reference cannot be found in the journal's contents; the direct volume-93 publisher PDF confirms that the 2009 article is published. We use the 2021 paper only as evidence that the residual branch was still considered open, not for its bibliographic claim about the 2009 paper.
4. **Latest survey check.** Gallian, [*A Dynamic Survey of Graph Labeling*, 29th edition (2026)](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf), §5.2, Table 7, still lists the \(n\equiv5\pmod8\) branch as open.

Accordingly, the complete classification is a **provisional first mathematical resolution** in the public literature checked. The established even branch and the small cases are explicitly credited.

## Lean priority

**Finding: provisional first formalization of the complete book-graph classification.**

Targeted GitHub code searches for the exact theorem identifiers `book_sem_iff` and `sem_mod_eight_five`, the graph name, and the original conjecture found no earlier formalization of the full classification. The repository's recursive tree also contained no book-graph / super-edge-magic project before this addition.

There is relevant prior Lean work in [Google DeepMind's formal-papers repository](https://github.com/google-deepmind/formal-papers):
- [Basic.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Combinatorics/SimpleGraph/EdgeMagic/Basic.lean) formalizes general edge-magic / super-edge-magic foundations and the consecutive-edge-sum characterization.
- [Parity.lean](https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/Combinatorics/SimpleGraph/EdgeMagic/Parity.lean) formalizes a general parity obstruction for even-degree graphs with edge count \(2\bmod4\). For \(B_n\), this covers the \(n\equiv3,7\pmod8\) obstruction, but not the \(n\equiv1\pmod8\) mod-4 case or the positive \(5\bmod8\) constructions.
- These general results do not formalize the book-graph classification, the eight infinite construction families, or the 46 finite witnesses.

The submitted package has 21 Lean files / 4,352 lines, is Init-only on Lean 4.36.0, and contains no `sorry`, `admit`, user `axiom`, or `native_decide`. The supplied report records a successful 44-job build with zero compiler warnings. GitHub CI replays the build and audits the two main theorems' axiom dependencies before the release workflow can publish.

## Scope and confidence

- Mathematical novelty: **🟡 provisional first**, limited to the previously open \(n\equiv5\pmod8\) branch and the resulting complete classification.
- Lean novelty: **🟡 provisional first**, limited to the complete book-graph classification formalization; the general characterization and parity obstruction are prior.
- No claim is made that the result has undergone journal peer review. The priority finding is based on the cited literature, the 2026 survey, and targeted public repository searches.
