# Priority audit — 2026-12-05

## Verdict

- **Mathematical proof:** provisional first proof of the corrected formula $\overline R(F,2K_2)=\max\{R(F),5\}$ for every finite simple graph $F$ of order at least three without isolated vertices.
- **Lean formalization:** provisional first formalization of this strong-Ramsey theorem and its unique $P_3$ exception.
- **Repository placement:** `papers/chartrand-zhang-strong-ramsey-2k2/`, because both the mathematical proof and the Lean development are assessed as provisionally first. The original conjecture's literal statement is false for $P_3$; the paper proves the corrected statement and identifies that exception.

Both priority conclusions are provisional. The searches below did not locate an equivalent earlier proof or formalization.

## Mathematical literature checked

1. **Original conjecture.** Gary Chartrand and Ping Zhang, “Strong Ramsey Numbers of Graphs,” *Electronic Journal of Mathematics* 11 (2026), 141–153, [DOI 10.47443/ejm.2026.027](https://doi.org/10.47443/ejm.2026.027). Conjecture 2.8 states that $\overline R(F,2K_2)=R(F)$ for every graph of order at least three other than $2K_2$. The paper says that the authors knew of no counterexample. Its preceding results cover the range $3\le p\le R(F)-2$, graphs with at most six edges in the stated cases, and selected graph families. The present result identifies $P_3$ as the unique exception to the literal conjecture and proves the uniform maximum formula.
2. **Small-size pair results.** Gary Chartrand and Ping Zhang, “Strong Ramsey Numbers of Graphs of Size 4,” *Mathematics* 14(12) (2026), 2158, [DOI 10.3390/math14122158](https://doi.org/10.3390/math14122158). This determines pairs of non-isomorphic graphs of size four; it does not prove the general $(F,2K_2)$ formula.
3. **Ramsey-number-six pairs.** Gary Chartrand and Ping Zhang, “Bi-coloring Two Complete Graphs and Resulting Strong Ramsey Numbers,” *Electronic Journal of Mathematics* 12 (2026), 50–60, [DOI 10.47443/ejm.2026.044](https://doi.org/10.47443/ejm.2026.044). It studies pairs with Ramsey number six, not the general family with second graph $2K_2$.
4. **Earlier edge-disjoint framework.** Emma Jent and Ping Zhang, “The Vertex-Disjoint and Edge-Disjoint Ramsey Numbers of a Set of Graphs,” *Axioms* 14(7) (2025), 486, [DOI 10.3390/axioms14070486](https://doi.org/10.3390/axioms14070486). This develops edge-disjoint Ramsey numbers for sets of graphs and discusses $E R_{t,s}(F,H)$ as a direction for further work; it does not give the present general theorem.
5. **Earlier multiple-copy results.** Gary Chartrand, Emma Jent, and Ping Zhang, “Monochromatic subgraphs in graphs,” *Contributions to Mathematics* 9 (2024), 62–68, [DOI 10.47443/cm.2024.036](https://doi.org/10.47443/cm.2024.036). This studies repeated edge-disjoint copies of a single graph, not the strong-Ramsey pair $(F,2K_2)$.

The 2026 follow-up papers and the 2025/2024 edge-disjoint Ramsey literature were checked for overlap. No equivalent general proof was located.

## Lean-priority check

- Mayank Kejriwal, “Small Ramsey numbers in Lean,” [arXiv:2612.04412](https://arxiv.org/abs/2612.04412), submitted 2026-12-01; code: [mayankkejriwal/small-ramsey-lean](https://github.com/mayankkejriwal/small-ramsey-lean). This is important adjacent prior work: it formalizes exact small classical clique Ramsey numbers, Graver–Yackel bounds, and witness-graph checks. Its stated scope does not include strong Ramsey numbers or edge-disjoint monochromatic copies of $F$ and $2K_2$, so it is not an equivalent prior formalization.
- Targeted GitHub code searches for `StrongRamseyProp`, `HasEdgeDisjointMono`, `strongRamsey`, `2K_2`, and `edge-disjoint` did not return an equivalent formalization. The current `vexpaer/justsomepaper` tree had no existing Chartrand–Zhang / strong-Ramsey-$2K_2$ entry.
- The supplied archive contains the full theorem declarations, the self-contained finite Ramsey development, and the explicit $P_3$ exception. The supplied project documentation reports a Lean 4.36.0 build with 12/12 jobs and an audit using only Lean's three standard core axioms. Per the project intake instruction, the supplied successful Lean report is accepted; the new repository CI independently replays the archive.

## Mathematical proof review

The proof's central reduction is sound: after removing the edges of a monochromatic $F$, any residual colour class containing two vertex-disjoint edges gives the required edge-disjoint $2K_2$. If neither residual colour class contains such a pair, its edge set is pairwise intersecting and therefore lies in a star or a triangle. The star–star, star–triangle, and triangle–triangle cases force the stated forbidden subgraphs in $F$; the two explicit colourings then contradict the assumption that $n=R(F)$. The lower bound $R(F)\ge p+1$ and $R(F)\ge5$ for $F\not\cong P_3$ handles the boundary sizes. The $P_3$ calculation gives $R(P_3)=3$ and $\overline R(P_3,2K_2)=5$.

The supplied Python verifier was run successfully: all 33,856 simple graphs of orders 4, 5, and 6 passed the structure-lemma check; exhaustive checks for $K_3,K_4,K_5$ and the finite obstruction checks also passed. These finite checks support the implementation but are not used as a substitute for the general mathematical proof.

## Scope statement

The appropriate priority claim is **provisional first proof and provisional first Lean formalization of the corrected all-graph formula**. Do not describe the literal conjecture as true without the $P_3$ exception. No claim is made that the result has been peer reviewed or independently certified by an external mathematician.
