# Ichishima–Oshima (2011) mK_{s,t} super edge-magic deficiency conjecture

**Mathematics:** 🟡 provisional first public refutation of the universal conjecture.  
**Lean:** 🟡 provisional first public formalization of the two infinite counterexample families and the mK_{2,2} parity obstruction.

## Result

Ichishima and Oshima conjectured

\[
\mu_s(mK_{s,t}) = m(st-s-t)+1 \qquad (m\geq1,\ s,t\geq2).
\]

The conjecture is false. This project gives two infinite families of explicit super edge-magic labelings:

1. For every \(t\geq3\),
   \[
   3K_{2,t}\cup(3t-8)K_1\text{ is super edge-magic},\qquad
   \mu_s(3K_{2,t})\leq3t-8<3t-5.
   \]
2. For every \(r\geq2\), with \(p(r)=\max(14,8r-3)\) and \(k(r)=p(r)-4r-4\),
   \[
   2K_{2,2r}\cup k(r)K_1\text{ is super edge-magic},\qquad
   \mu_s(2K_{2,2r})\leq k(r)<4r-3.
   \]

The first base case is \(3K_{2,3}\cup K_1\), giving \(\mu_s\leq1<4\). The second is \(2K_{2,4}\cup2K_1\), giving \(\mu_s\leq2<5\). These counterexamples refute the universal equality. They do **not** determine the exact deficiency for every parameter triple.

## Boundary cases and scope

The exact \(m=1\) formula \(\mu_s(K_{s,t})=(s-1)(t-1)\) and the exact value \(\mu_s(mK_{2,2})=1\) are prior results in Ichishima–Oshima (2011), Corollaries 1.3 and 3.6. The Lean development formalizes the lower-bound obstruction \(\mu_s(mK_{2,2})\geq1\); the matching upper bound is prior work. The Python verifier performs finite exhaustive checks for four small \(m=1\) pairs only: \((2,2),(2,3),(2,4),(3,3)\).

## Prior-art audit

- The original 2011 paper states the conjecture as Conjecture 1.
- Gallian's 29th-edition survey (November 6, 2026, §5.2, p. 182, ref. [1515]) still lists it as a conjecture.
- Ichishima et al. (2024) is related background on super edge-magic deficiency, but does not discuss this \(mK_{s,t}\) conjecture.
- Google DeepMind's formal-papers repository has general Lean definitions for edge-magic labelings and deficiencies, plus a separate parity obstruction. Exact searches found no formalization of this conjecture or the two families in formal-papers or formal-conjectures.
- vexpaer/justsomepaper already contains related book-graph and two-star work; neither is the complete-bipartite-multigraph conjecture treated here.

The priority result is marked provisional because a negative literature search cannot establish absolute priority.

## Lean and independent verification

The preserved source package contains six Lean modules (1,023 lines total), using Lean 4.36.0 and Init only (no Mathlib). The submitted verification report records lake build success (14/14 jobs), zero sorry, zero native_decide, and only the standard core axioms in the six #print axioms audits. Repository CI rebuilds the package and rechecks each theorem's axiom dependencies.

The independent Python verifier checks:

- full vertex/edge total-labeling bijections and constant magic sums for 3K_{2,t}, 3 ≤ t ≤ 100;
- the same for 2K_{2,2r}, 2 ≤ r ≤ 100;
- the mK_{2,2} parity obstruction for 1 ≤ m ≤ 200;
- exhaustive lower-bound checks for the four finite m=1 parameter pairs listed above.

The verifier was run on the submitted source and returned ALL_PASS.

## Files

- paper/round118_mkst_deficiency.tex — corrected, author-attributed manuscript. It narrows the scope statements to what is proved and distinguishes prior boundary results from new formalization.
- source/round118_mkst_deficiency_original.zip — immutable original submission package (Lean source, submitted TeX/PDF, and Python verifier).
- source/round118_mkst_deficiency_submitted.tex — original TeX document export as received.
- verification/verify_mkst_deficiency.py — standalone verifier, also preserved inside the original source ZIP.
- .github/workflows/ichishima-oshima-mkst-deficiency.yml — Lean build, axiom audit, Python checks, TeX compilation, and CI-gated v1.0.0 release.

## References

- R. Ichishima and A. Oshima, “On the super edge-magic deficiency and α-valuations of graphs,” J. Indones. Math. Soc., Special Edition (2011), 59–69. Original PDF: https://jims-a.org/index.php/jimsa/article/download/19/pdf_1
- J. A. Gallian, “A Dynamic Survey of Graph Labeling,” 29th ed., Electronic Journal of Combinatorics, #DS6 (November 6, 2026), §5.2, p. 182. Survey PDF: https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf
- R. Ichishima, S. C. López, F. Muntaner-Batle, and Y. Takahashi, “Recent studies on the super edge-magic deficiency of graphs,” Theory and Applications of Graphs 11 (2024), Article 1. DOI: https://doi.org/10.20429/tag.2024.110101
