# Barrientos–Hevia (1996): 2-equitable wheel conjecture

**Priority assessment (2026-12-10):** mathematical proof — 🟡 provisional first; Lean formalization — 🟡 provisional first.

## Main theorem

For every integer \(n\ge 3\) with \(n\equiv 3\pmod 4\),

\[
W_n \text{ is 2-equitable}\quad\Longleftrightarrow\quad n\ne 3.
\]

Here \(W_n=C_n+K_1\) has \(n+1\) vertices and \(2n\) edges. A 2-equitable labeling is an injection from the vertices into \(\{0,1,\ldots,2n\}\) such that each edge weight \(1,\ldots,n\) occurs exactly twice.

For \(n=4k+3\), \(k\ge1\), the construction is:

- hub: \(4k+2\);
- rim vertices \(v_0,v_1,v_2\): \(4k+1,8k+4,8k+3\);
- for \(0\le j<2k\):
  \[
  f(v_{3+2j})=4k-j,\qquad f(v_{4+2j})=j.
  \]

The image labels are pairwise distinct and lie in \(\{0,\ldots,2n\}\). A direct spoke/rim weight classification gives exactly two preimages for every weight. For \(W_3=K_4\), the two edges of weight 3 either share a vertex, forcing another edge to have weight 6, or are disjoint, forcing a cross-edge to have weight at least 4. Thus \(W_3\) is impossible.

## Verification

- Pure Lean 4.36.0, Init only, no Mathlib; six Lean source files including the root import module.
- Supplied build report: 14/14 Lake build jobs, zero sorry, zero native_decide, zero warnings; the three main theorems use only [propext, Classical.choice, Quot.sound].
- CI replays lake build, audits the three theorem axiom lists, and runs the independent Python verifier.
- Python checks all 840 injective assignments of W3 in {0,...,6} (zero solutions), all k=1,...,250 (250/250), and large cases k=500,1000,5000 (3/3).

## Prior-art and priority audit

1. Barrientos and Hevia, “On 2-equitable labelings of graphs,” Notas de la Sociedad de Matemática de Chile XV (1996), 97–110, established the cases n not congruent to 3 mod 4 and posed the remaining wheel conjecture.
2. Gallian, A Dynamic Survey of Graph Labeling, 29th ed. (2026), printed p. 121, §3.9, still states the conjecture as open: [official survey PDF](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf#page=122). The PDF viewer's page 122 is printed page 121; §3.10 begins on the following printed page.
3. Earlier editions of Gallian's survey also record the same conjecture. Targeted searches of graph-labeling literature and public code repositories found no earlier complete resolution or equivalent Lean proof. Searches included this repository, Mathlib4, and the Formal Conjectures repository.

Both priority claims are therefore marked **provisional** pending independent publication-level confirmation. The result is a complete resolution of the stated wheel conjecture, not a partial improvement.

## Reproduce

The source-bundle.zip file contains the manuscript source, Lean project, Python verifier, and JSON certificate. The CI normalization step corrects the submitted author line and the survey section reference (§3.9, p. 121) before compilation and release.

~~~sh
unzip source-bundle.zip -d source
cd source/lean_project
lake build
cd ..
python3 verify_barrientos_hevia_wheel.py
~~~

The corrected manuscript PDF and reproducible source bundle are attached to the GitHub release.
