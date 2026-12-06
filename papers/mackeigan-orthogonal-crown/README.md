# Exact Orthogonal Chromatic Number of Crown Graphs

**Author:** Ximing Wang.

This project solves the maximal-case question explicitly proposed by MacKeigan at the end of Section 2 of *Orthogonal Colourings of Tensor Graphs* (2025, p. 358): determine the exact orthogonal chromatic number of \(K_n \times K_2\).

## Main results

Define
\[
N(k)=
\begin{cases}
0,&k=0,1,\\
2,&k=2,\\
3,&k=3,\\
5,&k=4,\\
7,&k=5,\\
\lfloor k^2/4\rfloor,&k\ge6.
\end{cases}
\]
Then \(K_n\times K_2\) admits an orthogonal \(k\)-colouring exactly when \(n\le N(k)\). Consequently,
\[
\Ochi(K_n\times K_2)=
\begin{cases}
2,&n=1,2,\\
3,&n=3,\\
4,&n=4,5,\\
5,&n=6,7,\\
\lceil2\sqrt n\rceil,&n\ge8.
\end{cases}
\]

The proof first gives a necessary-and-sufficient six-parameter structural characterization. A support decomposition separates shared rows, shared columns, and disjoint product blocks; an integer optimization then gives the exact threshold. The hybrid shared-row/column construction is optimal for \(2\le k\le5\), while balanced pure blocks attain the optimum for every \(k\ge6\).

For every finite simple graph \(G\) on \(n\ge1\) vertices,
\[
\Ochi(G\times K_2)\le\Ochi(K_n\times K_2)\le\lceil2\sqrt n\rceil.
\]
This bound never exceeds MacKeigan's \(2\Ochi(G)\) bound and is strictly smaller whenever \(m=\Ochi(G)\ge2\) and \(n\le m(m-1)\). The exact value for arbitrary \(G\times K_2\) remains open; the present result solves the maximal family \(G=K_n\) and supplies a universal upper bound.

Among crown graphs, \(K_2\times K_2\) is the unique graph admitting a perfect orthogonal colouring.

## Prior work and scope

MacKeigan's 2025 paper explicitly states that the exact orthogonal chromatic number of general bipartite double covers remains open and suggests studying \(K_n\times K_2\). Its preprint is arXiv:2009.13576v2. Caro–Yuster (1999) introduced and studied orthogonal graph colourings, and MacKeigan (2021) studied independent coverings and orthogonal colourings of tree graphs. The targeted priority search found no earlier exact formula for the crown family.

The manuscript therefore claims provisional priority only for the maximal-case formula, structural characterization, and resulting universal bound. It does not claim to solve the full arbitrary-\(G\) problem.

## Verification

- Lean 4.36.0, zero Mathlib dependencies; the supplied source report records **lake clean && lake build** passing all 12 jobs with no errors or warnings, no sorry/admit/custom axiom/native_decide, and core axioms only.
- CI independently rebuilds the Lean project and audits the principal theorem axioms.
- The independent Python verifier checks constructions for \(1\le n\le100\), integer optimization for \(0\le k\le40\), and graph-level backtracking for the small cases \(k=1,2,3,4\). The supplied script was executed successfully during intake.
- The manuscript's small-\(k\) optimization proof is written out as a finite case table, and its abstract explicitly distinguishes the solved maximal case from the still-open general problem.

## Files

- *paper.tex*: canonical manuscript source.
- *orthogonal_crown_lean4.zip*: original supplied Lean source bundle, preserved byte-for-byte.
- *verify_orthogonal_crown.py*: independent Python verifier.
- *AxiomAudit.lean*: CI audit of the principal theorem dependencies.
- [PDF manuscript](https://github.com/vexpaer/justsomepaper/releases/download/mackeigan-orthogonal-crown-v1.0.0/paper.pdf) (published by CI after verification).
- [Original Drive source folder](https://drive.google.com/drive/folders/1s8FDD6KTvvecinzcofXWKyKo5T77SBpJ).

## O.W.L.

🐈 **P**, 60/100 (provisional). The score covers the exact maximal-case theorem and universal bound; it does not credit the Lean source's line count or claim the general double-cover problem is solved.
