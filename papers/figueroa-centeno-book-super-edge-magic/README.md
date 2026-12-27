# Complete resolution of the super edge-magic book-graph conjecture

**Main result.** For the book graph \(B_n=K_{1,n}\mathbin{\square}K_2\), a super edge-magic total labeling exists exactly when
\[
n=2,\qquad\text{or}\qquad n\ge5\text{ and }(n\equiv0\pmod2\text{ or }n\equiv5\pmod8).
\]
This resolves the remaining \(n\equiv5\pmod8\) branch of the Figueroa-Centeno–Ichishima–Muntaner-Batle conjecture.

## Priority and prior work

- The original conjecture and small cases are in Figueroa-Centeno, Ichishima, and Muntaner-Batle (2001), [*The place of super edge-magic labelings among other classes of labelings*](https://doi.org/10.1016/S0012-365X(00)00314-9).
- The even case \(n\ge6\) was proved by Yuansheng et al. (2009), [*Super Edge-Magic Labelings of Book Graphs*](https://combinatorialpress.com/article/ars/Volume%20093/volume-93-paper-42.pdf). The case \(n=2\) is already in the original work.
- Simanihuruk et al. (2021), [*A Conjecture on Super Edge-Magic Total Labeling of 4-Cycle Books*](https://doi.org/10.1155/2021/8483926), study the isomorphic cycle-book graph and explicitly state in their conclusion that the \(5\bmod8\) case remains open.
- Gallian's [2026 Dynamic Survey, 29th edition](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf), §5.2, Table 7, still lists this branch as open.

The 2021 article incorrectly suggests that the 2009 Ars Combinatoria paper could not be found in the journal contents; the publisher-hosted volume-93 paper above directly confirms its publication. The even branch is credited as prior work throughout this project.

## Proof and formalization

The manuscript combines:
- a degree-sum obstruction for \(n\equiv3,7\pmod8\), plus the sharper mod-4 obstruction for \(n\equiv1\pmod8\);
- an exhaustive finite obstruction for \(n=4\);
- the previously known even constructions;
- a unified spine reduction for \(n=8k+5\), \(k\ge1\);
- eight affine-block / affine-block-plus-14-peeling subfamilies and 46 explicit finite witnesses.

The submitted Lean project contains 21 Lean files and 4,352 lines, uses Lean 4.36.0 with only core `Init`, and has no `sorry`, `admit`, user axioms, or `native_decide`. The submitted report records a 44-job `lake build` with zero warnings. The GitHub workflow independently replays `lake build`, audits the main theorems' axioms, runs the Python verifier, compiles the corrected manuscript, and publishes the release only after all checks pass.

The independent Python verifier checks:
- nonexistence for \(n\equiv1,3,7\pmod8\) through \(n=200\), and exhaustive \(n=4\);
- 100 even cases, including \(n=2,6,8\) and every even \(10\le n\le202\);
- all 46 finite witnesses;
- 234 instances across the eight asymptotic subfamilies.

## Files

- [Corrected LaTeX manuscript](paper/book_super_edge_magic.tex)
- [Corrected PDF](https://github.com/vexpaer/justsomepaper/releases/download/figueroa-centeno-book-super-edge-magic-v1.0.0/book_super_edge_magic.pdf) — generated from the corrected TeX by CI.
- `source/round109-input.zip` — original submitted source bundle, retained as an immutable input snapshot. Its embedded TeX/PDF predate the bibliography and modular-proof wording corrections; the release's corrected source archive replaces those two files.
- [Python verification suite](verification/verify_book_sem.py)
- [Lean axiom audit driver](lean/AxiomAudit.lean)

## Manuscript corrections made during this audit

1. The conjecture is cited to the 2001 *Discrete Mathematics* paper, not the distinct 2002 *On super edge-magic graphs* paper.
2. The 2009 construction theorem is stated with its actual range \(n\ge6\); \(B_2\) is credited to the original work.
3. The \(n\equiv1\pmod8\) obstruction is correctly stated modulo 4, not as an odd/even contradiction.
4. The 2009 author list and title, and the 2021 cycle-book reference, are corrected/expanded.

## Release

Tag: `figueroa-centeno-book-super-edge-magic-v1.0.0`. The workflow creates the GitHub Release after the Lean, Python, axiom-audit, and PDF-build jobs succeed.
