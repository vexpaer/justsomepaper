# WOWII Conjecture 384b — Max-Cut 2-domination partial bounds

**Status:** partial result; the full Conjecture 384b remains open. The December 14, 2026 extension adds Theorems 4–5; mathematical and Lean priority are 🟡 provisional for those new results only.

## Official statement

The official conjecture is
\[
\gamma_2(G)\le \left\lfloor n-\frac{|T|}{2}\right\rfloor
=n-\left\lceil\frac{|T|}{2}\right\rceil,
\]
where \(T\) is the set of distinct triangle counts attained by vertices of \(G\).

This is the official source's \(\lfloor n-|T|/2\rfloor\) expression, not \(\lfloor(n-|T|)/2\rfloor\). The supplied manuscript and Lean development use the official expression.

## Proved scope

Let \(V_3=\{v:\deg_G(v)\ge3\}\) and \(u=|V_3|\).

1. **Triangle-count bound:** \(|T|\le u+2\), since vertices of degree at most one lie in no triangles and vertices of degree two lie in at most one.
2. **Max-Cut 2-domination theorem:** every finite simple graph has a set \(S\subseteq V_3\) with \(|S|\ge\lceil u/2\rceil\), such that every vertex of \(S\) has at least two neighbours outside \(S\). Hence \(\gamma_2(G)\le n-\lceil u/2\rceil\).
3. **Conjecture 384b follows** whenever \(\lceil |T|/2\rceil\le\lceil u/2\rceil\). This includes \(\delta(G)\ge3\), \(|T|\le u\), and \(|T|=u+1\) when \(u\) is odd.
4. **Additional cases:** \(|T|\le2\), \(u=0\), \(u=1\), and the stated leaf-deletion reductions.

The Max-Cut step is the standard local-optimality property of a maximum cut, applied to the induced subgraph on \(V_3\). The claimed contribution is its use to obtain the above structural bound and the resulting 384b cases.

## Remaining gap

The manuscript's own residual description is broader than an even-\(u\)-only shorthand. After the proved cases, the one-vertex gap remains when \(u\ge3\) and
\[
\left\lceil |T|/2\right\rceil=\left\lceil u/2\right\rceil+1.
\]
Equivalently, the manuscript identifies \(|T|=u+2\), or \(|T|=u+1\) with \(u\) even. These cases are not proved in this package. No full resolution of Conjecture 384b is claimed.

## 2026-12-14 extension: vertex-removal Max-Cut and small-\(V_3\) closure

The [extension README](extension-2026-12-14/README.md), [corrected PDF](extension-2026-12-14/partial-progress.pdf), and [Lean source](extension-2026-12-14/lean/) add:

1. **Vertex-removal Max-Cut:** for every \(u\in V_3\), \(2\gamma_2(G)\le2n-(|V_3|-1+|N_2(u)|)\). This closes cases with \(|N_2(u)|\ge3\), or \(|N_2(u)|\ge2\) when \(|V_3|\) is even.
2. **Small-core closure:** Conjecture 384b holds for every connected simple graph with \(|V_3|\le4\).

Theorem 1–3 of the extension overlap with the December 12 package and are not claimed as new. Theorem 4–5 are the new partial contributions, with mathematical and Lean priority both assessed as 🟡 provisional first. All five statements are formalized in the supplied Lean 4.36.0 project (report: 14/14 jobs, zero sorry/admit/native_decide, zero warnings). The independent Python verifier passed all four suites.

**Corrected residual:** the theorem-level open regime is \(|V_3|\ge5\), \(|T(G)\cap\{0,1\}|=2\), with \(\max |N_2(u)|\le1\) for even \(|V_3|\) and \(\max |N_2(u)|\le2\) for odd \(|V_3|\). The finite core-and-attachment checks for \(|V_3|=5,6\) are not a universal proof.

## Prior-art and priority audit

- The [official DeepMind statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b/) labels the conjecture research open; its theorem body still contains sorry.
- [DeepMind PR #9281](https://github.com/google-deepmind/formal-conjectures/pull/9281) added 384b as an open 2-domination conjecture.
- Targeted searches of mathematical literature and public GitHub code did not locate the same Max-Cut/V3 theorem package or an equivalent Lean development. Exact project theorem-name searches also returned no public code matches.
- These searches support **provisional**, not certified global, first-priority labels. The full conjecture remains open.

## Lean verification

- Lean toolchain: leanprover/lean4:v4.36.0.
- Six core modules plus the root import module; 1,631 Lean lines in total.
- The supplied project report states lake build 16/16 jobs, zero warnings, zero sorry, and only the standard Lean axioms [propext, Classical.choice, Quot.sound].
- Source inspection found no sorry, admit, or user-declared axiom.
- The package formalizes all theorems claimed as proved in the manuscript; it does **not** formalize the full conjecture.
- GitHub Actions replays the build and axiom audit.

## Computational verification

The supplied verify_graph384b.py was executed successfully:

| Suite | Passed |
| --- | ---: |
| All connected simple graphs, \(3\le n\le6\) | 27,474 |
| Targeted \(u=8,n=10,|T|=10\) samples | 59 |
| Random graphs with minimum degree at least three | 445 |
| Leaf-attachment checks | 1,050 |

All four suites passed. The manuscript also mentions C++ searches through \(n\le17\), but the C++ source was not included in the supplied folder; those larger searches are therefore not independently reproduced here.

## Files

- paper.pdf — supplied manuscript.
- paper.tex — LaTeX source.
- verify_graph384b.py — standalone Python verifier.
- lean/graph384b_lean.tar.gz — supplied Lean 4.36.0 project archive.
- CITATION.cff and .zenodo.json — citation and deposit metadata.

**Priority:** mathematical proof 🟡 provisional first (partial result only); Lean formalization 🟡 provisional first (partial package only).
