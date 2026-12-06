# Exact Extremal Orders of Three-Quarters Circulant Digraphs

**Author:** Ximing Wang.

**Mathematical priority:** 🟡 Provisional first proof of the all-diameter extremal-order theorem and complete resolution of Dalfó–Fiol–Reyes Conjecture 2.3.  
**Lean priority:** 🟡 Provisional first formalization of the universal optimality bound and exact all-diameter theorem.  
**Conjecture 2.4:** Its lattice/sector construction is prior work; no priority claim is made for that component.  
**O.W.L.:** 🐈 **P** (62/100, provisional).

## Main result

For every diameter $k\geq1$, the maximum order of a strongly connected three-quarters circulant digraph is
\[
N_{\max}(k)=\left\lfloor\frac{9k^2+22k+11}{8}\right\rfloor.
\]
The proof gives a matching construction and a universal upper bound for every $k\geq1$. It fully proves Conjecture 2.3 for even $k$ and extends the exact formula to odd $k$.

## Conjecture 2.4: scope and boundary

The $u=2$ specialization proves the lattice and three-sector distance assertions for every $k\geq1$. For $k\geq2$, its two generator residues are distinct and give the degree-two digraph.

At $k=1$, the conjectured parameters are $N=3$, $a=1$, $b=-5\equiv1\pmod3$. The generators coincide, so the simple digraph has outdegree one. The literal degree-two graph clause of Conjecture 2.4 therefore fails at this boundary; the sector/lattice statements remain valid. The all-diameter extremal construction instead uses $TQ(5,1,2)$ at $k=1$, a genuine degree-two digraph.

## Prior work and priority

Original problem: [Dalfó–Fiol–Reyes, DOI 10.61091/um128-09](https://doi.org/10.61091/um128-09), [arXiv:2609.33718](https://arxiv.org/abs/2609.33718).

A prior Lean formalization of the Conjecture 2.4 lattice/sector construction and the $k=1$ boundary appears in [TrureTuring commit 76aed8d (2026-09-29)](https://github.com/the-omega-institute/trureturing/commit/76aed8d3765fe7d337ba8256a950d7a1bd96eac0). See the [construction file](https://github.com/the-omega-institute/trureturing/blob/76aed8d3765fe7d337ba8256a950d7a1bd96eac0/D5/S3/Arith/Covering/ThreeQuarterCirculantConjecture.lean) and [boundary refutation](https://github.com/the-omega-institute/trureturing/blob/76aed8d3765fe7d337ba8256a950d7a1bd96eac0/D5/S3/Arith/Covering/ThreeQuarterCirculantConjecture24Refutation.lean). No first-proof or first-Lean claim is made for that component.

Targeted literature, exact-title/formula, and GitHub code searches found no equivalent proof or Lean formalization of the **universal all-diameter optimality theorem** $N_{\max}(k)$. Priority for this new theorem is provisional; see [PRIORITY.md](PRIORITY.md).

## Verification

- Pure Lean 4.36.0; no Mathlib or external packages.
- Six Lean source files, 57 theorems, 11 definitions in [original-submission.zip](original-submission.zip).
- The supplied package reports 14/14 successful `lake build` jobs; repository CI independently rebuilds and audits the main theorem axioms.
- [Python verifier](verify_three_quarters_circulant.py): five suites passed locally, including 350 parameter instances and finite exhaustive checks. These checks supplement, not replace, the proof.
- [CI workflow](../../.github/workflows/dalfo-fiol-reyes-three-quarters-circulant-lean.yml) rebuilds Lean, runs Python checks, compiles the corrected PDF, and creates the v1.0.0 release after success.

The corrected source is [manuscript.tex](manuscript.tex). The PDF is generated in CI and attached to the release. Original materials remain in the archived [Drive folder](https://drive.google.com/drive/folders/1ZbYYRZWwEAzJJmz4cHXEE03RS0AZXsrM).
