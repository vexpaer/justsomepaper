# Priority and prior-work audit

## Verdict

| Result | Status | Scope |
| --- | --- | --- |
| Mathematical priority | 🟡 Provisional first proof | Universal exact extremal-order theorem for every (k\geq1); complete proof of Conjecture 2.3 and extension to odd diameters |
| Lean priority | 🟡 Provisional first formalization | Universal optimality upper bound and exact all-diameter theorem |
| Conjecture 2.4 construction | ❌ Not first | Its lattice/sector construction and (k\geq2) degree-two realization were formalized earlier |
| Conjecture 2.4 at (k=1) | Literal graph claim false | The prescribed generators coincide modulo (3) |

The project belongs in `papers/` because its new mathematical contribution is the global upper bound and matching all-diameter extremal theorem. The prior Conjecture 2.4 work is credited and is not presented as new.

## Original problem

Dalfó, Fiol, and Reyes, *A note on three-quarters circulant digraphs*, Utilitas Mathematica 128 (2026), 185–200, DOI [10.61091/um128-09](https://doi.org/10.61091/um128-09), [arXiv:2609.33718](https://arxiv.org/abs/2609.33718), formulate Conjecture 2.3 (even-diameter existence and optimality) and Conjecture 2.4 (a lattice/sector construction of order (k^2+4k-2) for every (k\geq1)).

## Prior result: Conjecture 2.4

The public [TrureTuring commit 76aed8d3765fe7d337ba8256a950d7a1bd96eac0](https://github.com/the-omega-institute/trureturing/commit/76aed8d3765fe7d337ba8256a950d7a1bd96eac0) is dated 2026-09-29 and predates the supplied manuscript. Its [Lean construction](https://github.com/the-omega-institute/trureturing/blob/76aed8d3765fe7d337ba8256a950d7a1bd96eac0/D5/S3/Arith/Covering/ThreeQuarterCirculantConjecture.lean) formalizes the kernel/lattice identity, sector cover, exact sector-radius lower bound, and distinct-generator/degree-two property for (k\geq2). Its [boundary refutation](https://github.com/the-omega-institute/trureturing/blob/76aed8d3765fe7d337ba8256a950d7a1bd96eac0/D5/S3/Arith/Covering/ThreeQuarterCirculantConjecture24Refutation.lean) formalizes the (k=1) degeneracy.

For the original conjectured parameters at (k=1), (N=3), (a=1), and (b=-5\equiv1\pmod3). The two generator residues coincide, so a simple digraph has outdegree one. The literal degree-two graph assertion at (k=1) is false; the lattice and sector-distance statements remain true.

Do not claim first proof or first Lean formalization for Conjecture 2.4's lattice/sector construction.

## New contribution: exact all-diameter extremality

The new theorem proves
\[
N_{\max}(k)=\left\lfloor\frac{9k^2+22k+11}{8}\right\rfloor
\]
for every (k\geq1), using a two-parameter three-branch sector cover, a universal upper bound from primitive kernel vectors and modular fibers, and a matching parameter choice (u=\lfloor k/4\rfloor+1). It proves Conjecture 2.3 for even (k) and extends the exact extremal order to odd (k).

## Priority search and evidence

Checked 2026-12-06: original article and stated conjectures; exact-title and formula searches; GitHub code/repository searches for the title, Conjecture 2.3, formula, and theorem identifiers; and the supplied `vexpaer/justsomepaper` main tree. No equivalent all-diameter universal upper bound or matching exact theorem was identified. This is a **provisional** priority assessment, not a guarantee of worldwide first publication. The prior Conjecture 2.4 result is excluded from the novelty claim.

## Formalization scope

The Lean package formalizes the three-sector reachability model, parametric cover, fiber-counting upper bound, and exact all-(k) extremal theorem. Its Conjecture 2.4 theorem establishes lattice/sector-distance statements; it does not formalize a degree-two assertion at (k=1). The earlier TrureTuring formalization receives credit for the Conjecture 2.4 component.

The supplied package reports Lean 4.36.0, 14/14 successful build jobs, no `sorry`, `admit`, or custom axioms, and only core axioms. Repository CI repeats the build and theorem-axiom audit. The Python verifier is finite cross-checking, not the proof.
