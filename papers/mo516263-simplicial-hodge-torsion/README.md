# MO 516263 — Hodge-isospectral finite simplicial complexes with distinct integral homology torsion

**Status:** mathematics 🟡 provisional first affirmative construction; Lean 🟡 partial first formalization; Python verification 5/5 suites passed.

- Original question: [MathOverflow 516263](https://mathoverflow.net/questions/516263/can-two-simplicial-complexes-have-identical-hodge-spectra-but-different-integral)
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/mo516263-simplicial-hodge-torsion-v1.0.0) — CI builds the corrected PDF and publishes the source artifacts after checks pass.
- [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mo516263-simplicial-hodge-torsion-lean.yml)
- [Priority review](PRIORITY.md) · [Formalization scope audit](FORMALIZATION_SCOPE.md)

## Mathematical result

For a finite Gassmann triple \((G,H_1,H_2)\) with non-isomorphic abelianizations, the manuscript constructs
\[
K_{H_r}=\operatorname{Sd}(G*G*G)/H_r.
\]
The three-fold join and its barycentric subdivision provide a simply connected cover with a free, well-separated group action. The quotient complexes satisfy
\[
H_1(K_{H_r};\mathbb Z)\cong H_r^{\mathrm{ab}}.
\]
Gassmann equivalence gives an isomorphism of the rational permutation modules \(\mathbb Q[G/H_1]\) and \(\mathbb Q[G/H_2]\). The induced intertwining on the invariant chain spaces yields rational similarity of the unweighted combinatorial Hodge Laplacians in every degree. Hence the spectra, including multiplicities, and heat traces agree although the integral first-homology torsion groups differ.

Explicit families in the manuscript:

- **Order 16:** \(H_1=\mathbb Z/4\mathbb Z\times(\mathbb Z/2\mathbb Z)^2\) and \(H_2=D_8*C_4\), with abelianizations of orders 16 and 8.
- **Every odd prime \(p\):** the Heisenberg group \(\operatorname{Heis}_p\) and \((\mathbb Z/p\mathbb Z)^3\), with abelianizations of orders \(p^2\) and \(p^3\).

The manuscript also proves a rigidity identity for connected \(\mathbb Q\)-acyclic 2-complexes:
\[
|T_1(K)|^2=
\frac{f_0(K)\det L_2(K)}{\operatorname{Det}'(L_0(K))}.
\]
This auxiliary identity is closely related to the simplicial matrix-tree framework; the principal new contribution is the Gassmann quotient construction with distinct torsion.

## Priority and related work

The MathOverflow page was checked on 2026-12-07 and displayed no public answers. Targeted searches did not locate the same finite-abstract-simplicial-complex construction. The priority assessment remains provisional.

Relevant prior work includes:

- Bartel–Page (2016), [*Torsion homology and regulators of isospectral manifolds*](https://academic.oup.com/jtopol/article-abstract/9/4/1237/2498801) — the smooth-manifold analogue, not the finite combinatorial construction here.
- Duval–Klivans–Martin, [*Simplicial matrix-tree theorems*](https://arxiv.org/abs/0802.2576) — torsion-weighted simplicial spanning-tree enumerators and Laplacian determinants.
- Parzanchevski–Rosenthal, [*Simplicial complexes: spectrum, homology and random walks*](https://arxiv.org/abs/1211.6775) — related spectral and homological theory, without the same Gassmann construction.

## Verification

- **Python:** verify_mo516263.py was run during this audit; all 5/5 supplied suites passed.
- **Lean:** the submitted archive reports Lean 4.36.0 and lake build 14/14 passing. The repository CI replays the build. The formalization is partial; see FORMALIZATION_SCOPE.md. A successful build confirms compilation of the supplied declarations, not formal verification of the complete paper proof.

## Files

- MO516263_Simplicial_Hodge_Torsion.tex — corrected manuscript source; the Lean coverage statement has been narrowed to match the actual formalized scope.
- MO516263_Lean_Source.zip — submitted Lean 4.36.0 source archive.
- verify_mo516263.py — independent finite Python checks.
- The release workflow builds and attaches MO516263_Simplicial_Hodge_Torsion.pdf.
