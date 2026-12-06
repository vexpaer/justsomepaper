# Partial Domination Vizing Conjecture — disproof on connected trees

**Author:** Ximing Wang.

**Priority assessment: provisional first mathematical disproof and provisional first Lean formalization (2026-12-03).**

Original conjecture: B. M. Case, T. Fenstermacher, S. Ganguly, and R. C. Laskar, “Properties of Partial Dominating Sets of Graphs,” *Congressus Numerantium* 234 (2019), 183–194, [arXiv:1906.00135](https://arxiv.org/abs/1906.00135), Section 2. The authors proposed the partial-domination analogue of Vizing’s inequality and stated that they would primarily study \(p=1/2\).

## Main theorem

For every rational \(p=a/b\in(0,1)\) and every integer \(M\ge1\), there is a connected broom tree \(T\) such that

\[
\gamma_{a/b}(T)^2 > M\,\gamma_{a/b}(T\square T).
\]

Thus the conjectured inequality fails on connected trees for every rational \(p\in(0,1)\), and the violation ratio is unbounded.

The construction takes
\[
k=36Mb^2+1,\qquad n=2b^2k,\qquad A=a(a+b)k,
\]
and the broom \(T=B(A-2,n-A+1)\). A hub-neighborhood lower bound gives \(3\gamma_{a/b}(T)\ge k\), while the full cross set in \(T\square T\) gives \(\gamma_{a/b}(T\square T)\le2n-1\). The exact polynomial identity in the manuscript completes the comparison.

## Additional counterexamples

- **Infinite connected-tree family at \(p=1/2\):** \(T_k=B(8k-2,12k+1)\), for every \(k\ge55\).
- **307-vertex connected tree:** \(B(88,218)\), with \(\gamma_{1/2}(T)\ge23\) and \(\gamma_{1/2}(T\square T)\le524<529\).
- **27-vertex disconnected graph:** \(K_{1,7}\cup\overline{K_{19}}\), with \(\gamma_{1/2}(G)\ge7\) and \(\gamma_{1/2}(G\square G)\le46<49\).

## Lean and independent verification

The original Lean package is preserved byte-for-byte in **PartialDomVizing_Lean4_v4.36.0.zip**. It contains six Lean source files, uses Lean 4.36.0 without Mathlib, and has no actual sorry or admit proof holes. The supplied source README reports the build command lake clean && lake build passing 14/14 jobs with no errors or warnings. The repository CI repeats the build.

The Lean theorems formalize the universal rational disproof, the infinite \(p=1/2\) family, and the strict inequalities needed for the finite connected and disconnected counterexamples. The sharpened equalities \(\gamma_{1/2}(B(88,218))=23\) and \(\gamma_{1/2}(K_{1,7}\cup\overline{K_{19}})=7\) are checked by explicit witnesses in the independent Python verifier; those exact equalities are not separate theorem statements in the supplied Lean package.

Run the independent verifier with:

\`\`\`bash
python3 verify.py
\`\`\`

It checks the two finite graph constructions directly, traverses the relevant Cartesian squares, checks the \(p=1/2\) infinite family for \(k=55,\ldots,70\), and tests 32 parameter pairs for the universal rational construction.

## Files

- **partial_domination_vizing_disproof.pdf** — supplied manuscript PDF.
- **partial_domination_vizing_disproof.tex** — supplied LaTeX source.
- **PartialDomVizing_Lean4_v4.36.0.zip** — original Lean 4.36.0 project archive.
- **verify.py** — independent zero-dependency Python verifier.

## CI and release

- [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/partial-domination-vizing-disproof-lean.yml)
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/partial-domination-vizing-disproof-v1.0.0)

The priority assessment is provisional: the literature and public-code searches performed for this intake found no equivalent earlier disproof or Lean formalization. This is a scoped search result, not a certification of worldwide priority.
