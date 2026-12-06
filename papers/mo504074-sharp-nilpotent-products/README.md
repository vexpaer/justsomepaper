# MO 504074 — Sharp Bounds for Non-Vanishing Products of Nilpotents

**Author:** Ximing Wang.

**Result:** for every \(k\geq1\) and \(d\geq2\), the exact maximum is
\[
M(k,d)=d(k+1)-1.
\]
This resolves both questions in [MathOverflow 504074](https://mathoverflow.net/questions/504074): it gives the sharp upper bound and improves the trivial construction by exactly \(k\).

**Priority assessment:** mathematical priority is **provisional first**. Lean priority is **provisional first for the constructive lower bound and affirmative Q2**, not for the full exact Q1 theorem. See [PRIORITY.md](PRIORITY.md).

## Problem

For
\[
K=(\mathbb Z/n\mathbb Z)[x_1,\ldots,x_k]/\langle f_1,\ldots,f_m\rangle,
\qquad S=\{g\in K:g^d=0\},
\]
find the largest possible cardinality of a finite subset \(S'\subseteq S\) whose product is nonzero.

## Exact result

\[
\boxed{\max |S'|=d(k+1)-1=(d-1)(k+1)+k.}
\]

The upper bound lifts the elements to \(R=\mathbb Z[x_1,\ldots,x_k]\), takes \(J=(\tilde g_1^d,\ldots,\tilde g_M^d)\), and observes that \(P=\prod_i\tilde g_i\) is integral over \(J^{k+1}\) whenever \(M\geq d(k+1)\). The regular-ring Briançon–Skoda theorem then gives \(P\in J\subseteq I\).

The matching construction uses a recursive binomial–monomial cascade with \(2k\) generators, a prime-power modulus, a nontrivial \(d\)-th root of unity, and a coefficient-extracting functional defined by canonical binomial reduction. A telescoping valuation estimate proves that the final product is nonzero. The manuscript also gives the squarefree-modulus refinement \(M_{\rm sf}(k,d)=dk-1\).

### Smallest witness

In
\[
K=(\mathbb Z/729\mathbb Z)[x]/\langle x^4+81,9x^2\rangle,
\]
the three distinct elements \(x^2-9,\ x^2+9,\ 3x\) have square zero, while
\[
(x^2-9)(x^2+9)(3x)=243x\ne0.
\]

## Proof and formalization scope

- **Mathematical manuscript:** states and proves the exact maximum, including the Briançon–Skoda upper bound and the explicit lower-bound construction.
- **Lean 4.36.0 project:** the supplied source archive reports a clean build, zero sorry, zero custom axioms, and only the standard Lean core axioms. It formalizes the constructive lower bound for all \(k,d\), the affirmative Q2 result, the concrete witness, the \(k=0\) bound, the monomial barrier, and an abstract Briançon–Skoda reduction.
- **Formalization boundary:** the Lean theorem mo504074_briancon_skoda_upper assumes the abstract HasBrianconSkoda property. The project does not instantiate that property for \(\mathbb Z[x_1,\ldots,x_k]\). Therefore the exact Q1 upper bound is proved in the manuscript using the cited external theorem, but is not yet fully formalized in Lean.
- **Python:** verify_mo504074.py is a zero-dependency independent arithmetic and construction checker. Its full-polynomial checks are enabled for selected parameter cases; some larger cases use the script's reduced certificate checks.

The direct regular-ring dimension form of Briançon–Skoda is discussed in Lipman–Sathaye's reformulation Theorem 1''; their Theorem 2 is the Jacobian/conductor input to that result. The manuscript's theorem-number locator is indirect. See [Lipman–Sathaye (1981)](https://www.ms.uky.edu/~sohum/ma561/affgeom/BrSkThm_Lipman-Sathaye.pdf).

## Reproduction

The Lean source archive is self-contained and has no Mathlib dependency:

\`\`\`sh
unzip MO504074_Lean_Source.zip
cd MO504074_Lean
lake clean
lake build
\`\`\`

Run the independent checker from this directory:

\`\`\`sh
python3 verify_mo504074.py
\`\`\`

## Files

- [paper.pdf](paper.pdf) — original seven-page manuscript.
- [paper.tex](paper.tex) — original LaTeX source.
- [MO504074_Lean_Source.zip](MO504074_Lean_Source.zip) — complete standalone Lean project.
- [verify_mo504074.py](verify_mo504074.py) — independent Python checker.

## Sources

- [Original MathOverflow question](https://mathoverflow.net/questions/504074)
- [Left to Solve entry](https://lefttosolve.com/p/mo-504074) — still listed as open and without a Lean statement in the checked snapshot.
- [Lipman–Sathaye, *Jacobian ideals and a theorem of Briançon–Skoda*](https://www.ms.uky.edu/~sohum/ma561/affgeom/BrSkThm_Lipman-Sathaye.pdf)
