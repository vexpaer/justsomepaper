# Erratum — class-2 criterion in the supplied Google Doc

The supplied Google Doc proof draft gives an inconsistent fixed-parameter formulation of Theorem 5.2. In particular, it treats
\[
\langle u\rangle\cap\langle[g,u]\rangle\ne\{1\}
\]
as a criterion for an individual fixed multiset \(A(g,gu;m)\). This is false for a fixed \(m\).

Take
\[
D_8=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle,\quad
g=s,\quad u=r,\quad h=sr,\quad m=1.
\]
Then \([s,r]=r^2\), so
\[
\langle r\rangle\cap\langle[s,r]\rangle
=\langle r^2\rangle\ne\{1\}.
\]
Nevertheless, the multiset \(\{s^{[7]},sr\}\) has no product-one ordering: it is a product of eight reflections with exactly one reflection of the form \(sr\), so every ordering has product \(r\) or \(r^{-1}\), not \(1\).

This counterexample refutes the fixed-\(m\) reading only. The canonical TeX and Lean theorem is existential: a finite class-2 group admits some two-valued witness if and only if there exist \(g,u\) with the nontrivial cyclic-subgroup intersection. In the example above, \(m=2\) is a suitable witness. The TeX/Lean existential statement is not contradicted.

The Google Doc proof text should be corrected to match manuscript.tex and main_problem_5_6_class2_dichotomy before external citation.
