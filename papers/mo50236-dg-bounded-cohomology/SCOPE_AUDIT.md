# Scope and correction audit

## Retained result

The mixed-sign degree-one square-zero theorem is retained. Its proof checks differential closure, closure under every homogeneous degree of the algebra action, and acyclicity in degrees n<p, p, and p+1. The quotient is bounded because K_p^n=M^n below p, while M^n=0 above b.

## Removed or downgraded claims from the supplied draft

1. **Nonpositive smart truncation:** standard prior art (Yekutieli 2016, §1.4); not claimed as new.
2. **Regularity characterization Q2:** removed. The proposed converse treated the residue field k as a DG-module concentrated in degree zero while setting negative-degree elements to zero. In general the DG-module differential rule then requires the image of d_A(A^-1) to act trivially on k; this was not assumed. The argument is invalid as written.
3. **Nonnegative general regular-ring application:** removed. The conditional split-quotient lemma does not establish that the required top-degree complement exists. Projectivity of M'^b alone does not imply projectivity of ker(d^{b+1}) or splitting of the surjection onto it.
4. **Degree-two obstruction claim:** removed. The displayed seven-dimensional module is bounded, but the supplied argument does not prove that [-2,2] is minimal among all quasi-isomorphic bounded models or that it obstructs all degree-two truncations. The Lean witness also did not encode H^0(N) ≅ Z and 2[u] ≠ 0 as complete theorems.
5. **Incorrect bibliography:** arXiv:2108.00984 is *Monopoles, twisted integral homology, and Hirsch algebras* by Francesco Lin and Mike Miller Eismeier, not a DG-module truncation paper. The incorrect citation has been removed.

## Formalization limitations

The Lean package verifies the K_p construction and acyclicity and includes a general quotient_cohomology_iso lemma. Its algebra interface omits explicit fields for associativity and unitality of multiplication and the derivation law for the algebra differential. The module interface encodes the module action and a sign-flexible differential-action law. Thus the code formalizes the abstract algebraic core, not the entire category of conventional DG-algebras and DG-modules.

The Python checks are finite exact-arithmetic examples, not proofs of the general theorem.
