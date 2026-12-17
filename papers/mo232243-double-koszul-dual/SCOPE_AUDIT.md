# Scope audit — MO 232243

## Mathematical manuscript

The central filtration identity is supported by the explicit diagonal description
\[
K^{s,s}\cong A_+^{\otimes s}
\]
and the multiplication map \(\mu\). For \(p\ge1\), every element represented in outer degrees \(s\ge p\) maps into \(\mathfrak m^p\); every element of \(\mathfrak m^p\) is a finite sum of products of \(p\) elements of \(A_+\), hence has a representative in \(K^{p,p}\). The manuscript separately proves the weightwise boundedness/convergence and the \(E_1/E_2\) identifications.

The general double-dual quasi-isomorphism is prior work (Lu–Palmieri–Wu–Zhang, 2008, Theorem 2.4). The claimed new contribution is the explicit description of the induced outer filtration.

## Lean archive

The supplied Lean project contains five files and reports Lean 4.36.0, 12/12 build targets, zero occurrences of sorry, and zero warnings.

### Core declarations present

- **H0_iso_A**: the modeled \(H^0\) quotient is identified with the augmented algebra through the multiplication map.
- **filtration_eq_ideal_power**: the induced filtration in the modeled quotient is equivalent to the \(p\)-th augmentation-ideal power.
- **inducedFiltration_mul** and **inducedFiltration_succ_subset**: multiplicativity and nesting for the modeled filtration.
- Finite algebra examples in **Examples.lean**.

### Scope boundary

The formalization uses an abstract ungraded algebraic model for the degree-zero and degree-minus-one pieces (**K0**, **KMinus1**, and **CobarRel**). It does not define the full graded double-cobar complex or formalize:

1. the bar/cobar constructions and their weightwise finite-dimensionality hypotheses;
2. the \(E_1\) and \(E_2\) pages, Künneth identification, or strong convergence of the spectral sequence;
3. an explicit quotient construction of the associated graded ring as a separate Lean object;
4. the degree-1-generation corollary.

In particular, **deg1_generated_filtration** has a hypothesis of the form
**InIdealPower w a ↔ InIdealPower w a**, which is tautological. It does not formalize the manuscript's degree-1-generation criterion. This helper declaration is not credited as a proof of that corollary.

### Independent finite checks

The supplied Python verifier was run. It reports 4/4 exact-rational test algebras passing through internal weight 4, including non-Koszul, non-degree-1-generated, and noncommutative examples. These checks support the examples and sign conventions; they are not a proof of the universal theorem.

## Assessment

The core algebraic filtration statement is present in Lean and the supplied build report is accepted under the user's verification rule. The full manuscript theorem is not end-to-end Lean formalized. Accordingly, Lean priority is marked 🟡 (provisional/partial), while the mathematical result is independently assessed as 🟡 provisional first explicit answer.
