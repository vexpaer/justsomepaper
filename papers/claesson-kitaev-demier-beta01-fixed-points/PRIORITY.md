# Priority assessment — 2026-12-05

**Mathematical proof:** provisional first full resolution of Conjecture 13 (all n ≥ 2). **Lean:** first located full formalization; supplied manuscript reports Lean 4.36.0, 14/14 build jobs, zero sorry and warnings, core axioms only. Independent CI is configured.

Prior work:
- [Claesson, Kitaev and de Mier, AJC 61 (2015), 1–18, Conjecture 13, p.15](https://arxiv.org/abs/1210.3219) states the exact count and distinguishes the unresolved beta(0,1) case from beta(1,0).
- [Kitaev and de Mier, Graphs and Combinatorics (2014)](https://doi.org/10.1007/s00373-013-1336-6) treats beta(1,0), not beta(0,1).
- [Kitaev research statement, p.8](https://spider-v.science.strath.ac.uk/sergey.kitaev/research_statement.pdf) describes the beta(0,1) count as conjectural.
- [OEIS A003645](https://oeis.org/A003645) records the previously known numerical sequence, not a proof of this fixed-point interpretation.
- Public literature and GitHub searches did not locate earlier complete proofs or Lean formalizations. Priority remains provisional, pending external review.

The manuscript also gives a root-label-preserving parity bijection and quadratic generating function. Tutte's enumeration identity and the original involution properties are prior results; their reproving/formalization is not a new mathematical priority claim. No claim of an explicit bijection for Conjecture 16.
