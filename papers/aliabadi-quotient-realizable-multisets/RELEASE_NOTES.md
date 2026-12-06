# Aliabadi quotient-realizable multisets — v1.0.0

This release contains:

- A complete affirmative proof of Aliabadi's Problem 5.5 for every finite nonabelian group, with a sharp support bound of three.
- An exact necessary-and-sufficient criterion for Problem 5.6 within finite groups of nilpotency class at most two.
- The infinite Heisenberg obstruction family and the order-27 split between \(\mathrm{Heis}_3\) and \(M_{27}\).
- Pure Lean 4.36.0 source with an axiom audit, the manuscript source, and a zero-dependency Python verifier.

**Scope:** this release does not claim a full classification for Problem 5.6 over arbitrary finite nonabelian groups. The supplied Google Doc's fixed-\(m\) formulation is corrected in ERRATA.md; the TeX and Lean use the existential class-2 criterion.

The release is published only after the repository CI successfully builds Lean, checks the exported theorem axioms, runs the Python verifier, and compiles the manuscript.
