# Fallon-Warnberg Conjecture 2 - v1.0.0

Initial repository release of the exact fixed-difference rainbow-number formula and the sharp resolution of Conjecture 2.

- Proves rb([m] × [n], δ, 3) = 1 + Σᵢ (⌊|Dᵢ|/2⌋ + 1).
- Shows equality with the conjectured all-step expression iff every diagonal has length at most 5; gives explicit counterexamples beginning at length 6.
- Proves the parallel-direction additivity companion theorem.
- Includes Lean 4.36.0 source, a named-theorem axiom audit, and a standard-library Python verifier.
- Corrects the manuscript's attribution of the exact one-dimensional anti-van der Waerden formula to Berikkyzy-Schulte-Young (2017), and fixes the unused Python helper's n=7 boundary case.
- Documents the Lean coverage boundary: signed-direction reflection and global construction of awVal are not formalized.

The mathematical and Lean priority assessments are provisional. See PRIORITY.md and SCOPE_AUDIT.md.
