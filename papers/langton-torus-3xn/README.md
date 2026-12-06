# Exact Quadratic Periodicity of Langton’s Ant on the 3 × n Torus

**Author:** Ximing Wang.

Manuscript dated November 27, 2026, by Ximing Wang. AI-assisted research and formalization.

For the initially all-white 3 × n torus with initial heading along the variable axis, n ≥ 2, the manuscript proves first grid reset at 6n+4, displacement −2 modulo n, a global black-cell bound of 8 (5 for n=2), and exact minimal full-state period n(6n+4)/gcd(n,2), including the mirror convention.

The formula was previously recorded numerically at [langtonsant.es](https://langtonsant.es/results.php?lang=en). Proof and formalization priority are provisional. This is distinct from OEIS A386970. The supplied Lean build is reported by the manuscript; independent CI verification is not yet established.

- [PDF](paper/langton_torus_3xn_paper.pdf)
- [TeX](paper/langton_torus_3xn_paper.tex)
- [Original ZIP](original/langton-torus-3xn-lean.zip)
- Lean source: LangtonTorus3xn.lean, extracted without conversion from the original ZIP.
