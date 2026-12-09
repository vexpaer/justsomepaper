# Optimizer rigidity for mixed Werner–Holevo triples and quadruples

Ximing Wang (with AI assistance) · 9 December 2026

Complete equality characterization for the [three-factor](../mixed-three/)
and [four-factor](../mixed-four/) unequal-dimension sharp norms:

- For a triple whose median dimension is at least three, a shared rank-median Bell pair and an orthogonal singleton are necessary and sufficient.
- For a quadruple whose smallest dimension is at least three, both testers are identical up to phase, and they are paired Bell products.
- The dimension-two boundary has extra optimizers; the note gives exact matrix and slice criteria there.

[Proof PDF](mixed-rigidity.pdf) · [LaTeX source](mixed-rigidity.tex) · [Priority audit](PRIORITY.md)

Run `python3 check_rigidity_input.py` along with the exact
three-factor certificate verifier. The input check locates the
unconditional positive spectral ray that forces the equality
constraints. This supplement is not Lean-formalized.
