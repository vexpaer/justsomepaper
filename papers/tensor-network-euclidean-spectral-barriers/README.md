# Spectral Conversion Bounds on Triangulated Tensor Networks

**Author:** Ximing Wang. **O.W.L.:** 🦌 **A** / 70 (provisional; [assessment](RATING.md)). **Lean:** unformalized.

- **Closed surfaces:** Averaging the six merges of a proper four-coloring gives the necessary rate `log_D r ≥ 8 − 4√3`, improving the uniform equilateral bound (15/14). This is sharp for that family of merged three-block tests, not necessarily for unrestricted conversion.
- **Fixed tripartitions:** An exact scalar root optimizes the anisotropic certificate. The exhaustive icosahedron audit finds (81/74) as the best **three-block** certificate; the unrestricted threshold is open.
- **RVB:** The outer Koszul flattening of every grouped power (lambda^{otimes n}) is injective, so its border rank is at least (3^n+2). The standard folds on kagome/triangular families exclude rank-three GHZ preparation in the finite and border regimes. This does **not** separate asymptotic rank from (3). The prior EPR-triangle degeneration and square matrix exponent give (widetilde R(lambda)le2^{9/4}).

The [manuscript](paper.tex) separates face-incidence EPR bonds from singly counted geometric edges, corrects the prior spectral-region normalization, and does not use the unsupported strict asymptotic bound previously attributed to the alternating tensor. Run `python3 verify_round14.py` (SymPy) for the exact partition and matrix checks.
