# Global hyperbolicity of 2D-GHSWME at arbitrary moment order

**Author:** Ximing Wang.

[Zenodo preprint v1.0.0](https://doi.org/10.5281/zenodo.24793897) · DOI `10.5281/zenodo.24793897`

The paper proves real diagonalizability of the directional Jacobian of the rotationally invariant two-dimensional Globally Hyperbolic Shallow Water Moment Equations for every integer moment order (N ge 1), positive (gh), and unit direction. It proves strict hyperbolicity when the first velocity moment in that direction is nonzero, and gives a complete eigenbasis at the degenerate states. It treats the intended rotationally invariant formulation of Bauerle–Christlieb–Ding–Huang, with the typesetting correction in the displayed (B_G) entry explained in the paper.

The proof reduces the longitudinal moment block to a principal submatrix of the transverse block. A positive-pivot factorization bounds both spectra in ((-1,1)); strict tridiagonal interlacing separates them. See [the priority review](PRIORITY.md). Mathematical and Lean priority are provisional and are not claims of external recognition.

- [Corrected paper](paper.pdf) and [LaTeX source](paper.tex).
- [Original research package](original.zip), preserved byte-for-byte. The corrected manuscript uses the **subdiagonal** factors in both backward-eigenvector products, as the original Lean source already did; it also fixes the shifted pivot index in the abstract and identifies the actual missing factor in the published preprint display.
- [Independent Python replay](verify.py), including finite checks through order 120. The arbitrary-order result comes from the proof, not from this replay.
- Lean 4.36.0, no Mathlib dependency. A local clean build and audits of `GHSWME.ghswme_globally_hyperbolic` and `GHSWME.ghswme_strictly_hyperbolic` passed. The custom algebraic field interface assumes only the ordered-field operations and polynomial intermediate value property used by the proof.

To reproduce, unzip `original.zip`, enter its `lean_ghswme/` directory and run `lake build`. The [GitHub workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/ghswme-global-hyperbolicity.yml) also audits the two main theorems and replays the Python checks.
