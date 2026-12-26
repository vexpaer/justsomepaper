# Exact LOCC cost of antisymmetric support states

**December 26 priority and quantitative update.** Matthew Liston's [public October 22 manuscript](https://doi.org/10.5281/zenodo.23579771) already proves the one-ebit antisymmetric endpoint, exact all-copy purity/equality and arbitrary-CPTP companion statement. The December proof here is independent, not first public reporting of that endpoint. The [new collective-phase and rank-adaptive stability refinement](minimum-cost-locus/collective-rank-stability/) improves unrestricted constants in dimensions 3–8, supplies dimension-independent constants for local marginal rank at most five (d≥6), and strengthens the logarithmic cost gap. These new bounds are analytic, not newly Lean-formalized. See [priority audit](minimum-cost-locus/collective-rank-stability/PRIORITY.md) and [current rating](RATING.md).

The [stability and logarithmic strong-converse refinement](minimum-cost-locus/stability-refinement/) gives a sharper mixed-marginal Slater bound, improves the local stability constants (e.g. d=4: 44→12; d≥9: 8d→(3d−1)/2), and replaces the quadratic cost-gap lower bound by a logarithmic one. The [arbitrary-companion note](arbitrary-companion/) explains the all-dimensional norm theorem already proved in the December 10 minimum-cost-locus manuscript. These arguments are analytic and not newly Lean formalized.

The [orthogonal-twirl strong-converse supplement](orthogonal-twirl-strong-converse/) proves equality of the exponential and ordinary dilution thresholds for all Werner, isotropic, and Weyl Bell-diagonal states, and separately for every two-qubit state. It includes parallel and adaptive sequential channel consequences.

The [isotropic exponential strong-converse supplement](isotropic-exponential-strong-converse/) proves that the exponential converse threshold equals the ordinary LOCC cost in every dimension. It also applies to qubit Bell-diagonal states and depolarizing-channel simulation. The higher-dimensional cost value is not asserted.

The [separability threshold supplement](symmetry-threshold-cost/) gives the optimal one-copy qubit-extraction instrument, the sharp isotropic LOCC cost order near separability, and exact fixed-copy leading formation coefficients for both isotropic and Werner states. It does not evaluate the higher-dimensional regularized coefficient.

The [two-isotropic additivity supplement](two-isotropic-additivity/) proves exact formation additivity for two arbitrary isotropic states, with different dimensions and fidelities allowed, and sharp two-factor depolarizing log-Sobolev tensorization. It does not claim all-copy additivity.

The [coherent type correction supplement](coherent-type-correction/) proves an exact pure-block mean-sector variational principle for orthogonal local twirls, an unrestricted Werner endpoint slope reduction, and an equivalence between isotropic cost additivity near the pure endpoint and sharp qudit log-Sobolev tensorization. Higher-dimensional optimum values are not asserted.

The [mixed Werner endpoint supplement](mixed-werner-endpoint/) proves exact linear asymptotic order for the LOCC formation-cost deficit in every fixed dimension, and an optimal-order norm plateau. The exact interior cost for dimensions at least three remains open.

The [minimum-cost locus supplement](minimum-cost-locus/) classifies all states on any block of antisymmetric supports with minimum LOCC cost, and proves a strict quantitative strong-converse gap outside the convex hull of products of simple wedges.

The [strong-converse supplement](strong-converse/) proves strict exponential LOCC irreversibility and evaluates the large-dimension relative entropy limit.

The [all-dimensional supplement](all-dimensions/) proves the one-ebit LOCC cost in every local dimension, and exact purity for arbitrary mixed-dimensional products. The earlier v1.0.0 and v1.1.0 scopes are described below.

The [dimension-five supplement](five-dimensional/) extends the one-ebit theorem to local dimension five and gives finite-power results through dimensions six to nine. The original v1.0.0 scope is described below.

**Ximing Wang**, December 2026. [Paper (PDF)](antisymmetric-ququart-exact-cost.pdf) · [LaTeX](antisymmetric-ququart-exact-cost.tex) · [Priority and scope](PRIORITY.md).

For the normalized projector `alpha_4` onto the antisymmetric subspace of two four-dimensional systems, the asymptotic vanishing-error LOCC entanglement cost is exactly **one ebit**. In fact `E_F(alpha_4^tensor n)=n` and the maximum reduced purity of a vector in its support is exactly `2^(-n)`, for every positive integer n. Products of simple wedges attain purity equality.

The proof is a strong maximal-output 2-norm theorem for a channel with a signed transpose in its Hilbert–Schmidt Gram map. It also yields arbitrary-companion output 2-norm multiplicativity for polarized Werner–Holevo channels and all-power operator-norm multiplicativity for arbitrary products in the high-polarization regime `x_i >= 1/d_i`. The original v1.0.0 did not determine the exact costs in local dimensions at least five. The later supplements settle the antisymmetric endpoint but not the general Werner-state question.

Analytic proof with exact supporting replay and a [standalone Lean 4.33.1 core-backbone formalization](lean/README.md) covering v1.0.0–v1.10.0 (12 library modules, 314 theorems, 132 axiom-audited, 0 sorry; Hilbert-space/analytic bridges remain in the manuscripts). To replay Python checks:
`python -m pip install sympy==1.14.0`, then `python verify_exact_cost.py`.
Verify the package with `sha256sum -c SHA256SUMS`. See [O.W.L. assessment](RATING.md).

## Zenodo archive

- Version 1.10.0: [10.5281/zenodo.25126105](https://doi.org/10.5281/zenodo.25126105) — Bundle of the all-dimensional primary manuscript and replay (GitHub v1.2.0) plus the orthogonal-twirl strong-converse supplement and replay (GitHub v1.10.0); not an archive of every intervening supplement or the separate Lean release.
- Concept DOI: [10.5281/zenodo.25126104](https://doi.org/10.5281/zenodo.25126104).
- Author: Ximing Wang.
