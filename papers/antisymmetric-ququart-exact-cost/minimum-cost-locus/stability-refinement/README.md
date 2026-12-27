# Sharper Slater stability and logarithmic strong converse

The [December 26 refinement](../collective-rank-stability/) supersedes these constants in dimensions 3–8 and adds low-rank uniform bounds. Its [priority audit](../collective-rank-stability/PRIORITY.md) credits Liston's October 22 public endpoint proof and related phase/rank estimates; the current text is the historical December 24 refinement.

**Ximing Wang**, December 24, 2026. [PDF](stability-refinement.pdf) · [LaTeX](stability-refinement.tex) · [Exact replay](verify_stability.py).

For a local input marginal τ, the largest squared simple-wedge fidelity is at least Tr(τ²)−3p₀ = 1−2p₂−3p₀, by combining every eigenvector's Slater bound. It is also the largest purification overlap with a simple wedge times a companion vector.

The existing arbitrary-linear-companion purity theorem then admits strictly stronger stability constants: C′₂=0, C′₃=6, C′₄=12 (was 44), C′₅=108/7 (was 72), and C′d=max(8(d−2)/(d−4),(3d−1)/2) for d≥6 (was 8d). In particular C′d=(3d−1)/2 for d≥9. These are valid constants, not claimed optimal.

For a block of m sites and C′=½∑C′di, exact optimization of the existing tilted witness yields the lower bound E_C(ρ)≥m−log₂(1−D(ρ)²/(4C′)), with exponential strong converse below it. This strictly improves both the constants and the earlier quadratic gap for every nonzero distance to the product-Slater hull. For homogeneous large d, the leading quadratic coefficient improves by a factor approaching 16/3.

The [December 10 minimum-cost-locus manuscript](../minimum-cost-slater-locus.tex) already proved the all-dimensional arbitrary-linear-companion statement, using the cyclic trace step. The [separate explanatory note](../../arbitrary-companion/) is not a new priority claim. The genuine December 24 advances are the all-eigenvector estimate and sharper local constants/logarithmic gap. Exact algebra replay passed (10,000 mixture cases, 10,000 two-slice checks, 9,995 dimensions, 10,000 tilt identities). No claim of general Werner interior cost or new Lean coverage; priority on the refinement remains provisional.
