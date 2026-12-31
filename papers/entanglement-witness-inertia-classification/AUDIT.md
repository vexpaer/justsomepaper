# Mathematical and reproducibility audit

Internal proof review, 2026-12-31. No external referee or Lean verification.

1. Surjective spectral factor: zero eigenvalues are removed before projection, so the target projective dimension is exactly r+q−1.
2. Constructibility and closure: the image is constructible over C, so its Zariski closure agrees with its Euclidean closure. The homogeneous sign condition is closed and excludes the negative projective subspace even near the base locus. Projective dimension intersection gives d≤r−1.
3. The rank-d differential of the rational map at a smooth general point yields d independent coordinate tangent directions from the local factors. Restriction to the corresponding product of projective linear subspaces has dense image and thus spans the target. Surjectivity and Sylvester inertia establish compression, including arbitrary nullity.
4. Sharpness: anti-diagonal sums have no nonzero product in the orthogonal complement by polynomial multiplication. The explicit Mahler-measure estimate supports the rational negative weight; the dimension budget permits arbitrary positive and negative eigenspaces of the required dimensions. Prior maximum-negative decomposable constructions plus PSD adjustments establish the separate decomposable assertion.
5. Saturation: the slice is an isomorphism onto the spectral target. Its projective image is the whole smaller Segre. All remaining product images are decomposable; each fixed-input linear subspace has one fixed ray. Comparing independent local images establishes factorization, and hence actual support, not merely existence of a compression.
6. Recomputed finite dimension formulas, budget optima, special low-dimensional cases, rational Helmert orthogonality and sampled exact product inequalities. `verify.py` replay passed 147,251 checks; see `verify.log`. They are supplementary checks and are not universal certificates.

Limitations: no claim of complete numerical spectra, classification of indecomposable-only inertias, all NPT-only inertias, or unrestricted APPT–AS equivalence. External review and formal verification remain pending.
