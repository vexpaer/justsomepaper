# Mathematical and reproducibility audit

Internal proof review, 2026-12-31. No external referee or Lean verification.

1. Surjective spectral factor: zero eigenvalues are removed before projection, so the target projective dimension is exactly r+q−1.
2. Constructibility and closure: the image is constructible over C, so its Zariski closure agrees with its Euclidean closure. The homogeneous sign condition is closed and excludes the negative projective subspace even near the base locus. Projective dimension intersection gives d≤r−1.
3. The rank-d differential of the rational map at a smooth general point yields d independent coordinate tangent directions from the local factors. Restriction to the corresponding product of projective linear subspaces has dense image and thus spans the target. Surjectivity and Sylvester inertia establish compression, including arbitrary nullity.
4. Sharpness: anti-diagonal sums have no nonzero product in the orthogonal complement by polynomial multiplication. The explicit Mahler-measure estimate supports the rational negative weight; the dimension budget permits arbitrary positive and negative eigenspaces of the required dimensions. Prior maximum-negative decomposable constructions plus PSD adjustments establish the separate decomposable assertion.
5. Saturation: the slice is an isomorphism onto the spectral target. Its projective image is the whole smaller Segre. All remaining product images are decomposable; each fixed-input linear subspace has one fixed ray. Comparing independent local images establishes factorization, and hence actual support, not merely existence of a compression.
6. Recomputed finite dimension formulas, budget optima, special low-dimensional cases, rational Helmert orthogonality and sampled exact product inequalities. `verify.py` replay passed 147,251 checks; see `verify.log`. They are supplementary checks and are not universal certificates.

Limitations: no claim of complete numerical spectra, classification of indecomposable-only inertias, all NPT-only inertias, or unrestricted APPT–AS equivalence. External review and formal verification remain pending.

## January 1: exact minima and first inertia rows at border ranks seven through nine

[Supplement PDF](multipartite-border-rank-seven-nine-minima/paper.pdf) · [Audit](multipartite-border-rank-seven-nine-minima/AUDIT.md). Exact unrestricted minimum ranks R7=50, R8=57, R9=64; exact minimum positive rows r=49,56,63 with maximal negative counts 15,8,1 respectively, all attainable iff at least six nontrivial factors. Level-ten minimum narrowed to 75≤R10≤81 via four greedy bases and Boolean hyperplane obstruction. Analytic proof using prior R6 certificate and CGG; no Lean or external review. Provisional O/92 retained after six-axis review.

## January 1: complete unrestricted border-rank-eight inertia envelope

[Supplement PDF](multipartite-border-rank-eight-envelope/paper.pdf) · [Audit](multipartite-border-rank-eight-envelope/AUDIT.md). January 1, 2027: Complete unrestricted border-rank-eight inertia envelope: Q8(r)=2^d−8(d+1) for r=8(d+1)+s, d≥6, 0≤s≤7, zero below r56; all intermediate counts, sharp ambient truncation with ≥d active factors and necessity for attaining the unrestricted maximum. Two-sided tangent/evaluation splitting (Abo–Ottaviani–Peterson credited), four exceptional eight-vertex tuples, 8,695,073 rank-certified branches and 168,599 direct rank tests with clean exact replay; entropy induction all rows. No exact all-budget smaller-factor law, numerical spectra, external review or Lean claim. Six axes reviewed, provisional O/92 retained.

## January 1: first six border-rank-nine inertia rows

[Supplement PDF](multipartite-border-rank-nine-first-six-rows/paper.pdf) · [Audit](multipartite-border-rank-nine-first-six-rows/AUDIT.md). Exact Q9(r)=1 at r=63–68, attainable iff at least six active factors and N≥r+1; zero below r63. Five newly closed rows, recursive incidence bounds, nine exceptional tuples, 31,191,821 two-field certified branches, 134,658 direct rank certificates and fourteen incidence exclusions; fresh independent core replay also passed. No claim for r≥69, full level-nine envelope, numerical spectra, external review or Lean. Provisional O/92 retained after six-axis review.

## January 1: complete unrestricted border-rank-nine inertia envelope

[Supplement PDF](multipartite-border-rank-nine-envelope/paper.pdf) · [Audit](multipartite-border-rank-nine-envelope/AUDIT.md). Exact Q9(r)=2^d−9(d+1), r=9(d+1)+s, d≥6, 0≤s≤8; zero below r63. All intermediate counts and sharp ambient truncation for ≥d active factors. Recursive strengthened incidence and exact finite rank inputs close all nine initial unrestricted rows, then entropy induction covers every later band. Six nontrivial factors necessary through r69, but not claimed at all later budgets. 179,122,691 new certified branches and 12,250 direct ranks in two fields; no Lean or external review. Provisional O/92 retained.

## January 2: complete border-rank-ten first inertia row

[Supplement PDF](multipartite-border-rank-ten-first-row/paper.pdf) · [Audit](multipartite-border-rank-ten-first-row/AUDIT.md). January 2, 2027: Complete first positive-count row at border rank ten. For r=80, N≥80, maximum negative multiplicity is 0 with at most five nontrivial factors, 16 with six and 48 with at least seven; every smaller count attainable. All size81 ideals with ≥8 occupied categories are dominant by exact 18-tuple closure (6,462 factor checks, 3,710 rank-certified link branches, 124 explicit support exceptions excluded analytically, 157,572 direct incremental/rollback rank checks). Higher rows, numerical spectra, Lean and external review remain open. Provisional O/92 retained after evidence review.

## January 2: complete unrestricted border-rank-ten through twelve envelopes

[Supplement PDF](multipartite-border-rank-ten-twelve-envelope/paper.pdf) · [Audit](multipartite-border-rank-ten-twelve-envelope/AUDIT.md). January 2, 2027: Complete unrestricted border-rank-ten through twelve envelopes, Q_k(r)=2^d−k(d+1) at r=k(d+1)+s, d≥7, 0≤s<k, zero below r=8k. All intermediate counts and sharp ambient truncation with ≥d active factors; full maximum iff ≥d with sufficient ambient dimension. Quantitative smaller-factor gaps. Exact minima R11=89, R12=97, R13=105, R14=113, R15=121, and exact first positive rows in every format through rank fifteen: at r=8k, q maxima 0, max(0,96−8k),128−8k for ≤5,6,≥7 active factors. Hamming tangent cover and first-vertex bound yield 130≤R16≤145. Exact initial-band incidence, 20 rank-twelve tuple closures via graph ranks and tangent-relation perturbation, two-field finite three-jet replay. No exact higher-row restricted-format envelope, level13+ unrestricted envelope, numerical spectra, Lean or external review. O/92 retained.

## January 2: complete unrestricted border-rank-thirteen inertia envelope

[Supplement PDF](multipartite-border-rank-thirteen-envelope/paper.pdf) · [Audit](multipartite-border-rank-thirteen-envelope/AUDIT.md). January 2, 2027: Complete level-13 unrestricted envelope Q13(r)=2^d−13(d+1) at r=13(d+1)+s, d≥7, 0≤s≤12; zero below r104. Every intermediate count and sharp ambient truncation with ≥d active factors; full attainment iff ≥d when ambient dimension permits. Fewer than d factors lose at least ceil((2^d−24(d+1))/(d+2)) negatives in d≥8 bands. All 38 unrestricted and 42 restricted initial tuples resolved: rank-three seven-vertex certificates, new four-sample tangent-relation separation (even kernel dimension 11), and two-link 5+4+4 interpolation. 48 exact runs, 63,030 rank-certified branches, 2,058 independent direct rank checks. No exact level14+ entire envelope, smaller-format higher rows, Lean or external review. Six axes reviewed; provisional O/92 retained.

## January 2: complete unrestricted border-rank-fourteen envelope

[Supplement PDF](multipartite-border-rank-fourteen-envelope/paper.pdf) · [Audit](multipartite-border-rank-fourteen-envelope/AUDIT.md). January 2, 2027: Complete unrestricted border-rank-fourteen envelope Q14(r)=2^d−14(d+1) at r=14(d+1)+s, d≥7, 0≤s≤13; zero below r112. Every intermediate count, sharp ambient truncation and exact physical-factor threshold. For d≥8, fewer than d factors force loss at least ceil((2^d−26(d+1))/(d+2)). Clean recursive incidence closes all but 58/65 initial tuples, then partial-rank tangent recovery with one/two extra variables and flexible three-layer corner interpolation close all. 74 runs across both primes, 919,666 rank-certified branches, 29,706 independent direct rank checks. No exact rank15+ complete envelope, smaller-format higher rows, Lean, or external review. Six axes reviewed; provisional O/92 retained.
