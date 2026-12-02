# Three-neighbour reduction of the even-N spectral conjecture

> **Historical note:** this intermediate work is superseded for the all-dimensional statement by [ALL-N-SPECTRAL-PROOF.md](ALL-N-SPECTRAL-PROOF.md), December 2. Its original scope and earlier open-status statements are preserved below.

2026-12-02. **A sufficient local inequality; not an all-dimensional proof.** This note gives an exact analytic reduction from the remaining even-N spectral gap to an inequality using at most three neighboring vortices on either side of a cut and a prefix moment. Exact integer certificates extend the proven even-dimensional range to 256, with a gap greater than 11/10 (the existing 4--128 stronger 1.99 certificates remain intact).

## 1. Cauchy residues without long products

Use an even ordered symmetric equilibrium x=(-r_m,...,-r_1,r_1,...,r_m), with 0<r_1<...<r_m, and alternating unit signs. Put a_i=(-1)^(i-1) r_i (global sign can be reversed). The other charge set consists of -a_i. Define the positive residue

    d_i = product_j |a_i+a_j| / product_{j!=i} |a_i-a_j|.

The Cauchy orthogonal matrix and bipartite Laplacian of the manuscript, folded onto the reflection-even sector, give the positive graph Laplacian L with off-diagonal edge weights w_ij=d_i d_j/(a_i+a_j)^4. The full Hessian's even compression H_even dominates L. The conformal displacement v=x^2 is an equality case of the Cauchy SOS (K is symmetric), so L t=H_even t where t_i=r_i^2. At equilibrium Hx^2=2x^2-1, hence L t=2t-1 and sum_i t_i=m/2.

Fix cut k between r_k and r_(k+1), write p=r_k, q=r_(k+1), g=q-p. The exact nearest-edge weight satisfies

    g^2 w_(k,k+1) = d_k d_(k+1)/g^2
                    = product_{ell=1}^{left_count} f(D_ell)^((-1)^(ell+1))
                      product_{ell=1}^{right_count} f(E_ell)^((-1)^(ell+1)),
    f(z)=z/(z+g).

Here D_ell is the distance from p to the ell-th vortex to its left in the FULL ordered x, excluding q; E_ell is the distance from q to the ell-th vortex to its right. This follows by cancelling the mutual distance factor g^2 in the product of residues: neighboring charges are opposite, so for the nearest outside vortex on either side the factor is f; successive factors alternate between reciprocal and direct.

Each side has strictly increasing distances. Since f is increasing, the product remaining after an odd number h of factors is >=1: group successive reciprocal/direct factors f(D_(2j))^(-1) f(D_(2j+1))>=1, with a possible final reciprocal >=1. If fewer than h terms are available, use all. In particular the two three-term truncated products, denoted R_k, give

    g^2 w_(k,k+1) >= R_k.

No approximation enters this inequality.

## 2. Exact cut flux and path gap

Define g_t=t_(k+1)-t_k and c_k = sum_{i<=k<j} w_ij(t_j-t_i)/g_t. Summing L t=2t-1 over the first k indices cancels all internal edges, giving the exact formula

    c_k = (k-2 sum_{i<=k} r_i^2)/(r_(k+1)^2-r_k^2) > 0.

Let P be the path Laplacian with these conductances c_k. Then Pt=2t-1, by telescoping across the cuts. P1=0 and its second eigenvalue is exactly 2: on the quotient by constants the adjacent-difference map D induces a tridiagonal matrix B whose diagonal is 2c_k and off-diagonals are -c_(k-1), -c_(k+1). The vector of positive t-gaps is an eigenvector of B for eigenvalue 2; shifting by a sufficiently large multiple of the identity and applying Perron-Frobenius proves 2 is the simple minimum of the quotient spectrum. The dimension-one quotient is immediate.

For any gamma>1/2, the following explicitly computable inequalities, for every k, suffice:

    R_k > gamma * (r_(k+1)-r_k)/(r_(k+1)+r_k)
                    * (k-2 sum_{i<=k} r_i^2).              (Local-3)

Indeed the right side is gamma*g^2*c_k, and the residue bound proves w_(k,k+1)>gamma*c_k. Positivity of the remaining graph edges gives L>gamma P on the orthogonal complement of constants. Thus lambda_2(H_even)>2 gamma>1. The odd block equals H_even+2C for a positive definite signed Cauchy Gram matrix C, and contains the exact eigenvector r of eigenvalue 1. By the min-max principle its second and subsequent eigenvalues exceed 2 gamma. Consequently lambda_3(H)>2 gamma, so the instability count of Conjecture 4.6 follows by the established spectral inertia reduction.

This replaces a global residue product and dense spectral comparison by a fixed-size local product plus one prefix moment. Proving Local-3 uniformly at actual equilibria, for any gamma>1/2 or directly with gamma=1/2 and strict inequalities, would complete the remaining case.

## 3. Optional fully local condition

The prefix flux can also be written as

    k-2 sum_{i<=k}r_i^2
      = sum_{i<=k<j} (-1)^(i+j+1) 4r_i r_j/(r_j^2-r_i^2).

For any odd h, retain the nearest h radii on either side of this positive-half cut, or the full side if shorter. This is an upper bound for the full signed double sum: expand 4r_i r_j/(r_j^2-r_i^2) = 4 sum_{n>=0} (r_i/r_j)^(2n+1), and apply the alternating-series upper bound separately to each of the two nonnegative monotone finite sums for every n. Thus replacing the prefix moment in (Local-3) by this odd rectangular truncation gives a sufficient condition entirely local in the geometry. It is more conservative; in particular a small truncation need not certify outer cuts.

## 4. Why equilibrium is necessary

The nearest-edge criterion with gamma=1/2 does NOT hold for arbitrary symmetric ordered configurations. For example take positive radii (1,20,21,40). Direct rational evaluation at the first cut gives w_12 / c_1 < 1/2, where c_1 is defined using the graph cut flux rather than the equilibrium moment formula. Thus a proof of (Local-3) must use the force equations or a valid consequence of them; interlacing alone is insufficient.

A second tempting shortcut is to assert inverse positivity for the quotient of H_even on adjacent differences for every ordered configuration. This too fails for the same radii. These counterexamples are to proof strategies only, not to Conjecture 4.6, because the radii are not an equilibrium.

## 5. Exact certificate (finite range)

The archived witnesses through N=128 and the new rational witnesses for N=130,132,...,256 have denominator S=10^24. The exact verifier encloses the force residual in units 1/Q, Q=10^40, and uses the verified real-model antimonotonicity theorem to show the true equilibrium is within Euclidean distance 10^-18. Every coordinate is therefore within E/S, E=10^6. For each odd factor f(D), use D_min=D_hat-2E/S and g_max=g_hat+2E/S; for each even reciprocal factor use D_max and g_min. These bound R_k below by an exact rational. Bound the prefix moment above by replacing each positive r_i by its lower endpoint and bound g/(p+q) above using g_max and p+q_min. All comparisons are integer cross multiplications.

The verifier checks Local-3 with gamma=11/20 for every cut and every even N=4,6,...,256, and hence lambda_3(H)>11/10. The separate exact Bareiss certificates retain the stronger bound >1.99 through 128. The new method has O(N^2) arithmetic operations for residuals and O(N) for the local spectral inequalities, without dense eigenvalue or determinant calculations. Integer bit complexity is not included in this operation count.

Reproduce:

    python3 verify_even_n_local.py

The three-neighbour bound is proved as a mathematical lemma; the remaining all-dimensional geometric inequality is unproved. No new Lean spectral theorem or external priority claim is made.
