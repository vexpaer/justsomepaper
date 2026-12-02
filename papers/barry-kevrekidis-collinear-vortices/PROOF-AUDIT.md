# Mathematical audit and formalization roadmap for Conjecture 4.6

Date: 2026-12-02. This is an internal proof review, not an independent external referee report. No new all-dimensional counterexample or mathematical gap was found in the following review. Priority is provisional and full Lean certification remains unfinished.

## Mathematical review

| Step | Check and conclusion |
|---|---|
| Original problem and model | Checked original arXiv:1306.1545v2 p.3, Cartesian equations (1)--(2), and Section 4.2, Conjecture 4.6. The plus interaction sign in the printed complex equation (4) is inconsistent with (1)--(2). The paper uses the latter, with positive trap and interaction parameters normalized to one. |
| Cauchy matrix and residues | Even partial fraction Q/P=1-sum d/(z-a); odd partial fraction Q/P=sum d/(z-a), sum d=1. Evaluation at poles of opposite charge and derivative give the column orthogonality. The odd constant column is orthogonal by evaluation. |
| Actual Hessian | Log determinant differentiation with *fixed* residue scalings at the base configuration gives H>=G. The two equality displacements x and, for even N, x^2 make K symmetric and establish Gx=x and Gx^2=2x^2-1. |
| Odd N | Reflection preserves charge. The odd block of G is a symmetric matrix with nonpositive off-diagonals and positive eigenvector r at eigenvalue 1. The ground-state identity and connected consecutive edges establish simplicity. The even block contains a principal submatrix H_-+2C with C a strictly positive definite signed Gram matrix. Interlacing leaves only the constant zero mode at or below one. |
| Even N folded Laplacian | Reflection reverses charges. With normalized symmetric pair basis, each folded weight is exactly d_i d_j/(a_i+a_j)^4 (no factor of two). The exact even quadratic mode gives the prefix cut flux and path gap 2. |
| Hyperbolic series | Pairing reflected vortices gives t_i=1/2+sum (-1)^(i+j)csch(u_j-u_i). Adjacent subtraction has mutual contribution 2 csch(delta), and remaining contributions have the negative sign of the alternating tails. Prefix summation cancels internal interactions and gives the product (1-U_n)(1-V_n). Normalization Z=g^2 c_k/ell=2 sinh(delta) sum rho_n(1-U_n)(1-V_n). |
| Residue identity | The adjacent mutual term is 4pq tanh(delta/2)^2; dividing by g^2 gives ell=4pq/(p+q)^2. Remaining log-ratio factors give B_loss=2 sum (1-rho_n)(U_n+V_n)/n. Absolute convergence follows from strictly positive log-gaps and finitely many tails. |
| Scalar bound | Replaced the earlier stationary-point argument by a three-derivative Taylor comparison with an explicit sum-of-squares polynomial decomposition. The constant 11/16 is strictly below log 2. |
| Uniform comparison | The weighted inequality (1-U)(1-V)<=1-(U+V)/2 gives log Z<=-D_loss/2. The pointwise scalar bound gives B_loss<=(11/32)A+D_loss/2. Since A<2, exp(-B_loss)/Z>exp(-11/16)>1/2. The adjacent-edge path comparison yields the strict even-N gap. |
| Physical spectrum | J=[0,S(H-I); S(I+H),0]. The product BC is similar to a real symmetric matrix congruent to H-I. With H's eigenvalues 0,1 and N-2 above one, its inertia is (N-2,1,1). The block characteristic polynomial gives N-2 positive real eigenvalues and their partners, one imaginary pair, and a double zero. Nonzero modes are semisimple. |

The finite certificates through N=256 are independent regression evidence, not required in the analytic proof. The spectral theorem concerns the constant-frequency particle ODE, not the full GPE. N=1 is a trivial equilibrium at the origin, while Conjecture 4.6 begins at N=3.

## Lean stage

The verified 4.5 result and prior v2.0.0 release remain unchanged. The new [Spectral.lean](real-lean/Spectral.lean) is included in the Mathlib build and the axiom whitelist audit. The expanded [CI run 46858833959](https://github.com/vexpaer/justsomepaper/actions/runs/46858833959), commit `5e148695c6e91989e356f2a83a6287a126ce327f`, passed (18,285 build jobs, all 17 spectral declarations using only `propext`, `Classical.choice`, `Quot.sound`). Earlier attempts encountered Lean elaboration problems and were revised.

The new declarations are:

- scalar_exponential_bound, gamma_gt_half, cut_comparison_of_bounds, mode_loss_bound, mode_loss_unconditional, alternating_tail_product_bound, cut_comparison_of_summable_modes: scalar and infinite-series comparison, the latter with explicit summability and geometric-identity hypotheses;
- hessian_constant, hessian_position, hessian_equilibrium_position, sum_even_charges, hessian_equilibrium_square: actual Hessian operator and its basic exact modes;
- folded_pair_hyperbolic: the concrete real reciprocal/log-radius identity;
- ground_state_identity, ground_state_term_nonneg, ground_state_lower_bound, ground_state_strict_of_edge: finite-dimensional matrix comparison with explicit eigenvector and sign hypotheses.

The successful build verifies these 17 new declarations, not all of Conjecture 4.6. Remaining tasks: prove the alternating tails and their concrete summability, exact hyperbolic series and residue-product identities, Cauchy determinant and differentiation/SOS, folded Laplacian identification and path gap with connectivity, strict signed Gram positivity, parity compression and actual Jacobian and inertia. The final target must express the physical finite-dimensional vortex model and its eigenvalue multiplicities for arbitrary N>=3, rather than an abstract theorem assuming the conclusion. Require the same standard-axiom whitelist, and only then label 4.6 Lean verified.

## Second-stage spectral formalization (December 2)

[CI run 46862114434](https://github.com/vexpaer/justsomepaper/actions/runs/46862114434), commit `c3c0e7b17ce435991808eb6d62953ebb39b83030`, successfully compiled and audited 18 additional declarations in [SpectralBridge.lean](real-lean/SpectralBridge.lean). All depend only on the standard Lean axioms. This brings the verified spectral declarations to 35 (55 audited real-model declarations including the original 20).

The checked results include the actual reciprocal-force derivative, the actual Hessian quadratic-form nonnegativity for every ordered configuration, the odd exponential and logarithmic series, and boundedness and summability of finite alternating exponential tails. The Hessian PSD proof uses the previously verified force antimonotonicity directly, independently of the Cauchy determinant argument.

Further source work is present in [EvenFold.lean](real-lean/EvenFold.lean), [CutSeries.lean](real-lean/CutSeries.lean), and [CutLoss.lean](real-lean/CutLoss.lean): actual even-coordinate folding, normalized cut series, adjacent equation subtraction and A<2, cross-cut flux and prefix moment, and logarithmic loss B. These 55 further declaration targets are **not yet counted as verified**; earlier CI attempts had elaboration errors, revised versions are in [CI](https://github.com/vexpaer/justsomepaper/actions/runs/46864078237). The actual Cauchy residue weight/flux identification, determinant/SOS comparison H>=G, parity/path spectral gaps, and physical Jacobian inertia/count remain to be formalized. No all-dimensional 4.6 Lean theorem or v3 release is asserted.
