# A finite twirl and a scalar Jensen bridge for E9

This note records a simplification of the final relative-entropy step of the
paper, not a new value for E9. The unrestricted determinant and channel
operator-norm theorems are verified by Lean 4.36.0 in
`QutritFull.lean` (main CI [52115102739](https://github.com/vexpaer/justsomepaper/actions/runs/52115102739)),
and **all four parts of this finite twirl, tensorization, scalar Jensen, Choi equivalence, and matrix-level spectral theorem bridge are now unconditionally verified in Lean 4.36.0 + Mathlib** across `QutritEntropy.lean`, `QutritEntropyTensor.lean`, `QutritEntropyEquiv.lean`, and `QutritEntropyMatrix.lean` (PR #18, CI [52310811965](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965): 49 libraries, 50 audit files, 635 unique audited theorems, `failures: []`, [artifact 18060950279](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965/artifacts/18060950279)). The
Werner-state twirling reduction and value interpretation are credited as in
the paper (Vollbrecht–Werner, Zhu–Chen–Hayashi, Christandl–Schuch–Winter).

## 1. A finite 48-element twirl is sufficient

Let $F(e_i\otimes e_j)=e_j\otimes e_i$, and let
$P_-=(I-F)/2$ on two qutrits. Its rank is 3. Let $G$ be the signed
permutation matrices in dimension 3: $Ue_i=\epsilon_i e_{\pi(i)}$,
where each $\epsilon_i\in\{+1,-1\}$ and $\pi\in S_3$.
Thus $|G|=48$. Define
$$
 T(X)=\frac1{48}\sum_{U\in G}(U\otimes U)X(U\otimes U)^*.
$$
For *every* complex 9-by-9 matrix $X$,
$$
 T(X)P_-=\frac{\operatorname{Tr}(P_- X)}{3}P_- . \tag{1}
$$

Proof: $T(X)$ commutes with every $U\otimes U$, by reindexing the finite
group sum. Diagonal signs have common eigenspaces comprising the span of
the three diagonal basis vectors and the two-dimensional spans
$\langle e_i\otimes e_j,e_j\otimes e_i\rangle$ for unordered pairs
$i\ne j$. Their characters are distinct: the latter are
$\epsilon_i\epsilon_j$, the former identically 1. Hence $T(X)$ preserves
each space. Within each pair space, the permutation interchanging $i,j$
has distinct eigenvalues −1 and +1, with antisymmetric and symmetric
eigenvectors respectively. Commutation implies that the antisymmetric
line is invariant under $T(X)$. Permutations act transitively on these
three antisymmetric lines, implying identical scalar action on them.
All signed permutations commute with $P_-$, so
$\operatorname{Tr}(P_-T(X))=\operatorname{Tr}(P_-X)$. Since
$\operatorname{Tr}P_-=3$, the scalar is precisely that in (1).

No Haar integration, unitary 2-design theorem, or characterization of the
whole symmetric block is required. In integer arithmetic, putting
$P_2=I-F$ and $S(X)=48T(X)$, (1) is equivalent to
$$
 S(X)P_2=8\operatorname{Tr}(P_2 X)P_2.
$$
The accompanying script verifies this on all 81 elementary matrices,
using both direct enumeration of all 48 actions and diagonal-character
averaging followed by six permutations. Since the statement is linear,
the elementary-matrix identities certify the finite matrix identity
over the complex numbers.

## 2. Tensorization and separability

For $n$ copies regroup the tensor factors into $A^n:B^n$.
Set $P=P_-^{\otimes n}$, $r=3^n$, and $\rho=P/r$. Independently apply
$T$ to each $A_iB_i$ pair, obtaining $T_n$. Tensor products of
elementary matrices span the full matrix space, so applying (1) to a
simple tensor then extending linearly gives
$$
 T_n(X)P=\frac{\operatorname{Tr}(PX)}{r}P.
$$
For every separable density operator $\sigma$ across the grouped cut,
$T_n(\sigma)$ is again separable: it is a finite average of conjugations
by $|G|^n$ local unitaries
$(\bigotimes_i U_i)_A\otimes(\bigotimes_i U_i)_B$.
It is positive, trace one, and has the same $P$-overlap as $\sigma$.

## 3. Lower bound by scalar Jensen, without quantum data processing

Use logarithms base 2 and the standard convention
$D(\rho\|\sigma)=+\infty$ when the support of $\rho$ is not contained
in that of $\sigma$. Otherwise diagonalize
$\sigma=\sum_j\lambda_j\lvert v_j\rangle\langle v_j\rvert$, and set
$$
 a_j=\langle v_j,Pv_j\rangle/r,\qquad w=\operatorname{Tr}(P\sigma).
$$
The $a_j$ are nonnegative, sum to 1, and are zero when $\lambda_j=0$.
On the support of $\rho$, its nonzero eigenvalue is $1/r$.
Then ordinary scalar concavity of $\log_2$ yields
$$
 D(\rho\|\sigma)
 =-\log_2 r-\sum_{j:a_j>0}a_j\log_2\lambda_j
 \ge -\log_2 r-\log_2\left(\sum_j a_j\lambda_j\right)
 =-\log_2 w. \tag{2}
$$
The support-mismatch case obeys the same extended-real lower inequality.
For the upper bound, choose a normalized product vector attaining the
maximum overlap $w_*$ with $P$. Compactness of the product of unit
spheres ensures attainment, and linearity shows the same maximum over
the convex hull of pure products. $w_*>0$ since the projector has
positive trace and product basis vectors span the space. Apply the
finite twirl to its pure product density operator. The resulting
separable density has $P$ as an invariant block with eigenvalue
$w_*/r$, so its relative entropy from $\rho$ is exactly $-\log_2w_*$,
i.e. $D(\rho\|T_n(\sigma_*))=-\log_2w_*$. Together with (2), this proves
$$
 E_R(\rho)=-\log_2 w_*.
$$
The paper's existing Choi contraction, and the concrete channel norm
identity in the verified Lean development, identify
$w_*=\nu_\infty(\Phi_{\rm WH}^{\otimes n})=t_n^2/2^n$.

## 4. Exact finite values and limit

For $n=2m$, the already verified channel norm is $3^{-m}$;
for $n=2m+1$, it is $3^{-m}/2$. Therefore the separable relative entropy
of $\alpha_3^{\otimes n}$ is $m\log_2 3$ for even $n$ and
$m\log_2 3+1$ for odd $n$.
For $n\ge1$, division by $n$ gives the even value
$\tfrac12\log_2 3$ and the odd value
$$
 \tfrac12\log_2 3+\frac{1-\tfrac12\log_2 3}{2m+1}.
$$
The difference tends to zero. The same scalar computation gives the
regularized minimum output Rényi-infinity entropy.

## 5. Formalized Lean declarations (completed in PR #18)

All four steps are now verified in Lean 4.36.0 + Mathlib (74 new audited theorems beyond the 561 main-norm theorems; 635 total, strictly `[propext, Classical.choice, Quot.sound]`):

1. `QutritEntropy.lean` (`AuditEntropy.lean`, 17 theorems): signed permutation matrices, finite conjugation sum, (1) with elementary matrix certificate, scalar Jensen, exact finite-copy values, and regularized limit.
2. `QutritEntropyTensor.lean` (`AuditEntropyTensor.lean`, 28 theorems): tensorized (1) using grouped-coordinate reindexing and preservation of the convex hull of normalized pure product density matrices under the finite local-unitary average.
3. `QutritEntropyEquiv.lean` (`AuditEntropyEquiv.lean`, 17 theorems): spectral relative entropy with its support convention, `whOperatorMax` / Choi contraction equivalence, compact product-vector maximization, finite-copy entropy equality, and scalar limit.
4. `QutritEntropyMatrix.lean` (`AuditEntropyMatrix.lean`, 12 theorems): matrix-level `Matrix.IsHermitian.spectral_theorem` wrapper proving `e9_matrixRelEntropy_isLeast`, `e9_matrixRelEntropy_even`, `e9_matrixRelEntropy_odd`, and `e9_matrixRelEntropy_limit`.

No general quantum-relative-entropy data-processing theorem is imported.
