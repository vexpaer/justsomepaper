# Conjecture 4.6: all odd vortex numbers via reflection and a positive Cauchy kernel

> **Historical note:** this intermediate work is superseded for the all-dimensional statement by [ALL-N-SPECTRAL-PROOF.md](ALL-N-SPECTRAL-PROOF.md), December 2. Its original scope and earlier open-status statements are preserved below.

2026-12-02. Supplementary mathematical proof candidate; not yet independently reviewed or Lean formalized. This closes the odd-N spectral-gap obstruction in the December 1 manuscript, provided its equilibrium and Hessian framework is used as specified below. It does not claim a proof for arbitrary even N.

Source: Barry and Kevrekidis, [arXiv:1306.1545v2, Section 4.2](https://arxiv.org/abs/1306.1545). The physical linearization below is derived from their Cartesian equations (1)-(2); the printed complex equation (4) has a different interaction sign. This distinction does not affect the equilibrium equations stated in Section 4.2.

## 1. Statement and Hessian

Let x be a strictly increasing, reflection-symmetric solution of the real equilibrium equations, with s_i = (-1)^(i-1), unit precession and interaction:
    
    x_i = F_i(x) := sum_{j != i} s_i s_j/(x_j-x_i).
    
Let H be the Hessian of V(x) = sum_{i<j} s_i s_j log(x_j-x_i). Its off-diagonal entry is H_ij = s_i s_j/(x_j-x_i)^2, and its diagonal is fixed by H 1 = 0. The equilibrium equation gives H x = x. The claim is that if N = 2m+1 >= 3, the remaining N-2 eigenvalues of H are strictly larger than 1. Together with the Cartesian linearization this proves the precise instability count in Conjecture 4.6 for every odd N, assuming the existence result in Conjecture 4.5.

## 2. Cauchy Laplacian and the equality mode

For N odd, write the interlaced positive-charge positions a_1 < ... < a_{m+1} and negative-charge positions b_1 < ... < b_m. Put P(z) = product_r(z-a_r) and Q(z) = product_s(z-b_s). Define d_r = Q(a_r)/P'(a_r) and c_s = -P(b_s)/Q'(b_s); interlacing makes all of them positive. Partial fractions give Q(z)/P(z) = sum_r d_r/(z-a_r), sum_r d_r = 1. Evaluating at b_s and differentiating gives

    sum_r d_r/(b_s-a_r) = 0,
    sum_r d_r/(b_s-a_r)^2 = 1/c_s.

Subtract the two evaluations for distinct b_s,b_t and divide by their difference to get orthogonality of the corresponding columns. Thus the square matrix U with columns U_rs = sqrt(d_r c_s)/(b_s-a_r) and a last column sqrt(d_r) is orthogonal.

Let C have columns 1/(b_s-a_r) and a last constant column 1. The Cauchy-Vandermonde determinant identity gives log|det C| = V. For an arbitrary displacement v, differentiate C twice in the linear direction v, holding the diagonal scalings D = diag(sqrt(d_r)) and T = diag(sqrt(c_1),...,sqrt(c_m),1) fixed at the base configuration. Write A = D C' T and K = U^T A. For a real Cauchy column, A_rs = U_rs (v_{a_r}-v_{b_s})/(b_s-a_r); its last column vanishes. Jacobi's determinant formula then gives

    v^T H v = 2 ||A||_F^2 - tr(K^2)
             = ||A||_F^2 + (1/2)||K-K^T||_F^2.

The first term is v^T G v, where G is the positive weighted bipartite graph Laplacian with cross-charge edge weights

    W(a_r,b_s) = d_r c_s/(b_s-a_r)^4.

This proves H >= G in the positive-semidefinite order and H >= 0. For v = x, A is -U with the final column replaced by zero; hence K = -diag(1,...,1,0) is symmetric. The positive-semidefinite matrix H-G has zero quadratic form on x, so (H-G)x = 0. Consequently Gx = x at equilibrium.

## 3. Odd reflection sector: 1 is the simple minimum

The odd-N reflection preserves the two charge sets. Because P(-z) = (-1)^(m+1) P(z) and Q(-z) = (-1)^m Q(z), both positive residue weights d and c are invariant under reflection. Hence H and G commute with reflection.

Write the positive positions as 0 < r_1 < ... < r_m. The odd reflection sector uses the orthonormal basis (e_{r_i}-e_{-r_i})/sqrt(2). Let B denote the restriction of G to this sector. For i != j with opposite charges,

    B_ij = -W(r_i,r_j) + W(r_i,-r_j) < 0,

since both weights have the same positive numerator, while |r_i-r_j| < r_i+r_j. For equal charges both weights vanish, so B_ij = 0. The negative-edge graph is connected for m >= 2 because consecutive positive positions have alternating charges. The one-dimensional case m=1 needs no connectivity argument.

The equality mode Gx=x yields B r = r (the common sqrt(2) basis scaling cancels), where r=(r_1,...,r_m) is strictly positive. The elementary ground-state identity, for arbitrary z in R^m, is

    z^T(B-I)z
       = sum_{i<j} (-B_ij) r_i r_j (z_i/r_i-z_j/r_j)^2 >= 0.

To verify it, expand and use (B_ii-1)r_i = -sum_{j!=i} B_ij r_j. Connectivity gives equality exactly on span(r). Thus B >= I with simple eigenvalue 1. Since H_odd >= B and H_odd r = r, H_odd also has simple minimum 1, and its other eigenvalues are strictly greater than 1.

## 4. Even reflection sector: a positive Cauchy correction

Let A_0 be the positive-positive principal block of H, and C_0 its positive-negative block indexed by r_i,-r_j. Since reflection preserves charges,

    (C_0)_ij = s(r_i)s(r_j)/(r_i+r_j)^2.

This matrix is positive definite. Indeed, after conjugation by the diagonal sign matrix it is the Gram matrix

    1/(r_i+r_j)^2 = integral_0^infinity t exp(-r_i t) exp(-r_j t) dt.

Distinct positive r_i imply linear independence of the exponential functions, so every nonzero coefficient vector has a strictly positive integral of its squared exponential sum.

The odd-sector matrix of H is A_0-C_0. The even-sector matrix has size m+1, including the origin, and its principal submatrix on (e_{r_i}+e_{-r_i})/sqrt(2) is A_0+C_0. This latter matrix is strictly greater than I because

    A_0+C_0 = H_odd + 2 C_0 > I.

Cauchy eigenvalue interlacing gives lambda_2(H_even) >= lambda_1(A_0+C_0) > 1, using increasing eigenvalue order. The full even sector has a zero eigenvalue from the constant vector, and no other eigenvalue <= 1.

Combining the two sectors proves

    spectrum(H) = {0,1} union {N-2 eigenvalues strictly greater than 1}.

More precisely, the even-sector nonzero eigenvalues are bounded below by 1 + 2 lambda_min(C_0). This is a configuration-dependent, strictly positive spectral margin.

## 5. Actual vortex linearization

From the Cartesian equations (1)-(2) of the source paper, with b=2 and Omega=1, the linearization in horizontal and vertical perturbations is

    J = [[0, S(H-I)], [S(I+H), 0]],   S=diag(s_i).

This follows directly by differentiating the reciprocal distance terms at y=0. Its squared-eigenvalue matrix is S(H-I)S(I+H), similar via the positive square root of I+H to

    (I+H)^(1/2) S(H-I) S (I+H)^(1/2).

The latter is symmetric and has the inertia of H-I by congruence. For odd N the inertia is (N-2 positive, one zero, one negative). The block characteristic polynomial det(lambda^2 I - S(H-I)S(I+H)) therefore gives exactly N-2 positive real eigenvalues counted with multiplicity, their negative partners, one purely imaginary pair, and a double zero. No complex quartets are possible. This is the exact real instability count for every odd N, not just a numerical test.

## 6. Even N: remaining obstruction and a simpler equivalent target

For N even, reflection reverses charges, so the positive-negative block of H is -C_0 where C_0 is again positive definite (the same signed Gram representation). The odd-sector matrix is therefore H_odd = H_even + 2 C_0. In particular, lambda_k(H_odd) > lambda_k(H_even) for every k.

The constant and equilibrium-position eigenvectors lie in the even and odd sectors respectively. For even N >= 4 the full conjecture is equivalent to the single inequality lambda_2(H_even) > 1: if it holds then all odd-sector eigenvalues except the known eigenvalue 1 are greater than 1 as well; the converse follows from the full spectrum.

Direct expansion using the equilibrium equation and sum_j s_j = 0 gives H(x^2) = 2 x^2 - 1 componentwise. Thus 2 is an exact even-sector eigenvalue. For N=4 the even sector has dimension two and its spectrum is exactly {0,2}, which settles that case. For larger even N this identity alone does not exclude an additional eigenvalue in (0,1]. A sufficient route is to prove lambda_2(G_even)>1 using the positive folded graph Laplacian from the manuscript. That inequality is still open here.

## 7. Scope

- Mathematical advance: all odd N >= 3, plus a parity reduction for even N; no claim of complete Conjecture 4.6.
- Depends on the symmetric equilibrium of Conjecture 4.5; its mathematical existence is developed separately in the manuscript and alternative proof.
- Cauchy determinant differentiation and spectral arguments above are paper proofs; no Lean verification of this new result is claimed.
- Priority and independent review remain to be completed. The previously reported N=3 and low-N computations are credited to the existing literature and earlier manuscript.

## 8. A local sufficient criterion for the remaining even-N case

For even N=2m, use the manuscript's Cauchy orthogonal factor without the extra constant column. The same differentiation identity proves H>=G. For the displacement v=x^2, the matrix A is now -diag(a) U - U diag(b), and hence K=-U^T diag(a) U-diag(b) is symmetric. Thus (H-G)x^2=0, and G(x^2)=2x^2-1 as well.

On the reflection-even sector, index positive coordinates 0<r_1<...<r_m and put t_i=r_i^2. Let L=G_even be the ordinary positive weighted Laplacian on these m coordinates. Off-diagonal weights w_ij are the sum of the direct and reflected cross-charge weights (exactly one is nonzero). We have L 1=0 and L t=2(t-mean(t)1); indeed the mean of t is 1/2, by taking the scalar product of the equilibrium equation with x and pairing interactions.

For k=1,...,m-1 define
     
    g_k=t_{k+1}-t_k>0,
    c_k = (sum_{i<=k<j} w_ij (t_j-t_i))/g_k >0.

Let P be the path Laplacian with edge conductances c_k. By telescoping across each cut, P t = L t, while P 1=0. Its first positive eigenvalue is exactly 2: on the quotient by constants, apply the difference map Dv=(v_{k+1}-v_k)_k. The induced tridiagonal matrix B has diagonal 2c_k and off-diagonals -c_{k-1}, -c_{k+1} (with absent boundary terms zero). Its eigenvalues are the nonzero eigenvalues of P. The strictly positive vector g satisfies B g=2g. For sufficiently large scalar M, MI-B is nonnegative and irreducible; the Perron-Frobenius theorem makes M-2 its largest eigenvalue in modulus. Thus 2 is the smallest eigenvalue of B, equivalently the first positive eigenvalue of P. For m=2 the quotient is one-dimensional and the same conclusion is immediate.

It follows that a concrete sufficient condition for the full even-N spectral gap is

    2 w_{k,k+1} (t_{k+1}-t_k)
        > sum_{i<=k<j} w_ij (t_j-t_i)     for every k.

Indeed, the condition is exactly w_{k,k+1}>c_k/2. The nearest-neighbor subgraph of L then has energy strictly larger than (1/2) P on the orthogonal complement of constants, implying lambda_2(L)>1. Section 6 then closes the even-N problem via H_even>=L.

This is a sufficient criterion only, not an established bound on equilibrium residues. Numerical exploration of symmetric equilibrium configurations suggests the nearest-edge fraction w_{k,k+1}/c_k is often around 0.8; arbitrary symmetric configurations away from equilibrium can violate the condition. Consequently a proof must use the equilibrium equations, rather than only interlacing and reflection. No claim of the even-N result is made here.
