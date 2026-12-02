# All-dimensional analytic proof of Conjecture 4.6

**2026-12-02. Complete mathematical proof candidate for all N >= 3, with no finite-range hypothesis. Not independently refereed or end-to-end Lean verified.** The crucial new result is the hyperbolic-series cut inequality in Sections 4--5, which removes the entire even-N obstruction. A consolidated LaTeX manuscript proving both 4.5 and 4.6 is [paper-v3.tex](paper-v3.tex). The previously verified Lean theorem for 4.5 is unchanged.

Source: A. M. Barry and P. G. Kevrekidis, [arXiv:1306.1545v2](https://arxiv.org/abs/1306.1545), J. Phys. A 46 (2013), 445001, Section 4.2, Conjecture 4.6 (N-2 real directions of instability). We use the Cartesian equations (1)--(2), b=2, Omega=1, consistent with the equilibrium equations in Section 4.2. Equation (4) as printed has the opposite interaction sign.

## 1. Statement and Cauchy sum of squares

Let x_1<...<x_N be the symmetric ordered equilibrium, with charges s_i=(-1)^(i-1). Existence, uniqueness and reflection symmetry are established by the prior proof of Conjecture 4.5 (actual real-coordinate theorem [Main.lean](real-lean/Main.lean), CI run 46819385450).

Define F_i(x)=sum_{j!=i} s_i s_j/(x_j-x_i), so F(x)=x. Put V(x)=sum_{i<j} s_i s_j log(x_j-x_i), H=D^2 V(x). Thus H_ij=s_i s_j/(x_j-x_i)^2 for i!=j and H_ii=-sum_{j!=i} H_ij. In particular H1=0, Hx=x.

Partition into interlaced charge sets a_1<...<a_p and b_1<...<b_q, p=ceil(N/2), q=floor(N/2), starting with a. Let P(z)=product_r(z-a_r), Q(z)=product_s(z-b_s). Define positive residues d_r=|Q(a_r)/P'(a_r)|, c_s=|P(b_s)/Q'(b_s)|. For even N, Q/P=1-sum_r d_r/(z-a_r); for odd N, Q/P=sum_r d_r/(z-a_r), sum_r d_r=1. Evaluating at b_s gives sum_r d_r/(b_s-a_r)=1 for even N and 0 for odd N; differentiation gives sum_r d_r/(b_s-a_r)^2=1/c_s. Subtracting the evaluations at two distinct b's proves mutual orthogonality of the corresponding columns of U_rs=sqrt(d_r c_s)/(b_s-a_r). For odd N append the last column sqrt(d_r); it has unit norm and is orthogonal to the other columns. Thus U is square and orthogonal.

Let C be the Cauchy matrix with entries 1/(b_s-a_r), and append a column of ones for odd N. The Cauchy determinant identity (in the odd case, send the extra pole to infinity after multiplying its column by the pole) gives log|det C|=V. For displacement v, hold the residue scalings fixed at the base configuration when differentiating C along x+epsilon v. Write A_rs=U_rs(v_{a_r}-v_{b_s})/(b_s-a_r), with last column zero in the odd case, and K=U^T A. Jacobi's formula gives

    v^T H v = 2 ||A||_F^2 - tr(K^2)
              = ||A||_F^2 + (1/2)||K-K^T||_F^2.

Consequently H >= G >= 0, where G is the positive bipartite Laplacian with edges W_rs=d_r c_s/(b_s-a_r)^4. It is connected. For v=x, A=-U (last column replaced by zero if odd), so K is symmetric. This makes (H-G)x=0, because H-G is PSD; hence Gx=x at equilibrium. Both H and G annihilate 1.

For even N, v=x^2 (entrywise) also makes K symmetric: A=-diag(a)U-U diag(b), so K=-U^T diag(a)U-diag(b). Since sum_i s_i=0, direct expansion gives

    (H x^2)_i = sum_{j!=i} s_i s_j (x_j^2-x_i^2)/(x_j-x_i)^2
              = 2x_i F_i(x)-1 = 2x_i^2-1.

It follows that G x^2=H x^2=2x^2-1.

## 2. Odd N (all dimensions)

For N=2m+1, reflection preserves charges and residues. Thus H and G commute with reflection. Let 0<r_1<...<r_m be the positive positions. In the odd reflection subspace, use basis (e_{r_i}-e_{-r_i})/sqrt(2). The restriction G_- has off-diagonal entries -W(r_i,r_j)+W(r_i,-r_j)<0 for opposite charges (the numerators are equal, direct distance is strictly smaller); entries for equal charges are zero. Its negative-edge graph is connected for m>=2 because successive radii have opposite charges.

The identity Gx=x gives G_- r=r. For any z,

    z^T(G_--I)z = sum_{i<j} (-(G_-)_{ij}) r_i r_j
                                   (z_i/r_i-z_j/r_j)^2.

This follows by expanding and using the eigenvector relation for the diagonal. It is nonnegative and vanishes exactly on span(r), also when m=1. Hence H_- >= G_- >= I, with simple eigenvalue 1 on r.

Let A_0 be the positive-positive principal block of H and C_0 its positive-negative block after matching reflected indices. For odd N,

    (C_0)_ij = s(r_i)s(r_j)/(r_i+r_j)^2.

This is strictly positive definite, since after conjugation by the sign diagonal its entries are Gram products integral_0^infty t exp(-r_i t)exp(-r_j t) dt, and the distinct exponentials are linearly independent. H_-=A_0-C_0. The even block has dimension m+1 because it includes the origin, and the principal submatrix on paired coordinates is A_0+C_0=H_-+2C_0>I. Cauchy interlacing yields lambda_2(H_+)>1; its zero eigenvalue comes from the constants. Therefore the entire H has eigenvalues 0,1 and N-2 others strictly above 1.

## 3. Even N: the exact path reduction

For N=2m>=4 reflection reverses charges. Write x=(-r_m,...,-r_1,r_1,...,r_m), 0<r_1<...<r_m. The paired reflection-even compression L=G_+ is a positive graph Laplacian on the m radii. Set a_i=(-1)^(i-1)r_i (a global sign change or a reordering of the charge sets does not change the weights). The other charge set is -a_i. The residues at reflected partners are equal:

    d_i = product_j |a_i+a_j| / product_{j!=i} |a_i-a_j|.

For i!=j the folded edge weight is w_ij=d_i d_j/(a_i+a_j)^4>0. Indeed exactly one of the direct and reflected edges has opposite charges. Put t_i=r_i^2, t=(t_i). From Section 1,

    L t=2t-1,    L1=0,    sum_i t_i=m/2.

Define conductances for k=1,...,m-1 by

    c_k = [sum_{i<=k<j} w_ij(t_j-t_i)]/(t_(k+1)-t_k)
        = [k-2 sum_{i<=k}t_i]/(t_(k+1)-t_k)>0.

The second equality is the telescoping cut sum of L t. Let D be the adjacent difference matrix, (Dv)_k=v_(k+1)-v_k, and P_path=D^T diag(c_k)D. Then P_path t=2t-1 (all prefix sums agree with L t), and P_path 1=0. Its nonzero eigenvalues equal those of the symmetric positive definite matrix B=diag(sqrt(c)) D D^T diag(sqrt(c)), whose off-diagonals are strictly negative exactly at neighbors. B has the strictly positive eigenvector diag(sqrt(c)) D t at eigenvalue 2. The ground-state identity of Section 2 shows B>=2I with simple minimum 2 (for m=2 this is one-dimensional). Thus lambda_2(P_path)=2.

It remains to prove w_(k,k+1)>gamma c_k uniformly for some gamma>1/2. This will give H_+ >= L > gamma P_path on 1-perp.

## 4. A universal elementary exponential inequality

For every s>0,

    (1-e^(-s))/s <= (11/32)(1+e^(-s)) + (1/2)e^(-s).       (E)

Equivalently f(s)=32+27s-(32-11s)e^s >= 0. We have f(0)=0, f(s)->+infty, f'=27-(21-11s)e^s, f''=(11s-10)e^s. If a negative global minimum existed, its location s0 would satisfy f'(s0)=0, f''(s0)>=0. Hence s0>=10/11. At s=11/10, f'>0: use e<49/18 and e^(1/10)<10/9, giving (89/10)e^(11/10)<(89/10)(245/81)<27. These exponential bounds follow from their power series (for e, sum through n=5 and bound the remaining tail by (1/720)*(7/6); for e^(1/10) compare to the geometric series). Since f' is increasing for s>=10/11, s0<11/10. At a stationary point,

    f(s0) = [-192+512s0-297s0^2]/(21-11s0).

The denominator is positive because f'=0; the numerator is concave and positive at both endpoints 10/11 (value 28) and 11/10 (value 1183/100). This contradicts negativity. So (E) holds. Also log 2 > 56/81 > 11/16, by the first two terms of 2*artanh(1/3). In particular gamma=exp(-11/16)>1/2.

## 5. New all-dimensional hyperbolic cut inequality

This is the step that closes the previous open even-N argument. Fix any cut k, let p=r_k, q=r_(k+1), g=q-p, u_i=log r_i, delta=u_(k+1)-u_k>0, h(z)=tanh(z/2) for z>0, and ell_k=4pq/(p+q)^2=sech^2(delta/2).

The equilibrium equation on the positive half, after pairing each vortex with its reflection, is

    r_i = 1/(2r_i) + sum_{j!=i} (-1)^(i+j)
                           [1/(r_j-r_i)+1/(r_j+r_i)].

Multiplying by r_i gives the exact folded relation

    t_i = 1/2 + sum_{j!=i} (-1)^(i+j) / sinh(u_j-u_i).       (F)

For each odd positive integer n define alternating tails

    U_n = sum_{l=1}^{k-1} (-1)^(l+1) exp[-n(u_k-u_(k-l))],
    V_n = sum_{l=1}^{m-k-1} (-1)^(l+1) exp[-n(u_(k+1+l)-u_(k+1))].

Empty tails are zero. The summands in each alternate in sign with strictly decreasing positive magnitudes below 1. Therefore 0<=U_n,V_n<1. Write rho_n=exp(-n delta). All series below are absolutely convergent (finite tails with strictly positive gaps; at an endpoint an empty tail contributes zero).

Subtract the k equation (F) from the k+1 equation. The mutual contribution is 2/sinh(delta); all others form the alternating tails. Expanding csch(z)=2 sum_{n odd>=1} exp(-nz) yields

    A := 2 sinh(delta) sum_n (1+rho_n)(U_n+V_n)
       = 2 - sinh(delta)(t_(k+1)-t_k) < 2.                 (A)

Here A>=0 from the series. Summing (F) over i<=k cancels internal pairs, and expansion over the two sides of the cut gives

    k-2 sum_{i<=k}t_i
        = 4 sum_n rho_n (1-U_n)(1-V_n).

Since g/(p+q)=tanh(delta/2), the normalized path flux is

    Z := g^2 c_k / ell_k
       = 2 sinh(delta) sum_n rho_n (1-U_n)(1-V_n).         (Z)

Define D_loss=2 sinh(delta) sum_n rho_n(U_n+V_n). The coefficients 2 sinh(delta) rho_n sum to 1. Since (1-U)(1-V)<=1-(U+V)/2 on [0,1]^2,

    0<Z <= 1-D_loss/2 <= exp(-D_loss/2).                   (L)

Now compute the adjacent residue product exactly. The expression for d_i in Section 3 gives

    d_i=2r_i product_{j!=i} h(|u_i-u_j|)^((-1)^(i+j+1)).

The mutual term in d_k*d_(k+1) is 4pq*h(delta)^2. The remaining factors on either side are alternating ratios h(D)/h(D+delta), with exponent (-1)^(l+1), D the log-distance from the nearer endpoint. Using

    -log h(z) = 2 sum_{n odd>=1} exp(-nz)/n

gives, exactly,

    g^2 w_(k,k+1) = ell_k exp(-B_loss),
    B_loss=2 sum_n [(1-rho_n)/n](U_n+V_n).                 (R)

There is no truncation or geometric approximation here.

Apply inequality (E) to s=n delta. As sinh(delta)>=delta, multiplying by nonnegative tails gives

    (1-rho_n)/n
       <= sinh(delta) [(11/32)(1+rho_n)+(1/2)rho_n],

and summation yields B_loss <= (11/32) A + D_loss/2. Combining (A), (L) and (R),

    log Z + B_loss <= (11/32) A < 11/16.

Therefore at EVERY cut of EVERY even equilibrium,

    w_(k,k+1)/c_k = exp(-B_loss)/Z > exp(-11/16) > 1/2.   (CUT)

This completes the former missing comparison. It uses actual equilibrium relation (F), not mere interlacing. The local three-neighbour criterion and finite exact certificates in older notes are no longer needed.

## 6. All even dimensions and full spectrum

For any nonconstant v, some adjacent difference is nonzero. Since all folded weights are positive, (CUT) gives

    v^T L v >= sum_k w_(k,k+1)(v_(k+1)-v_k)^2
              > gamma v^T P_path v,  gamma=exp(-11/16).

Thus on 1-perp, H_+ >= L > 2gamma I, and lambda_2(H_+)>2gamma. The cross-block of H now equals -C_0 with C_0 the strictly positive Gram matrix from Section 2. Hence H_-=H_++2C_0. By min-max its second and subsequent eigenvalues exceed 2gamma. But H_- r=r, so 1 is its simple smallest eigenvalue (m>=2). Together with H_+1=0 this proves

    spectrum(H) = {0,1} union {N-2 eigenvalues strictly greater than 2 exp(-11/16)>1}

for every even N>=4. The case N=2 has only the translation and scale modes and is outside Conjecture 4.6. Section 2 settles all odd N>=3.

## 7. Physical spectral inertia

Differentiate the actual Cartesian equations (1)--(2) at the collinear equilibrium, with horizontal and vertical perturbations (xi,eta), b=2 and Omega=1. Put S=diag(s_i). The exact real Jacobian is

    J = [[0, S(H-I)], [S(I+H), 0]].

Indeed the derivative of the interaction in dot xi is -sum_{j!=i} s_j (eta_i-eta_j)/(x_i-x_j)^2, and the derivative in dot eta is -sum_{j!=i} s_j (xi_i-xi_j)/(x_i-x_j)^2. These signs agree with the Cartesian equilibrium equation; the correct normalized complex rewriting is i dot z_i=-s_i z_i-sum_{j!=i}s_j/(bar z_i-bar z_j), rather than the printed plus sign in Eq. (4).

The block product BC=S(H-I)S(I+H) is similar to the real symmetric matrix

    (I+H)^(1/2) S(H-I)S (I+H)^(1/2).

By Sylvester inertia its positive, zero, negative counts equal those of H-I: (N-2,1,1). The characteristic polynomial det(lambda I-J)=det(lambda^2 I-BC) therefore yields exactly N-2 positive real eigenvalues counted with algebraic multiplicity and N-2 negative partners, one purely imaginary conjugate pair and a double zero. Nonzero eigenvalues are semisimple because BC is diagonalizable and the nonzero two-dimensional block reductions give distinct square roots. The rotational mode is (0,x). No complex quartets occur. Positive physical trap frequency and interaction strength rescale positions and time and preserve this count. This is precisely Conjecture 4.6 at the ODE level, with an additional exact description of the remaining spectrum.

## 8. Status and scope

- Both parities now have complete analytic proof candidates. No argument relies on a finite-dimensional numerical experiment or unproved local gap-ratio condition.
- The original 2013 paper's low-N computations and conjecture are credited. [2015 polynomial approach](https://arxiv.org/abs/1407.7965), [2020 small-cluster computational algebra](https://www.sciencedirect.com/science/article/pii/S0196885820301020), and the [separate polygon result](https://www.trureturing.org/research/barry-kevrekidis-2013-alternating-vortex-polygon-spectrum/) do not establish this all-N collinear instability theorem on the evidence inspected. Priority remains provisional pending a more comprehensive independent audit.
- Mathematical proof and Lean status are separate: the actual all-N 4.5 theorem passed CI; 4.6's Cauchy determinant, analytic series comparison, PSD comparisons and final spectral-inertia argument have not yet been end-to-end formalized. No new spectral Lean certification is claimed.
- The result is for the homogeneous finite-dimensional point-vortex ODE. It does not assert an all-N Gross-Pitaevskii PDE instability theorem or a nonlinear/global dynamics theorem.
