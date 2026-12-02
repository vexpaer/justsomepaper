# Determinant-free coefficient proof of the Cauchy Hessian comparison

2026-12-02. New algebraic proof route for the comparison H >= G in the all-N spectral argument. It replaces differentiation of the Cauchy determinant by partial fractions, elementary matrix multiplication, and one second-derivative identity for scalar rational functions. This is a paper lemma, not yet Lean verified. It does not change the scope of the all-N proof candidate.

## Setup

Let a_1<...<a_p and b_1<...<b_q be the two interlaced charge sets, starting with an a, with p=q (even N) or p=q+1 (odd N). Put P(z)=prod_r(z-a_r), Q(z)=prod_s(z-b_s), d_r=|Q(a_r)/P'(a_r)| and c_s=|P(b_s)/Q'(b_s)|. Let epsilon=1 for even N, 0 for odd N, and sigma=-1 for even N, +1 for odd N. The partial fractions are

    Q/P = epsilon + sigma sum_r d_r/(z-a_r),
    P/Q = polynomial part (degree <=1) - sigma sum_s c_s/(z-b_s).

The normalized Cauchy matrix U_rs=sqrt(d_r c_s)/(b_s-a_r) is square orthogonal after appending the column sqrt(d_r) in the odd case. This follows from the partial-fraction evaluations and derivatives as in the main proof.

For each actual b column set C_rs=U_rs/(b_s-a_r). For the appended column set C=0. Define M=C U^T, L=U^T C. The following identities are valid for every strictly interlaced configuration, not just equilibria.

## 1. Same-charge coefficients

For distinct r,t, the orthogonality of the rows of U gives

    sum_s c_s/(b_s-a_r)^2 = 1/d_r - (1-epsilon),
    sum_s c_s/[(b_s-a_r)(b_s-a_t)] = -(1-epsilon).

Here the sums are over actual b columns; the missing odd column contributes the indicated constants after division by sqrt(d_r d_t). Using

    1/[X^2 Y] = (1/X^2-1/(X Y))/(Y-X),

with X=b_s-a_r, Y=b_s-a_t, we obtain

    M_rt = sqrt(d_t)/sqrt(d_r)/(a_r-a_t),     r != t.

Consequently M_rt M_tr=-1/(a_r-a_t)^2. The same computation using orthonormal columns gives

    L_st = sqrt(c_s)/sqrt(c_t)/(b_s-b_t),     s != t,

for actual b columns, so L_st L_ts=-1/(b_s-b_t)^2.

## 2. Diagonal identity

Fix a_r and put R(z)=epsilon+sigma sum_(t!=r) d_t/(z-a_t), a regular rational function near a_r. Let f=P/Q. The partial-fraction identity implies on a neighborhood of a_r (by continuity also at a_r)

    [sigma d_r+(z-a_r)R(z)] f(z)=z-a_r.

Since f(a_r)=0, differentiating this scalar identity once and twice gives

    f'(a_r)=1/(sigma d_r),
    f''(a_r)=-2 R(a_r)/d_r^2.

Differentiating the other partial-fraction representation twice gives

    f''(a_r)=2 sigma sum_s c_s/(b_s-a_r)^3.

The polynomial part has second derivative zero in both parity cases. Therefore

    M_rr = [epsilon - sum_(t!=r) d_t/(a_r-a_t)]/d_r.

In the odd case epsilon=0; in the even case sigma=-1 gives the stated sign. This requires only scalar rational differentiation, not a determinant derivative.

## 3. Opposite-charge coefficients

Write g=b_s-a_r. Using the preceding off-diagonal and diagonal identities,

    U_rs (M C)_rs
      = d_r c_s M_rr/g^3
        + (c_s/g) sum_(t!=r) d_t/[(a_r-a_t)(b_s-a_t)^2].

For each t!=r,

    1/[(a_r-a_t)(b_s-a_t)^2]
      = [1/(a_r-a_t)-1/(b_s-a_t)]/g^2
          -1/[g(b_s-a_t)^2].

At z=b_s the partial fraction and derivative give

    sum_t d_t/(b_s-a_t)=epsilon,
    sum_t d_t/(b_s-a_t)^2=1/c_s.

Substitution cancels the regular part at a_r exactly and proves

    U_rs (M C)_rs = 2 d_r c_s/g^4 - 1/g^2
                  = 2 C_rs^2 - 1/g^2.

The identity has been cross-checked numerically on arbitrary interlaced non-equilibrium configurations for N=3,...,16 (floating residual <= 6e-16); the algebra above is the proof.

## 4. Hessian equality by coefficients

For an actual vortex displacement v, write v_a and v_b for its charge restrictions. Append zero to v_b in the odd case. Define

    A=diag(v_a) C-C diag(v_b),   K=U^T A,
    Q_v=2||A||_F^2-tr(K^2).

Expanding the trace using cyclicity,

    tr(K^2)
      = sum_(r,t) v_a[r] v_a[t] M_rt M_tr
        + sum_(s,t) v_b[s] v_b[t] L_st L_ts
        - 2 sum_(r,s) v_a[r] v_b[s] U_rs (M C)_rs.

In odd N, all terms involving the appended b displacement vanish. The first two sums and Section 1 imply that the same-charge off-diagonal coefficients of Q_v are +2/(distance)^2. The mixed term together with 2||A||^2 and Section 3 implies that opposite-charge coefficients are -2/(distance)^2. These are exactly the non-diagonal coefficients of v^T H v, where H is the actual signed-log Hessian from the real model.

Both quadratic forms have the constant direction in their bilinear kernel: H1=0 by its row sum, while A(v+constant)=A(v) since C's appended column is zero. Thus equality of all non-diagonal coefficients also forces equality of every diagonal coefficient. We conclude

    v^T H v = Q_v = ||A||_F^2 + (1/2)||K-K^T||_F^2,

since orthogonality of U yields ||K||_F=||A||_F. The first term is the bipartite Laplacian G quadratic form. This proves H>=G without invoking a determinant formula or Jacobi's formula. The x and (even N) x^2 equality cases are unchanged.

## Formalization plan

CauchyFractions.lean introduces the barycentric rational identities and the column orthogonality; the remaining algebraic work is to establish signs of residues, the reciprocal polynomial-part identity (degree <=1), the scalar second derivative in Section 2, and the three displayed coefficient identities. Finite matrix algebra can then replace all Cauchy determinant calculus in the end-to-end formalization. This route has not yet been machine-checked.

## 2026-12-02 refinement: the second derivative is unnecessary

Let eps be 1 in the even case and 0 in the odd case. Define the rational coefficient
`R_rt = sum_s c_s / ((b_s-a_r)^2 (b_s-a_t))`.
Then `M_rt = sqrt(d_r d_t) R_rt` (the augmented column contributes zero). Interchange the finite sums and use the column partial-fraction relation:

    sum_t d_t R_rt
      = sum_s c_s/(b_s-a_r)^2 * sum_t d_t/(b_s-a_t)
      = eps*(1/d_r-(1-eps))
      = eps/d_r.

The off-diagonal coefficient is `R_rt=1/(d_r(a_r-a_t))` for r!=t, by Section 1. Hence

    M_rr = d_r R_rr = [eps - sum_(t!=r) d_t/(a_r-a_t)]/d_r.

This proves the diagonal formula in Section 2 without taking any derivatives; the mixed calculation of Section 3 is unchanged. The rational row-moment identities and mixed coefficient theorem are Lean-verified by [CI 46876209956](https://github.com/vexpaer/justsomepaper/actions/runs/46876209956), with explicit partial-fraction and Gram hypotheses. The hypotheses still must be assembled into the final all-dimensional geometric theorem.
