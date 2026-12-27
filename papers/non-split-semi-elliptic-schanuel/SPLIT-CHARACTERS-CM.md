# Split characters in the complex multiplication case

This supplements the [integer-matrix normalization](SPLIT-CHARACTERS.md). For a fixed algebraic elliptic curve with complex multiplication (CM), an anti-Hermitian matrix relation now gives an explicit split exponent and an explicit order-two obstruction to making its remaining factor rational on the original product. It does **not** give a new transcendence lower bound or reinstate the archived claim.

## Setup and exact formula

Write \(E(\mathbb C)=\mathbb C/\Lambda\), \(\mathcal O=\operatorname{End}(E)\), \(x=(q_i)\in\mathbb C^m\), and \(P_i=\exp_E(q_i)\). Use the manuscript's Serre factors \(F_q(p)=\sigma(p-q)e^{p\zeta(q)}/(\sigma(p)\sigma(q))\). As before, omit zero matrix entries and require all included factors to be finite and nonzero at the input. For matrices \(M_\nu\) over \(\mathcal O\) put
\[
R_\nu=\exp(t_\nu)\prod_{(M_\nu)_{ij}\ne0} F_{(M_\nu)_{ij}q_j}(q_i).
\]
Let \(n\in\mathbb Z^N\) satisfy \(\sum_\nu n_\nu(M_\nu+M_\nu^*)=0\), with \(M^*=\overline M^T\), and write \(K=\sum n_\nu M_\nu\).

Extend the quasi-period map \(\eta:\Lambda\to\mathbb C\) real-linearly, writing \(\eta(w)=A w+B\overline w\). For a nonreal CM endomorphism \(\mu\) and any nonzero period \(\omega\),
\[
 A=\frac{\eta(\mu\omega)-\overline\mu\,\eta(\omega)}
          {(\mu-\overline\mu)\omega}.
\]
Since \(\mu\omega\in\Lambda\), this places \(A\) in the field of periods and quasi-periods over \(\overline{\mathbb Q}\). Define
\[
 S_{\rm CM}(n)=\sum_\nu n_\nu t_\nu+
   \sum_{\nu,i,j:\,(M_\nu)_{ij}\ne0}
              n_\nu q_i\zeta((M_\nu)_{ij}q_j)-A x^T Kx .
\]
There is an explicit rational function \(C_n\) over \(\overline{\mathbb Q}\) on \(E^m\), in the sense of the normalized rational divisor construction below, such that
\[
   \left(\prod_\nu R_\nu^{n_\nu}\right)^2
       = C_n(P_1,\ldots,P_m)\exp(2 S_{\rm CM}(n)),
       \qquad C_n(P_1,\ldots,P_m)\ne0,\infty .
\]
One can remove the squares exactly when the normalized meromorphic factor below has trivial lattice character. In particular all relations at odd CM discriminant have trivial character. For even CM discriminant \(D\), write \(K_{ii}=b_i\sqrt D/2\), \(b_i\in\mathbb Z\); the character is trivial iff all \(b_i\) are even. This criterion concerns rational single-valuedness on \(E^m\), not accidental identities at a specified point.

## Sigma automorphy and descent

Collect the sigma ratios into \(P_n(x)=\prod_\alpha \sigma(\alpha x)^{d_\alpha}\), where each row \(\alpha\) is an \(\mathcal O\)-linear form on \(\mathbb C^m\) arising as \(q_i-\lambda q_j,\ q_i,\ \lambda q_j\) with powers \(+n_\nu,-n_\nu,-n_\nu\), respectively. A linear form identically zero would violate the finite, nonzero factor hypothesis. Since the rows have endomorphism coefficients, \(\alpha W\in\Lambda\) for \(W\in\Lambda^m\). Use \(\sigma(z+w)=\epsilon(w)\exp(\eta(w)(z+w/2))\sigma(z)\) (see [DLMF §23.2](https://dlmf.nist.gov/23.2)). The \(B\)-terms in the exponent vanish because
\[
  \sum_\alpha d_\alpha\overline\alpha^T\alpha=-(K+K^*)=0,
\]
and the \(A\)-terms have symmetric matrix \(T=\sum_\alpha d_\alpha\alpha^T\alpha=-(K+K^T)\). They give \(\exp(A(x+W)^T T(x+W)/2-Ax^TTx/2)\). Consequently \(U_n(x)=P_n(x)\exp(-Ax^TTx/2)\) transforms only by the sign
\[
 \chi_n(W)=\prod_\alpha\epsilon(\alpha W)^{d_\alpha}.
\]
Thus \(U_n^2\) descends to a meromorphic function on \(E^m(\mathbb C)\). Its divisor is \(2\sum_\alpha d_\alpha\,\alpha^*[O]\), algebraic over \(\overline{\mathbb Q}\). By projectivity it is rational over \(\mathbb C\) (see [Serre, GAGA](https://www.numdam.org/item/?id=AIF_1956__6__1_0)). The divisor is principal already over \(\overline{\mathbb Q}\): its line bundle becomes trivial over \(\mathbb C\), so by base change on global sections a nonzero section defined over \(\overline{\mathbb Q}\) is nowhere vanishing after base change and hence before base change. Fix its scalar by an algebraic formal arc at the origin, with standard parameters \(-2x_i/y_i=v_i t\) and \(v_i\in\overline{\mathbb Q}\) chosen so that every \(\alpha v\ne0\). The analytic logarithms on this arc satisfy \(q_i=v_i t+O(t^2)\). The leading Laurent coefficient of \(U_n^2\) on it is \(\prod_\alpha(\alpha v)^{2d_\alpha}\in\overline{\mathbb Q}^\times\), since \(\sigma(z)=z+O(z^5)\) and the quadratic exponential has leading coefficient 1. The normalization determines the scalar in \(\overline{\mathbb Q}\), proving \(U_n^2=C_n\) as claimed. If the sign is trivial, the identical argument without squares gives \(U_n\) itself rational over \(\overline{\mathbb Q}\). Combining this with \(Ax^TTx/2=-Ax^TKx\) gives the displayed exponent and its sign.

## Exact sign and a nontrivial example

In an oriented basis \(w=m\omega_1+n\omega_2\) of \(\Lambda\), the sign \(\epsilon(w)\) is \((-1)^{m+n+mn}\). This is the quadratic refinement modulo 2 of the alternating unimodular form \(E_\Lambda\) with \(E_\Lambda(\omega_1,\omega_2)=1\). Thus each sigma ratio gives the sign \((-1)^{E_\Lambda(w_i,\lambda w_j)}\). The adjoint relative to \(E_\Lambda\) is complex conjugation. Since \(K^*=-K\), contributions from \(i<j\) combine to \(2E_\Lambda(w_i,K_{ij}w_j)\) and vanish modulo 2. Hence
\[
 \chi_n(W)=(-1)^{\sum_i E_\Lambda(w_i,K_{ii}w_i)}.
\]
For \(u=K_{ii}\) pure imaginary, the two diagonal coefficients of the quadratic form \(w\mapsto E_\Lambda(w,uw)\bmod2\) are the off-diagonal entries of \(u\) on a lattice basis; the cross coefficient is even because \(u^*=-u\). The two diagonal entries of that action matrix are equal modulo 2 (the trace is zero). Therefore the factor is trivial iff \(u\) acts as a scalar modulo \(2\Lambda\), equivalently \(u\in\mathbb Z+2\mathcal O\): this equivalence follows by testing \((u-k)\Lambda\subseteq2\Lambda\). In an order of odd discriminant \(D\), any pure imaginary element is \(a\sqrt D\) and \(\sqrt D\equiv -1\pmod {2\mathcal O}\); for even \(D\), the order has basis \(1,\sqrt D/2\), giving the stated parity criterion. On \(E\) with \(\Lambda=\mathbb Z+i\mathbb Z\), \(m=N=1\), \(K=(i)\), and shift \(w=1\), \(E_\Lambda(1,i)=1\), so \(U_n(q+1)=-U_n(q)\). The square is genuinely needed there for descent to the original curve.

## Field scope

Let \(B^+\) contain \(\overline{\mathbb Q}\), the periods/quasi-periods and \(q_i,\wp(q_i),\wp'(q_i),\zeta(q_i),t_\nu\) (one can also adjoin the zeta values at the finitely many CM multiples). Then \(C_n(P)\in (B^+)^\times\). For a basis of the saturated relation lattice, the squared split monomial field is exactly the field of the corresponding \(\exp(2 S_{\rm CM}(n))\) over \(B^+\). The unsquared exponential and monomial fields are both finite algebraic over that common field, with exact unsquared equality for relations of trivial character. Extending the relation basis to a unimodular basis leaves \(r=\operatorname{rank}_{\mathbb Q}(M_\nu+M_\nu^*)_\nu\) further monomial coordinates, so the same form of relative **upper** bound as in the integer addendum follows. Nothing here proves that this upper bound is attained or that the archived absolute lower bound can be repaired by only changing its exponents.

There is no claim of priority for sigma quasiperiodicity, the algebraic descent argument, or the classical quadratic refinement. The point of this addendum is the exact correction and its parity, in this particular matrix presentation. The [finite integer replay](verify_split_cm_parity.js) checks the adjoint, polarization and parity tests in 200 quadratic-order discriminants (including nonfundamental ones).
