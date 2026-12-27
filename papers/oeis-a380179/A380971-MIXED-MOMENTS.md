# Mixed moments and the limiting logarithmic row simplex for A380971

Ximing Wang · December 27, 2026

This AI-assisted supplement studies the existing sequence [A380971](https://oeis.org/A380971), defined by Mikhail Kurkov. It builds on the [zero-run formula](A380971-ROW-RECOVERY.md) and [first aggregate moments](A380971-WEIGHT-AGGREGATES.md). It is a mathematical supplement, not a new OEIS submission, exclusive priority claim, or Lean certificate.

Write a binary word starting with one as \(1\,0^{z_1}1\,0^{z_2}\cdots1\,0^{z_w}\), with \(Z=\sum_s z_s\). The reversed coefficient vector is \(A_j\), \(1\le j\le w\). Put \(a_{s,j}=s+1-j\), \(b_{s,j}=s\binom{s}{j}\) for \(j\le s\). The established affine update at a zero digit of current weight \(s\) is \(A_j\mapsto a_{s,j}A_j+b_{s,j}\); a one adds a zero coordinate at the end.

## 1. Every mixed moment has a rational generating function

For a nonnegative integer vector \(\boldsymbol{k}=(k_1,\ldots,k_w)\) put
\[
 M_{w,\boldsymbol{k}}(Z)=\sum_{z_1+\cdots+z_w=Z}
 \prod_{j=1}^w A_j^{k_j},\qquad
 F_{w,\boldsymbol{k}}(t)=\sum_{Z\ge0}M_{w,\boldsymbol{k}}(Z)t^Z.
\]
Use \(0^0=1\). Let \(T_k(t)=\sum_{z\ge0}z^kt^z\), a rational function since \(T_k=(t\,d/dt)^k(1-t)^{-1}\). The base case is \(F_{1,(k)}=T_k\).

For \(w\ge2\), set \(a_j=w+1-j\), \(c_j=w\binom wj/(w-j)\) for \(1\le j<w\), and write \(\boldsymbol{k}'=(k_1,\dots,k_{w-1})\). For each \(0\le e_j\le k_j\), define
\[
 L_{\boldsymbol e}=\prod_{j<w}a_j^{e_j},\qquad
 H_{\boldsymbol e}(t)=\sum_{0\le b_j\le e_j}
 \left(\prod_{j<w}\binom{e_j}{b_j}c_j^{e_j-b_j}\right)
 F_{w-1,\boldsymbol b}(t).
\]
Then
\[
 \boxed{ F_{w,\boldsymbol k}(t)=
 w^{k_w}\sum_{0\le\boldsymbol e\le\boldsymbol k'}
 \left(\prod_{j<w}\binom{k_j}{e_j}(-c_j)^{k_j-e_j}\right)
 H_{\boldsymbol e}(t)\,T_{k_w}(L_{\boldsymbol e}t).}
\]
Indeed, separate the final zero run \(z=z_w\) from the prefix of weight \(w-1\). If the prefix coefficients are \(A_j^*\), then appending the last one and its \(z\) zeros gives \(A_j=a_j^z(A_j^*+c_j)-c_j\) for \(j<w\), and \(A_w=wz\). Expand the powers of these expressions and convolve the prefix generating functions with the final-run generating series. The formula follows and induction proves rationality for every mixed moment.

An independent unshifted recurrence, useful for verification, splits by the final bit. For \(Z\ge1,w\ge2\) the final-one contribution is \(M_{w-1,\boldsymbol k'}(Z)\) if \(k_w=0\) and zero otherwise. The final-zero contribution is
\[
 \sum_{0\le\boldsymbol e\le\boldsymbol k}
 \left(\prod_{j=1}^w\binom{k_j}{e_j}
 a_{w,j}^{e_j}b_{w,j}^{k_j-e_j}\right)
 M_{w,\boldsymbol e}(Z-1).
\]
At \(Z=0\), the value is one for the zero vector \(\boldsymbol k\), and zero otherwise.

## 2. Exact dominant growth of mixed moments

Suppose some \(k_j>0\) for \(j<w\), and put \(\Lambda=L_{\boldsymbol k'}>1\). The unique pole of smallest modulus of \(F_{w,\boldsymbol k}\) is \(t=1/\Lambda\), and its order is exactly \(k_w+1\). In particular,
\[
 \boxed{\lim_{Z\to\infty}\frac{M_{w,\boldsymbol k}(Z)}
 {\Lambda^Z Z^{k_w}}=w^{k_w}H_{\boldsymbol k'}(1/\Lambda)>0.}
\]
To prove this, the zero-run formula in the prefix bounds \(A_j^*\) by a fixed multiple of \((1+r)(w-j)^r\) when the prefix has \(r\) zeros; its number of words is polynomial in \(r\) at fixed \(w\). Thus the coefficients of \(H_{\boldsymbol e}\) are at most a polynomial in \(r\) times \(\prod_{j<w}(w-j)^{e_jr}\). For every \(\boldsymbol e\le\boldsymbol k'\) this exponential base is strictly smaller than \(\Lambda\), because at least one \(k_j\) is positive and \(w-j<w+1-j\). All these rational functions are therefore analytic on a disk strictly larger than \(|t|\le1/\Lambda\). For \(\boldsymbol e\ne\boldsymbol k'\), the factor \(T_{k_w}(L_{\boldsymbol e}t)\) is also analytic there. The sole dominant summand has positive \(H_{\boldsymbol k'}(1/\Lambda)\), and \(T_{k_w}(x)\) has a pole of order \(k_w+1\) with leading coefficient \(k_w!\) in powers of \((1-x)^{-1}\). Rational partial fractions give the asserted limit, including the case \(k_w=0\).

If all \(k_j=0\) for \(j<w\), writing \(k=k_w\) instead gives
\[
 F_{w,(0,\ldots,0,k)}=w^k(1-t)^{-(w-1)}T_k(t),\qquad
 M_{w,(0,\ldots,0,k)}(Z)\sim\frac{w^k k!}{(w+k-1)!}Z^{w+k-1}.
\]
This also applies when \(w=1\). For example at \(w=2\), the leading constant for \(k=(2,0)\) is \(692/27\) at exponential rate 4; for \(k=(1,1)\) it is 20 at rate 2 multiplied by \(Z\). These exact rational constants follow from the prefix series above.

## 3. Limiting distribution of the logarithmic row

Fix \(w\ge2\). Sample uniformly among all \(\binom{Z+w-1}{w-1}\) binary words of weight \(w\) and zero count \(Z\). Define
\[
 X_j^{(Z)}=\frac{\log_2(1+A_j)}{Z},\quad 1\le j<w,\qquad
 P_j=\prod_{u=j}^w(u+1-j)^{z_u}.
\]
For every word (not merely almost every word), there is the deterministic sandwich
\[
 P_j\le 1+A_j\le(1+C_j Z)P_j,\qquad
 C_j=\sum_{s=j}^w s\binom{s}{j}.
\]
For the upper bound apply \(G_z(a)\le z a^z\) to each summand in the zero-run formula. For the lower bound, if every zero run at or after \(j\) is empty then \(P_j=1\). Otherwise let \(s\) be the first nonempty such run. If \(s=j\), its summand is \(jz_j P_j\ge P_j\). If \(s>j\), its multiplier \(a_{s,j}\ge2\), and \(G_{z_s}(a_{s,j})\ge a_{s,j}^{z_s-1}\). Since \(s\binom{s}{j}\ge a_{s,j}\), this summand is at least \(P_j\). This proves the bound, with logarithmic error at most \(\log_2(1+C_jZ)/Z\) after division by \(Z\).

The normalized zero-run vector \((z_1,\ldots,z_w)/Z\) converges in distribution to the uniform simplex vector \(V\sim\operatorname{Dirichlet}(1,\ldots,1)\): the uniform lattice-composition sums are Riemann sums over \(\{v_i\ge0,\ \sum_i v_i=1\}\). Therefore
\[
 (X_1^{(Z)},\ldots,X_{w-1}^{(Z)}, A_w/Z)
 \ \Longrightarrow\
 (Y_1,\ldots,Y_{w-1}, wV_w),
 \quad
 Y_j=\sum_{u=j+1}^{w}V_u\log_2(u+1-j).
\]
The logarithmic coordinates alone are uniformly distributed in the limit on an explicit, full-dimensional simplex in \(\mathbb R^{w-1}\). Its vertices are zero and the \(w-1\) vectors indexed by \(u=2,\dots,w\), with coordinate \(j\) equal to \(\log_2(u+1-j)\) for \(j<u\), and zero otherwise. The transformation from \((V_2,\dots,V_w)\) is triangular, with all diagonal entries \(\log_2 2=1\); its determinant is one. Hence the simplex has volume \(1/(w-1)!\) and the limiting density is \((w-1)!\) on it. In particular \(Y_{w-1}=V_w\) and the last coefficient divided by \(Z\) tends to \(wY_{w-1}\).

For \(b_{ju}=\log_2(u+1-j)\) when \(u>j\), and zero otherwise, its mean and covariance are explicitly
\[
 \mathbb E Y_j=\frac1w\sum_u b_{ju},\qquad
 \operatorname{Cov}(Y_j,Y_i)=
 \frac{w\sum_u b_{ju}b_{iu}-(\sum_u b_{ju})(\sum_u b_{iu})}{w^2(w+1)}.
\]
These follow from the uniform simplex first and second moments. The deterministic sandwich makes the convergence uniform in the logarithmic approximation to the lattice image; the bounded normalized coordinates also give convergence of their polynomial moments. This logarithmic distribution is distinct from the exponentially growing unnormalized mixed moments in Section 2.

## 4. Verification

The included exact integer/rational script checks 6,275 coefficients of the mixed-moment generating functions against the independent unshifted recurrence. It enumerates 32,767 positive binary words up to 15 bits, checking 245,760 integer log-product inequalities and 1,496 complete mixed-moment sums; checks the two explicit leading constants and six numerical-rational limiting coefficient comparisons. These finite checks support, but do not replace, the all-index arguments. The original sequence and editorial status are unchanged.
