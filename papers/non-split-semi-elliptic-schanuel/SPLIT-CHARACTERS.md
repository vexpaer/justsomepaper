# Calibrating the split characters of the fixed-curve draft

**Scope.** This is an exact normalization of the characters of the original matrix presentation when \(\operatorname{End}(E)=\mathbb Z\). It does not prove a new transcendence lower bound, prove the archived assertion, or handle the CM Hermitian case. The inputs and signs are those of [the archived manuscript](paper.tex) and its [counterexample](FIELD-AUDIT.md). The elliptic addition formulas used here are classical; see [DLMF 23.10](https://dlmf.nist.gov/23.10).

Write \(q_i=e_i\), \(P_i=\exp_E(q_i)\), and take
\[
B=\overline{\mathbb Q}\bigl(q_i,\wp(q_i),\zeta(q_i),t_\nu,\omega_1,\omega_2,\eta_1,\eta_2\bigr).
\]
Assume, as in the manuscript, that the \(q_i\) are linearly independent over \(\mathbb Q\) modulo the rational span of periods. In the printed product omit zero entries of \(M_\nu\); assume that all included factors are finite and nonzero. In particular a diagonal entry \(1\) is not permitted. Put \(k_{\nu ij}=(M_\nu)_{ij}\) and
\[
R_\nu=\exp(t_\nu)\prod_{k_{\nu ij}\ne0}F_{k_{\nu ij}q_j}(q_i),
\qquad F_q(p)=\frac{\sigma(p-q)e^{p\zeta(q)}}{\sigma(p)\sigma(q)}.
\]

## 1. Integer multiplication: separate the exponent before adding matrices

For \(Q=\exp_E(q)\) nontorsion and integer \(k\ne0\), define the elliptic function
\[
g_{k,Q}(\exp_E p)=
(-1)^{k-1}\frac{F_{kq}(p)}{F_q(p)^k}
\exp\bigl(-p\,[\zeta(kq)-k\zeta(q)]\bigr).
\]
Quasiperiodicity in \(p\) shows directly that it is elliptic; its divisor is
\([kQ]-k[Q]+(k-1)[O]\) and its leading Laurent term at \(p=0\) is \(p^{k-1}\). Equivalently it is the rational function with that divisor and normalized leading coefficient. The normalization is over the field of the Weierstrass model and \(Q\): the local parameter \(-2x/y\) has expansion \(p+O(p^5)\). One can calculate it without analytic inputs. Set \(g_{1,Q}=1\). For \(k\ge1\) set \(g_{k+1,Q}=g_{k,Q}/\widetilde m_{kQ,Q}\), where \(\widetilde m_{U,V}\) is the chord or tangent line divided by the vertical line through \(U+V\), normalized to lead with \(p^{-1}\). For \(k\ge1\), set \(g_{-k,Q}=(x-x(kQ))/g_{k,Q}\). These identities follow from the divisors and leading terms. They also account for all signs; for example \(g_{-1,Q}=x-x(Q)\).

To evaluate the shifts \(\lambda_{k,j}=\zeta(kq_j)-k\zeta(q_j)\), use the zeta addition formula recursively for positive \(k\) (with the tangent limit for doubling), and oddness for negative \(k\). The coordinate \(\wp'(q_j)\) is algebraic over \(B\) by the Weierstrass equation, but need not itself lie in \(B\). To state exact field equalities without silently adjoining coordinates, set
\[
B^+=B\bigl(\wp'(q_i):1\le i\le m\bigr).
\]
Thus both \(\lambda_{k,j}\) and the Miller evaluations are in \(B^+\). The finite extension \(B^+/B\) has no effect on transcendence degrees. For the case \(k=0\) set the shift to zero and omit the corresponding factor.

## 2. The relation lattice and its corrected exponential coordinates

For \(n=(n_\nu)\in\mathbb Z^N\) satisfying \(\sum n_\nu(M_\nu+M_\nu^T)=0\), put \(K=\sum_\nu n_\nu M_\nu\), a skew matrix, and
\[
S(n)=\sum_\nu n_\nu t_\nu+
\sum_{\nu,i,j}n_\nu q_i\lambda_{k_{\nu ij},j}
+\sum_{i<j}K_{ij}\bigl(q_i\zeta(q_j)-q_j\zeta(q_i)\bigr).
\]
Then \(\prod_\nu R_\nu^{n_\nu}=C(n)\exp S(n)\) with \(C(n)\in(B^+)^\times\).

To verify this formula, apply the multiplication identity first using independent first arguments \(p_i\) in place of \(q_i\). Fold each of the signed integer powers into \(F_{q_j}(p_i)^{K_{ij}}\), a rational factor and its shift. On the diagonal \(K_{ii}=0\); combine the rational factors **before** evaluation so their apparent zero or pole at \(p_i=q_i\) cancels. More explicitly \(g_{k,P_i}\) has order \(-k\) at \(P_i\) for every admitted nonzero diagonal coefficient \(k\ne1\), since \(P_i\) is nontorsion; the combined order is \(-K_{ii}=0\). Each off-diagonal evaluation is nonzero and finite, by the independence hypothesis, including the case of negative coefficients. At \(p_i=q_i\), the skew part pairs \(F_{q_j}(q_i)/F_{q_i}(q_j)\); oddness of \(\sigma\) makes this ratio
\(-\exp(q_i\zeta(q_j)-q_j\zeta(q_i))\). The minus sign belongs to the rational factor. All other terms are exactly the recorded shifts. This argument also explains why combining only \(M_\nu+M_\nu^T\) and raw \(t_\nu\) loses information. As an example of another shift even when \(K=0\), for \(m=1\) take \(M_1=(2)\), \(M_2=(3)\), \(n=(3,-2)\). The correction to \(3t_1-2t_2\) is \(q_1(3\zeta(2q_1)-2\zeta(3q_1))\); the raw Serre coordinate at parameter \(q_1\) is zero, but the combined rational factor has order zero there.

Let \(L\) be this relation lattice, and \(r=\operatorname{rank}_{\mathbb Q}(M_\nu+M_\nu^T)_\nu\). The lattice \(L\) is saturated, since it is the kernel of the homomorphism to the free abelian group of symmetric integral matrices. Extend any integral basis \(n^{(1)},\ldots,n^{(N-r)}\) of \(L\) to a unimodular basis of \(\mathbb Z^N\). The resulting invertible monomial coordinate change shows
\[
 B^+(R_1,\ldots,R_N)
 =
 B^+\bigl(\exp S(n^{(1)}),\ldots,\exp S(n^{(N-r)}),\,U_1,\ldots,U_r\bigr),
\]
where the \(U_i\) are the remaining \(r\) monomial coordinates. In particular the relative transcendence degree contributed by the \(R_\nu\) is at most \(r+\operatorname{trdeg}_{B^+}B^+(\exp S(n^{(a)}):a)\); this need not be attained. This proves the normalized split-coordinate statement over the stated base field; it does not establish independence of these exponential values, nor identify the correct full 1-motive in all cases. A classical numerical/finite-field check of the Miller and zeta recursions cannot supply those missing implications.

The companion replay `node verify_split_characters.js` checks 729,960 cocycle instances in 20 good finite characteristics on the same Weierstrass model used in the audit. It checks positive and negative multipliers and the vertical-line boundary; the proof above uses characteristic zero and an elliptic divisor argument.

This normalization is recorded to fix the precise failure in this draft, not as a priority claim on the underlying elliptic function identities. Compare [Bertolin's 1-motive conjectures](https://arxiv.org/abs/2509.08700v3) for the distinct general problem.

For the CM case, see the [companion calibration and parity obstruction](SPLIT-CHARACTERS-CM.md).
