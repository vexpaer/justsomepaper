# Fourier normalization, entropy formulation, and exact phase certificates

## Dependencies and attribution

[CKSU, Theorem 4.4](https://arxiv.org/abs/math/0511460) already gives the SDPP power-sum inequality with exponent \(\omega/2\). Its substitution at \(\omega=9/4\) gives the stated facet and finite-group \(16/9\) exponent at \(\beta=2\). Thus this is a quantitative consequence of the [matrix exponent result](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), not an independent first refutation of Conjecture 4.7. The exact rectangular spectrum used here is [Zhou v3, Theorem 1.6](https://arxiv.org/html/2611.38525v3). The following statements certify calculations in that framework; they do not certify the upstream preprints.

## Complex QFT: exact scaling and the local-unitary obstruction

Use the counting inner product and the unitary Fourier map \(\widehat f_\rho=\sqrt{d_\rho/|G|}\sum_{g\in G}f(g)\rho(g)\) into matrix blocks with Frobenius inner product. Then
\[
  \widehat{f*h}_\rho = \sqrt{|G|/d_\rho}\,\widehat f_\rho\widehat h_\rho,
\]
so local unitaries (using dual/conjugate conventions on input legs) give the **weighted** block tensor \(\bigoplus_\rho \sqrt{|G|/d_\rho}\langle d_\rho,d_\rho,d_\rho\rangle\). The Wedderburn equivalence to the unweighted sum is by invertible local rescaling, hence it is valid for the restriction/spectral proof, but is not generally a local-unitary equivalence of normalized states. The group tensor has one-leg reduced spectrum uniform on \(|G|\) dimensions. The unweighted block tensor has reduced eigenvalue \(d_\rho/\sum_\sigma d_\sigma^3\) with multiplicity \(d_\rho^2\); e.g. for \(S_3\) these are \(1/10\) twice and \(1/5\) four times, not \(1/6\) six times. The weighted formula restores six equal values exactly.

## Nonuniform STPP: an entropy formulation

Write \(x_i=(\log_2 a_i,\log_2 b_i,\log_2 c_i)\), and \(\mathcal P\) for the exact three-party spectral region. For any abelian STPP family, its joint inequality is equivalently
\[
 \log_2|H|\ \ge\ \max_{p\in\Delta_n}
 \left[H_2(p)+\Psi\!\left(\sum_i p_i x_i\right)\right].
\]
Proof: the base-two Gibbs variational identity is \(\log_2\sum_i2^{u_i}=\max_p(H_2(p)+\sum_i p_i u_i)\), by relative entropy or direct optimization. Apply it to \(u_i=\theta\cdot x_i\); maximizing over the compact product \(\Delta_n\times\mathcal P\) allows the maxima in either order. The uniform case is the existing bound; the optimized nonuniform version can be strictly stronger than testing only the largest triple or only the uniform distribution. The same lower expression is bounded by \(\log_2\sum_\rho d_\rho^{9/4}\) in the nonabelian case, by bounding each spectral right-hand side. This is an equivalent reformulation in the abelian case, not an extra independent spectral constraint.

The strict aspect-ratio inequality in the curved region has the short exact certificate \(4abc[\Psi(a,b,c)-3(a+b+c)/4]=[(ab-ac)^2+(ac-bc)^2+(bc-ab)^2]/2\). In the flat region use \(c\le ab/(a+b)\le(a+b)/4\).

## Symmetric-tail strong-USP crossover (proof instead of a finite scan)

For \(q\ge 3\) let \(Q_q=qJ(q)=\min_{0<x<1}(\sum_{j=0}^{q-1}x^j)/x^{(q-1)/3}\). At \(p_1=1/3\), \(Q_q/(q-1)^{2/3}\ge (2/3)(q-1)^{1/3}\) by AM–GM on \(j=0,\ldots,\lfloor2(q-1)/3\rfloor\). For \(q\ge20\) this exceeds \(1.76\), hence exceeds the \(q=3\) value. For prime powers \(q<20\), the stationary root of \(3\sum j x^j=(q-1)\sum x^j\) is unique, since the tilted mean is strictly increasing. A certificate brackets that root between \(a_q/10^9\) and \((a_q+1)/10^9\):
\[
\begin{array}{c|rrrrrrrrrrr}
q&3&4&5&7&8&9&11&13&16&17&19\\
a_q&593070330&657298106&704152682&767806779&790388723&808977227&837767479&859025101&882188942&888307580&898818565
\end{array}
\]
Use \(\sum(a_q/10^9)^j\) for a lower numerator and \(((a_q+1)/10^9)^{(q-1)/3}\) for an upper denominator, then cube to check \(Q_q/(q-1)^{2/3}>17357/10000\) for \(q>3\). At \(q=3\) evaluate at \(593070330/10^9\) for the strict reverse inequality. These comparisons use only integer arithmetic. Including \(q=2\) would not affect the comparison, since its value exceeds \(17357/10000\).

For any \(p_1\ge1/3\), the ratio of the \(q>3\) bound to the \(q=3\) bound is increasing with \(p_1\), so \(q=3\) remains optimal over all prime powers, not only those sampled in the original script. Put \(r=p_1\), \(\psi=(1+r)/2+(1-r)^2/(16r)\) on the symmetric tail. It increases strictly past \(r=1/3\), while the \(q=3\) bound increases. On \([.348,.349]\) the spectral integer optimizer is \(m=4\): the continuous optimizer lies between 4 and 5 there, and \(\psi<19/25<\ln(5/4)/\ln(4/3)\). The logarithm of the spectral-to-cap-set ratio has opposite signs at .348 and .349, respectively. To reproduce with rational bounds, use \(x=(\sqrt{33}-1)/8\) in \(Q_3=(1+x+x^2)x^{-2/3}\), bracket \(x\) as above, and truncate \(\ln z=2\sum_{k\ge0}((z-1)/(z+1))^{2k+1}/(2k+1)\) after 64 terms, with geometric tail \(2|u|^{129}/[129(1-u^2)]\). This proves existence and uniqueness of the crossover and gives the displayed decimal \(.34857672384\ldots\) as an approximation, not a certified decimal equality.

## Extraspecial primes: exact comparison with Neumann, for all ranks

Put \(g=p^{2k+1}\) and \(N_0=g^{3/2}/2^{3/2}\). The spectral estimate divided by \(N_0\) is
\[
 R=2^{3/2}p^{-1/6}(1-1/p+p^{-1-k/4})^{4/3}.
\]
Neumann's exact bound is \(N=N_0(\sqrt{1+1/(8g)}+1/\sqrt{8g})^3>N_0\). For \(p\ge512\), \(R<1\). At \(p=509\) use \(p^{-k/4}<1/4\) and \(512(4p-3)^8<p(4p)^8\), which gives \(R<1\). No other primes lie in \([509,511]\). This proves the all-ranks assertion without extrapolating from finitely many numerical tests.

Conversely no prime below 509 beats this particular Neumann bound with this particular spectral estimate. For \(p\ge3\) use \(R>R_0=2^{3/2}(p-1)^{4/3}/p^{3/2}\) and \(N/N_0 \le (1+1/\sqrt{8p^3}+1/(16p^3))^3\). The former increases up to 9 and decreases thereafter. Split \([3,503]\) into \([3,100], [100,300], [300,503]\): the latter upper bounds are respectively \(<5/4,\ 101/100,\ 4501/4500\), and the endpoint minimum of \(R_0\) in each interval is respectively \(>5/4,\ 101/100,\ 4001/4000\). All are rational comparisons after raising the lower estimate to the sixth power. For the three upper comparisons, bound the two small summands by \((1/14,1/400)\), \((1/2800,1/10^7)\), and \((1/14000,1/10^8)\), respectively, then cube. At \(p=2\), \(\ln R=(4/3)\ln(1+2^{-k/4})\ge (2/3)2^{-k/4}>(3/4)2^{-k}\), while \(\ln(N/N_0)=3\operatorname{arsinh}(1/\sqrt{8g})\le(3/4)2^{-k}\). Thus 509 is the exact comparison threshold for each positive integer \(k\), not a statement about which estimate equals the actual TPP capacity.
