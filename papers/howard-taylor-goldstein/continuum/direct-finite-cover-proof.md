# Direct finite-cover proof of Howard's high-wavenumber decay

2026-12-06. This is a replacement analytical proof strategy for the general
finite-interval theorem, eliminating the critical-layer blow-up entirely.
The argument uses only the Howard energy identity, local rotated power
transforms, integration by parts and a finite cover of a compact set.
The proof is not yet an end-to-end Lean theorem.

## 1. Uniform bounds and active-set mass

Let \(U,\rho\in C^2([0,D])\), \(\rho>0\), \(N^2\ge0\) continuous, and suppose
an unstable mode has wavenumber \(k>0\), phase speed \(c=c_r+i a\), \(a>0\).
Write \(Z=U-c\), \(T=U'^2/4-N^2\), \(M=\max T\), and \(G=Z^{-1/2}W\).
Normalize \(\int_0^D\rho|G|^2=1\). The exact Howard identity is
\[
  \int \rho(|G'|^2+k^2|G|^2)
  =\int\rho\,T|G|^2/|Z|^2.
\]
In particular \(M\ge k^2a^2>0\).

Fix \(\delta>0\) and restrict to modes with \(ka\ge\delta\). If
\(M<\delta^2\) there are no such modes. Otherwise set
\[
 S=\{z\in[0,D]:T(z)\ge\delta^2/2\},\qquad C=M/\delta^2.
\]
Outside \(S\), \(T/|Z|^2\le k^2/2\) (the assertion also holds when \(T<0\));
on \(S\) this potential is at most \(Ck^2\).
By the identity,
\[
 1 \le 1/2+C\int_S\rho|G|^2,\qquad
 \int_S\rho|G|^2\ge 1/(2C).
\]
This uses a fixed compact active set, not shrinking critical-layer balls.

There is also a uniform bound on \(|Z|\) for all such modes with \(k\ge1\),
without invoking the semicircle theorem. Let \(L=\max|U|\).
If \(|c_r|>L+\sqrt M\), then \(|U-c_r|>\sqrt M\) uniformly, which by
compactness and the energy identity forces \(k^2<1\). Thus
\(|c_r|\le L+\sqrt M\), and \(a\le\sqrt M\) for \(k\ge1\).
It follows that \(|Z|\le Q:=2L+2\sqrt M\). Consequently
\[
 \int \rho|W|^2=\int\rho|Z||G|^2\le Q,\qquad
 |W|^2=|Z||G|^2\ge(\delta/k)|G|^2.
\]

## 2. Local rotated power transform

For each \(z_0\in S\), \(U'(z_0)^2\ge2\delta^2>0\). Define
\(J_0=N^2(z_0)/U'(z_0)^2\in[0,1/4)\),
\(p=(1-\sqrt{1-4J_0})/2\), and \(\sigma=\cos(\pi p)>0\).
Thus \(0\le p<1/2\) and \(p(1-p)=J_0\).
The principal powers are smooth because \(\operatorname{Im}Z=-a<0\).

For \(V=Z^{-p}W\), direct differentiation of the original TG equation gives
\[
 (A V')'= A(k^2+R)V,\qquad A=e^{i\pi p}\rho Z^{2p},
\]
where
\[
 R=(1-p)\frac{(\rho U')'}{\rho Z}
     -\frac{N^2-p(1-p)U'^2}{Z^2}.
\]
The sign and factors can also be checked by substituting \(W=Z^p V\):
the coefficient of \(V'\) in the divergence form is
\((\rho Z^{2p})'\), and the second-order power term is
\(p(p-1)\rho U'^2 Z^{2p-2}\).
As \(\arg Z\in(-\pi,0)\),
\[
 \operatorname{Re} A\ge\sigma |A|,\qquad
 |A||V|^2=\rho|W|^2.
\]

The residual numerator \(N^2-p(1-p)U'^2\) vanishes at \(z_0\) and is
continuous. Choose an open real interval \(O_{z_0}\) about \(z_0\)
so that on its intersection with \([0,D]\) its absolute value is at most
\(\sigma\delta^2/4\). The coefficient
\((1-p)(\rho U')'/\rho\) is uniformly bounded on the closed physical
interval; write its bound as \(B\). Since \(|Z|\ge a\ge\delta/k\),
on \(O_{z_0}\)
\[
 |R|\le B k/\delta+(\sigma/4)k^2
      \le(\sigma/2)k^2
\]
for all \(k\ge4B/(\sigma\delta)\).
This estimate is uniform in the real phase speed.

## 3. Cutoff energy estimate

Choose a real \(C^1\) cutoff \(\chi\), with support in \(O_{z_0}\),
equal to one on a smaller open neighborhood of \(z_0\).
At a physical boundary, \(V=0\) by the Dirichlet condition, even when
the cutoff is not zero there. Multiplication by \(\chi^2\bar V\),
integration by parts over \([0,D]\), and taking real parts imply
\[
 \sigma\int\chi^2 |A| (|V'|^2+k^2|V|^2)
 \le 2\int |\chi\chi'| |A||V'||V|
       +(\sigma/2) k^2\int\chi^2 |A||V|^2.
\]
Using \(2xy\le(\sigma/2)x^2+(2/\sigma)y^2\) and dropping the nonnegative
remaining derivative term gives
\[
 k^2\int\chi^2\rho|W|^2
 \le (4/\sigma^2)\int(\chi')^2\rho|W|^2.
\]
Therefore, with \(C_{z_0}=4Q\|\chi'\|_\infty^2/(\sigma^2\delta)\),
\[
 \int\chi^2\rho|G|^2\le C_{z_0}/k.
\]
For Lean, the integration by parts can be implemented via the derivative
of the real flux \(\chi^2\operatorname{Re}(A V'\bar V)\) and the real FTC.
Only the cutoff support needs the residual bound.

## 4. Finite cover contradiction

The smaller neighborhoods on which the cutoffs are one form an open
cover of the compact set \(S\). Select finitely many, with cutoffs
\(\chi_j\), exponents \(p_j\), coercivity constants \(\sigma_j\), and
bounds \(C_j\). For every sufficiently large \(k\) (the maximum of the
finitely many local thresholds), the preceding estimates all apply.
Since \(\sum_j\chi_j^2\ge1\) on \(S\),
\[
 1/(2C)\le\int_S\rho|G|^2
 \le\sum_j\int\chi_j^2\rho|G|^2
 \le k^{-1}\sum_j C_j.
\]
This is impossible for arbitrarily large \(k\). Hence for every
\(\delta>0\) there is a threshold above which every unstable mode
satisfies \(k\,\operatorname{Im}c<\delta\), which is Howard's conjecture
in its quantifier form.

## 5. Formalization implications

This proof removes all need for compactness of Sobolev spaces,
semiclassical rescaling, moving-boundary limits, limiting ODE exclusion,
Bessel functions or improper complex integrals. It needs the already
developed physical Howard identity, a generalized constant-power jet
transform, elementary sector positivity, a real cutoff flux estimate,
and finite compactness/cover arguments. The existing sector-positive
limiting exclusion remains an independent supplementary result.

No priority claim is made for the alternative argument without a
separate literature audit. The manuscript PDF has not been replaced.
