# Exact laser optimization and priority audit

The original calculation in this manuscript is the asymmetric extension of the small Coppersmith–Winograd lower bound; the old symmetric regime is prior. [Tomar v4, Remark 7.2](https://hexagonmath.org/pdf/2612.00226v4#page=21) records the same balanced lower bound, including the quantitative \(\widetilde R(\mathrm{cw}_2)>3.178\) and the separation for \(2\le q\le7\). Since Dicke is locally equivalent to \(\mathrm{cw}_2\) over \(\mathbb C\), the numerical Dicke separation and the counterexample in the \(3\times3\times3\) format are not first here. The [OpenAI square matrix multiplication manuscript](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/consequences.tex) had already refuted the general tight-tensor prediction. This note analyzes the laser expression from the manuscript; the resulting rank lower bounds retain its cited rectangular exponent and the tight-support asymptotic subrank theorem; the manuscript now gives the explicit marginal-type lift. It does not determine the exact asymptotic rank.

## Full simplex, not just a symmetric ansatz

Let \(a\ge b\ge c>0\) be the three block fractions with \(a+b+c=1\). The minimum of their binary marginal entropies is \(h(c)\): each fraction and its complement is at least \(c\). At fixed \(c\), put \(P=ab\) and \(K=c(1-c)\). The rectangular exponent is \((P+K)^2/(4cP)\) when \(P<K\), otherwise \(1-c\). The curved expression decreases with \(P\) up to \(K\), since its derivative has the sign of \(P^2-K^2\); it then joins the constant branch. On \(c\le b\le(1-c)/2\), \(P=b(1-c-b)\) increases with \(b\). Thus choosing \(b=c\) maximizes the laser objective at fixed minimum \(c\). This is an exact optimization of the stated entropy-plus-rectangular-exponent expression, not an optimality theorem for all laser methods.

## Exact phase boundary

Use natural logs here. Put \(L=\ln q\), \(v(t)=1-t+t^2/[4(1-2t)]\), and \(F_q(t)=-t\ln t-(1-t)\ln(1-t)+Lv(t)\). Direct differentiation gives
\[
 F_q''(t)=-1/[t(1-t)]+L/[2(1-2t)^3].
\]
The ratio \(2(1-2t)^3/[t(1-t)]\) is strictly decreasing from infinity to \(1/3\) on \(0<t\le1/3\), so \(F_q''\) changes sign exactly once, from negative to positive. Also \(F_q'(0^+)=+\infty\) and \(F_q'(1/3)=\ln2\), so there is at most one interior local maximum, on the concave interval.

For \(q=7\) set \(a=3/20,\ b=4/25\). The bounds
\[
 F_7'(a)>41/1000,\quad F_7'(b)<-4/1000,\quad
 F_7(a)+(b-a)F_7'(a)<2093/1000<2095/1000<F_7(1/3)
\]
certify the endpoint against the only interior local maximum, using the upper tangent on \([a,b]\). Indeed the first derivative zero lies in this interval, and to bound \(F_7\) at that zero it suffices to use the upper tangent at \(a\), where the function is concave. The \(t=0\) limiting value \(\ln 7\) is smaller as well. For rational \(x>1\) take \(u=(x-1)/(x+1)\) and use the sum \(2\sum_{k=0}^{63}u^{2k+1}/(2k+1)\) with nonnegative remainder at most \(2u^{129}/[129(1-u^2)]\); for \(x<1\) use the negative of the interval for \(1/x\). Rational substitution verifies the four displayed comparisons; the rounded estimates are roughly \(0.041857787,-0.004885442,2.092788070,2.095946780\), respectively. This is not an inference from sampled objective values. Since \(v(t)\ge v(1/3)\) throughout the domain, decreasing \(q\) from 7 can only make an interior point worse relative to the endpoint.

For \(q\ge8\) the symmetric bound is below \(q+1\): at 8 this is equivalent to \(2^{19}<3^{12}\), and its ratio to \(q+1\) decreases for \(q>3\). At \(t_0=1/(q+1)\) the manuscript's exact substitution gives a value greater than \(q+1\). Thus the global maximum is the unique interior local maximum, and \(F_q'(t_0)=Lq/[2(q-1)^2]>0\) together with \(F_q(t_0)>F_q(1/3)\) implies the maximizer is strictly beyond \(t_0\).

## Improved explicit all-large-\(q\) bound

On \([t_0,1/3]\), \(F_q''(t)\ge -1/[t_0(1-t_0)]\). Use the explicit trial increment
\[
 d=F_q'(t_0)t_0(1-t_0)=Lq^2/[2(q^2-1)^2].
\]
For \(q\ge8\), \(d\le1/q\) (use \(\ln q\le q\)), so \(t_0+d\le1/3\). Integrating the second derivative bound gives the stronger closed lower bound
\[
 \widetilde R_{\mathbb F}(T)\ \ge\
 (q+1)\exp\left(\frac{L}{4(q^2-1)}+
 \frac{L^2 q^3}{8(q-1)^4(q+1)^2}\right).
\]
This is strictly stronger than the original explicit asymmetric trial bound for every \(q\ge8\). It is not asserted to exceed both old trial bounds for small \(q\).

If \(t_*\) is the optimizer and \(B_q=\exp(F_q(t_*))\), expansion gives
\[
 t_*=t_0+\frac{L}{2q^2}+O(L^2/q^3),\qquad
 B_q=q+1+\frac{L}{4q}+\frac{L^2/8+L/4}{q^2}+O(L^3/q^3).
\]
Indeed \(F_q'(2/q)\to-\ln2\), so the first zero lies in \([t_0,2/q]\) for all large \(q\), where \(F_q''=-\Theta(q)\). The mean value theorem first gives \(t_*-t_0=O(L/q^2)\); on the shorter interval \(F_q''=-q+O(L)\). Taylor's formula gives \(F_q(t_*)-F_q(t_0)=L^2/(8q^3)+O(L^3/q^4)\). Exponentiation yields the displayed expression, for the laser lower bound alone.

## December 14 proof and scope update

The full manuscript now constructs monomial asymptotic subrank matchings on the scalar marginal-word tensor and lifts the disjoint selected blocks; it no longer claims a finite-size degeneration for every type denominator. Every joint block type in the fiber is forced. The stricter real transition interval, 7.23 < q_c < 7.24, is checked by exact rational logarithm intervals in `verify_strengthened.py`; the exact ranks themselves are not determined.

The invertible gluing family has exact asymptotic subrank 3(q/2)^(2/3) over all fields, from the triangle subrank and a matching slice-cover upper bound. Standard small CW subrank is prior; the point here is that changing the three invertible blocks need not preserve tightness, but does preserve this asymptotic subrank. A cosquare test classifies full tightness over an algebraically closed field of characteristic other than 2; we use classical bilinear congruence forms (Horn–Sergeichuk), and independently identify the tensor's invariant distinguished lines. No earlier global priority is asserted for these extensions.
