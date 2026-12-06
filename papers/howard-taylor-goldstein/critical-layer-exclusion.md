# Critical-layer exclusion without Bessel connection formulas

Research progress, 2026-12-06. This is a mathematical proof supplement to Step 4 of paper.tex, not a claim of complete Lean verification.

## 1. Precise limiting lemma

Let \(a>0\), \(0\le J<1/4\), and let \(I\) be the real line or either open half-line with finite endpoint. The equation
\[
w''-w+\frac{J}{(s-ia)^2}w=0
\]
has no nonzero classical solution satisfying
\[
\int_I \frac{|w(s)|^2}{\sqrt{s^2+a^2}}\,ds<\infty
\]
and a continuous zero boundary value at the finite endpoint, if any.

The proof below constructs the decaying solution directly. It avoids both the complex Bessel connection formula and the Macdonald–Watson zero theorem, and includes \(J=0\).

## 2. Integral solution

Put \(p=(1-\sqrt{1-4J})/2\), so \(0\le p<1/2\), \(J=p(1-p)\), and set \(q=1-p\).
On the slit plane \(D=\mathbb C\setminus(-\infty,0]\) define, using principal powers,
\[
F(z)=\int_0^\infty e^{-t}t^{-p}\left(1+\frac{t}{2z}\right)^{-p}\,dt,\qquad
V(z)=e^{-z}F(z).
\]
For \(z\in D\), the factor \(1+t/(2z)\) never lies on the nonpositive real axis for \(t>0\). On each compact subset of \(D\) its modulus has a uniform positive lower bound for \(t\ge0\): use compactness on bounded \(t\), and \(|1+t/(2z)|\ge t/(2\max|z|)-1\) on the tail. Thus the integral is holomorphic by locally dominated parameter integration, with the integrable majorant \(C e^{-t}t^{-p}\). The case \(p=0\) is immediate.

For real \(z>0\), substitute \(t=2zu\):
\[
V(z)=2^q e^{-z} z^q H(z),\qquad
H(z)=\int_0^\infty e^{-2zu}u^{-p}(1+u)^{-p}\,du.
\]
The latter integral may be differentiated twice under the integral for \(z>0\).
Integration of the derivative of \(e^{-2zu}u^{1-p}(1+u)^{1-p}\) gives zero (both boundary terms vanish), hence
\[
0=qH-qH'+zH'-\frac z2 H'',
\quad
zH''+(2q-2z)H'-2qH=0.
\]
Substitution into the expression for \(V\), using \(q(q-1)+J=0\), yields
\[
V''-V+\frac{J}{z^2}V=0.
\]
The holomorphic identity theorem extends this identity from the positive real axis to \(D\).

For comparison, the integral is the familiar scaled modified-Bessel solution:
\(V(z)=\Gamma(q)\sqrt{2z/\pi}\,K_{1/2-p}(z)\).
This identification is optional and is not used in the proof. See NIST DLMF 10.32.8 (https://dlmf.nist.gov/10.32.E8).

## 3. Non-vanishing and two tails

Since the argument of \(1+t/(2z)\) belongs to \((-\pi,\pi)\),
\[
\Re\left(1+\frac{t}{2z}\right)^{-p}
\ge \cos(\pi p)\left|1+\frac{t}{2z}\right|^{-p}>0.
\]
Consequently \(\Re F(z)>0\), and \(V(z)\ne0\) throughout \(D\).

Along \(z=s-ia\), \(s\to+\infty\), the factor has modulus at least one for \(s>0\) and converges pointwise to one. Dominated convergence gives
\[
F(s-ia)\to A:=\int_0^\infty e^{-t}t^{-p}\,dt=\Gamma(q)>0.
\]
Thus \(v(s):=V(s-ia)=A e^{-(s-ia)}(1+o(1))\).

For \(|z|\ge1\), restricting the positive real-part integral to \(1\le t\le2\) and using \(|1+t/(2z)|\le2\) gives the uniform bound
\[
\Re F(z)\ge c_p:=2^{-p}\cos(\pi p)\int_1^2 e^{-t}t^{-p}\,dt>0.
\]
In particular, \(|v(s)|\ge c_p e^{-s}\) for all sufficiently negative \(s\). No sectorial asymptotic expansion at the negative axis is needed.

## 4. Exhaustion of the solution space

On a right-unbounded interval choose an interior \(s_*\). Since \(v\) has no zeros, a second solution is
\[
v_2(s)=v(s)\int_{s_*}^{s} v(r)^{-2}\,dr.
\]
Its Wronskian with \(v\) equals one, so every classical solution is a complex linear combination of these two functions (ordinary linear ODE uniqueness).
From the positive-tail asymptotic,
\[
v(r)^{-2}=A^{-2}e^{2(r-ia)}(1+o(1)).
\]
Integration gives \(\int_{s_*}^{s}v(r)^{-2}\,dr
=(2A^2)^{-1}e^{2(s-ia)}(1+o(1))\): split the integral at a fixed sufficiently large \(R\), bound the relative error on \(r\ge R\) by an arbitrary epsilon times \(\int_R^s e^{2r}dr\), and divide by \(e^{2s}\).
Hence \(v_2(s)=(2A)^{-1}e^{s-ia}(1+o(1))\).

Weighted square integrability on the positive tail forces the coefficient of \(v_2\) to be zero, since any nonzero such coefficient produces exponential growth and the weight is asymptotic to \(1/s\). On a right half-line the remaining multiple of \(v\) must vanish by its finite-endpoint Dirichlet condition and non-vanishing of \(v\). On the full line it must vanish by the lower bound at the negative tail and the same weighted integrability. A left half-line is reduced to a right half-line by \(w(s)\mapsto\overline{w(-s)}\); the equation and weight are preserved. This proves the lemma.

## 5. Manuscript audit and next formalization tasks

- Step 4 can be replaced by Sections 1–4 above without importing Bessel special-function theory. This supplies the entire limiting exclusion lemma, including a critical point lying outside the physical interval after rescaling (arbitrary finite half-line endpoint).
- The original auxiliary imaginary-part argument on the positive half-line requires \(J>0\); it does not by itself exclude \(J=0\). The new proof handles that case.
- State the main theorem as: for each epsilon > 0 there exists K such that every unstable eigenmode at k >= K satisfies k Im(c) < epsilon. Equivalently take the supremum of the growth-rate set augmented by {0}, avoiding an empty-set supremum when no unstable eigenmode exists.
- In Step 3 the conclusion about a finite endpoint follows from zero extension and the one-dimensional continuous representative of H^1: the limit is zero on the exterior open interval by local L^2 convergence, hence zero at the finite endpoint by continuity. The nonzero local mass is retained by strong local L^2 convergence.
- The existing pure-Lean finite-sum code does not implement the continuum mode equation, weak identity, compactness, or this exclusion lemma. A Mathlib-based development should first define the physical eigenmode and prove the continuous weighted energy identity and localization; separately implement the parameter integral, differential identity, sector positivity, and reduction of order above. The final compactness argument must connect these independently proved statements to the physical theorem.

Status: analytical supplement only; no new Lean theorem has been compiled or claimed. The original manuscript PDF is unchanged. Independent review of the entire proof and priority scope remains outstanding.
