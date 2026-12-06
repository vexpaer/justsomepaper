# Sector-positive flux exclusion (2026-12-06)

This supplement replaces Step 4 of the Howard proof by an elementary argument
with complex powers and real fluxes. Unlike the earlier integral-solution
proof, it needs no special functions, no connection formula, no asymptotic
expansions, and no differentiation under an improper integral. It is intended
as the next route for the continuum Lean development.

## 1. Sector-positive transformation

Let \(a>0\), \(0\le J<1/4\), and let \(I\) be the whole real line or a half-line.
Let \(w\) be a classical solution of
\[
w''-w+J(s-ia)^{-2}w=0,
\qquad \int_I |w|^2/|s-ia|\,ds<\infty,
\]
with continuous zero boundary value at a finite endpoint. Put
\(z=s-ia\), \(p=(1-\sqrt{1-4J})/2\), and \(v=z^{-p}w\), using the principal
complex powers on the lower half-plane. Then \(0\le p<1/2\) and
\(p(1-p)=J\). Direct differentiation gives
\[
 (z^{2p}v')'=z^{2p}v.
\]
Set \(A(s)=e^{i\pi p} z^{2p}\). Since \(-\pi<\arg z<0\),
the argument in the exponential defining \(A\) belongs to
\([-\pi p,\pi p]\). Hence
\[
  \operatorname{Re}A(s)\ge c|A(s)|,\qquad
  c=\cos(\pi p)>0,\qquad |A|=|z|^{2p}.
\]
Also \(m:=|A||v|^2=|w|^2\), and let \(e:=|A||v'|^2\).

## 2. Monotone flux, with no cutoff or asymptotic argument

Define the real flux
\[
  F=\operatorname{Re}(A v'\overline v).
\]
The divergence equation and the product rule imply
\[
  F'=\operatorname{Re}A(|v'|^2+|v|^2)\ge c(e+m)\ge0,
  \qquad F^2\le em.
\]
Thus \(F\) is nondecreasing. Suppose that \(I\) is right-unbounded and
\(F(s_*)=f_*>0\) at some point. For \(s\ge s_*\) in \(I\) define
\(H(s)=-1/F(s)\). Then
\[
 H'=F'/F^2\ge0,\qquad mH'\ge c.
\]
For every fixed \(\lambda>0\),
\[
 \lambda m+H'/\lambda\ge d:=\min(1,c)>0.
\]
Indeed if \(\lambda m\ge1\) this is immediate, and otherwise the product
\((\lambda m)(H'/\lambda)\ge c\) forces \(H'/\lambda\ge c\).

Let \(M=\int_I m/|s-ia|\,ds<\infty\). For any
\(R\ge\max(1,a,s_*+1)\), \(|s-ia|\le3R\) on \([R,2R]\); consequently
\[
 \int_R^{2R}m(s)\,ds\le3MR,\qquad
 \int_R^{2R}H'(s)\,ds=H(2R)-H(R)\le1/f_*.
\]
Integrating the pointwise lower bound gives
\[
 dR\le 3\lambda MR+1/(\lambda f_*).
\]
Choose \(\lambda=d/(6M+2)\), which is positive and satisfies
\(3\lambda M<d/2\). Letting \(R\to\infty\) yields a contradiction.
It follows that \(F\le0\) everywhere on a right-unbounded domain. Reflection
and conjugation of the original equation yield the opposite bound on
a left-unbounded domain (alternatively repeat the real-flux argument with
\(F_{\rm ref}(s)=-F(-s)\)).

On the whole line, both bounds imply \(F=0\), hence \(m=0\) by the derivative
identity. On a right half-line \((s_0,\infty)\), the regular ODE coefficients
extend smoothly across the finite endpoint. The solution has a finite
derivative there: on \((s_0,s_1]\), \(w''=(1-J/z^2)w\) is bounded by
continuity and the nonvanishing denominator, so \(w'\) has a finite limit.
Thus \(F\) extends continuously with \(F(s_0)=0\), since \(w(s_0)=0\).
Monotonicity gives \(F\ge0\), and the right-tail argument gives \(F\le0\).
Again \(m=0\). The left half-line follows by conjugate reflection.
The proof includes \(J=0\) and all finite endpoint locations.

## 3. Lean decomposition

* Principal real-power derivative on the lower half-plane and exact
  transformation into divergence form.
* Sector positivity of \(A=e^{i\pi p}z^{2p}\) via the elementary cosine bound.
* Derivative and Cauchy product inequalities for the real flux; no
  integration by parts involving complex integrals is needed.
* A purely real finite-interval contradiction: given \(F\) positive on
  a right tail, \(F'\ge c e\), \(F^2\le em\), and
  \(\int_R^{2R}m\le B R\) for all sufficiently large \(R\), show
  \(F(s_*)\le0\) using the reciprocal derivative and FTC.
* Derive the dyadic bound from weighted integrability, and apply the
  argument on either tail. Finish with finite-endpoint continuity.

Status: mathematical supplement; the entire exclusion lemma has not yet
been compiled in Lean. This route should substantially reduce the
formalization burden relative to the Bessel or integral-solution routes.
