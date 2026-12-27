# Fixed-weight aggregate coefficients and extremal rows of A380971

Ximing Wang · December 27, 2026

This AI-assisted supplement to the [zero-run formula](A380971-ROW-RECOVERY.md) for Mikhail Kurkov's [A380971](https://oeis.org/A380971) concerns aggregate coefficients and extremal binary words, not a new sequence submission or a claim of exclusive priority.

Let \(A_j(n)=[x^{w+1-j}]R_n(x)\), where \(w\) is the number of ones in the binary word of \(n\). Fix integers \(1\le j\le w\), and let \(U_{w,j}(Z)\) be the sum of \(A_j(n)\) over all binary words starting with one and containing precisely \(w\) ones and \(Z\) zeros. Set \(U_{w-1,w}=0\).

## 1. Rational generating function and minimal denominator

For \(Z=0\) the unique row is zero. For \(Z\ge1\), splitting by the last digit and using the affine recurrence proved in the earlier supplement gives
\[
U_{w,j}(Z)=U_{w-1,j}(Z)+(w+1-j)U_{w,j}(Z-1)
+w\binom wj\binom{Z+w-2}{w-1}.
\]
Indeed, the number of words with final zero is \(\binom{Z+w-2}{w-1}\); the final-one term is the sum at the previous weight. This applies even at \(w=j=1\), with no previous weight term.

Writing \(F_{w,j}(t)=\sum_{Z\ge0} U_{w,j}(Z)t^Z\), the binomial series and induction give the exact formula
\[
F_{w,j}(t)=\sum_{s=j}^w
\frac{s\binom sj t}{(1-t)^s\prod_{u=s}^w(1-(u+1-j)t)}.
\]
For \(j=w\) this is \(wt/(1-t)^{w+1}\), hence \(U_{w,w}(Z)=w\binom{Z+w-1}{w}\).

For \(j<w\), put \(a=w+1-j\). The minimal denominator over \(\mathbb Q[t]\), normalized to constant coefficient one, is
\[
(1-t)^w\prod_{b=2}^a(1-bt).
\]
To see that no pole cancels, fix \(2\le b\le a\). In the summation, only \(s\le j+b-1\) have the factor \(1-bt\). After multiplication by that factor and evaluation at \(t=1/b\), all these terms are nonzero and have the same sign, since the number of remaining negative factors is \(a-b\). At \(t=1\), the summand \(s=w\) has pole order \(w\); the only possible other summand of that order is \(s=j=w-1\), and its leading coefficient has the same sign. The remaining terms have lower order. This proves minimality. For \(j=w\) the stated denominator of degree \(w+1\) is also minimal.

Consequently the minimal eventual constant-coefficient recurrence for \(j<w\) has characteristic polynomial \((\lambda-1)^w\prod_{b=2}^a(\lambda-b)\) of order \(2w-j\). For \(j=w\), its order is \(w+1\).

The largest pole in exponential growth has nonzero positive coefficient
\[
H=\left.(1-at)F_{w,j}(t)\right|_{t=1/a}
=a^{w-1}\sum_{s=j}^{w}\frac{s\binom sj}{(a-1)^s(w-s)!}.
\]
Partial fractions therefore yield \(U_{w,j}(Z)=Ha^Z+O(Z^w(a-1)^Z)\) as \(Z\to\infty\), for each fixed \(w,j<w\).

## 2. Componentwise extremal words

For a fixed \(w,Z\), the coefficient vector is minimized componentwise by \(10^Z1^{w-1}\) and maximized by \(1^w0^Z\). These give respectively \((Z,0,\ldots,0)\) and
\[
\left(w\binom wj G_Z(w+1-j)\right)_{j=1}^{w},
\qquad G_Z(b)=\sum_{h=0}^{Z-1}b^h.
\]
Proof: consider adjacent digits \(01\) after a prefix of weight \(s\ge1\). Replacing them by \(10\) moves the affine zero update from weight \(s\) to \(s+1\). At each existing reverse coefficient \(j\le s\), both its nonnegative multiplier and its strictly positive source term increase, and at \(j=s+1\) the erstwhile new zero coefficient receives source \(s+1\). Subsequent updates preserve the componentwise ordering and the strict inequality at \(j=1\). Repeated adjacent swaps move all zeros to the end, and reverse swaps move all zeros immediately after the initial one. Thus if \(w>1,Z>0\), the extremizing words are unique for the first reversed coefficient as well. Degenerate cases \(w=1\) or \(Z=0\) have only one word.

## 3. Exact checks

The companion verifier checks 17,010 generating-function coefficients against the independent aggregate recurrence, 1,540 noncancelled poles, 32,767 binary words with 120 aggregate rows, and 1,982 adjacent-swap tests by exact arithmetic. These checks support the all-index proof above. Neither this result nor the preceding zero-run supplement has a separate Lean certificate. The original sequence and its existing publication/editorial history are unchanged.
