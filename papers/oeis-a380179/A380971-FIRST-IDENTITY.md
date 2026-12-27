# Correcting the first A380971 identity by binary-row conjugation

Ximing Wang, December 25, 2026.

## Result and attribution

In [A380971](https://oeis.org/A380971) (Mikhail Kurkov), the first conjecture compares the sequence [A380944](https://oeis.org/A380944), denoted here by $a(n)$, with the row coefficients $C(k,i)=[x^i]R_k(x)$ of A380971. Write $w=w(k)$ for binary weight. The correct baseline is the all-ones number of length $w+1$, not $w$. For every $k,m\ge0$,

$$
a(2^m(2k+1))=
a(2^m(2^{w+1}-1))+
\sum_{i=1}^{w}(-1)^{w-i}(i+1)^m C(k,i).
$$

This corrects the first printed formula for all indices, and below we establish a stronger coefficient-by-coefficient statement. The original conjecture was already refuted at $k=0,m=1$ by [Robert Joseph, Left to Solve PR #70571](https://github.com/lefttosolve2/open-math-agents/pull/70571), with [actual pinned proof](https://github.com/lefttosolve2/open-math-agents/blob/6750a6bfdb8bd43a64d837137e1f3a89c2a82394/proofs/oeis-a380971.lean). We do not claim first refutation. The all-ones identity, also quoted in A380971, already has [a merged Lean proof by @marcusbuffett](https://github.com/lefttosolve2/open-math-agents/blob/6750a6bfdb8bd43a64d837137e1f3a89c2a82394/proofs/oeis-a380944.lean); Section 3 is an alternate short proof and not an originality claim. The [previous supplement](A380971-CORRECTION.md) corrected the second printed A380971 identity. Thus both false identities have independently proved corrections, while the true baseline identity is credited. The new first-identity correction has not yet been formalized in Lean.

## 1. The conjugating polynomial

Use the recurrence of A380944, written $B(n,j)$, with $B(n,0)=1$, $B(0,j)=0$ for $j>0$, and zero for negative indices. For $j>0$,

$$
B(2r+1,j)=B(r,j)+B(r,j-1),\qquad
B(2r,j)=(w(r)-j+1)(B(r,j)+B(r,j-1))\quad(r>0).
$$

Induction gives $B(n,j)=0$ for $j>w(n)$: the odd step increases weight by one; the even step annihilates the potentially remaining coefficient at $j=w(r)+1$. Set $P_n(x)=\sum_{j=0}^{w(n)}B(n,j)x^j$ and

$$
Q_n(y)=(1-y)^{w(n)}P_n\bigl(y/(1-y)\bigr).
$$

This is a polynomial of degree at most $w(n)$, with $Q_n(0)=1$ and $Q_n(1)=a(n)$; the latter follows by expanding the finite sum rather than evaluating a rational singularity.

The odd recurrence gives $P_{2r+1}=(1+x)P_r$, hence $Q_{2r+1}=Q_r$. For the even recurrence put $w=w(r)$. Multiplying $(1+x)P_r$ coefficientwise by $w-j+1$ and correcting the constant term gives

$$
P_{2r}=(w+1)(1+x)P_r-x\big((1+x)P_r\big)'-w.
$$

Since $P_r(x)=(1+x)^wQ_r(x/(1+x))$, the change of variable $y=x/(1+x)$ gives

$$
Q_{2r}=(w+1)Q_r-yQ_r'-w(1-y)^w.
$$

Consequently the polynomial $S_r(x)=x^{w(r)+1}(1-Q_r(-1/x))$ has degree at most $w(r)$ and vanishing constant term. Under an odd step it satisfies $S_{2r+1}=xS_r$; under an even step it satisfies

$$
S_{2r}=xS_r'(x)+w(r)x((1+x)^{w(r)}-x^{w(r)}).
$$

These are precisely the defining recurrences of $R_r$ in A380971, and both start at zero. Thus $R_r=S_r$ by induction on $r$. Coefficient extraction yields

$$
[y^{w+1-i}]Q_k(y)=(-1)^{w-i}C(k,i),\qquad 1\le i\le w.
$$

## 2. Corrected identity and all-row extension

The all-ones row at $r=2^W-1$ is $P_r=(1+x)^W$ by the odd recurrence, and therefore $Q_r=1$. Put $W=w(k)+1$. Both $2k+1$ and $2^W-1$ have weight $W$. Their initial Q-polynomials differ by $Q_k-1$.

Upon appending $m$ zero binary digits, the even recurrence has the same affine term for both rows, hence their difference is acted on $m$ times by the linear operator $D_W=(W+1)-y\,d/dy$. The monomial $y^j$ is its eigenvector of eigenvalue $W+1-j$. With $j=W-i$, the difference is

$$
Q_{2^m(2k+1)}(y)-Q_{2^m(2^W-1)}(y)=
\sum_{i=1}^w (-1)^{w-i}(i+1)^m C(k,i)y^{W-i}.
$$

Evaluation at 1 proves the corrected first conjecture, including an empty sum at $k=0$. Inverting the polynomial change of variable gives the stronger full-row formula, for every $0\le j\le W$,

$$
\begin{aligned}
B(2^m(2k+1),j)={}&B(2^m(2^W-1),j)\\
&+\sum_{i=1}^w (-1)^{w-i}(i+1)^m C(k,i)
\binom{i}{j-W+i}.
\end{aligned}
$$

We use zero for binomial coefficients outside their usual index range. Indeed a monomial $y^{W-i}$ becomes $x^{W-i}(1+x)^i$ after inversion, giving exactly the displayed coefficient.

The printed identity fails for every $m\ge1$ already at $k=0$: $a(2^m)=m+1$ by the weight-one recurrence, whereas its right-hand side is $a(0)=1$. The present formula explains the error as one missing initial digit.

## 3. Short alternate derivation of the known all-ones identity

For fixed $n>0$, the initial Q-polynomial of $2^n-1$ is 1, and appending $m$ zeros applies $D_n$ and subtracts $n(1-y)^n$ each time. Thus

$$
Q_{2^m(2^n-1)}=D_n^m1-n\sum_{t=0}^{m-1}D_n^t(1-y)^n.
$$

At 1, the first term is $(n+1)^m$, and the binomial theorem and the usual Stirling finite-difference identity give

$$
\left[D_n^t(1-y)^n\right]_{y=1}
=\sum_{j=0}^n(-1)^j\binom nj(n+1-j)^t
=n!{t+1\brace n+1}.
$$

The final equality also follows directly by inclusion-exclusion for surjections of $t+1$ elements onto $n+1$ labels with the first element assigned to a prescribed label. Summing over $t=0,\ldots,m-1$, and using the empty-sum convention, yields

$$
a(2^m(2^n-1))=(n+1)^m-n\,n!\sum_{i=0}^{m-(n+1)}{n+1+i\brace n+1}.
$$

For $n=0$, both sides are 1 separately. This is the already formally proved all-ones identity in A380944, credited above.

## 4. Reproduction and scope

Run the included Python verifier; optionally supply the public A380944 and A380971 b-files as its two arguments. It independently computes the original integer recurrences, checks the coefficient conjugation, the corrected entire row identity, the known baseline, and matches the current published sequence values. The finite verification complements but does not replace the all-index polynomial proof. The earlier A380179 Lean source and second correction are unchanged. No exclusive priority, new Lean validation, or external OEIS/LTS submission is claimed.
