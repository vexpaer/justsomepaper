# A corrected binary-weight identity for A380971 and A380179

Ximing Wang, December 25, 2026

## Statement and scope

The second conjecture recorded in [A380971](https://oeis.org/A380971) (Mikhail Kurkov, February 10, 2025) relates its row coefficients $C(i,j)=[x^j]R_i(x)$ to the triangle $T(n,k)$ of [A380179](https://oeis.org/A380179). With the ordinary zero extension of missing coefficients, the printed weight restriction $w(i)\le k+1$ is false. The corrected restriction is $w(i)\ge k+1$. For $0\le k<n$, we prove

$$
T(n,k)=\sum_{0\le i<2^{n+1},\ w(i)\ge k+1}(-1)^{w(i)-k+1}C(i,k+1).
$$

Here $w(i)$ is binary digit weight. No claim is made about the other two formulas on A380971.

The already merged [Left to Solve refutation](https://github.com/lefttosolve2/open-math-agents/blob/696f9bfd0fd3073ad28d44f2f6c343d3992266cb/proofs/oeis-a380971.lean) (Robert Joseph, subsequently shortened; PR [#70571](https://github.com/lefttosolve2/open-math-agents/pull/70571)) refutes the **first** conjecture at $m=1,k=0$. It is credited here; no independent first refutation of the conjunction is claimed. The result below instead proves a corrected all-index form of the **second** conjecture. No new Lean verification or exclusive priority claim is made.

## 1. A recurrence for the A380179 triangle

Write $U(N,K)=\sum_{r=0}^K S_r(N-r,K-r)$, where $S_r(a,b)$ is the shifted Broder r-Stirling number. The earlier [A380179 manuscript](paper/oeis_a380179_paper.tex) gives $T(n,k)=U(n+1,k+1)-\binom{n+1}{k}$. For $1\le K\le N$, summing the usual r-Stirling recurrence (and taking the second summand for $r=K$ to be zero) yields $U(N+1,K)=K U(N,K)+U(N,K-1)$. Subtracting Pascal's identity gives, for $1\le k<n$,

$$
T(n,k)=(k+1)T(n-1,k)+T(n-1,k-1)+k\binom nk.
$$

The boundaries are $T(n,0)=T(n,n)=1$ (including $T(0,0)=1$). Consequently the row polynomial $P_n(x)=\sum_{k=0}^n T(n,k)x^k$ obeys

$$
P_n=(1+x)P_{n-1}+xP'_{n-1}+nx((1+x)^{n-1}-x^{n-1}),\qquad P_0=1.
$$

The subtracted monomial removes exactly the inhomogeneous diagonal term; the shifted previous diagonal supplies the coefficient one.

## 2. The signed binary aggregate

Let $D=x\,d/dx$. The defining row-polynomial rules of A380971 are

$$
R_0=0,\quad R_{2i+1}=xR_i,\quad R_{2i}=D R_i+w(i)x((1+x)^{w(i)}-x^{w(i)}).
$$

In particular, by induction $\deg R_i\le w(i)$ for nonzero row polynomials; every coefficient outside that range is zero.

For $m\ge1$ put

$$
S_m(x)=\sum_{0\le i<2^m}(-1)^{w(i)}R_i(-x).
$$

Splitting into even and odd indices, the odd part equals $xS_{m-1}$ and the derivative part of the even sum equals $D S_{m-1}$. Set $N=m-1$. Since exactly $\binom Nw$ indices in $0\le i<2^N$ have weight $w$, the remaining even part is

$$
-x\sum_{w=0}^N(-1)^w\binom Nw w((1-x)^w-(-x)^w)
=N x^N(1-x)+Nx^2(1+x)^{N-1}.
$$

This follows from $\sum_w w\binom Nw t^w=Nt(1+t)^{N-1}$, for $N\ge1$.

We claim the exact polynomial identity

$$
S_m(x)=xP_{m-1}(x)-x^m\qquad(m\ge1).
$$

The base case is $S_1=0=xP_0-x$. In the recurrence for $S_m$, substitute $S_{m-1}=xP_{m-2}-x^{m-1}$. Applying $x+D$ to the negative monomial gives $-x^m-Nx^{m-1}$. The $Nx^N$ term cancels, leaving

$$
S_m=(x+D)(xP_{m-2})+Nx^2(1+x)^{N-1}-Nx^{N+1}-x^m.
$$

The first three terms equal $xP_{m-1}$ by the row recurrence above, proving the identity.

Extracting $x^{k+1}$ at $m=n+1$ and $k<n$ proves the corrected formula: the exponent in the sign is congruent to $w(i)+k+1$ modulo two, and the coefficient vanishes for $w(i)<k+1$. For $k=n$ the signed aggregate is zero instead of $T(n,n)=1$, so the original strict range $k<n$ is essential.

## 3. The literal inequality is false

At $k=0$, its weight restriction selects precisely the powers of two (weight one); their signs are all positive. The even recursion at weight one gives $R_{2^j}=jx$. Thus the printed right-hand side equals $\sum_{j=0}^n j=\binom{n+1}{2}$, while $T(n,0)=1$. For every $n\ge2$ this differs; the first such example is $n=2,k=0$, where the two sides are 1 and 3.

The corrected weight restriction includes all coefficients that can contribute, rather than only those at their top degree. It is not a claim that reversing the restriction repairs either of the other displayed conjectures.

## 4. Reproduction

Run the included Python verifier. It uses the literal rational double sum for small A380179 rows, the separate r-Stirling recurrence, direct integer-index binary polynomial enumeration, and an independent signed aggregate grouped by binary weight. It checks the corrected identity and explicit counterexamples, and replays the fixed public data in the existing repository triangle file. The all-index proof is Sections 1–3, not the finite replay. Existing source and Lean proof of the A380179 row-sum conjecture are unchanged; the new binary identity is not yet formalized.
