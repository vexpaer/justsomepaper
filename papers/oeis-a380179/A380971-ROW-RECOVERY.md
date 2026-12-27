# A zero-run formula and inverse for the rows of A380971

Ximing Wang · December 27, 2026

This AI-assisted supplement to the two [corrected identities](A380971-FIRST-IDENTITY.md) concerns Mikhail Kurkov's [A380971](https://oeis.org/A380971) itself. It gives a finite closed expression from the binary digits and its exact inverse. It does not claim a new solution to the already-refuted original conjunction or a Lean formalization.

## 1. Formula

For a positive integer $n$, write its binary expansion uniquely as
$$
  1\,0^{z_1}\,1\,0^{z_2}\cdots 1\,0^{z_w},
  \qquad w=\operatorname{wt}(n),\quad z_s\ge 0.
$$
Thus $z_s$ counts the zeros after the $s$-th one, before the next one or the end. Put $G_z(a)=\sum_{h=0}^{z-1}a^h$, with $G_0(a)=0$.

Let $C(n,i)=[x^i]R_n(x)$, where $R_n$ is Kurkov's polynomial, and reverse its coefficients by $A_j(n)=C(n,w+1-j)$ for $1\le j\le w$. Then
$$
\boxed{
 A_j(n)=\sum_{s=j}^{w}s\binom{s}{j}\,
 G_{z_s}(s+1-j)\,
 \prod_{u=s+1}^{w}(u+1-j)^{z_u}.
}
$$

**Proof.** The defining recurrence after an appended one multiplies $R_n$ by $x$ and increases its weight by one; the reversed coefficients are therefore unchanged, with the new last entry zero. After an appended zero at weight $s$, the term $xR'_n(x)$ multiplies $C(n,i)$ by $i$, and the source polynomial $s x((1+x)^s-x^s)$ contributes $s\binom{s}{i-1}$ for $1\le i\le s$. Consequently at fixed reverse index $j=s+1-i$,
$$
 A_j\longmapsto(s+1-j)A_j+s\binom{s}{j}.
$$
At the moment the $j$-th one appears, $A_j=0$; earlier weights have no such reverse index. Iterating the affine update through the $z_s$ zero digits gives the geometric sum in the box, and each later zero run supplies its indicated homogeneous multiplier. This proves the formula for every binary word. No infinite sum, limit, or numerical fit is involved.

If at least one $z_s>0$, let $s_*=\max\{s:z_s>0\}$. All terms are nonnegative and all multiplicative factors in a nonzero summand are positive. Hence $A_j>0$ exactly for $1\le j\le s_*$. Equivalently, the nonzero coefficients of $R_n$ occupy precisely degrees $w+1-s_*,\ldots,w$. Its first nonzero coefficient is $s_*z_{s_*}$, since for $j=s_*$ only the last nonempty run contributes and its multiplier is 1.

## 2. Unique recovery and image characterization

For any nonzero row, its degree is $w$ by the preceding support formula (the degree property is already recorded in the OEIS entry). Starting with $j=w$ and descending, all $z_s$ for $s>j$ are already known. The displayed formula is triangular: the term $s=j$ equals
$$
 j z_j \prod_{u=j+1}^w (u+1-j)^{z_u}.
$$
Subtract the known terms with $s>j$, then divide by the coefficient of $z_j$, which is a positive integer. The recursion determines $z_j$ uniquely, including zero runs. The reconstructed binary expansion gives $n$. In particular:

* $R_n=0$ exactly for $n=0$ and the all-ones positive integers $2^w-1$.
* All nonzero row polynomials are pairwise distinct, even across binary weights.
* A polynomial with nonnegative integer coefficients, zero constant term and positive leading coefficient is a nonzero row if and only if all triangular recovery divisions have nonnegative integer quotients. Sufficiency follows from the boxed expression, and necessity was just proved.

A separate inverse can be obtained directly from the defining recurrence. For a nonzero row, its coefficient of $x$ distinguishes the last binary digit: it vanishes for an odd integer, whereas the even recurrence at positive weight contributes at least $w$ to that coefficient. In the odd case divide $R_n$ by $x$ and subtract one from $w$. In the even case subtract $w x((1+x)^w-x^w)$ and invert $x\,d/dx$ on each positive-degree monomial, using exact integer division. Continue until reaching the zero polynomial, at which point the remaining word is all ones of the retained weight. Reversing the recorded digits recovers $n$. This decoder is independent of the triangular formula.

For example, at $w=3$ and $(z_1,z_2,z_3)=(1,0,2)$ we obtain $n=44$ (binary $101100$) and $R_n=6x+27x^2+45x^3$.

## 3. Verification and limits

The included VERIFY-A380971-ROW-RECOVERY.py implements the published recurrence, the closed zero-run expression, the triangular inverse and the separate last-digit inverse. It checks 200,000 consecutive rows and 1,000 seeded random binary words up to 150 bits with exact Python integers. The proof applies to all indices. The existing original-row data and earlier corrected identities are unchanged. This is a mathematical supplement, not a submission-ready new OEIS entry, an exclusive priority claim, or a new Lean certificate.

