# A Recursive Same-Side Spectral Lift for Symmetric and Exterior Mixed Traces

**Ximing Wang** · December 24, 2026

**Theorem.** Let $U_a(A,S,T)=\operatorname{tr}(AST)$ for arbitrary $a$-square $A$ and symmetric $S,T$, and let $V_a$ be the analogous tensor for two skew-symmetric matrices, over $\mathbb C$. Both have asymptotic rank strictly above $a^2$ for every integer $a\ge 35$. At $a=35$ each rank is greater than $1230$, versus largest flattening dimension $1225$. At the common spectral point used below,

$$
\liminf_{a\to\infty}a^{-9/4}\min\{\phi_0(U_a),\phi_0(V_a)\}>0.4147.
$$

This improves the preceding range $a\ge46$ and coefficient $0.3841$; it does not determine either exact rank or a general tensor exponent.

## 1. Ingredients

Use a normalized third-order spectral point $\phi_0$ with three pair-label prices $3/4$, whose existence follows from Zhou's exact rectangular spectral region, Theorem 1.6 and Lemma 4.18 of [arXiv:2611.38525v3](https://arxiv.org/html/2611.38525v3), rather than a normalized Euclidean equilateral placement (which has prices $2/3$). Thus a rectangular multiplication tensor on label sizes $d,e,f$ has value $(def)^{3/4}$. It is multiplicative, additive on direct sums, monotone under restrictions, and no greater than asymptotic rank. There is no assumption of leg-permutation symmetry for arbitrary tensors.

Write $m_a=\min\{\phi_0(U_a),\phi_0(V_a)\}$. Let $b_j$ be the minimum of $\phi_0$ on either sign of the symmetric/exterior product tensor $B_j^\pm$ and over all six leg permutations. By the [previous recursive product bound](recursive-mixed-trace.tex), $b_2\ge 2^{3/4}$, $b_3\ge3\,2^{1/12}$, and

$$
\liminf_{j\to\infty}b_j^2/j^3\ge2^{-625/483}>4078/10000
$$

by the refined entropy choice in the [zero-grade companion](zero-grade-mixed.tex).

We use the tight-block lift (Strassen's tight-support asymptotic subrank theorem, applied to scalar block support as in the preceding companion): if all nonzero block grades sum to zero, their joint distribution has marginal entropies $H_i$, and the marginals uniquely determine the joint distribution $P$, then

$$
\phi_0(T)\ge 2^{\min_i H_i}\prod_\xi \phi_0(T_\xi)^{P(\xi)} .
$$

Indeed, for rational masses restrict a high tensor power to the marginal type classes. The support obtained by encoding sequences of block grades in a sufficiently large base is tight; a uniform joint type gives uniform marginals over their respective classes. The tight-support theorem gives the smallest marginal type-class exponential cardinality worth of an induced matching, and the selected block products all have the same geometric-mean value because the joint frequency is fixed. This yields a direct sum of blocks in that power; apply additivity, multiplicativity and monotonicity. General limiting probabilities follow by continuity of the right side. This is an evaluation at one common spectral point.

For exact finite recurrence, choose $j=d+e$, $d,e\ge2$, and masses $p,q,r,r$ on the two diagonal and two crossing product blocks, $p+q+2r=1$. The diagonal blocks are $B_d^\pm,B_e^\pm$; each crossing block has value $(de)^{3/4}$. Input marginals are $(p+r,q+r)$ and output is $(p,2r,q)$, and their entries fix the four masses uniquely. Therefore

$$
b_j\ge 2^{\min(H(p+r,q+r), H(p,2r,q))}
 b_d^p b_e^q(de)^{3r/2}. \tag{1}
$$

Here and below $H$ is base-two entropy and a zero mass contributes zero.

## 2. Retain the large same-side block

Split the index set into a small part $D$ of size $d$ and a large part $E$ of size $e$; $a=d+e$. Use grade $g=0$ on $D$ and $g=1$ on $E$. In a trace term $A_{ki}S_{ij}T_{jk}$ the grades $g(k)-g(i),\ g(i)+g(j),\ -g(j)-g(k)$ sum to zero. Delete the grade-zero coordinate spaces of **both** symmetric/skew legs, not the grade-zero space of the arbitrary matrix leg. Index the last leg by the nonnegative number which is the negative of its grade.

Exactly the following four blocks remain:

| First grade | Second label | Third label | Roles and lower value |
|---|---|---|---|
| 0 | 2 | 2 | All indices in $E$, exactly the old mixed trace; $\ge m_e$ |
| +1 | 1 | 2 | $i\in D,\ j,k\in E$; $\ge b_e d^{3/4}$ |
| -1 | 2 | 1 | $i,j\in E,\ k\in D$; $\ge b_e d^{3/4}$ |
| 0 | 1 | 1 | Crossed zero-grade tensor; restrict $A$ to its $E$-square summand, so $\ge(e^2d)^{3/4}$ |

For the two nonzero first grades the repeated $E$ indices contract through a symmetric or exterior product and the lone $D$ index is an independent shared pair label. The crossed block is not a direct sum: both of its arbitrary square summands share the last two spaces. Only its $E$-square summand is needed here. Signs from moving skew entries to a canonical coordinate are scalar signs or invertible local sign changes in these factorizations, so the estimates hold for both signs.

Give the four blocks in the displayed order masses $p,w/2,w/2,z$, where $p,w,z\ge0$, $p+w+z=1$. The first marginal is $(w/2,w/2,1-w)$; each of the other two is $(p+w/2,1-p-w/2)$. These determine every joint mass: the first marginal sets each nonzero-grade block, either last marginal then fixes the all-$E$ block, and total mass fixes the crossed block. In particular it is legitimate to lift the *complete* larger mixed trace $m_e$, although it shares coordinate spaces with other blocks in the original tensor. The induced matching, not block additivity before taking powers, is the reason this works.

Consequently the unequal recursive split gives

$$
m_a\ge 2^H m_e^p (b_e d^{3/4})^w(e^2d)^{3z/4},\qquad
H=\min\{H(w/2,w/2,1-w),H(p+w/2,1-p-w/2)\}. \tag{2}
$$

This is the new inequality. The prior zero-grade proof purposely used no all-equal block; (2) instead retains just the larger one while preserving the singleton fiber. No symmetry of the value of arbitrary tensors under leg permutations is used.

## 3. Finite threshold (integer certificate)

We start with $m_2\ge1$, since each tensor is nonzero, and $m_3\ge3$: restrict both last legs to off-diagonal pairs and the arbitrary leg to diagonal matrices. The three coefficients in the first leg are proportional to $A_{11}+A_{22}, A_{11}+A_{33}, A_{22}+A_{33}$, which are independent in characteristic zero; the signs do not change that. The resulting tensor is a rank-three diagonal tensor.

For $a=4,5,6$ use the preceding zero-grade lift, based on the repeated-$d$, repeated-$e$, and crossed blocks with total masses $\alpha,\beta,v$, $\alpha+\beta+v=1$. Its certified lower value is

$$
2^{H'}(b_d e^{3/4})^\alpha(b_e d^{3/4})^\beta(e^2d)^{3v/4},
\quad H'=\min\{H(u,u,v),H(\alpha/2,\beta/2,1-u)\},\quad u=(\alpha+\beta)/2.
$$

The all-equal blocks are excluded by the earlier marginal identity; this formula is independently proved in the linked companion. For $7\le a\le45$ apply (2), using the rational parameters in the verifier. No asymptotic or numerical extrapolation is needed.

The integer-only [verifier](verify_same_side_mixed.js) evaluates (1), the three initial outer steps and (2) with denominator $M=400$ for masses and a downward grid of size $1/10^6$. For marginal count vector $n$ summing to $M$, $2^{MH(n/M)}=M^M/\prod n_i^{n_i}$ (zero terms omitted). Each recurrence is raised to $M$, so all exponentiations and divisions reduce to integer comparisons; the floor is confirmed by checking the consecutive grid numerators. The initial $b_2,b_3$ bounds are certified by fourth and twelfth powers respectively. The resulting lower grid numerators for $m_a$ are:

| $a$ | Numerator (divide by 1,000,000) |
|---:|---:|
| 35 | 1230199036 |
| 36 | 1309842228 |
| 37 | 1392148280 |
| 38 | 1478440842 |
| 39 | 1568685987 |
| 40 | 1661637807 |
| 41 | 1756723460 |
| 42 | 1853992049 |
| 43 | 1953723299 |
| 44 | 2057953393 |
| 45 | 2164360175 |

Every value for $35\le a\le45$ exceeds $a^2$. For $a\ge46$ the [prior nested crossed-zero theorem](crossed-zero-lift.tex) supplies the strict inequality. This proves the unbounded range, not only these eleven finite cases.

## 4. Asymptotic constant

Let $L=\liminf m_a/a^{9/4}$, positive by the preceding crossed-zero theorem. If it is infinite, there is nothing to prove. Otherwise use $d=\lfloor\lambda a\rfloor,\ e=a-d,\ p=552/1000,\ w=203/1000,\ z=245/1000,\ \lambda=56/375=(1-p)/3$. Both parts tend to infinity. Dividing (2) by $a^{9/4}$ and taking the liminf gives

$$
L\ge 2^H(4078/10000)^{w/2}\lambda^{3(1-p)/4}(1-\lambda)^{3/2+3p/4}L^p.
$$

For rigor, first use $m_e/e^{9/4}\ge L-\epsilon>0$ eventually and the strict product-liminf lower bound, then let $\epsilon\downarrow0$. The positive limit $L$ cancels to give $L^{1-p}$ bounded below by the explicit other factors.

With $M=4000$, the two entropy numerator vectors are $(406,406,3188)$ and $(2614,1386)$. If $D_H$ is the larger of their integer entropy denominators, the exact comparison

$$
M^M 4078^{406}56^{1344}319^{7656}10000^{1792}
>D_H\,10000^{406}375^{9000}4147^{1792}
$$

establishes $L>4147/10000$. All comparison exponents are integers; this is the announced strict improvement.

## 5. Independent checks and scope

The verifier uses integer arithmetic for all certificates (JavaScript BigInt, run with Node.js, no dependencies). It additionally compares 82,236 signed trace coefficients over 112 choices of sizes and signs against the four predicted retained grade blocks. Finite replays corroborate the symbolic block decomposition rather than replace it. The proof is for the two specified mixed-trace tensor families over $\mathbb C$, at a common prior spectral point. A scoped search did not find the same recursive same-side bound; this is not a worldwide priority guarantee. No Lean verification, exact rank, general matrix multiplication exponent, or unrestricted incidence-angle claim. The earlier manuscript PDFs are unchanged; this is a standalone exact proof supplement in readable source form. AI assistance was used in proof exploration, drafting and verification.

**References.** H. Zhou, *Asymptotic spectral geometry and the complexity of tensors*, [arXiv:2611.38525v3](https://arxiv.org/html/2611.38525v3), Theorem 1.6 and Lemma 4.18. V. Strassen, *Degeneration and complexity of bilinear maps: some asymptotic spectra*, J. Reine Angew. Math. 413 (1991), 127–180. Ximing Wang, preceding recursive, zero-grade and crossed-zero mixed trace companions linked above.
