# Level-set height bounds for symmetric matrices

**Ximing Wang**  
Version 1.0.0 · 14 December 2026

## Abstract

Let \(A\) be a nonzero real symmetric matrix, let \(\rho(A)\) be its spectral radius, and let \(\|A\|_\infty\) be its maximum absolute row sum. If \(\|A\|_\infty\le K\rho(A)\), then there is a nonzero vector \(x\) whose image under \(A\) is quantitatively large while its coordinate height is controlled:
\[
\|Ax\|_2\ge \frac{2}{15}\rho(A)\|x\|_2,
\qquad
\frac{\|x\|_1\|x\|_\infty}{\|x\|_2^2}\le 9K^2.
\]
This gives a stronger polynomial height bound than the \(10K^{10}\) target in MathOverflow question 163104. The proof partitions a dominant eigenvector into geometric level sets and separates near-level interactions from the far-level tail.

## 1. Statement

For a nonzero vector \(x\in\mathbb R^n\), define its height by
\[
h(x)=\frac{\|x\|_1\|x\|_\infty}{\|x\|_2^2}.
\]
For a real symmetric matrix \(A\), write
\[
S=\|A\|_\infty=\max_i\sum_j|A_{ij}|,
\qquad \rho=\rho(A)>0.
\]
Symmetry gives \(\|A\|_1=\|A\|_\infty=S\), and hence the matrix height is
\[
h(A)=\frac{\|A\|_1\|A\|_\infty}{\|A\|_2^2}
=\frac{S^2}{\rho^2}.
\]

**Theorem 1.** Let \(A\in\mathbb R^{n\times n}\) be nonzero and symmetric. Suppose \(S\le K\rho\) for some \(K\ge1\). Then there exists \(x\ne0\) such that
\[
\|Ax\|_2\ge \frac{2}{15}\rho\|x\|_2,
\qquad h(x)\le 9K^2.
\]

In particular, this implies the original MathOverflow target
\[
\|Ax\|_2>0.1\,\rho(A)\|x\|_2,
\qquad
\|x\|_1\|x\|_\infty
\le 10K^{10}\|x\|_2^2.
\]

**Corollary 2 (matrix-height formulation).** If \(h(A)\le K\), then there exists \(x\ne0\) with
\[
\|Ax\|_2\ge \frac{2}{15\sqrt K}\rho(A)\|x\|_2,
\qquad h(x)\le 9K.
\]
Indeed, \(h(A)\le K\) gives \(S/\rho\le\sqrt K\), and Theorem 1 applies with \(K_{\rm eff}=\sqrt K\).

## 2. Geometric level sets

Choose an eigenpair \(Av=\mu v\) with \(v\ne0\) and \(|\mu|=\rho\). Put \(\lambda=3K\). For each integer \(a\), define the level slice \(s_a\) by
\[
(s_a)_i=
\begin{cases}
v_i,&\lambda^a\le |v_i|<\lambda^{a+1},\\
0,&\text{otherwise}.
\end{cases}
\]
Only finitely many slices are nonzero, their supports are disjoint, and \(v=\sum_a s_a\). Consequently,
\[
\sum_a\|s_a\|_2^2=\|v\|_2^2.
\]

For every nonzero slice,
\[
\|s_a\|_\infty\le\lambda^{a+1},
\qquad
\lambda^a\|s_a\|_1\le\|s_a\|_2^2.
\]
Thus
\[
h(s_a)
=\frac{\|s_a\|_1\|s_a\|_\infty}{\|s_a\|_2^2}
\le\lambda\le\lambda^2=9K^2.
\]
(The sharper intermediate factor is \(\lambda\); the stated theorem uses the convenient \(\lambda^2\) bound.)

## 3. Near-level interactions

Set
\[
g(a,b)=|\langle As_a,s_b\rangle|.
\]
Assume for contradiction that every nonzero slice fails the desired image-norm bound. Then
\[
\|As_a\|_2^2\le\frac{4}{225}\rho^2\|s_a\|_2^2
\quad\text{for every }a.
\]
For \(d\in\{0,1,2\}\), Cauchy–Schwarz and Young's inequality, with \(t=15/(2\rho)\), give
\[
\begin{aligned}
\sum_a g(a,a+d)
&\le \frac12\left(
t\sum_a\|As_a\|_2^2+
t^{-1}\sum_a\|s_{a+d}\|_2^2
\right)\\
&\le \frac{2}{15}\rho\|v\|_2^2.
\end{aligned}
\]
Since \(A\) is symmetric, \(g(a,b)=g(b,a)\). The five ordered near-diagonal bands
\[
b=a,\quad b=a+1,\quad b=a-1,\quad b=a+2,\quad b=a-2
\]
therefore contribute at most
\[
\frac{2}{3}\rho\|v\|_2^2.
\]

## 4. Far-level interactions

If \(a+3\le b\), then every nonzero coordinate of \(s_a\) has magnitude below \(\lambda^{a+1}\), while every nonzero coordinate of \(s_b\) has magnitude at least \(\lambda^b\). Using symmetry to bound column sums by \(S\),
\[
\begin{aligned}
g(a,b)
&\le \sum_j |(s_b)_j|\sum_i |A_{ij}|\,|(s_a)_i|\\
&\le S\lambda^{a+1}\|s_b\|_1\\
&\le S\lambda^{a+1-b}\|s_b\|_2^2.
\end{aligned}
\]
For a fixed \(b\), summing over \(a\le b-3\) gives
\[
\sum_{a\le b-3}g(a,b)
<
\frac{S}{\lambda(\lambda-1)}\|s_b\|_2^2
\le \frac{\rho}{6}\|s_b\|_2^2,
\]
because \(\lambda=3K\), \(S\le K\rho\), and \(K\ge1\). Summing over \(b\) bounds one far triangle by strictly less than \(\rho\|v\|_2^2/6\). Symmetry gives the same bound for the opposite far triangle. The total far contribution is therefore strictly less than
\[
\frac13\rho\|v\|_2^2.
\]

## 5. Contradiction and conclusion

The eigenpair identity gives
\[
|\langle Av,v\rangle|=\rho\|v\|_2^2.
\]
On the other hand, expanding \(v=\sum_a s_a\), the near and far estimates imply
\[
|\langle Av,v\rangle|
\le\sum_{a,b}g(a,b)
<
\left(\frac23+\frac13\right)\rho\|v\|_2^2,
\]
a contradiction. Hence some nonzero slice \(x=s_a\) satisfies
\[
\|Ax\|_2^2>\frac{4}{225}\rho^2\|x\|_2^2,
\]
which implies the claimed lower bound. Its height is at most \(9K^2\) by the level-slice estimate.

## 6. Explicit bipartite witness

Let \(A\) be the \(10\times10\) weighted star matrix with
\[
A_{0j}=A_{j0}=\frac13\quad(1\le j\le9),
\]
and all other entries zero. Then \(v=(1,\frac13,\ldots,\frac13)\) satisfies \(Av=v\), \(\rho(A)=1\), and \(S=3\). Each of the two nonzero level slices lies entirely on one side of the bipartition, so \(\langle Ax,x\rangle=0\) for each slice. Nevertheless, for the root slice \(x=e_0\),
\[
\|Ax\|_2^2=\|x\|_2^2=1.
\]
This illustrates why the proof controls \(\|Ax\|_2\), rather than relying only on the slice's quadratic form.

## 7. Formalization scope

The supplied Lean 4.36.0 project formalizes the level-set theorem over an abstract ArchimedeanOrderedField and takes a nonzero eigenpair with \(|\mu|=\rho\) as input. It includes the main estimate, the height restatement, and the explicit witness. It does not formalize the real spectral theorem or construct a concrete instance for the real numbers. The supplied project README reports a successful lake build; the repository CI independently rebuilds the archived source.

## Acknowledgment and prior-work context

Terry Tao's comment on MathOverflow question 163104 (24 April 2014) suggested decomposing a top eigenvector into approximate step functions / geometric level sets. That observation is credited as the conceptual starting point. The quantitative five-band / far-tail argument and the constants above are the result established here.

**Reference:** [MathOverflow question 163104, “Symmetric matrices with \(\rho(A)\gg\|A\|_\infty\)”](https://mathoverflow.net/questions/163104/symmetric-matrices-with-rhoa-gg-a-infty).
