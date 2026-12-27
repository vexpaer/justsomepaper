# Exact defect frequencies and logarithmic densities

Ximing Wang · December 25, 2026

This is a consequence of the exact wave theorem in the [original publicly committed manuscript](https://github.com/vexpaer/justsomepaper/tree/2b71a03daab2673912fa813a5735e24ccc4f9562/papers/forbidden-sum-complementary). For the earlier $m=3$ analysis and independent threshold/interval results credit [EulerSolve 1017](https://eulersolve.org/problem/1017/) and Krish Sardesai, [Equality intervals for greedy sequences avoiding consecutive sums](https://hexagonmath.org/2612.02505v1) (released December 14). The original problem and computation are due to Hoang Xuan Thanh. We use their overlapping wave/threshold results as established mathematics. The aggregation below concerns the empirical defect distribution, not another claim of a first solution. Targeted searches and inspection of Sardesai's [source](https://github.com/ksardesai/greedy-equality-intervals/blob/v1.0/paper/EqualityIntervals.tex) did not identify this particular distribution formula, but no exclusive priority claim is made.

## Statements

Let $m\ge3$, $M=(m+1)(m-2)/2$, $D=\lfloor m/2\rfloor$. Define the bounded nonnegative defect
$$
d(n)=\left\lfloor\frac{(m+1)n-1}{m}\right\rfloor-a_n,
\quad F_j(N)=\#\{1\le n\le N:d(n)=j\},\quad 0\le j\le D.
$$
For all $m$, the vector $(F_j(N)/N)_{j=0}^D$ has an explicitly described nonconstant finite polygonal accumulation set. None of the individual defect frequencies has a natural density. All defect classes have logarithmic densities. For the two existing OEIS entries these are exact:

| Entry | Defect | Lower natural density | Upper natural density | Logarithmic density |
|---|---:|---:|---:|---:|
| A394576 (m=3) | 0 | 8/15 | 4/5 | 2/3 |
| A394576 (m=3) | 1 | 1/5 | 7/15 | 1/3 |
| A394676 (m=4) | 0 | 5/24 | 31/48 | log(768/7)/(8 log 4) |
| A394676 (m=4) | 1 | 1/3 | 43/60 | log(3136/9)/(8 log 4) |
| A394676 (m=4) | 2 | 1/84 | 1/9 | log(12/7)/(8 log 4) |

In particular the A394676 envelope-equality set has no limiting ordinary density, even though the retained sequence itself has asymptotic density $4/5$ in the positive integers. Its logarithmic density is approximately 0.4236004737. These statements concern *indices of envelope equality*, not the density of retained integers.

For each $m\ge4$ the lower natural density of envelope equality is
$$
\underline\delta_0=\frac{m+1}{m(m-1)(m-2)}.
$$
Its upper natural density is the exact finite maximum
$$
\overline\delta_0=\max_{0\le k\le m-1}
\frac{(m^2+H)/(m^2-1)+(km-k(k+1)/2)/(m+1)}
{m(c+k/(m+1))},\quad H=m(m-1)/2,\quad c=\frac{m+2}{2(m+1)}.
$$

## 1. Local block weights

Use the notation of the wave theorem, $p_q=mq+e_q$, $a_n=n+g(n)$, where $g(n)=\#\{q\ge1:p_q<n\}$. For $n=mq+r$, $q\ge0,1\le r\le m$, the envelope is $n+q$ and $d(n)=q-g(n)\in[0,D]$. Whenever $q>D$ and $e_{q-D},\ldots,e_q$ are all constant $E$, strict increase of $p$ and the defect bound give
$$
d(mq+r)=\max\{0,\lfloor(E-r)/m\rfloor+1\}.
$$
Indeed $g(n)=q-d$ is the largest $s\le q$ with $p_s<n$, and for $s=q-d\ge1$ the inequality is $E-md<r$. Define integer block weights
$$
w_j(E)=\#\{1\le r\le m:\max(0,\lfloor(E-r)/m\rfloor+1)=j\}.
$$
They sum to $m$. In particular $w_0(E)=\max(0,m-E)$.

There are at most $M$ step positions in each wave phase. As phase starts grow geometrically, only $O_m(\log N)$ aligned $q$-blocks up to $N/m$ are within $D$ places after a step (plus bounded initial exceptions). Thus replacing the actual histogram by $w_j(e_q)$ changes each prefix count by at most $O_m(\log N)$ and changes the logarithmically weighted count by a uniformly bounded amount: the discrepant blocks occur in a bounded number of positions per phase at indices of order $m^t$, so their reciprocal weights sum to a finite number.

An **exact**, not asymptotic, prefix-count algorithm is also available. For each constant wave segment $[s,t]$, add its length times $w_j(E)$; correct the first at most $D$ aligned blocks by finding the least $d\in[0,\min(q,D)]$ with $q-d=0$ or $p_{q-d}<mq+r$, and treat the final partial block directly. The initial $q=0$ block has all defect zero. This uses $O_m(\log N)$ segments and corrections; binary search in the phase-start list evaluates the wave in $O(\log\log N)$ arithmetic operations per correction, without generating the retained sequence through $N$. See the prefix_counts function in the verifier.

## 2. Scaling intervals and all accumulation points

Set $c=(m+2)/(2(m+1))$. In phase $t$, rescale the block coordinate by $m^{t+1}$. The cited exact recurrences give $u_t/m^{t+1}\to c$, $\Delta_t/m^{t+1}\to1/(m+1)$, and $u_{t+1}/m^{t+1}\to mc$. The phase starts with one exceptional point, negligible at this scale. Thus the limiting descending even phase has successive heights $M-1,M-2,\ldots,1$ each for length $1/(m+1)$, then height $0$ for length $1$; the ascending odd phase has heights $1,2,\ldots,M-1$ with the same lengths, then height $M$ for length $1$. The coordinate interval is $[c,mc]$ in both phases.

Use $p=0,1$ for the two parities, and let their ordered height/length pairs be $(E_{p,i},\ell_i)$. Put
$$
T_{p,j}=\sum_i\ell_iw_j(E_{p,i}),\qquad
B_{p,j}=\frac{T_{1-p,j}/m+T_{p,j}/m^2}{1-m^{-2}}.
$$
The $B_{p,j}$ are the completed earlier phases' rescaled counts at the start of a parity-$p$ phase: preceding phases have scales $m^{-1},m^{-2},\ldots$ and alternate parity, giving the geometric series. Exact finite phase lengths differ from their scaled limiting lengths by $O_m(1)$; cumulative count discrepancies through phase $t$, including the local corrections, are $O_m(t)$.

At each segment start $x_i=c+\sum_{a<i}\ell_a$ define $H_{p,i,j}=B_{p,j}+\sum_{a<i}\ell_aw_j(E_{p,a})$. For $0\le z\le\ell_i$, the simultaneous limit profile is
$$
\boxed{f_j=\frac{H_{p,i,j}+zw_j(E_{p,i})}{m(x_i+z)}.}
$$
Every such vector occurs as a subsequential limit by taking $q$ to the nearest integer to $(x_i+z)m^{t+1}$ in sufficiently large phases of parity $p$. If an endpoint falls just outside a finite phase, use the closest point inside it; the scaling discrepancy vanishes. Conversely any subsequence has a further subsequence in one of these finitely many scaled intervals by compactness. The error $O_m(t)/m^{t+1}$ tends to zero, and a partial aligned block changes frequencies by $O_m(1/N)$. Therefore these and only these are the accumulation points. On each segment the vector is a convex interpolation between its two boundary frequency vectors, with interpolation parameter continuously running from zero to one. All extrema are the minima and maxima over the finite set of boundaries at both parities.

Each $j$ has different weight values at two heights in $0,\ldots,M$: defect zero has weight $m$ at height zero and smaller weight at height $M$; every $j>0$ has zero weight at height zero and positive weight at some height because $\lceil M/m\rceil=D$. Each height occupies a positive limiting interval. If any ordinary frequency converged, the difference of the two boundary counts at such an interval (whose length is proportional to its endpoint scale) would force that limiting frequency to equal $w_j(E)/m$ for every height. Contradiction. The lower and upper densities are distinct for every class.

For $j=0,m\ge4$, $w_0(M)=0$ and $H=\sum_{E=1}^{M-1}w_0(E)=m(m-1)/2$. Completed phases give $B_{0,0}=m/(2(m-1))$ and $B_{1,0}=(m^2+H)/(m^2-1)$. In the descending phase the mean first falls during the $M-m$ zero-weight segments, then rises: at that transition the raw mean is $(m+1)/((m-1)(m-2))<1$ and the weights thereafter rise from 1 to $m$. Its minimum occurs at $x=c+(M-m)/(m+1)=m(m-2)/(2(m+1))$, giving the stated lower density. The ascending-phase weights decrease, so its running mean cannot have an interior minimum and its maximum occurs at the boundary of one of the $m-1$ positive-weight segments (or its start); the descending phase cannot have an interior maximum. This yields the displayed maximum formula. For $m=3$ use the general two-phase expression directly.

## 3. Logarithmic density

The logarithmically weighted count in a block of size $m$ at $q\ge1$ is $w_j(e_q)/(mq)+O_m(q^{-2})$, apart from the summable boundary corrections of Section 1. On each segment in large phases the harmonic sum of $1/q$ tends to the logarithm of its endpoint ratio; errors $O_m(m^{-t})$ are summable because the exact endpoints differ from scaled endpoints by bounded quantities. A complete pair of phases contributes, in the limit,
$$
\frac1m\sum_{p,i}w_j(E_{p,i})\log\frac{x_i+\ell_i}{x_i}.
$$
The logarithm of the upper index increases by $2\log m+o(1)$ per full pair, and a final partial phase contributes $O_m(1)$ to the weighted sum. Hence the normalized logarithmic density exists:
$$
\boxed{\delta^{\log}_j=\frac{\log P_j}{2m\log m},\qquad
P_j=\prod_{p,i}\left(\frac{x_i+\ell_i}{x_i}\right)^{w_j(E_{p,i})}\in\mathbb Q_{>0}.}
$$
Every class has positive weight on some positive-length interval. The product of all $P_j$ is $m^{2m}$ (telescoping within each phase using $\sum_jw_j=m$), so the logarithmic densities sum to one. The rational verifier computes the boundary profiles and products exactly: for $m=3$, $P=(81,9)$; for $m=4$, $P=(768/7,3136/9,12/7)$. The table uses these exact values, not simulated estimates.

## Reproducibility and scope

Run [VERIFY-DEFECT-DISTRIBUTION.py](VERIFY-DEFECT-DISTRIBUTION.py). The full greedy term generation used by the audit is independent of the wave/phase formula. The histogram algorithm verifies 2,000,000 independent terms, 7,016 exact prefix histograms and 570 huge phase-endpoint controls across $m=3,\ldots,12$; all checks passed ([log](density-audit.log)). The original wave proof is formally verified; the new aggregation and density consequences are not separately Lean-formalized. This is a mathematical/data supplement to A394576/A394676, not a proposed OEIS edit or new sequence. The pending A394676 revision should not be duplicated.

