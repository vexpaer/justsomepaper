# Sharper rigorous lower density for A382837
Ximing Wang — December 24, 2026 (AI-assisted research and independent exact arithmetic).

Let \(\chi(n)\) be the alternating sum of divisors in descending order, and set
\[
 A=\{n\in\mathbb Z_{>0}: n-\chi(n)>\varphi(n)\}.
\]
The preceding certificate proves \(\underline d(A)\ge0.061478861437\ldots\). We prove the stronger rational bound
\[
 \boxed{\underline d(A)\ge \frac{6598006717913813791}{103692776972877415050}> \frac{636}{10000}.}
\]
Its decimal value is approximately 0.06363034061321005. The proof continues to use the same modulus and 884,736 gcd classes, without expanding the modulus as the suffix cutoff grows. The stronger test uses a correlation between the next missing reciprocal divisor and the totient ratio, and a forced-divisor dynamic program.

## Exact prefix and class weights

Put \(B=58\), \(L=\operatorname{lcm}(1,\ldots,B)=164249358725037825439200\).
For each \(g\mid L\) and \(n>0\) with \(\gcd(n,L)=g\), all its nontrivial cofactors (divisors) at most \(B\) are precisely those of \(g\). If \(2\le d_1<\cdots<d_s\le B\) are these, put \(S=\sum_{i=1}^{s}(-1)^{i-1}/d_i\). Pairing the decreasing reciprocal divisor terms gives
\[
 \frac{n-\chi(n)}{n}
 =\sum_{j=1}^r\frac{(-1)^{j-1}}{c_j}
\]
where the \(c_j>1\) are all divisors of \(n\) in increasing order. The finite alternating suffix beyond any cutoff \(M\ge B\) is nonnegative if the prefix has even length, and at least \(-1/(M+1)\) if it has odd length. In the latter case, if the next divisor \(k\) exists, the sharper lower bound is \(-1/k\); if it does not, the suffix equals zero. These statements follow by pairing successive decreasing nonnegative reciprocal terms, including the possible last unpaired term. The Euler product gives \(\varphi(n)/n\le\varphi(g)/g\).

The class \(g\) is periodic modulo \(L\), with exactly \(\varphi(L/g)\) residues; this follows by writing \(n=gm\) and \(\gcd(m,L/g)=1\). The disjoint union of any finite set of certified classes therefore has density \(\sum \varphi(L/g)/L\), a rigorous lower bound on the lower asymptotic density of \(A\). No natural-density existence assumption is used.

## Two new certificates for a fixed gcd class

First retain every old class passing \(S-\mathbf1_{\{s\text{ odd}\}}/(B+1)>\varphi(g)/g\).

**Next-cofactor correlation.** For the remaining classes with odd \(s\), define \(\Delta=S-\varphi(g)/g\). If \(\Delta>1/(M+1)\), put \(K=\lfloor 1/\Delta\rfloor\le M\). If the next cofactor does not exist, or exceeds \(K\), the tail inequality already implies \(n\in A\). Otherwise the next cofactor \(k\) lies in \(B<k\le K\). A necessary condition for \(k\mid n\) is \(\gcd(k,L)\mid g\), since \(\gcd(k,L)\mid \gcd(n,L)\). Also all primes \(p\mid k\) with \(p\nmid L\) divide \(n\) but not \(g\); hence
\[
 \frac{\varphi(n)}n\le\frac{\varphi(g)}g\prod_{p\mid k,\,p\nmid L}(1-1/p).
\]
Consequently the class is wholly contained in \(A\) if all compatible \(k\) in the finite range satisfy
\[
 S-\frac1k>\frac{\varphi(g)}g\prod_{p\mid k,\,p\nmid L}(1-1/p).
\]
Only the necessity, not the sufficiency, of the compatibility test is required. The strict inequality and the floor definition cover the equality boundary.

**Forced-divisor dynamic program.** For \(B<d\le M\), classify each possible cofactor as forbidden if \(\gcd(d,L)\nmid g\); mandatory if \(d\mid g\); otherwise optional. The actual cofactor set satisfies these requirements because \(g\mid n\). We relax any further multiplicative consistency constraints, so minimizing the truncated normalized gap over every such choice can only reduce its lower bound.

Set \(D=\operatorname{lcm}(1,\ldots,M+1)\). Initially \(E=S D\), \(O=+\infty\) if the prefix has even length, and \(E=+\infty,O=S D\) otherwise. Interpret each variable as the smallest scaled alternating prefix sum among admissible relaxed completions of the indicated parity so far. For \(d=B+1,\ldots,M\), put \(t=D/d\). Taking \(d\) changes the pair to
\[
 (E',O')=(O-t,\ E+t).
\]
Forbidden \(d\) leaves the pair unchanged; mandatory \(d\) requires the new pair; optional \(d\) takes the componentwise minimum of old and new. These recurrences follow by considering the sign of the next term. The invariant is proved by induction over the finite range, because taking and skipping are precisely the possible decisions and every taking operation has the prescribed sign. The actual alternating sum through \(M\) is at least its parity's DP value. Continuing beyond \(M\) therefore gives
\[
 \frac{n-\chi(n)}n\ge \frac{\min\{E,O-D/(M+1)\}}D.
\]
Whenever this bound exceeds \(\varphi(g)/g\) strictly the entire class lies in \(A\), regardless of any still unknown tail. In the code, the positive integer sentinel \(100D\) represents an unattainable parity; every attained scaled prefix sum lies in \([0,D]\) by the same alternating bound. Sentinel transitions are explicitly kept unattainable.

For independent replay the recursion starts at the final two tail bounds \(e=0,o=-D/(M+1)\) and scans \(d=M,\ldots,B+1\) backward. If \(d\) must be taken the suffix pair becomes \((D/d+o,-D/d+e)\), if optional use the minimum of the skip and take alternatives, and if forbidden retain the pair. This computes the same relaxed minimum directly by backward induction and does not use the forward sentinel. All arithmetic is exact, including both totient numerator and denominator ratios.

## Exact enumeration

For \(M=1000\), classify each of the 884,736 gcd classes once, first testing the old criterion, then the next-cofactor correlation, then the DP criterion. The exact class-weight sums are:

| Disjoint class category | Count | Weight |
|---|---:|---:|
| Old prefix certificate | 686,741 | 10,097,863,566,220,317,942,768 |
| New next-cofactor certificate | 933 | 280,218,196,757,926,593,024 |
| New forced-divisor DP certificate | 1,344 | 73,160,878,197,236,509,152 |
| Not certified | 195,718 | 153,798,116,083,862,344,394,256 |
| Total | 884,736 | 164,249,358,725,037,825,439,200 |

Certified weight \(W=10451242641175481044944\) gives the stated fraction upon dividing by \(L\), and \(10000W>636L\) holds by exact integer comparison. This certificate does not assert that uncertified classes are disjoint from \(A\).

With \(M=250\) there are the same 933 new next-cofactor classes and 1,191 DP classes, giving the slightly smaller rational lower bound \(130759344802825483/2055172156219192010\). The correlation-only rule was separately replayed through \(M=10000\), with no increase past the 933 new classes, and maximum actual cutoff 92 among them. The DP result at \(M=1000\) uses new forced-cofactor information, not an increase in the gcd modulus. The comparisons are integers or Python Fraction; there is no floating-point threshold.

**Independent verification.** The accompanying script has an exact valuation-state enumeration and a separate direct divisor/Euler-phi enumeration with backward recursion and Fraction-based correlation tests. Run:
    python3 density_forced_cofactor.py --cutoff 1000
    python3 density_forced_cofactor.py --cutoff 1000 --independent
The \(M=250\) variant may be checked with either flag as well.

**Scope and priority.** OEIS [A382837](https://oeis.org/A382837) records the elementary \(1/210\) lower bound and numerical evidence of a density near 0.08. [Jaiswal's linked paper](https://oeis.org/A382837/a382837.pdf), [Atanassov's original question](https://nntdm.net/volume-15-2009/number-3/21-22/), and [Left to Solve PR #20036](https://github.com/lefttosolve2/open-math-agents/pull/20036) are credited; the latter solves the even-gap conjecture, not this exact lower-density estimate. A targeted public search did not locate an equivalent lower-density bound or the exact forced-divisor/correlated-tail method. Priority remains provisional. The proof does not establish natural-density existence, exact density, optimality, or a new even-gap proof. The pre-existing partial Lean core is not a complete formalization of these new inequalities or the numerical sum; no Lean-verified or external submission claim is made.
