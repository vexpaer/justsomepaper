# Quantitative rarity of odd terms in OEIS A382837

**Ximing Wang — December 24, 2026.** AI-assisted proof development and exact arithmetic audit.

Write \(A=\{n\ge1:n-\chi(n)>\varphi(n)\}\), where \(\chi\) is the descending alternating divisor sum. The earlier constellation theorem already proves infinitely many odd terms and positive lower density; the following are quantitative refinements, not a new claim of infinitude. We prove
\[
\begin{aligned}
&n\in A,\quad n\text{ odd}\ \Longrightarrow\ n\ge
59962058822313070431766304096730645990525,\\
&\frac{1}{11829275587071136809766737402022080070910971076523718564825275}
\le \underline d(A\cap(2\mathbb Z+1))\\
&\qquad\le \overline d(A\cap(2\mathbb Z+1))
\le \frac{16460666261905372799250453427677907}{2028771723382384207500000000000000000000000000000000000}
<8.2\times10^{-21}.
\end{aligned}
\]
Densities here are relative to all positive integers, not just odd integers. In particular no odd member lies below \(5.99\times10^{40}\). The positive lower bound is approximately \(8.45\times10^{-62}\). Neither bound asserts the exact least odd member, the exact density, or existence of the natural density.

## Fixed cofactor classes

Let \(B=58\), \(L=\operatorname{lcm}(1,\ldots,58)=164249358725037825439200\), and \(g=\gcd(n,L)\). For odd \(n\), its possible \(g\)'s are the 147456 odd divisors of \(L\). Put \(w_g=\varphi(L/g)\) and \(t_g=\varphi(g)/g\). The class is a union of exactly \(w_g\) residue classes modulo \(L\).

List all divisors \(2\le d_1<\cdots<d_s\le B\) of \(g\) and set \(S_g=\sum_{i=1}^s(-1)^{i-1}/d_i\). These are exactly the nontrivial cofactors of \(n\) through \(B\). By pairing decreasing reciprocal terms, the alternating suffix lies in \([0,1/(B+1)]\) if \(s\) is even and in \([-1/(B+1),0]\) if odd. Thus
\[
L_g=S_g-\mathbf1_{s\text{ odd}}/(B+1)
\le (n-\chi(n))/n\le U_g=S_g+\mathbf1_{s\text{ even}}/(B+1).
\]
When \(g>1\) the upper bound can also be capped by the reciprocal of its least prime, because the full alternating reciprocal sum cannot exceed its first term. The Euler product is
\[
\varphi(n)/n=t_g\prod_{p>B,\ p\mid n}(1-1/p).
\]

## Excluding all smaller odd members

Let \(q_1<q_2<\cdots\) be the primes strictly above \(B\), \(P_k=\prod_{i=1}^kq_i\), and \(r_k=\prod_{i=1}^k(1-1/q_i)\), with empty products one. If exactly \(k\) different primes above \(B\) divide \(n\), then \(n\ge gP_k\) (the small divisor \(g\) and these primes are coprime) and \(\varphi(n)/n\ge t_gr_k\), since the first \(k\) primes minimize the Euler factor product. Fix the claimed threshold \(N_0\). For each \(g<N_0\), take the largest \(k\) with \(gP_k<N_0\). Any \(n<N_0\) has at most that many distinct outside primes and hence totient ratio at least \(t_gr_k\). Exact arithmetic verifies \(t_gr_k\ge U_g\) for every odd class (classes \(g\ge N_0\) are impossible below \(N_0\)). This proves the exclusion, including equality because membership in \(A\) is strict. The program needs only primes until the initial product exceeds \(N_0\), not an enumeration of integers near \(N_0\).

## Upper asymptotic density by a high-moment estimate

Define \(Y(n)=\sum_{p>B,p\mid n}1/p\). For each class, \(\prod(1-1/p)\ge1-Y(n)\) by induction. Consequently membership requires \(Y(n)>\delta_g=1-U_g/t_g\); the certificate checks \(\delta_g>0\) in every odd class.

Let \(M_j=\sum_{p>B}p^{-j-1}\). For an ordered \(k\)-tuple of outside primes, group equal indices into a set partition \(\pi\) of \(\{1,\ldots,k\}\). In a fixed gcd class, simultaneous divisibility by the distinct primes in the tuple has density \(w_g/(L\prod p)\), by the Chinese remainder theorem. For finite \(X\), its count is at most \(X w_g/(L\prod p)+w_g\). Sum the expanded moment over primes \(p\le X\). The total error after division by \(X\) is at most \(w_g(1+\log X)^k/X\), tending to zero for fixed \(g,k\). For the main term, dropping distinctness across the partition blocks gives the nonnegative majorant \(\prod_{C\in\pi}M_{|C|}\). Thus
\[
\limsup_{X\to\infty}\frac1X\sum_{n\le X,\gcd(n,L)=g}Y(n)^k
\le \frac{w_g}{L} b_k,\qquad
b_k=\sum_{\pi}\prod_{C\in\pi}M_{|C|}.
\]
No independence of infinite prime divisibility events has been assumed. Expanding the block containing index one gives \(b_0=1\) and \(b_k=\sum_{j=1}^k\binom{k-1}{j-1}M_jb_{k-j}\). Markov's inequality bounds the contribution of the class to the upper density by \((w_g/L)\min(1,b_{16}/\delta_g^{16})\).

For \(R=100000\), every \(M_j\) is bounded above by the exact finite prime sum through \(R\) plus \(1/(jR^j)\), the integral bound for the tail over all integers. Round each summand and the tail upward to a multiple of \(10^{-48}\), compute the nonnegative Bell recursion exactly, and round each class probability upward to a multiple of \(10^{-36}\) (capped at one). The resulting sum of integer weights is
\[
W=1332655540563858981827316709504803350720,
\qquad
\overline d(A\cap(2\mathbb Z+1))\le W/(10^{36} L).
\]
The exact reduction is the displayed fraction at the start. The Bell recursion is independently checked against coefficients of \(\exp(\sum_{j=1}^{16}M_jz^j/j!)\), using the actual outward-rounded moments. The finite-n count argument justifies the use of the asymptotic bound even for arbitrarily large prime factors.

## Explicit odd family

Take \(g=570310273350825782775\) and \(H=\prod_{58<p\le151}p=6913941492215513128567684369380652801567\). For every positive \(n\) with \(\gcd(n,L)=g\) and \(H\mid n\), exact arithmetic gives
\[
L_g=\frac{7409301268112861116504}{33648306127698721183725}
>
t_g\prod_{58<p\le151}(1-1/p)
=\frac{1808744034181926261195015530200694784000000000}{8230141620147088147339985875095278294748508223}.
\]
Hence all such \(n\) are odd terms. The coprimality of \(H,L\) gives exactly \(w_g=96\) allowed residues modulo \(LH\), so their density is \(96/(LH)\), the lower bound displayed above.

## Reproduction and scope

Run `python3 odd_density.py`. The certificate independently enumerates all 147456 odd classes by prime powers, computes class weights directly by Euler products, checks the finite-integer exclusion and rigorous moment upper bound, and verifies the explicit lower family. An initial separate valuation-state enumeration with scaled alternating sums found the same threshold and moment weight; the released replay instead uses paired cofactor sums. No floating-point threshold is used.

The earlier [constellation manuscript](Jaiswal_OEIS_A382837_Manuscript.tex) already establishes positive-density odd families, and Jaiswal's [original note](https://oeis.org/A382837/a382837.pdf) proves the even primorial counterexamples. [OEIS A382837](https://oeis.org/A382837) records the observed rarity of odd terms, with no comparable explicit quantitative estimate located in the checked sources. These new finite-exclusion and upper-density estimates are scoped quantitative advances; mathematical priority remains provisional. The new analytic moment bound and exact odd-class arithmetic are **not Lean-formalized**, and do not change the earlier Lean theorem scope. No OEIS submission is made.
