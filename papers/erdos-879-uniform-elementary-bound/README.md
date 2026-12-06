# A uniform elementary bound for Erdős Problem 879

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Scope:** the all-n elementary quantitative bound omega(m)<=14 is admitted. Kenta Kitamura's September 2026 [paper/code](https://github.com/KitaKen1/erdos-879-lean) already proves the stronger eventual bound omega(m)<=2 using PNT and formalizes it in Lean (see [Formal Conjectures PR #5302](https://github.com/google-deepmind/formal-conjectures/pull/5302)). Neither the first refutation of Part II nor the weaker asymptotic bound <=3 is claimed as new.

## Theorem and proof summary
For every n>=1 and every maximizing pairwise-coprime subset A of {1,...,n}, every m in A has at most 14 distinct prime factors. The proof is elementary, without PNT. It applies to the strict convention by replacing n with n-1.

Suppose m has 15 distinct prime factors. Their product is at least the product of the first 15 primes, greater than 2^59. For each of the 13 smallest p_i, p_i^3<n by distinctness and the presence of the other two larger primes, so x_i=floor(n/p_i) satisfies n^2<(x_i+1)^3. The manuscript's elementary Chebyshev/primorial interval lemma shows that for n>=2^59 and such x, the interval (floor(x/8),x] has more than floor(sqrt n)+13 primes. Its proof uses primorial and central binomial coefficient bounds and explicit inequalities; see the source TeX. At most floor(sqrt n) primes above sqrt n are blocked by composite members of A: choosing a small prime divisor of each such member injects blocked primes into primes <=sqrt n by coprimality. The intervals here lie above sqrt n. Greedily choose 13 distinct unblocked q_i in the intervals. Then p_i q_i<=n and 8p_i q_i>n. Remove m and any singletons q_i in A, and insert all p_i q_i. The new set is admissible. Since p_1>=2, 24(p_1-1)q_1>n; the other 12 have p_i>=3 and 24(p_i-1)q_i>2n. The gain exceeds 25n/24-m>0, contradicting optimality. The detailed interval estimate and replacement lemma are in the complete source archive.

Priority is provisional for the uniform elementary bound alone. The original tarball includes full TeX, PDF, Lean source and supplied build log, which is not an independent replay. The exact all-n bound has a reported unconditional Lean theorem; scope and priority remain subject to independent build and code search. AI-assisted research (Gemini) and scoped review (ChatGPT).
[Original archive](https://drive.google.com/drive/folders/1olX2royE55-uSvEEVNCTE730CV8AoQFs).
