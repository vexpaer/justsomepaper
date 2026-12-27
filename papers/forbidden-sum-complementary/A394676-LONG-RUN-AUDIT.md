# A394676: exhaustive long-run deduction and public-source chronology

The original module was publicly committed on 2026-11-28 at 17:46:43 UTC ([commit](https://github.com/vexpaer/justsomepaper/commit/2b71a03daab2673912fa813a5735e24ccc4f9562)). The original and current Lean source have the identical Git blob 2f2571bf218ce4a2f7626bc382811a98f90ab544 (74,812 bytes). Its declarations include existence and uniqueness of the complementary pair, the envelope, stable-block lengths and endpoints, maximality, and a394676_complete_resolution. The separately stated long-run exhaustiveness deduction below is mathematical, not a claim of a new compiled Lean declaration.

## Exhaustiveness

Let $m\ge3$. Write each positive index uniquely as $n=mq+r$ with $q\ge0$ and $1\le r\le m$. The original module defines $p_q=mq+e_q$, $a_n=n+g(n)$, and proves $p_q<n\iff q\le g(n)$ for $q\ge1$. The upper envelope implies $g(n)\le q$. For $q\ge1$ this yields the exact equivalence

$$
a_n=\lfloor((m+1)n-1)/m\rfloor
\quad\Longleftrightarrow\quad e_q<r.
$$

For $q=0$, the original theorem gives equality at every $1\le n\le m$.

Every interval of at least $m$ consecutive integer indices contains an aligned index $mq+1$. If it is an equality interval and $q\ge1$, the equivalence forces $e_q=0$. The original Lean lemma e_star_eq_zero_iff therefore puts $q$ inside $[v_{2j}+1,u_{2j+1}]$ for some $j\ge0$. Thus $mq+1$ lies in the original stable block

$$
[mv_{2j}+2,\ m(u_{2j+1}+1)].
$$

That entire block is an equality interval and both adjacent indices are strict by stable_blocks_exact. A maximal equality interval containing $mq+1$ must be exactly that block. If $q=0$, the same argument uses the first block $[1,m]$ and its strict right boundary. Conversely every listed block is maximal and has length at least $m$ by the original theorems. This proves that there are no omitted long runs; shorter equality runs need not be listed.

For $m=4$ the first five intervals are $[1,4],[22,40],[358,616],[5734,9832],[91750,157288]$. Both endpoints in the live OEIS entry at the time of this audit differ by one from the third interval onward.

## Independent public results and date limitation

- [OEIS A394676 revision history](https://oeis.org/history?seq=A394676), checked 2026-12-24: revision 40 proposes credit for the proof of Conjecture 1 by Krish Sardesai; the currently published entry still labels both statements conjectures.
- Krish Sardesai, [Equality Intervals for Greedy Sequences Avoiding Consecutive Sums](https://github.com/ksardesai/greedy-equality-intervals/releases/tag/v1.0), dated and publicly released 2026-12-14 (21:57:44 UTC). Corollary 4 independently gives the long-run endpoints and length formula for general $m$, including the exact same five intervals at $m=4$, and describes the shorter runs. It also notes that Thanh's software uses the corrected endpoints. This is a later public proof relative to the pinned November 28 source, not a basis for claiming exclusive global priority.
- The independent exact [replay](verify_long_runs.py) compares the actual greedy process to the suffix identity at 2,800,000 indices (14 values $m=3,\dots,16$) and checks all 46 complete long runs inside those prefixes. Finite tests corroborate the proof, not replace it.

No new external OEIS edit, priority claim, or Lean verification result is implied by this note.
