# First-publication and formalization-priority audit

## Scope

The claim under review is the full Sethuraman–Elumalai conjecture: for every $n\ge6$ and every even $k\ge4$, the cycle $C_n$ with parallel, pairwise vertex-disjoint $P_k$-chords is graceful.

## Mathematical priority

**Verdict: 🟡 provisional first complete proof.**

- Sethuraman and Elumalai (2005) define the graph family, prove gracefulness for $k=3$ and $k=4,6,8,10$, and conjecture the result for all even $k$.
- Gallian's *A Dynamic Survey of Graph Labeling*, 29th edition, dated 2026-11-06, §2.2, still lists the same proved cases and the all-even-$k$ conjecture. This is the most recent broad survey located in the review.
- Targeted searches for the exact conjecture and its distinctive graph family through 2026-12-10 found no later complete proof. The present four-case construction covers every $n\ge6$ and every even $k\ge4$.

The first-proof claim remains provisional because the survey establishes the open status only as of 2026-11-06 and a global priority search cannot be exhaustive.

## Lean priority

**Verdict: 🟡 provisional first public end-to-end formalization.**

Exact-identifier searches for `Sethuraman`, `sethuraman_elumalai_conjecture`, `CycleParallelChords`, and `parallel Pk chords` found no earlier public GitHub implementation, including in the current `vexpaer/justsomepaper` repository. No earlier Lean development of this exact theorem was located in targeted public web searches.

The submitted package reports Lean 4.36.0, `Init` only, 9 source files, 3,130 lines, a 20/20 `lake build`, zero `sorry`, zero `native_decide`, and the main theorem's axiom set `[propext, Classical.choice, Quot.sound]`. The repository CI independently rebuilds the package and audits the main theorem.

## Prior-art distinctions

- The 2007 paper on cordialness of cycles with parallel $P_k$-chords studies cordial labeling, not graceful labeling.
- Results on cycles with parallel $P_k$-chords of increasing lengths concern a different graph family from the fixed common-$k$ conjecture reviewed here.

## Sources

1. G. Sethuraman and A. Elumalai, “Gracefulness of a cycle with parallel $P_k$-chords,” *Australasian Journal of Combinatorics* 32 (2005), 205–211. [PDF](https://ajc.maths.uq.edu.au/pdf/32/ajc_v32_p205.pdf).
2. J. A. Gallian, “A Dynamic Survey of Graph Labeling,” 29th ed. (2026-11-06), §2.2, p. 17. [PDF](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
3. A. Elumalai and G. Sethuraman, “Cordialness of cycles with parallel $P_k$-chords and multiple subdivision graphs,” *Ars Combinatoria* 85 (2007), 85–98. [PDF](https://combinatorialpress.com/article/ars/Volume%20085/volume-85-paper-8.pdf).

## Repository disposition

Both mathematics and Lean priority are provisional firsts. Since the mathematical proof is first (including provisional firsts), the complete package belongs in `papers/` only; it is not duplicated under `formalizations/`.
