# Exact Counter-Translation Stability in Catch-Up

**Author:** Ximing Wang (South China University of Technology)

**Status:** Complete proof of a scoped theorem, with an exact integer verifier. **Not Lean-formalized.** The historical Catch-Up conjecture at initial interval `{1,...,N}` is still open in general.

For a finite nonempty offset set T and initial deficit d0, let j=floor((|T|-1)/2) and H(T) be the sum of the j largest offsets minus the sum of the j+1 smallest. When a is a positive integer with a≥d0+H(T), the translated-counter game tree on a+T and its optimal affine margin have an exact symbolic description. The slope is 0 for even cardinality and ±1 for odd. In particular, for length 2m the sufficient threshold is a≥m(m−1)+d0; lengths 8, 12 and 16 draw throughout a≥12, 30 and 56, respectively. The threshold is not claimed optimal.

Files: [paper.pdf](paper.pdf), [paper.tex](paper.tex), [verify.cpp](verify.cpp), [verification log](verify.log), [priority assessment](PRIORITY.md).

Reproduce: `g++ -O3 -std=c++17 verify.cpp -o verify && ./verify`. The verifier evaluates independent symbolic and concrete exact-integer recurrences; 4,800 threshold-or-larger cross-checks and 15,754,896 memoized recursive states passed.

This is a mathematical subcase/method result, not a full first solution. The four-counter case is credited to prior work. See PRIORITY.md for distinctions from prior score-shift invariance and geometric pair-family results.

A separate absolute-score minimax, [verify_independent.cpp](verify_independent.cpp), uses fixed first-player payoffs and explicit forced-sweep termination rather than the deficit/slope recurrence. Run `g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent`. It independently checks lengths 4 through 16 at both the threshold and threshold+1: [26 exact comparisons and 7,051,470 memoized states passed](verify_independent.log).


## Exact linear-threshold margins

Priority correction: Cairn Commons C-154 (Dec 12) already proves the long-translation parity-compatible draw range, including the previous v20 length 8/12/16 draws; not new priority. New scoped result: for 2m consecutive counters and r≥m+1, the exact physical signed margin is m−r at a≥r+m−1 (linear sufficient shift, sharp uniformly at m=2). At a≥2m, 0≤r≤m and m−r odd, |M|=1; M=−1 on r=m−1 for m≥2. Both physical turn legality and fixed-seat strategy checked, >5.5 million transitions plus independent minimax cases. Original a=1 tied-start conjecture and general middle sign open; no Lean.

[PDF](linear-threshold-exact-margins/paper.pdf) · [TeX](linear-threshold-exact-margins/paper.tex) · [Verification files](linear-threshold-exact-margins/)


## Exact physical odd-interval margins

v23 repaired and strengthened: exact low-deficit odd margin m−1−r at a≥max(2m,3m−4−r); parity-compatible middle margin zero; first mismatched r=m margin one. Earlier even strategies and C154 credited; finite-shift duality fails at 21 examples, while the high-shift identity follows on the proved branches. Over ten million states and 70.5 million transitions independently replayed, five status controls pass. Incremental corollaries retain P/54, general middle signs and original a=1 conjecture open; no Lean.

[PDF](odd-interval-exact-margins/paper.pdf) · [TeX](odd-interval-exact-margins/paper.tex) · [Verification](odd-interval-exact-margins/)


## December 26 — Three adjacent-pair residual boundaries

Independent Gemini2 v24/v25 reconstruction: symbolic infinite-translation Catch-Up value for arbitrary nonoverlapping adjacent unit pairs is bounded above by −1, 0, −1 at deficits r=m−1,m−2,m−3 with m≥2,2,4; m=3,r=0 at most 1. Exact boundary strategies and canonical gap correction, 150 boundary and 102 auxiliary exact minimax checks. Not equality at all spacings, finite physical a=1, or general middle sign; C-154 credited, no Lean. Provisional P/56 (difficulty and originality each +1).

[PDF](adjacent-pair-residual-boundaries/paper.pdf) · [TeX](adjacent-pair-residual-boundaries/paper.tex) · [Scope and priority](adjacent-pair-residual-boundaries/PRIORITY.md) · [Verification](adjacent-pair-residual-boundaries/)

## December 26 — Residual four and five

[PDF](residual-four-five-bounds/paper.pdf) · [Source](residual-four-five-bounds/paper.tex) · [Priority](residual-four-five-bounds/PRIORITY.md) · [Exact checks](residual-four-five-bounds/verify.log). Independent reconstruction of Gemini2 v26/v27: arbitrary separated unit pairs at residual m−r=4,5 have symbolic upper bounds 0 (m≥4) and −1 (m≥6); both all-spacing bases closed analytically by singleton strategies and mixed ordered-pair residual-one lemma. Valid physically at a>r+sum(S). 409 exact independent control cases; no general equality or original a=1 claim; C-154 credited, Lean pending. P/58 (difficulty and originality each +1).

## December 26 — All residuals and exact tied parity

[PDF](all-residual-prefix-theorem/paper.pdf) · [TeX](all-residual-prefix-theorem/paper.tex) · [Priority](all-residual-prefix-theorem/PRIORITY.md) · [Verification](all-residual-prefix-theorem/). Independent Gemini2 v28 reconstruction: all residuals for arbitrary separated unit pairs with exact r=0 and r=1 parity, upper m−r at r≥m, 0 even positive residual, −1 odd positive residual r≥1. Acyclic simultaneous mixed-prefix/top-singleton induction and physical threshold a>r+D(S) for arbitrary even S. 1,760 exact controls; C-154, geometric-separated checkerboard results and LTS #373874 credited. Original a=1 remains open and no Lean. A/65 (17 difficulty,17 originality,9 importance,12 scope,5 history,5 method).

## December 26 — Original sixth-from-top endpoint

[PDF](original-sixth-endpoint/paper.pdf) · [TeX](original-sixth-endpoint/paper.tex) · [Priority](original-sixth-endpoint/PRIORITY.md) · [Verification](original-sixth-endpoint/). Gemini2 v29 independently advanced to original opening-one game: for every N≥26, if Player 2's reply is sixth from top N−5, Player 1 cannot be forced to lose. Finite symbolic exact-deficit forcing DAG (109 reachable rows, 118 edges, 38 leaves), 19,293 independent instantiations; analytic lemma and complete path induction, no reliance on finite N enumeration. Cowgill fourth/fifth endpoints and exact-sum obstruction credited, v29 finite rechecks not counted. A/67 (difficulty and originality each +1); general opening-one remains open, no Lean.

## December 26 — Three-quarter deficit exclusion

[PDF](three-quarter-deficit-exclusion/paper.pdf) · [TeX](three-quarter-deficit-exclusion/paper.tex) · [Priority](three-quarter-deficit-exclusion/PRIORITY.md) · [Verification](three-quarter-deficit-exclusion/). Gemini2 v31 independently extended from contiguous paired blocks (5/9) to arbitrary nonconsecutive unit pairs (3/4). For N≥8, K=floor((N−4)/4) and T=N(N+1)/2, original mover cannot lose for T−2K(N−K)−1≤d≤T; exact induction and interval construction. 12,487,503 interval inequalities, 208,504 concrete pair constructions, 164 exact whole-turn minimax checks and 709 arbitrary-gap controls pass. Original 25,142 verifier checks pass. The general even-sum tied-start draw and seventh endpoint remain open; no Lean. A/71 (difficulty +1, originality +1, reach +2).

## December 26 — Low-deficit two and three unit pairs

[PDF](low-deficit-unit-pairs/paper.pdf) · [TeX](low-deficit-unit-pairs/paper.tex) · [Priority](low-deficit-unit-pairs/PRIORITY.md) · [Verification](low-deficit-unit-pairs/). Gemini2 v33 independently extended: arbitrary separated two unit pairs at tie have exact value zero; arbitrary three unit pairs at deficit one have mover value ≤0, including smallest element 1 or 2 via an exact affine sign-cell reduction to 2,508 representative games. Brown-complete set {1,…,10,12} disproves unit-Lipschitz deficit claim (margins 1 and 4). Prior high-translation and paired-response bounds credited, no general tied-start or seventh endpoint solution, no Lean; A/71 retained.

## December 26 — Four unit pairs endpoint criterion

[PDF](four-unit-pair-endpoint-criterion/paper.pdf) · [TeX](four-unit-pair-endpoint-criterion/paper.tex) · [Priority](four-unit-pair-endpoint-criterion/PRIORITY.md) · [Verification](four-unit-pair-endpoint-criterion/). Gemini2 v34 independently strengthened: four disjoint unit pairs with lower endpoints u1<u2<u3<u4 and gaps≥2 have exact tied value zero and maximal opening nonloss whenever 3u1≥2u4+1 (incoming 4u1≥3u4). New region beyond previous common-translation cutoff; 6,249 independent whole-turn games, 4,565 beyond incoming and 3,609 outside old translation, four exact auxiliary obstruction values. General four/all-even pairs and seventh endpoint still open, no Lean. A/71 retained.

## Four unit pairs with separated gaps (v35) — December 27, 2026

[Manuscript](four-unit-pair-separated-gap/paper.pdf) · [TeX](four-unit-pair-separated-gap/paper.tex) · [Scope and priority](four-unit-pair-separated-gap/PRIORITY.md) · [Verification](four-unit-pair-separated-gap/).

Repaired exact draw proof for u1≥3,u2≥u1+2,u3≥2u2+1,u4≥u3+2, arbitrary unbounded gaps; opening u1+1 nonloss. 560 games plus 560 openings. A/71 retained. No Lean verification or general-conjecture claim.


## Four separated pairs, arbitrary positive minimum (v36) — December 27, 2026

[PDF](four-pair-small-start-closure/paper.pdf) · [TeX](four-pair-small-start-closure/paper.tex) · [Scope and verification](four-pair-small-start-closure/). A/71 retained. Extends four-pair separated-gap draw to u1=1,2, using earlier already-proved all-positive three-pair sign-cell lemma; 720 new whole-turn boards and 720 fixed openings. u3≥2u2+1, otherwise arbitrary gaps. General conjecture open, no Lean.

## Unified five-counter draw and expanded four-pair defense (v37) — December 27, 2026

[PDF](unified-st-four-pair-defense/paper.pdf) · [TeX](unified-st-four-pair-defense/paper.tex) · [Scope and verification](unified-st-four-pair-defense/). Unified ST five-counter exact draw and expanded four-pair upper bound, repaired mandatory stops and equality branch. 940 whole-turn checks, 156 boundaries, 896 four-pair checks. No general lower bound or original conjecture; A/71 retained, no Lean.


## expanded four pair draws — December 27, 2026

[PDF](expanded-four-pair-draws/paper.pdf) · [TeX](expanded-four-pair-draws/paper.tex) · [Verification and scope](expanded-four-pair-draws/). Exact expanded four-pair draw equality for first gap≥3 under the v37 intermediate-band hypotheses; first gap=2 additionally under 2u3>3u1+3 and u3,u4≠2u1+4. Five-counter defense derived with equality stops; 4,101 cross-checks and sharp counterexample. A/71 retained; original interval conjecture still open; no Lean.
