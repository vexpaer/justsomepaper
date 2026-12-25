# Exact occupation and cell-visit statistics for the A386970 linear-period family

Ximing Wang, December 25, 2026.

This is a mathematical supplement to the [original five-phase trajectory proof](https://github.com/vexpaer/justsomepaper/tree/e34e595f51e1532db83ca8abd1f5386f518d694d/papers/oeis-a386970) (see the original source in this directory, particularly the first-half trajectory proposition and local-window table; the exact period and the upper bound of eleven black cells are already in that paper). The new contribution is the complete population histogram and the cell-by-cell flip-count distribution, derived from those original windows, not a new proof of priority for the period.

## Statement

Let (n\ge2), (m=3n+1), and let the ant start at ((0,0)) facing along the vertical axis on an all-white (m\times3) torus. The original theorem establishes exact first return after (P=96n+16) updates. Count configurations at times (0,\ldots,P-1), and write (N_k) for the number with exactly (k) cells changed relative to the initial uniform color. Then the exact histogram is:

| k | N_k |
|---:|---:|
| 0 | 1 |
| 1 | 2 |
| 2 | 2 |
| 3 | 4 |
| 4 | 4 |
| 5 | 6 |
| 6 | (12n+7) |
| 7 | (18n+6) |
| 8 | (12n+8) |
| 9 | (24n-4) |
| 10 | (24n-14) |
| 11 | (6n-6) |

There are no higher populations. The cumulative changed-cell occupation over one period is (816n-30), so the time mean is ((816n-30)/(96n+16)\to17/2). The sum of squares of the counts is (7152n-1132) (here the count is the population at each time, not the histogram frequency), so the limiting variance is (9/4). There are exactly (6n-6) states at the maximum eleven changed cells.

For turn-right-on-white, the number of flips at the three cells in each column (ordered by rows 0,1,2) is the following list:
[
 (14,14,12),(12,10,10),(10,6,8),(10,10,8);
 quad [(12,10,10),(10,10,12),(10,12,10)]^{n-2};
 quad (10,10,8),(6,10,8),(10,12,10).
]
Here the bracket is repeated (n-2) times and may be empty. All cells are visited. Exactly two cells are flipped six times, four eight times, (6n-2) ten times, (3n-3) twelve times and two fourteen times. Horizontal reflection gives the other turn convention; uniform-black initialization exchanges turn conventions when counting changed cells.

## Proof

Use the original finite-window simulator and exact time-reversal involution. The unchanged original phase decomposition of the first half (T=48n+8) has lengths (31,30(n-2),55,6(3n-6),18). We count states **after** each update in a window. The original window-lifting lemma leaves all outside cells unchanged; the fixed outside black-cell counts in phases 1–5 are respectively (0,3,0,7,2). Exact enumeration of the five short trajectories (31, 30, 55, 6, 18 updates) gives the nonzero population-frequency lists below. Each pair is (population, count), with the outside count included.

- Phase 1: (1,1),(2,1),(3,2),(4,2),(5,1),(6,6),(7,8),(8,4),(9,4),(10,2).
- Phase 2: (6,6),(7,9),(8,6),(9,6),(10,3).
- Phase 3: (5,1),(6,8),(7,12),(8,10),(9,13),(10,10),(11,1).
- Phase 4: (9,2),(10,3),(11,1).
- Phase 5: (5,1),(6,2),(7,1),(8,2),(9,5),(10,5),(11,2).

These lists are obtained by directly updating the original finite states and counting their bits; the accompanying exact integer script also checks each original final window. The first half distribution is the sum with multipliers (1,n-2,1,3n-6,1). The original time-reversal involution preserves the number of changed cells. The full-period histogram on half-open times (0\le t<P) is twice that of times (1\le t\le T), plus one occurrence of the initial population 0 and minus one occurrence of the midpoint population 6. This proves the histogram and moment formulas by addition, including the zero-cycle cases (n=2).

For the flip count, record the location **before** each update in the five local windows. Let (V_l(j)\in\mathbb N^3) denote the resulting row vectors of flip counts in local column (j) of phase (l), repeated once per listed window. Explicit vectors (in order from column 0, trailing or leading zero columns included) are:

| Phase | Local-column vectors |
|---|---|
| 1 | (0,0,0); (1,1,2); (1,4,3); (4,4,2); (4,2,1); (1,1,0) |
| 2 | (0,0,0); (1,1,2); (1,4,3); (4,4,2); (3,1,2); (1,0,1) |
| 3 | (0,1,1); (3,3,4); (5,3,6); (4,3,3); (5,4,1); (3,2,2); (1,0,1) |
| 4 | (1,0,1); (1,1,1); (0,1,0) |
| 5 | (1,0,1); (2,1,2); (1,2,1); (2,1,1); (2,0,1) |

For an offset (b), add (V_l(j)) to column ((b+j)\bmod m). The offsets in order are (m-4); (3,6,\ldots,m-7) (the leftward traversal uses these in reverse order but counts commute); (m-1); (3,4,\ldots,m-5); (m-4). This gives the first-half flip-vector function (h(x)) exactly for every column. The second half is the rotated reverse of the first: original involution (Psi) maps the grid by ((x,y)\mapsto(-x,1-y\bmod3)). Since consecutive grids differ solely at the flipped cell, the full flip-count vector is (h(x)+\operatorname{swap}_{0,1}h((-x)\bmod m)).

Here is a direct reduction of the offset sums to the displayed periodic list, so no extrapolation from simulated sizes is required. For (n\ge5) and (7\le x\le m-7), the fixed-offset windows 1,3,5 are absent, all three phase-4 offsets (x-j) are present, contributing (2,2,2), and the phase-2 local columns selected are {1,4}, {2,5}, or {3} for residues (x=1,2,0\pmod3). Thus (h(x)) respectively equals (6,4,6), (4,6,6), (6,6,4). The reflected column has residue (1-x\pmod3), giving the three full bulk vectors in the stated order.

For (x=0,\ldots,6) or (x=m-r\) with (1\le r\le6), the offset memberships are independent of (n\ge5): for a fixed left column, (b=x-j\) is bounded by 6 and the upper cutoff (m-7\ge9) cannot bind; for a right column phase 2 requires only (r+j\ge7) and the residue condition (1-r-j\equiv0\pmod3). Phase 4 analogously requires (r+j\ge5) on the right, while its upper cutoff cannot bind at the left. The fixed-offset windows' membership is likewise unchanged in these boundary coordinates. Consequently direct substitution of (m=16) into the five displayed short-vector offsets determines all these boundary values for (n\ge5); it gives the displayed initial and final columns and the continuing bulk vectors for the adjacent columns. For (n=2,3,4), the same finite offset sums give the formula directly, with empty phase-2 and phase-4 lists at (n=2). This proves the full spatial law. Summing its entries gives (96n+16); counting their multiplicities gives the stated cell law.

## Verification and scope

`python3 verify_ant_occupation.py` reproduces the exact finite windows, the closed histogram and spatial table, and independently runs a dense torus simulator for both turn rules and both initial uniform colors at every (n=2,\ldots,500). All 1,996 full trajectories (48,127,552 updates) agree, including the exact first return and absence of earlier uniform configurations. The mathematical proof is the original verified phase decomposition plus finite, size-independent counter identities above, not simply the finite-size tests. The original Lean proves periodicity and minimality; this supplement is mathematical and executable, **not newly Lean-formalized**. Existing prior observations about the period and original eleven-cell bound are credited separately. No new A-number, external comment, priority assertion, or submission is authorized by this supplement.
