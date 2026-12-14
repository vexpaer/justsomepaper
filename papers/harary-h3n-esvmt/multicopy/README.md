# Wang (2025), Conjectures 1 and 2: every disjoint union of at least two K4s

Ximing Wang · December 14, 2026 · mathematical proof and complete Lean formalization; no external submission.

## Statement and equivalence

For every integer t ≥ 2, t disjoint copies of K4 admit an E-super vertex-magic total labeling, with edge labels 1,…,6t, vertex labels 6t+1,…,10t, and magic constant 17t+2. This resolves Conjecture 2 and the n=4 case of Conjecture 1 in [T.-M. Wang, *On Vertex Magic 3-Regular Graphs with a Perfect Matching*, §5](https://www.mdpi.com/2227-7390/13/24/3969). The same paper reports 2≤t≤9 already known by computation. The present argument is uniform and the five template components are just a fixed certificate; the proof does not extrapolate from a finite scan. Together with the single-graph result in the repository and the replication lemma below, it gives Conjecture 1 for all of its parameters. The separate Conjecture 3 is not addressed.

A cubic graph on 4t vertices has 6t edges. The sum of all incident edge sums is 2·6t(6t+1)/2, so an edge bijection is extendible iff its incident sums form the interval [7t+2,11t+1]; define the vertex label as 17t+2 minus its incident sum.

## Five-component affine packet template

Write t=2p+3q with p,q nonnegative. If t is even take p=t/2,q=0; otherwise take p=(t−3)/2,q=1. Let A consist of two template K4s and B of three. Within each K4, the listed labels are in order 01,02,03,12,13,23. The two A rows use ranks 1…12; the three B rows independently use ranks 1…18.

| Class | Edge ranks | Incident sums in vertex order 0,1,2,3 |
| --- | --- | --- |
| A | 1,6,9,10,8,5 | 16,19,21,22 |
| A | 2,3,12,11,7,4 | 17,20,18,23 |
| B | 1,8,14,12,11,7 | 23,24,27,32 |
| B | 2,9,18,16,10,5 | 29,28,30,33 |
| B | 3,6,17,15,13,4 | 26,31,25,34 |

Lay out six periods of edge packets in the class order **BAABB**, in ascending rank within each class. Each A packet has p slots, each B packet q slots. Write e_A(i) for the count of B packets preceding A rank i and e_B(j) for the count of A packets preceding B rank j (ranks are 1-based). Then the numbers of labels before each packet are
A: p(i−1)+q e_A(i), B: q(j−1)+p e_B(j).
The 30 packets partition [1,6t], also when one class has length zero.

Lay out four periods of *vertex* packets in order **AABBB**. Within class A a vertex of template sum s has zero-based rank r=s−16; within B it has r=s−23. Let v_A(r) and v_B(r) count preceding opposite-class vertex packets. Direct summation of the fixed table gives, in every template vertex,
- A: sum of its three e_A values = 21 + v_A(r);
- B: sum of its three e_B values = 14 + v_B(r).

For A the six terms of the edge packet sequence crossed at successive ranks are e_A=[1,1,4,4,7,7,10,10,13,13,16,16]; v_A(r)=3 floor(r/2). For B the corresponding lists are e_B=[0,2,2,2,4,4,4,6,6,6,8,8,8,10,10,10,12,12] and v_B(r)=2 floor(r/3)+2. The identities are dimension-free integer equalities; see the exact verifier.

Replace each A component by p copies indexed 1≤h≤p, each B component by q copies indexed 1≤h≤q. An edge receives its packet start plus h on each of the perfect matchings {01,23} and {02,13}, and its start plus p+1−h on {03,12} for A (use q+1−h for B). Thus every packet is used exactly once. The offsets incident at a vertex sum to p+1+h in A and q+1+h in B.

At an A vertex, the incident sum on copy h is
p(s−3)+q(21+v_A(r))+p+1+h = 7t+2 + p r + q v_A(r)+(h−1).
At a B vertex it is similarly 7t+2 + q r + p v_B(r)+(h−1). These are exactly the consecutive positions of the four periods of vertex packets, whose total length is 4t. The edge and incident-sum bijections are proved and yield the stated total labeling.

## Uniform replication for the other branch of Conjecture 1

Let a cubic graph G with 4m vertices have an E-super labeling and an even-cycle 2-factor. The incident edge sums of its edge permutation are [7m+2,11m+1]. Replace each edge label f by a packet of length t starting after t(f−1). Assign offsets h and t+1−h on alternating 2-factor edges in copy h, and h on the complementary perfect matching. The incident sum at (v,h) is exactly t(S(v)−2)+1+h. Thus incident sums are a bijection onto [7mt+2,11mt+1]. The natural even rim and opposite rungs supply the two factors for every H_{3,4m}. Apply the previously proved single-copy theorem for m≥2. In Conjecture 1 the permitted n≥12 have this form; n=4 is exactly the five-component construction above.

## End-to-end Lean verification

- `HararyK4Packets.lean`: `Wang2025.wang_conjecture_2` on exactly `Fin t` components, with true K4 endpoint incidence, injectivity, exact edge and vertex interval ranges, and the common magic total.
- `HararyMulti.lean`: `HararyESVM.wang_harary_all` for every m≥1 and t≥2, and `HararyESVM.wang_conjecture_1` at m=2k+1 for every k≥0; it connects the K4 template to the original Harary rim and rung definitions and proves the even-rim replication. For m≥2 it imports the existing single-copy construction rather than re-axiomatizing its conclusions.
- Verified locally on Lean **4.33.1** and **4.36.0** with warnings as errors, no Mathlib required. Final theorem axioms: only `propext`, `Classical.choice`, `Quot.sound`. No sorry, admit, native_decide, custom axioms, or external CI claim. Run `bash verify_lean.sh` with the chosen Lean executable on PATH.

The exact verifier checks the fixed coefficient identities as pairs of integers (not numerical fits), replays the construction, and separately checks the K4 exception at t=1. The search solver is not relied on and is not a dependency. The fixed template is credited as AI-assisted mathematics; the original conjectures and finite cases are credited to Wang (2025).
