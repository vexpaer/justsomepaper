# Quantitative factor-count gaps for multipartite witness inertia

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

At levels k=5,…,9, for d≥7 and r=k(d+1)+s, 0≤s<k, fewer than d physical nontrivial factors imply
q ≤ 2^d−k(d+1)−H(k,d), where H(k,d)=max(1,ceil((2^d−2(k−1)(d+1))/(d+2))).
The guaranteed deficit grows as 2^d/d for fixed k. It is 12 at k=9,d=8 and 32 at k=9,d=9. At level nine this establishes necessity of ≥d active factors to attain the unrestricted maximum in every band d≥7. The initial r=70,71 factor-count cases and exact constrained envelopes are not resolved.

Proof: Borel projection criterion, earlier unrestricted envelope seed, incompatible-pair vertex count, downward-family entropy with its strict endpoint, and deletion/evaluation induction. The 278,320 integer/rational tests corroborate arithmetic, not a separate proof or new replay of the earlier rank certificates. No Lean or external peer review. Parent provisional O/92; no independent new O entry.
