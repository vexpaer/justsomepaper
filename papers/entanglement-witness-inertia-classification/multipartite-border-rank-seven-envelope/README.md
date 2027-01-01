# Complete unrestricted border-rank-seven inertia envelope

Ximing Wang — South China University of Technology, January 1, 2027.

[Paper](paper.pdf) · [source](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md) · [rating](RATING.md).

For an operator nonnegative on all complex tensors of border rank at most seven, the maximum negative count at prescribed positive count r is zero below 49. For r=7(d+1)+s, d≥6, 0≤s≤6, the exact unrestricted maximum is

    Q7(r) = 2^d − 7(d+1).

Every intermediate count occurs. In formats with at least d active factors, truncate the bound at N−r; attaining the unrestricted maximum requires at least d active factors. First plateaux: 15 at r=49–55, 72 at 56–62, 193 at 63–69. No exact claim in other restricted-mode formats.

A new mixed tangent/evaluation deletion gain handles high-incidence cases beyond ordinary deletion. Two independent exact size-71 branch-rank certificates have 168,932 and 53,738 certified branches, zero uncertified terminal leaves; 242,004 additional exact rank checks handle the mixed-split and incompatible-pair seeds. An entropy induction establishes all remaining positive counts. Replay: `sh reproduce.sh` (C++20/Python 3).
