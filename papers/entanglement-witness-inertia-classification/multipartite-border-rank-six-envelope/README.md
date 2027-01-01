# Complete unrestricted border-rank-six inertia envelope

Ximing Wang — South China University of Technology, January 1, 2027.

[Paper (PDF)](paper.pdf) · [source](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md) · [rating](RATING.md).

For Hermitian witnesses nonnegative on all complex tensors of border rank at most six, write r for the number of positive eigenvalues. If r < 42, no negative eigenvalue is possible. Otherwise write r = 6(d+1)+s, d ≥ 6, 0 ≤ s ≤ 5. The exact maximum number of negative eigenvalues, over unrestricted finite formats, is

    Q6(r) = 2^d - 6(d+1).

Every smaller count is attained. The first plateaux are 22, 80 and 202 at r=42–47, 48–53 and 54–59 respectively. In a fixed format with at least d nontrivial factors, truncate Q6 at N−r. Attaining the unrestricted maximum requires at least d active factors. This does not classify lower counts in every smaller-factor format.

The proof uses 744 exact rank certificates for 372 exceptional size-64 families; all sizes 65–70 have no high-incidence seven-vertex core. A deletion-with-evaluation inequality and induction give all remaining rows analytically. Replay: `sh reproduce.sh` (C++20/Python 3).
