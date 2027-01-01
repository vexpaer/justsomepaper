# Border-rank-five witness inertia: first two rows

Ximing Wang, South China University of Technology. [PDF](paper.pdf) · [TeX](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md).

Minimum non-PSD rank 31 in unrestricted tensor formats, attained iff at least five nontrivial modes. Complete r=30 and r=31 rows; with fewer than five active modes no non-PSD rank at most 32. A general O(k log k) upper construction for the unrestricted-format minimum is included. No claim of full classification for fewer than five modes or for higher rows, no Lean. Reproduce using `sh reproduce.sh` (C++17 and Python 3).

## January 1: superlinear asymptotic minimum rank

[Supplement PDF](../asymptotic-minimum-rank/paper.pdf) · [Audit](../asymptotic-minimum-rank/AUDIT.md). Superlinear universal minimum-rank lower bound: liminf R_k (ln ln k)^2/(k ln k) ≥ 1/2, valid across arbitrary tensor formats and factor counts, with explicit bound R_k>k ln k/[32(ln ln k)^2] for k≥exp(64). Together with prior O(k log k) upper construction this narrows the gap to two iterated logarithms. Uses the Borel coordinate-ideal criterion, low-incidence peeling, downward-family entropy bound and probabilistic product-coordinate tangent covering. 167 exact downset incidence checks, 15,030 finite cover inequalities and eight exact large-k certificates. No general exact asymptotic, numerical spectrum, APPT–AS, Lean or external review. O/92 provisional retained.

## January 1 follow-up: exact R6=43

[New supplement](../multipartite-border-rank-six-minimum/paper.pdf) proves the unrestricted level-six minimum is exactly 43 and strengthens the finite recurrence at every higher level. See the supplement for scope and exact certificates.
