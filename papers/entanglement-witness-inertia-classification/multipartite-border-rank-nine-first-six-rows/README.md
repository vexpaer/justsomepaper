# First six inertia rows at multipartite border rank nine

Ximing Wang — South China University of Technology; January 1, 2027.

[Paper](paper.pdf) · [Source](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md).

For positive counts 63 through 68 exactly one negative eigenvalue is maximally possible, and it occurs iff the tensor format has at least six nontrivial factors and ambient dimension at least r+1. No negative eigenvalues below 63. This extends the earlier minimum row and does not claim any result at r ≥ 69.

Exact proof: recursive incidence bound, nine exceptional tuples, 31,191,821 prior two-field certified branches, 134,658 direct successful rank certificates and fourteen necessary-incidence exclusions. Fresh independent rerun of the 73-position core also completed with 14,855,833 certified branches, no failures. Run `sh reproduce.sh` (C++20 and Python 3) to verify all cases anew; branch counts can vary with points/search order, without changing the rank guarantees. No Lean or external peer review.

The original and rerun rank logs are bundled in `rank-logs.zip` with their own hash manifest. Extract it beside the sources to inspect or rerun only `python3 verify_rows.py`.
