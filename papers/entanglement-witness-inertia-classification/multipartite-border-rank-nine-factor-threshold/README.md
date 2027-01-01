# Exact rank-nine physical-factor threshold

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Rating](RATING.md).

The full unrestricted envelope at multipartite border rank nine is attainable exactly when at least d physical factors are nontrivial (provided N≥r+Q9(r)), for r=9(d+1)+s, d≥6, 0≤s≤8. This closes the last two physical-factor rows r=70,71. For r63–71 the sole possible negative eigenvalue can occur iff at least six nontrivial factors and N≥r+1. Higher-band necessity is supplied by the preceding quantitative factor-count gap. No new exact smaller-mode maximum at later bands, no Lean or external peer review.

Reproduce the finite recursive and factorization check with python3 verify.py. Run bash replay.sh to recompute all additional core, compatible-domain and large-link cases from source; the larger finite enumerations can take time. All rank certificates use two finite primes, exact integer operations, and explicit generic-minor logic. Prior certificate dependencies are listed in the audit.
