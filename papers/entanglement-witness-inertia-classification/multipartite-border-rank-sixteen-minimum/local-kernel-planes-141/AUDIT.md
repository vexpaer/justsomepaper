# Exact audit — local kernel planes at 141

The preceding ledger closed 67/90 residual tuples. This supplement closes twelve more (79/90):
six-link t=29,30,35,36,41,42; seven-link t=30,31,32,33,36,42. The universal bound remains 141 ≤ R16 ≤ 145.

All coefficient-plane and rank tests are exact modular elimination. Full rank over a finite field certifies generic full rank over characteristic zero. For the collision searches the modular failure list is conservative, not a declaration of characteristic-zero failure. The Bloom filters have no false negatives; all exact matched pairs were checked by independent direct rank tests at 1000003. For t31, 1,531,271 A profiles and all 839,266 canonical B profiles yielded 16,288,428 projective B points and 241,210 exact matches (all rescued). For t32, 32,230 exact matches were rescued; the two A rank exceptions were separately checked at 251, and eleven B rank exceptions were checked by full direct rank tests at 1000003. For t33, 89,485 exact matches were rescued and 410 A rank exceptions checked at 251. See the manuscript for the coverage reductions, certificate source and archive for reproducibility. Large intermediate files are represented by SHA-256 digests and summaries, regenerated using reproduce.sh; the raw lists are not included.

Remaining tuples (t,v,b,a,deficit):
```
32 9 5 109 1
38 8 7 103 3
39 8 7 102 2
40 8 7 101 1
43 9 7 98 2
45 8 7 96 3
46 8 7 95 2
47 8 7 94 1
52 8 7 89 2
53 8 7 88 2
54 8 7 87 1
```
No Lean formalization or external review. The parent provisional O/92 remains unchanged.
