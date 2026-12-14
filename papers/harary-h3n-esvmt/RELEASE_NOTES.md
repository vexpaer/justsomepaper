# Harary H3n E-SVMT v1.0.0

Provisional first proof of the remaining single-Möbius-ladder family: every cubic Harary graph $H_{3,n}$ with $n>4$ and $n\equiv4\pmod8$ admits an E-super vertex-magic total labeling. This settles Zhang–Wang (2015), Conjecture 5.1. The case $n=12$ was already illustrated by Wang (2025, Figure 9); the new uniform family begins at $n=20$.

The release includes the corrected manuscript, Lean 4.36.0 formalization archive, and Python verifier. Wang (2025), Conjecture 1, is the distinct multi-copy problem for $tH_{3,n}$ with $t\ge2$; it is not claimed solved by this single-copy theorem.

CI: Lean build and axiom audit, Python exact construction checks ($m\le200$), and manuscript PDF compilation.
