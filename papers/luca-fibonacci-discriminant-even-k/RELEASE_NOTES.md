# Luca even-k Fibonacci discriminant v1.0.0

Provisional first general proof of the corrected even-order formula
ν₂(Disc(h_k)) = k(k−2)(k−3)/4 for every even k ≥ 4. The correction matches
Luca's 2021 Table 1 and disproves the factor-of-two even branch as printed in
Conjecture 1.2. The odd branch remains outside the scope of this release.

The release includes the manuscript PDF, TeX source, exact finite combinatorial
checker and Lean 4.36.0 arithmetic-support source. Lean CI checks buildability;
it does not claim an end-to-end formal proof of the discriminant theorem. See
PRIORITY.md and LEAN_SCOPE.md.
