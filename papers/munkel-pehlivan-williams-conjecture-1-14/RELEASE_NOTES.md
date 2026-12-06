# Münkel–Pehlivan–Williams Conjecture 1.14 — v1.0.0

Provisional first complete unconditional elementary proof of Conjecture 1.14 in *INTEGERS* 22 (2022), #A70.

- Proves the parity of \(r_1(k;n)\) and both representation-count identities for every positive \(n\equiv3\pmod4\).
- Uses exact index-four lattice bijections and the sign-flip involution.
- Includes the full manuscript, pure Lean 4.36.0 project, and independent Python verifier in the original supplied ZIP.
- CI runs lake clean && lake build and python3 verify.py before publishing this release.

Prior work is credited: the original paper already contains Theorems 1.3 and 1.4 and the even-\(n\) bijection used in the present exposition. The priority claim is limited to the complete proof of Conjecture 1.14 and remains provisional pending independent priority review.

Source: https://math.colgate.edu/~integers/w70/w70.pdf
