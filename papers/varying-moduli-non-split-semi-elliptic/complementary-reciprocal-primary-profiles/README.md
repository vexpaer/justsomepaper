# Sharp complementary-reciprocal primary rank profiles on fixed-depth Tate grids

Ximing Wang, South China University of Technology (Dec. 26, 2026).

For distinct torsion primes ℓ, prescribe rank fractions ρℓ from the union of reciprocal fractions 1/s and complementary reciprocal fractions t/(t+1), and positive logarithmic scales λℓ. This note proves that the sharp mixed profile budget is Σρℓλℓ ≤ 1/2 on fixed-depth (2,2) Tate grids as R grows. New: rank 2/3 at scale 3/4, rank 3/4 at scale 2/3, and the full complementary-reciprocal family. A signed tensor-axis block product diagonalizes by integral unit pivots to an identity and t residual blocks; symmetric projective incidence augmentation satisfies B² = ℓ^(d−2) I, permitting exact finite primary profiles before asymptotics.

This is a substantive extension of the preceding continuous mixed-primary Smith profile theorem, not a proof of the numerical Schanuel conjecture, not a claim for arbitrary rank fractions, and not a universal exact homocyclicity claim. Lean pending; AI-assisted mathematical work. No external release.

- `paper.tex`, `paper.pdf`: proof.
- `verify.py`, `verify.log`: independent exact finite replay using Python, NumPy and SymPy.
- `PRIORITY.md`: prior-art boundaries.

Run `python verify.py` with NumPy and SymPy installed.
