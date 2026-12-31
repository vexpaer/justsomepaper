# Complete-incidence D-stability: sharp size boundary of the principal-minor test

Unreleased continuation, Ximing Wang, South China University of Technology, 2026-12-31. [PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md).

For the original incidence family with all entries of Y equal to one:
- P₀ iff γ² Mᵤ Mᵥ≤1, with Mᵤ=max nonempty subsets I of sum(uᵢ)/(1−ρ+ρ|I|); strict inequality iff P.
- With one guild a singleton, D-stability iff P₀ and positive determinant, an exact finite test.
- For any two guild sizes ≥2, even a positive-stable strict P-matrix may fail D-stability. The 4×4 rational witness has negative scaled quartic Hurwitz determinant and extends to all larger complete-incidence sizes.

Replay `python verify.py` (Python 3 and SymPy): 3,553 exact assertions, [verification.log](verification.log). The original Lean scope remains partial. No complete classification for both nonsingleton sides, external review, or release.
