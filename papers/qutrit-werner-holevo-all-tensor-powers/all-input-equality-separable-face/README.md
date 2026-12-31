# All maximizing inputs and the optimal separable face

[Paper PDF](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md).

Unrestricted all-length equality cases: even-copy maximizing Werner–Holevo inputs are necessarily pure Bell-pair products. Odd-copy maximizing density operators are a fixed Bell-pair product and a local density of rank at most two, with explicit output spectra and top eigenspaces. All separable maximizers of the antisymmetric projector are the convex hull of the stated product vectors; all nearest separable states in relative entropy are the subset satisfying one linear equation. Their independently twirled part is a finite polytope whose vertices are exactly the labeled pair matchings (with one unpaired site for odd length).

The new theorem is a consequence of the parent exact norm, previous Bell-pair rigidity, and Carando–Rodríguez's 2019 Theorem 1.1. It does not claim a new numerical endpoint, dimensions above three, or a new O admission. Reproduce with `python3 verify.py` (standard library only). 36,872 exact checks. Not Lean-formalized; independent external peer review pending.
