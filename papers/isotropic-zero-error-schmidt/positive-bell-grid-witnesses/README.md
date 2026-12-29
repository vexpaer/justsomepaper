# Exact positive Bell-marginal witnesses by grid downsets

**Ximing Wang · South China University of Technology · December 29, 2026**

- [Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Exact replay](verify.py)
- Exact support of every nonnegative weighted combination of joint Bell and complementary-block moments, for all tensor-block dimensions and ranks: maximize the Perron eigenvalue over size-k grid downsets. Extends the parent two-block reduction; Costa Rico–Wolf's arXiv:2507.18278 Lemma 1 provides an alternative derivation.
- At grouped dimensions 4×4, rank five implies q+p+2b ≤ 1+√3/2. The rational target (13/40,187/200,2431/8000) violates this despite satisfying every nonnegative two-moment support inequality on these three grouped moments. Explicit rank-five diagonal certificates certify the latter.
- Exact SN=6 throughout the four-copy heterogeneous box F1∈[.51000,.51001], F2∈[.6371,.6372], F3,F4∈[.96693,.96695], although the global Bell lower bound is five. A second three-copy example is also exact SN=6, below global rank-five Bell bound, while every two-moment nonnegative restriction of the grouped witness passes.
- The 37,108 exact arithmetic checks include every five-entry diagonal support in 4×4 and 2×4, not only Ferrers diagrams, characteristic-polynomial verification, all rational pair certificates and interval bounds, and finite grid sorting checks. Run `python3 verify.py` and compare with `verify.log`.

Scope: these complement existing nested and Bell-saturation tests. No claim about signed weights, all overlapping subsets, the equal four-copy rank-five endpoint, or a new independent O rating. Parent O/91 retained. Analytic, not Lean-formalized.
