# Parity-conditioned one-body rigidity
Ximing Wang (South China University of Technology), December 30, 2026.

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Exact audit](AUDIT.md)

For four-qubit trace-five positive contractions, the exact maximum of squared diagonal magnetizations at fixed absolute product parity t is 35+t² (0≤t≤1), 33+3(t−2)² (1≤t≤3), 36−18(t−3)+3(t−3)² (3≤t≤5). For projections with one-body axes aligned we prove a strictly stronger low-parity estimate using actual offdiagonal cancellation and the projection row identities, and deduce A1≤103/3+(101/100)√A4+(49/50)A4. In combination with prior single-site-classical bounds, every hypothetical Bell-saturating rank-five ensemble needs strictly more than 1/22 weight outside all single-site-classical projector classes (previous >1/27). General endpoint unresolved, no new Lean or release.

Run `python3 verify.py` with assertions enabled. Pure standard-library exact Fraction arithmetic.
