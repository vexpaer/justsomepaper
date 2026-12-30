# Proportional macro-layer packing and nonempty-triple ACZ exclusion

Ximing Wang, South China University of Technology, December 30, 2026.

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md)

General finite-group bipartite macrograph with degree gcd g and minimum monodromy order r: quotient cut at least gr, disjoint dijoins at least g min(2,r). Permuting transported subgroups give at least gr colors, hence exact equality when the minimum quotient vertex degree is gr. This includes arbitrary regular abelian macrographs for all internal degrees and specific nonregular graphs where degree divisibility alone is weaker. The specified simple ACZ (4,5) minor realization must have m>=6 even for nonempty triple sink sets. General Woodall remains open; not Lean-formalized or peer reviewed. E/89 retained.

Reproduce: `python -B source0.py`, `python -B source1.py`, `python -B source2.py`, `python -B quotient.py`, `python -B acz.py`.
