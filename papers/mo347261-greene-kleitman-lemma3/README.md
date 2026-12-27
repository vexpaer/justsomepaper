# Repairing Lemma 3 of Greene and Kleitman on Chains in the Dominance Lattice of Integer Partitions

Ximing Wang — AI-assisted research package, December 10, 2026.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean project](MO_347261_Lean4.zip) · [Python verification](verify_mo347261.py) · [Priority](PRIORITY.md).

A constructive repair of the local length-two rewriting gap raised in MathOverflow 347261. The H-first replacement theorem, plateau extension invariant, and strong induction on the row-weighted potential produce an HV-chain at least as long as any given saturated chain between arbitrary endpoints.

## Reproduction

```sh
unzip MO_347261_Lean4.zip -d lean
cd lean
lake build
cd ..
python3 verify_mo347261.py
```

Gemini reports Lean 4.36.0, Init only, 1,751 lines, 93 declarations, 14/14 build, no sorry or native_decide, standard core axioms; Python 5/5. CI will independently replay the project and publish a release only if checks pass. The original PDF and TeX are kept unchanged; see priority notes for historical attribution.

## Priority assessment (2026-12-10)

- Mathematics: provisional first complete repair of Greene–Kleitman Lemma 3 for arbitrary intervals, not the first statement of the result. [Greene–Kleitman (1986)](https://doi.org/10.1016/S0195-6698(86)80013-0) stated the lemma and explicitly recognized overlapping H/V steps. [Sam Hopkins (2019)](https://mathoverflow.net/questions/347261) identified the local rewriting gap; Brian Hopkins's comment on 2020-02-03 already gives the length-four replacement chain.
- [Goles–Kiwi (1993), §5](https://doi.org/10.1016/0304-3975(93)90122-A) independently analyzes longest modular chains from the top to the bottom of the whole partition lattice, not arbitrary intervals. [Goles–Morvan–Phan (2002), §4.1](https://www.academia.edu/15333290/Sandpiles_and_Order_Structure_of_Integer_Partitions) uses Greene–Kleitman's longest-HV-chain result. [Early (2013)](https://www.sciencedirect.com/science/article/pii/S0012365X13002537) treats unions of chains. No earlier full repair of the arbitrary-interval lemma was located.
- Lean: provisional first complete formal proof of the cover-chain formulation, not the first formal statement. [Left to Solve](https://lefttosolve.com/p/mo-347261) had a statement record on December 4; no earlier full proof was found in indexed sources. The supplied Lean main theorem quantifies arbitrary finitely supported partitions and saturated chains, using the classical cover characterization. Compilation is reported by Gemini (14/14, 0 sorry); independent repository CI is pending.
- The manuscript's introductory claim about H/V disjointness refers to the local rewriting argument, not the original authors' definitions. The length-four example is credited to Brian Hopkins. The supplied manuscript and source are preserved as submitted.
