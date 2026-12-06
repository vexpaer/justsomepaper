# Volkmann (2016), Conjecture 3.6

**Author:** Ximing Wang.

Provisional first mathematical disproof and first Lean formalization located as of 2026-12-02. For every k ≥ 2, the construction has n=4k−2, degrees 2k−2 and 2k−1, and exact signed Roman k-domatic numbers 2k−1 and 2k. The sum n+1 refutes the conjecture. Minimum order for k=2 is six.

## Evidence
- [Original conjecture, p.456](https://ajc.maths.uq.edu.au/pdf/64/ajc_v64_p444.pdf).
- [2022 survey](https://www.academia.edu/84863525/The_Roman_domatic_problem_in_graphs_and_digraphs_a_survey).
- [2026 survey](https://doi.org/10.7151/dmgt.2616).
- Indexed literature, arXiv and GitHub searches (including formal-conjectures, atlas-lean, unsolved-science and this repository) located no earlier identical proof or Lean formalization. Priority is provisional.
- Gemini reports Lean 4.36.0 complete, no sorry, standard axioms only; verify.py independently passed for k=2..25 and k=2 minimality. CI audits the original Lean files and publishes the release upon success.
- The synchronized Google Doc has a counting typo and abbreviated complement construction; manuscript.tex has the correct sum and explicit functions consistent with Lean and Python.

## Reproduce
```sh
lake build
python3 verify.py
```
