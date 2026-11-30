# E24 — A 158-qubit graph-state pair separating LC₃ from LC₂

Imported 2026-11-30 from the author's research archive. The manuscript establishes the claimed upper bound c(3) ≤ 158; determining the exact value and the general asymptotics remain open. Mathematical and bibliographical review is distinct from formal build verification. No global priority assertion is made here.

- [PDF](e24_lc3_graph_states_158.pdf) · [TeX](e24_lc3_graph_states_158.tex)
- [Lean project archive](e24_lean_formalization.tar.gz) · [submitted build and axiom log](e24_lean_build_and_axiom_audit.log)
- [Witness JSON](rm24_witness.json) · [Python verifier](verify_e24.py)
- [Original submission documentation](SUBMISSION_README.md)

Independent Python replay on 2026-11-30 passed all six checks, including 65,536 phase-polynomial evaluations. Submitted Lean log is not an independent replay. The graphical witness theorem is the formal target; the translation to quantum LC equivalence invokes prior literature. See [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/november-30-research-lean.yml) for the independent build and main theorem axiom audit.

```sh
python3 verify_e24.py
tar -xzf e24_lean_formalization.tar.gz
lake exe cache get
lake build
```
