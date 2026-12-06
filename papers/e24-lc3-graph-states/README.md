# E24 — A 158-qubit graph-state pair separating LC₃ from LC₂

**Author:** Ximing Wang.

Imported 2026-11-30 from the author's research archive. The manuscript establishes the claimed upper bound c(3) ≤ 158; determining the exact value and the general asymptotics remain open. Mathematical and bibliographical review is distinct from formal build verification. No global priority assertion is made here.

- [PDF](e24_lc3_graph_states_158.pdf) · [TeX](e24_lc3_graph_states_158.tex)
- [Lean project archive](e24_lean_formalization.tar.gz) · [submitted build and axiom log](e24_lean_build_and_axiom_audit.log)
- [Witness JSON](rm24_witness.json) · [Python verifier](verify_e24.py)
- [Original submission documentation](SUBMISSION_README.md)

Independent GitHub Actions replay on 2026-11-30 at commit [`849ff0aaac`](https://github.com/vexpaer/justsomepaper/commit/849ff0aaacd7e6743a8c4c52bb9b5942add11b32) **passed**: Lean 4.33.1, successful `lake build`, no `sorry` warnings, and [selected-declaration axiom audit](https://github.com/vexpaer/justsomepaper/actions/runs/46419165175/job/141849550321) passed. Audited declarations: `E24GraphStates.witness158_main_theorem`. Their dependencies are limited to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (or a subset). Python verification also passed all six checks, including 65,536 phase-polynomial evaluations. The graphical witness theorem is the formal target; the translation to quantum LC equivalence invokes prior literature.

```sh
python3 verify_e24.py
tar -xzf e24_lean_formalization.tar.gz
lake exe cache get
lake build
```
