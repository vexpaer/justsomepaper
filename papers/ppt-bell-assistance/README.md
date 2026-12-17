# The exact effect of a Bell ancilla on PPT relative entropy

**Ximing Wang**, with AI assistance · 2026-12-09

For a bipartite state `rho`, we determine the full finite-dimensional effect of a maximally entangled ancilla of Schmidt rank `d` on the one-copy PPT relative entropy of entanglement. After subtracting `log d`, the answer is a relative-entropy minimization over an explicit semidefinite reference set on the original system. Its limiting reference set is the unit ball of the established kappa-negativity gauge, not the Rains ball.

- The dimension-free error bound **log(1+1/d)** is sharp, with a closed form for every assisted Werner state. Even unlimited Bell assistance saves at most one bit of the one-copy PPT relative entropy.
- We give an exact Rains stabilization criterion and a first-order coefficient for faithful inputs. We prove inverse-rank convergence when the limiting value strictly exceeds Rains, and inverse-square convergence at every singular binegativity contact with Rains, including singular partial transposes.
- A full-rank two-qutrit input certifies **Rains < infinite-ancilla < Bell-pair-assisted < unassisted PPT**. A second rational instance realizes the inverse-square regime.

[Manuscript](paper.tex) · [Priority and scope](PRIORITY.md) · [Provisional O.W.L. assessment](RATING.md)

Run `python3 verify.py` to replay all numerical separation inequalities using exact rational arithmetic. Build the PDF by running `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. A standalone, CI-gated, zero-`sorry` Lean 4.33.1 end-to-end formalization (`lean/`, 9 library modules, 11 `.lean` files, 6,173 lines, 292 theorems/lemmas, 62 audited headline theorems, concrete `SymBipMat` Bell/Werner/`9×9` qutrit realizations, 9 kernel-verified qutrit certificates, standard axioms only) is included; see `lean/README.md` for the full theorem map.
