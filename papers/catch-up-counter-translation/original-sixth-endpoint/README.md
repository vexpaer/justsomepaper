# Sixth-from-top reply in the original Catch-Up game
**Author:** Ximing Wang (South China University of Technology)

For the original game on {1,...,N}, if Player 1 opens 1 and Player 2 replies N−5, Player 1 cannot be forced to lose for all N≥26. This covers every residue class and does not assume a smaller opening-one conjecture. It is not a resolution of the unrestricted Catch-Up conjecture. The sufficient bound is not claimed sharp.

The proof uses a known exact-deficit obstruction and an explicit, finite, symbolic DAG of 109 states, 118 edges and 38 leaves. For all N≥26, every permitted successor is included and strictly increases the high-offset removal count, so reverse induction excludes loss. Run `python3 verify.py` to verify the entire certificate and supplemental concrete checks.

Files: paper.tex, paper.pdf, certificate.json, verify.py, verification.txt, PRIORITY.md.
No Lean formalization or claim of general conjecture resolution.
