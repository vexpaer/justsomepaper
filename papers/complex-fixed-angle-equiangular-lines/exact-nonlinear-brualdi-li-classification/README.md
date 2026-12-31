# Eventual exact nonlinear even-cluster sign classification

[Paper](paper.pdf) · [LaTeX](paper.tex) · [audit](AUDIT.md) · [priority](PRIORITY.md).

For every sufficiently large even n, every global minimizing circulation of the actual nonlinear squared-phase objective has Brualdi–Li signs up to permutation. Earlier unique-per-sign rigidity now gives exactly n! labeled global minimizing circulations. The proof uses weighted stable transport and sign-specific fourth-order comparison Ψ(S)−Ψ(S*)=8(q−q*)+O(B/n⁴). Unlike the earlier resolvent result, the theorem concerns the full nonlinear objective.

The exact magnitudes, closed-form minimum values and effective order threshold remain unresolved. Reassessed provisional O/91 (23/24/18/15/6/5), same project, no Lean.

Run transport_exact.py (standard library), algebra_verify.py (SymPy), and probe.py (NumPy; numerical exploration only). 74,480 new exact supporting checks.
