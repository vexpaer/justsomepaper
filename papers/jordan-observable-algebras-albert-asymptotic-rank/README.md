# Asymptotic Rank and SLOCC Irreversibility of Jordan Cubics

**Ximing Wang** · O.W.L. [provisional A / 73](RATING.md). No Lean formalization or new external deposit is claimed.

- **Traceless classical families:** Rank exceeds local dimension for all complex sizes (n≥3), all real-symmetric sizes (n≥12), and quaternionic sizes (n=3) and (n≥5). The new lower bounds exceed **78.47** at real-symmetric (n=12) (dimension 77) and **45.98** at quaternionic (n=5) (dimension 44). The outstanding sizes are not proven failures.
- **Subrank:** Explicit tight weight restrictions attain their own local dimensions, within O(n) of the ambient dimension in all three families. The classical SLOCC irreversibility tends to ω(ℂ)/2; the ambient subranks are not determined exactly.
- **Exceptional tensors:** The Cartan cubic and traceless Albert trace cubic bounds remain **29.86649** and **28.22985**, respectively. These are bounds, not exact rank determinations.
- **Proof and checks:** A trace-compensating scalar outside the active rectangle preserves all its coordinates, and the five-grade marginal forces the outer-block frequency throughout the fiber. See [paper.tex](paper.tex), [scope and prior art](PRIORITY.md) and run `python verify_five_grade.py` (requires SymPy). The earlier exact verifier and numerical diagnostics are retained.

The balanced small-Coppersmith–Winograd/Dicke bounds were already noted by Tomar.
