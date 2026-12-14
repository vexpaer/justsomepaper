# Asymptotic Rank and SLOCC Irreversibility of Jordan Cubics

**Ximing Wang** · O.W.L. [provisional A / 71](RATING.md). No Lean formalization or new external deposit is claimed.

- **Traceless classical families:** Rank exceeds local dimension from n = 10, 32 and 14, respectively, in the complex matrix, real-symmetric and quaternionic cases. The exact dimension-growth exponent is the matrix multiplication exponent for all three full and traceless families.
- **Exceptional tensors:** Exact rational witnesses give asymptotic rank > **29.86649** for the Cartan cubic and > **28.22985** for the traceless Albert trace cubic (previous bounds 29.340928 and 27.653059). These are bounds, not exact rank determinations.
- **Proof audit:** The tight block lift now controls each joint-type fiber and uses the minimum marginal entropy. The alternating-tensor input has a direct block proof. Cubic polarization identifies asymptotic Waring and ordinary asymptotic rank over the complex numbers.

The balanced small-Coppersmith–Winograd/Dicke bounds were already noted by Tomar. See [paper.tex](paper.tex) and run `python verify_strengthened.py` for five exact entropy bounds and 300 dimensional comparisons. The older verifier is retained as a numerical diagnostic.
