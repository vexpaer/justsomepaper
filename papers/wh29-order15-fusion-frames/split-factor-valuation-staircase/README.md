# Split-factor valuation staircase (corrected R364)

**Ximing Wang** · South China University of Technology · **Unformalized** · local E/88 (conditional); parent E/89 unchanged.

[PDF](paper.pdf) · [TeX](paper.tex) · [Independent modular verifier](verify.py) · [verification output](verification.log) · [priority and scope](PRIORITY.md)

The denominator bound now applies only to the free CRT factor. Under the one sufficient collapse threshold, every nontrivial Mellin mode has its exact staircase (nonzero eigenvalue exponent), or its strengthened lower valuation (zero exponent). The exact error contains a Gauss factor; the residue law includes the hyperbolic/elliptic sign. The normalized lift is constructed directly with a consistent Weyl-product sign. Distinct nonzero quadratic levels also gain a factor of the uniformizer in the split error.

Independent replay: 853,856 exact modular identities/checks (covariance, lift, Kloosterman moments, DFT and Mellin). This is algebraic consistency checking, not a numerical SIC search or a formal proof. Requires Python 3 and SymPy.

The hypotheses are conditional; no general cyclicity, conjecture resolution or Lean claim. Based on Gemini1 R364, corrected and strengthened by Dot.
