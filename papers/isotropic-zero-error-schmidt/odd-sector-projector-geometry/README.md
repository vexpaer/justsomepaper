# Exact odd-sector geometry and restricted rank-five endpoint obstructions

Ximing Wang, South China University of Technology. AI-assisted research.

[PDF](paper.pdf) · [TeX](paper.tex) · [exact verifier](verify.py) · [audit](AUDIT.md)

For rank-three (or complementary rank) projectors on every odd number n≥3 of qubits, the entire attainable region for the one-body sector length b and sum of odd sector lengths o is exact: o=2^(n−1)+2^n s² and 0≤b≤(n−2)(1+2s)²+2, 0≤s≤1. The proof uses skew principal-angle pairing, an explicit extremizing family, a zero-Bloch family, and continuous antiunitary-preserving interpolation.

Applied to the four-copy rank-five Bell endpoint, three restricted classes are excluded by the signed Pauli-sector functional: pure local factor, three classical sites, or two classical sites with an empty joint outcome. Any putative endpoint mixture requires nontrivial mean off-block coherence; the unrestricted endpoint remains OPEN. O/91 parent rating retained; no new Lean or external submission.

Run `python verify.py`. All 6,794 exact assertions pass (no numerical solver required).
