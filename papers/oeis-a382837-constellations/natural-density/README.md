# Existence of the natural density of OEIS A382837

**Ximing Wang**, South China University of Technology. [PDF](paper.pdf) · [TeX](paper.tex) · [priority](PRIORITY.md).

The limiting distribution of the normalized Atanassov difference is atomless, by a coupled large-prime insertion and Ford's divisor-window estimate. Consequently the natural density exists, as do all finite shifted occurrence/nonoccurrence pattern densities and their arithmetic progression restrictions. Certified convergent rational enclosures establish computability. Previous explicit lower bound >6.36% and new rigorous coarse upper <29.1%; odd bounds now apply to actual densities. This does not determine the exact value, prove the OEIS heuristic 0.08, or re-claim the prior even-gap solution. No new Lean.

Run `python verify.py`, `python upper.py`, `python upper_independent.py`; both moment implementations independently reproduce the weighted upper sum. The limit is established analytically, not from numerical evidence.
