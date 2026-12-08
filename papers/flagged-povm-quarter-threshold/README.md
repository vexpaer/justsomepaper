# The sharp quarter threshold for highly flagged quantum measurements

**Ximing Wang**, with AI assistance · 2026-12-08

We prove the exact worst projective-simulation critical visibility \(1/4\) in the joint limit of growing core dimension and diverging flag-to-core dimension ratio. The finite universal lower bound is \(f/(4f+3m)\) for a lumped flag when \(f\ge4m\), and for individually labeled or grouped flags when \(f\ge6m\). A whitened Gaussian measurement family attains the matching limiting obstruction. As a consequence, the unrestricted worst threshold has limsup at most \(1/4\); no unrestricted lower bound of \(1/4\) is claimed.

## v1.1.0: unrestricted native guarantee

The [companion theorem](native-lower.tex) proves that every finite POVM is simulable without an ancillary system at visibility **1/15**, improving the prior dimension-independent guarantee 0.02 by a factor 10/3. Its large-dimension lower bound is 17500/259863. This supports the unrestricted lower side, without matching the asymptotic upper 1/4. See [expanded proof](native-lower-proof.md) and run the exact and numerical corroboration script \`verify_native_lower.py\`.

- [Flagged manuscript source](paper.tex) · [Priority and scope](PRIORITY.md) · [O.W.L. assessment](RATING.md)
- Build the two PDFs by running pdflatex twice on each TeX file, or use tectonic.
- Run OPENBLAS_NUM_THREADS=1 python3 verify.py with NumPy installed. The checks are finite corroboration, not a substitute for the two asymptotic proof directions.
- No Lean formalization, peer review or external submission is claimed. The original Hesse/flagged-Hesse finite-dimensional N22 optimality problems remain open.
