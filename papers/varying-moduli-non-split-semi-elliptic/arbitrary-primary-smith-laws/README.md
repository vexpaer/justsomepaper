# Arbitrary primary rank and prescribed Smith laws on fixed-depth Tate grids

Ximing Wang (South China University of Technology), 2026-12-26.

This supplement completes the asymptotic attainable continuous primary rank--scale region of the previously studied fixed-depth Tate incidence model, including ranks above one half. It also realizes arbitrary prescribed marginal laws of scaled primary Smith valuations at finitely many fixed primes, with finite means and sharp sum-of-means budget 1/2. The proof combines a sliding-window product, integral polynomial Schur reduction, projective Smith concentration and mean-preserving direct-sum mixtures.

The result concerns the normalized residual presentation, not the full grid's dilution by unit factors. It makes no claim about joint correlations, exact finite homocyclicity above rank one half, general numerical Schanuel, or an unrestricted arithmetic tensor geometry inequality. Local suggested assessment A/73; the parent research project remains Pending. No Lean formalization.

Files: paper.tex, paper.pdf, verify.py, verify.log, PRIORITY.md.

Replay: Python 3 with NumPy, SciPy and SymPy; run `python verify.py`. All matrix and polynomial checks are exact integer arithmetic, with guards against fixed-width overflow. The physical grid replay is complete at rank 2/3 and a selected ten-row replay at rank 3/5. Finite checks support, rather than replace, the analytical proof. Compile with two runs of pdflatex.
