# Density-supercritical joint ellipse orbit averages
Ximing Wang (South China University of Technology), 2026-12-27.

For any fixed tuple of distinct caustic orders q>=3 with e_q=q/gcd(2,q) and sum(1/e_q)>1, the joint unweighted normal-angle orbit averages from L² to the product of invariant-function spaces are not onto at every sufficiently small fixed positive eccentricity. In particular both (3,4,5) and (3,4,6) fail surjectivity. The proof uses fixed-strip analytic bounds and an exact real rank-nullity cancellation; the residual tends exponentially to zero as the number of modes increases at fixed eccentricity. This strengthens earlier necessary inverse-norm lower bounds; it is not a solution of the nonlinear Birkhoff or PC-6259 conjectures. No Lean verification. No numerical threshold is asserted. No statement about closedness or density of the range. Classical geometry credited; Gemini2 G2-04 proposed density-based super-polynomial obstruction; Dot independently reconstructed and strengthened to fixed-ellipse non-surjectivity.

Run `python3 verify.py` for exact frequency-count and exponent book-keeping. The analytic theorem follows from the proof, not finite computation.
