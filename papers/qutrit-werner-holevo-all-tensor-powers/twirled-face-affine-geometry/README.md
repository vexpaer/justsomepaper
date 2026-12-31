# Exact affine geometry of the optimal twirled separable face

Ximing Wang — South China University of Technology, December 31, 2026. [PDF](paper.pdf), [source](paper.tex), [audit](AUDIT.md), [priority](PRIORITY.md).

This supplements the earlier all-input equality classification, which identifies the optimal independently twirled qutrit Werner–Holevo separable states as the convex hull of matching sign laws. We prove:

- Full affine dimension: half the central binomial coefficient minus one for even lengths 2m; binom(2m+1,m)−1 for odd lengths 2m+1.
- Exact odd-to-next-even affine isomorphism, hence all faces and facets correspond.
- The one-/two-site marginal image is precisely the classical perfect matching polytope, extended by one dummy site for odd lengths.
- These low marginals determine the whole twirled optimal state through even length 6 and odd length 5, but no longer at even length 8 and odd length 7. Explicit distinct mixtures have identical low marginals; the fiber dimension at every relative interior image point is determined.

Replay: `python3 verify.py` with NumPy. 8,856 exact integer/modular assertions, including rank tests through 10 sites and explicit counterexamples. The general proof uses standard orthogonal invariant theory; finite tests do not replace it. No new Lean, norm or untwirled result.
