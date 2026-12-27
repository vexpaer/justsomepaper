# O.W.L. reassessment — 2026-12-14

**Provisional A / 65**, from P / 62 (recorded in Git history).
The rated result is a partial solution of F19, not a solution for general single-mode states.

| Dimension | Score | Evidence |
| --- | ---: | --- |
| Difficulty | 18 | Laguerre fourth moments and countable mixtures; Bargmann squeeze recurrence, anisotropic rescaling, uniform three-photon comparison. |
| Originality | 16 | Countable diagonal sharp inequality, plus previously untreated full-squeezing two- and three-photon cases; Wang's earlier v4.1 already covers one photon. No claim of global priority. |
| Importance | 13 | Strict scale-one inequality on distinct analytic sectors of a public phase-space problem; the unrestricted conjecture remains open. |
| Reach | 10 | Arbitrary diagonal mixtures, a non-diagonal infinite family, and a reusable all-photon angular bound. |
| History and attention | 5 | Recent public problem with independently studied optical-qubit and sparse Fock-coherence families; no longstanding-open premium. |
| Method | 3 | The Gaussian-ellipse change of variables isolates the top angular Fourier coefficient, with a rational Laguerre certificate for the low-photon case. |

The project qualifies for A, not E or O. The exact arithmetic verifier is not a Lean proof of the squeeze section. Existing Lean only checks the explicit diagonal series. Closest checked sources: [Gagatsos](https://arxiv.org/abs/2611.30969), [sparse Fock-coherence bounds](https://research.shunyaekam.com/papers/sparse-fock-coherence/), and [TruReTuring](https://the-omega-institute.github.io/trureturing-mdbook/Library/ContinuousObservables/gagatsos2026wignerhusimi.html). The last source reports reuse of Wang's estimate; it does not establish priority for the squeeze result or imply coauthorship of the superposition theorem.


December 24: **A / 70 (provisional)**, 18/17/13/13/5/4. Full angular coefficient formula and exact uniform comparisons for 8–40 strengthen the prior accepted sector 0–7 and cover countable mixtures. Reach and methodology increased; no full F19 or new Lean. [Proof](all-mode-squeezing/paper.pdf), [replay](all-mode-squeezing/certificate.py).

December 24 quantitative mixing: **A/71 provisional** (18/18/13/13/5/4). One originality point for the sharp pairwise mixing remainder and explicit coherent-mixture purity gap beyond the prior qualitative transfer; no general F19 or new Lean. [Proof](quantitative-mixing/paper.pdf) · [priority](quantitative-mixing/PRIORITY.md).
