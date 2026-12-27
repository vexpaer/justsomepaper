# Isotropic — focused journal manuscript
Status: draft, highest immediate priority. Target Quantum; IEEE TIT alternative (50 single-column pages at submission; https://www.itsoc.org/it-trans/author-info).
Source: https://github.com/vexpaer/justsomepaper/tree/main/papers/isotropic-zero-error-schmidt ; archive https://doi.org/10.5281/zenodo.25126037 .

The original 192 kB TeX bundles many logically independent results. main.tex extracts the divisible-budget theorem, arbitrary-budget overhead, regularized cost and coherence consequence into a single argument, removes references to unrelated finite-rank sections, and supplies definitions and a bounded abstract. Original source untouched. Remaining finite-rank and correlated-channel results require their own overlap review before separate publication.

## Evidence
OQP issue #125 and report https://github.com/jpbruneton/open_quantum_problems/blob/main/docs/reviews/2026-12-14-literature-update.md: sections 1–2 checked and rational reconstructions matched. Later sections not reviewed. Transport scalar algebra only is formalized there; coupling, flow and quantum realization not end-to-end Lean.
Distinguish Fang https://arxiv.org/abs/2610.00187 (vanishing-error cost), Wang–Wilde https://arxiv.org/abs/1809.09592 (PPT exact, with errata), Parentin–Ganardi https://arxiv.org/abs/2612.27193 (correlated catalytic regimes). Check full texts and cite the relevant distinction before submission.

## Acceptance tests
- Check the flow source/sink decomposition and normalization, randomized rounding at real Q, active separable factors, endpoint Q=1 and integer ebit rounding.
- Verify the exact protocol and finite-dimensional LOCC realization, including channel simulation scope and all coherence-operation assumptions.
- Check relevant bibliography against originals, add verified Fang and catalytic references; ensure no duplicated publication across follow-ons.
- Compile main.tex twice and check references; run verify_transport.py; archive source PDF, script and pinned logs. No build executed in this pass.
- Confirm author declarations and quant-ph preprint identifier.
