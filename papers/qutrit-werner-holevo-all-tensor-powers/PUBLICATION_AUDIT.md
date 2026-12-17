# Publication readiness audit — 2026-12-11

Target: Quantum. Status: revised manuscript; independent expert review and submission prerequisites pending. This audit is an AI-assisted internal technical review, not peer review.

| Item | Disposition |
|---|---|
| Core theorem | Statement unchanged; no fatal defect identified in this pass. |
| Parity and supermultiplicativity | Proof checked at the mathematical-text level; product tester lower bound made explicit. |
| Calibration | Replaced compressed diagonal/multiplicity argument by direct general composite-index contraction, with all 6,561 matrix-unit coefficients checked independently using exact integers. |
| Third moment | Expanded trace identities, SVD/Haar projection, Cauchy–Schwarz constants, Casimir normalization, and endpoint argument. Exact scalar constants independently checked. |
| Extendibility | Specified trace norm, finite-dimensional compactness and closed constraints; supplied additional reference. |
| Entanglement application | Expanded data processing and twirled block-weight optimization. |
| Related work | Added four references and distinguished known one-/two-copy witnesses from the new converse. Priority provisional. |
| Lean | Corrected scope in manuscript and READMEs. No Lean code changed. Abstract master theorem assumes parity, moment gate and near-separability. Ordered-field Gram model is not the full complex Hermitian problem. |
| Reproducibility | Added exact contraction test and CI manuscript build/artifact. The new contraction and scalar tests passed locally; full CI replay is pending. |
| AI disclosure | Expanded to describe proof discovery, formalization, code, calculations, literature searches and drafting. Author must verify disclosure and assume responsibility. |

## Before submission

- Require successful CI builds of revised LaTeX, existing Lean and full Python replay; replace the stale checked-in PDF with the compiled revised version before releasing.
- Obtain an independent specialist's review, particularly of the complex representation-theoretic calibration and Haar third-moment reduction. No independent peer review claimed.
- Reconfirm priority and check overlap with related project manuscripts.
- Author review and approval of the mathematical content and AI disclosure.
- Quantum requires a preprint posted to or cross-listed with quant-ph on arXiv: https://quantum-journal.org/instructions/authors/
- OQP E9 records the claim as not peer reviewed: https://open-quantum-problems.vercel.app/p/E9

No journal submission or new release is made by this revision.
