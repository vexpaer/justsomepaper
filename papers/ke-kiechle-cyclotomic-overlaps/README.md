# Ke–Kiechle Remark 4.14 — Cyclotomic overlap conjecture

**Status:** provisional first general mathematical proof, checked against the original problem on 2026-12-07. The algebraic core is reported compiled by Gemini (Lean 4.36.0, 12/12 jobs, 0 sorry); repository CI independently builds the supplied archive. The Lean theorem `ke_kiechle_remark_4_14` proves witness transfer for abstract integral domains and `Ak_subset_Q2k` proves a corresponding divisibility/witness disjunction. It does not define the actual cyclotomic norms, prime ideals or exceptional-prime sets, nor prove their bridge in Lean. Do not interpret this as end-to-end formalization of the original conjecture. The bridge is given in the LaTeX manuscript.

## Prior work and priority
- Ke & Kiechle, Utilitas Mathematica 128 (2026), 329–373, Remark 4.14 and Lemma 4.13: https://doi.org/10.61091/um128-17 (special cases only).
- Ke & Kiechle, Overlaps in field generated circular planar nearrings (2023): https://arxiv.org/abs/2307.07303.
- Public literature and GitHub searches for the exact conjecture and CyclotomicOverlaps returned no earlier general proof or equivalent Lean implementation. Priority is provisional.

## Artifacts
- manuscript.pdf and manuscript.tex (authoritative proof; the companion Google Doc contains transcription errors).
- cyclotomic_overlaps_lean.zip: original source archive, extract and run lake build inside cyclotomic_overlaps_lean/.
- verify_cyclotomic_overlaps.py: supplied numerical audit, not a proof.

AI-assisted research. Release v1.0.0 is gated on CI.
