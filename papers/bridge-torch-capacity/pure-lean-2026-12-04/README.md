# Boundary extension and standalone Lean 4 formalization (2026-12-04)

This is a follow-up to the existing bridge-torch-capacity entry, not a new solution of the same conjecture. The earlier mathematical results and formalization were publicly committed on 2026-11-28 (f67e115fc00c8fa2bff71339ab92be31c3532fc9); the exact capacity-nine formula was committed on 2026-12-03 (13e8f99b745d574b8e93aaa2010609b221561666).

**Provisional priority, incremental scope only:** the new universal lower bound covers c >= 4, n >= 3c-3, adding the boundary n=3c-3 compared with the prior Lean theorem (n >= 3c-2). The earlier result for c=3 remains credited to Ern and Sayson. The other exact formulas and recurrences are already present. The new standalone proof uses Lean 4.36.0 without Mathlib; its boundary theorem is a new formalized statement, not a first formalization of the already established formulas. Gemini reports 16/16 jobs, zero sorry/admit and only standard kernel axioms; independent CI is configured.

The supplied TeX/PDF and ZIP are preserved as received. Prefer the TeX and Lean source to the Google Docs transcription, which contains incorrect slack expressions and an illegal description of the block reduction. The TeX interval accounting also needs editorial clarification (default linear weights in the middle interval); the Lean statement and its source are the reference for the incremental claim.

Prior literature: [Ern–Sayson (2026)](https://arxiv.org/abs/2608.05190), [Backhouse–Truong (2015)](https://doi.org/10.1016/j.scico.2015.01.003). Searches did not identify an earlier exact boundary theorem independently of this repository; priority remains provisional.

Files: [paper.tex](paper.tex), [paper.pdf](paper.pdf), [Lean source archive](BridgeTorchCapC_Lean4.zip), [Python verifier](verify_bridge_torch.py).
