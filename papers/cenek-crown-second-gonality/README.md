# The Second Gonality of Crown Graphs

**Author:** Ximing Wang.

Provisional first complete classification of the conjecture in Cenek et al., [Bounds on higher graph gonality](https://arxiv.org/abs/2206.06907) (2022 preprint; Theorem 3.3 already establishes n=5). For n≥3, α₂(Cr₂ₙ)=2; gon₂(Cr₆)=3 and gon₂(Cr₂ₙ)=2n−2 for n≥4. The cycle case is classical; the novelty claim concerns the general crown family. Search of arXiv, web and GitHub code did not locate an earlier full result or matching Lean development as of 2026-12-04 (China time); both priority assessments are provisional.

- [Paper PDF](paper.pdf) and [TeX](paper.tex): original supplied files.
- [Lean project ZIP](crown_gonality.zip): Lean 4.36.0, no Mathlib; Gemini reports a clean build and standard kernel axioms. Main theorem: `CrownGonality.crown_second_gonality_complete`.
- [Python verification](verify_crown_gonality.py): independently executed successfully in this audit.

To reproduce: unzip the Lean archive, cd into crown_gonality, then run `lake build`. The [CI workflow](https://github.com/vexpaer/justsomepaper/actions/workflows/cenek-crown-second-gonality-lean.yml) independently builds the supplied project and publishes the release after successful checks. The online Google Docs draft has transcription errors; the supplied TeX is the canonical manuscript.
