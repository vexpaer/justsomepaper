# Planar connected-complement conjecture for three disjoint dijoins (R358)

Ximing Wang, December 24, 2026. Gemini1 mathematical research; independently reviewed by dot.

[Manuscript](paper.pdf) · [TeX](paper.tex) · [original verification](verify.py) · [independent audit](independent.py).

**Result:** The literal Conjecture 8.4 of Abdi–Cornuéjols–Zlatin ([original, p. 44](https://arxiv.org/pdf/2202.00392)) is false. Even if the digraph must be simple, planar and 3-vertex-connected, the 37-vertex construction and its uniform inflation yield counterexamples for every discrepancy ρ≥3; the 135-vertex construction and its inflation refute the existential-over-three-prescribed-bases weakening for every ρ≥9. All constructed graphs admit three disjoint rounded 1-factor dijoins. It is the connected complement for a *prescribed* double-cover base that fails, via a parity argument over a six-vertex separator and seven components.

This does **not** disprove Woodall, Barnette, or existence of a connected complement over *all* possible bases. The degree-three cubic non-Hamiltonian example at ρ=0 is elementary prior-type background, not a priority claim. Targeted literature checking found the primary conjecture and a still-empty MathDB entry, not an earlier equivalent 3-connected construction. Priority provisional. No formal Lean proof yet. No external review, release or DOI asserted.

## Replay

Run `python3 verify.py` then `python3 independent.py` with assertions enabled. The original 5/5 checks passed. The independent audit replays 6 rotations, 14,683 vertex deletion checks, all 18 packing colors on the finite instances, 7 parity separators and 18 contracted gadget SCCs covering every boundary permutation. The source data for the 37-vertex and 135-vertex packing witnesses are `certificate-37.json` and `certificate-135.json`. The universal statements are analytic, not extrapolations from finite tests. Lean pending.
