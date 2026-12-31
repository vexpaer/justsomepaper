# Multipartite border-rank-three witness inertia: the first two rows and exact minimum rank

**Ximing Wang — South China University of Technology**, January 1, 2027.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Audit](AUDIT.md) · [Priority](PRIORITY.md) · [Assessment](RATING.md).

For non-PSD level-three witnesses, let r count positive and q negative eigenvalues. The full ambient-dimensional minimum rank is **15** with at least four nontrivial factors, **16** with fewer factors and a bipartition having both product dimensions at least four, **19** on three qutrits, and nonexistence otherwise. At r=14, q=1 or 2 exactly with four nontrivial factors; at r=15, q=1 exactly with a large bipartition and q=2 exactly with four factors (always r+q≤N). No q≥3 at these rows. On 3×3×3, qmax=0 for r<18, 1 at r=18–20, and 27−r at r≥21. Explicit rational rank-15 and rank-19 detectors of actual four-product tensors.

The proof uses a new simplicial-complex moment reduction and exact low-incidence peeling at all k. Exhaustive bounded-core certificate: 735 cores through 16 faces, 100 attaching-face checks, and 980 three-qutrit coordinate ideals; **5,442 exact modular Jacobian ranks** and explicit integer polynomial evaluations. Lower ranks are proved by nonzero minors; upper ranks by algebraic identities, not deficient modular ranks. Replay: `python3 verify.py`. No Lean, no external review or claim of arbitrary higher rows.
