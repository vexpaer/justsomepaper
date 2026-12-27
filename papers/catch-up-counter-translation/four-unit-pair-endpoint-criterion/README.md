# Four unit pairs: a two-thirds minimum-endpoint criterion

**Ximing Wang, South China University of Technology**

For four disjoint unit pairs with lower endpoints u1<u2<u3<u4 and gaps at least 2, the tied-turn value is zero whenever **3u1≥2u4+1**; opening the largest element guarantees nonloss. The exact cross-gap identity improves Gemini2 v34's 4u1≥3u4 threshold. It also covers instances outside the earlier sufficient common-translation condition, for example endpoints (13,15,17,19).

Independent whole-turn minimax verifies 6,249 instances, including 4,565 outside the incoming v34 threshold and 3,609 outside the previous translation threshold; four exact obstacle values pass. The incoming verifier additionally replays 1,112 ties and maximal openings, 400 finite all-even defense controls, 198 pair bounds, and 24 finite six-pair checks. These are supporting controls, not a general all-even-pair proof.

The unrestricted four-pair theorem, unrestricted even-pair tie, all-N seventh reply and original even-total Catch-Up conjecture are still open. No Lean verification claimed.

[Paper PDF](paper.pdf) · [TeX](paper.tex) · [Independent verifier](verify.py) · [Log](verification.log) · [Incoming verifier](verify_v34.cpp) · [Incoming log](verification_v34.log) · [Priority](PRIORITY.md)
