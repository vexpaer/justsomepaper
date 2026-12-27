# Rank-ten third, fourth, and fifth ternary-layer obstructions

Author: Ximing Wang (South China University of Technology)

For a hypothetical distinct odd cover with period Q and omega(Q)=10, uniformly at every finite quinary height v5>=2:
- v3=3 forces 17,19 dividing Q, and 11^2 or 13^2 dividing Q.
- v3=4 and v7=1 force 19,23 dividing Q; v11=1 forces 19 dividing Q.
- v3=5 with 17 absent forces 7^2 and 11^2 dividing Q.

The certificate extends the pinned rank-ten fourth-layer convex comparison at commit 1a857cf03615ba51de327516deb69ae39f2122ee. Run `node verify.js` (exact BigInt arithmetic; no dependencies). All 80 branches must print PASS. Two masks (24a,24e) are redundant controls; the other eight yield 68 new branch comparisons. No Lean claim. The general Erdős–Selfridge odd covering conjecture remains open; no improvement of the global Q bound is claimed.

Local evaluation: A/74 retained, not a solved-conjecture O-level result. Gemini2 Round 18 candidate masks independently replayed and compared against the pinned main.

