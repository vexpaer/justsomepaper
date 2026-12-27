# Fifth-layer joint valuation obstructions

For a hypothetical odd distinct covering with least common multiple Q, if ω(Q)≤9, v₃(Q)=5 and v₅(Q)=2, then 11²·23 divides Q, giving the combined divisor 3,478,575,575,475. Twelve additional joint obstructions are established, eight with no further restriction on the prime support and four if 29 is absent. In particular v₁₃=1 forces 7³·17²·19² | Q. Three simultaneous low-valuation profiles force 29² | Q. If ω(Q)=9 exactly in this branch, the implied arithmetic lower bound is Q≥156,059,336,042,534,925, **not** a global floor for arbitrary hypothetical odd covers.

Theorem 1 independently reconstructs the Gemini2 R12 claim using the earlier branchwise ternary/quinary distortion argument, with exact affine tails. Theorem 2 is a new extension using 12 additional sets of joint certificates. Dynamic programming optimizes the adaptive branch-mask maximum. The 224 arbitrary-precision rational branch checks and the 96 finite low-prime masks are reproducible using Node.js, no dependencies.

Author: Ximing Wang (South China University of Technology). Not Lean-formalized. Run `node verify.js`. [PDF](paper.pdf) · [TeX](paper.tex) · [Priority](PRIORITY.md)
