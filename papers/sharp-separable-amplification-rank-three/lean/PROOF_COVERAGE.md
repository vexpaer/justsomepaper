# Verified theorem coverage

Certified source: [241-theorem CI](https://github.com/vexpaer/justsomepaper/actions/runs/47651835424), commit `c74686e08e1e9c9d03aa965ec21619df7d95309c`.

| Mathematical statement | Lean declaration |
|---|---|
| Product overlap is an attained maximum | `separableOverlapGreatest` |
| Arbitrary grouped-tester upper bound | `sharpLowRankAmplification` |
| General-rank bound | `generalMinimumRankAmplification` |
| Sharpness at ranks 1 and 2 | `lowRankIdentitySharpness` |
| Sharpness at rank 3 | `qutritSharpness` |
| Rank-three equality classification | `sharpMinimumRankThreeRigidity` |
| Rank divisibility | `sharpMinimumRankThreeDivisibility` |
| Both normalized compressions in orthonormal Werner–Holevo block form | `rankThreeEqualityWitnessOfSaturation`, `rankThreeNormalFormTranspose`, `saturatedOperatorWernerHolevoBlocks` |
| Common spectator filter | `saturatedSpectatorFilter` |
| Strong multiplicativity | `qubitStrongMultiplicativity` |

The main equality witness is an explicit orthonormal block representation, not an assumed abstract equivalence. The extra literal Kronecker-product normal form and filter matrix identity remain on the development branch until their own audit passes. Channel and tripartite norm translations are not separately certified in specialized APIs.
