# Proof-to-paper coverage (development)

This is a statement-level map, not a substitute for the Lean build or axiom audit. All named results below must pass the workflow before the corresponding scope is certified.

| Paper step | Lean entry points |
|---|---|
| Actual maximum over complex unit product vectors | `unitProductValuesCompact`, `separableOverlapGreatest`, `overlapAtMostIffUnit`, `separableOverlapBound` |
| PSD two-coordinate trace inequalities and phase tests | `pairBoundFromTests`, `productPositivePhaseTests`, `deficitPhaseTests`, `weightedDefectEnergy` |
| Sharp filtered upper bounds | `originalFilteredRankOne`, `originalFilteredRankTwo`, `originalFilteredRankThree`, `originalFilteredGeneralRank` |
| Actual arbitrary grouped tester and Schmidt decomposition | `matrixSchmidtExistence`, `svdTesterNorm`, `groupedTesterEmbedding`, `tensorCompressionExpectation` |
| Main low-rank upper bound, smaller rank on either side | `sharpLowRankAmplification` |
| General r/2 upper bound | `generalMinimumRankAmplification` |
| Sharpness for exact tester ranks 1 and 2 | `lowRankIdentitySharpness` |
| Sharpness for exact tester rank 3, identical PSD pair | `qutritSharpness` |
| Equality in trace transfer and inverse filtering | `pairedRankThreeSaturation`, `pairedRankThreeRigidity` |
| Exact rank-three filtered rigidity | `rankThreeDefectRigidity`, `saturatedOperatorProjections`, `saturatedOperatorPartialIsometries`, `saturatedOperatorCoherence` |
| Orthonormal common spectator bases and rank divisibility | `saturatedOperatorWernerHolevoBlocks`, `sharpMinimumRankThreeDivisibility` |
| Both normalized compressions, flat smaller tester, arbitrary orientation | `sharpMinimumRankThreeRigidity`, `rankThreeEqualityWitnessOfSaturation` |
| Explicit conjugation to the Werner–Holevo operator tensored with an identity | `rankThreeNormalFormUnitary` |
| Identical spectator restrictions of the Schmidt filter | `saturatedSpectatorFilter`, `spectatorFilterMatrixForm`, `spectatorFilterSquareForm` |
| Actual grouped operator overlap and strong multiplicativity | `groupedOverlapLower`, `groupedOverlapDimensionBound`, `qubitStrongMultiplicativity` |

The main theorem is finite-dimensional complex matrix mathematics. The Choi-map and pure tripartite-tensor interpretations in the paper are standard translations, not separate formalizations of a quantum-channel API or tensor norm library.

The CI checks every listed theorem in `Audit.lean` against the permitted standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, and rejects proof placeholders and custom axioms in the source.

Latest confirmed successful promoted checkpoint: [192 targets](https://github.com/vexpaer/justsomepaper/actions/runs/47650550286). The complete development audit must be confirmed separately.
