# Barry–Kevrekidis collinear alternating-sign point vortices

**Author:** Ximing Wang.

**Version 3.0.0.** The full Lean builds and axiom audit passed for `conjecture45_proved` and `conjecture46_proved`, covering ordered equilibrium existence and uniqueness for every N ≥ 2 and the exact spectrum count of the physical block Jacobian for every N ≥ 3. Mathematical priority and independent review remain provisional. [Lean CI](https://github.com/vexpaer/justsomepaper/actions/runs/46931759881) · [GitHub release](https://github.com/vexpaer/justsomepaper/releases/tag/barry-kevrekidis-collinear-vortices-v3.0.0)

**Zenodo preprint.** [Version DOI 10.5281/zenodo.24757120](https://doi.org/10.5281/zenodo.24757120) · [Concept DOI 10.5281/zenodo.24757119](https://doi.org/10.5281/zenodo.24757119). The deposit includes the PDF and the exact GitHub release source archive. The manuscript and checkpoints below record the status at their respective dates.

Source: [Barry & Kevrekidis (2013), §4.2](https://arxiv.org/abs/1306.1545), [DOI](https://doi.org/10.1088/1751-8113/46/44/445001). Related [Barry–Hajir–Kevrekidis polynomial approach](https://arxiv.org/abs/1407.7965). The [adjacent Conjecture 4.4 formalization](https://github.com/the-omega-institute/trureturing/blob/ade158c23f4b7e84e7820c21f47b3a61b5e1e036/Problems/barry-kevrekidis-2013-alternating-vortex-polygon-spectrum.md) excludes collinear questions.

## Verified end-to-end proof (December 2)

[Lean CI run 46819385450](https://github.com/vexpaer/justsomepaper/actions/runs/46819385450) at commit `3919d441e1ad87e02074b30b5c6a5206902deb3d` passed both the algebraic and real Mathlib model builds (18,282 jobs in the latter). All 20 real-model audited declarations use only `propext`, `Classical.choice`, `Quot.sound`, including the unconditional actual-coordinate theorems

- `BarryKevrekidis.RealModel.equilibrium_exists`
- `BarryKevrekidis.RealModel.force_antimonotone`
- `BarryKevrekidis.RealModel.uniqueEquilibria_proved`
- `BarryKevrekidis.RealModel.conjecture45_proved`

See [Main.lean](real-lean/Main.lean), [FORMALIZATION.md](FORMALIZATION.md), and [ALTERNATIVE-PROOF.md](ALTERNATIVE-PROOF.md). The latter uses a finite directed-cut and reciprocal-hinge argument rather than the Cauchy determinant differentiation in the original manuscript. The explicit collision barrier and compact minimizer construction are now formalized. The original determinant-based Hessian proof and the physical spectral-inertia identification are paper proofs, not part of the end-to-end 4.5 formalization.

[Release v2.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/barry-kevrekidis-collinear-vortices-v2.0.0) was published successfully with the verified source bundle, original TeX and Python verifier. Earlier v1.0.0 and original artifacts remain available. [Original Drive archive](https://drive.google.com/drive/folders/16ac_WXAIa0EaZTO4Dks7UrW1V2Ih5Tji).

## Conjecture 4.6: complete analytic proof candidate

[ALL-N-SPECTRAL-PROOF.md](ALL-N-SPECTRAL-PROOF.md) is the current complete argument, with a uniform hyperbolic-series comparison establishing the even-N spectral gap greater than 2 exp(-11/16) > 1 for every even N>=4. The earlier odd-N reflection and Gram argument covers all odd N>=3. The full physical linearization has N-2 positive real eigenvalues with negative partners, one imaginary pair, and a double zero. [paper-v3.tex](paper-v3.tex) consolidates both conjectures, corrects the complex-ODE sign, and accurately separates Lean status. The v2.0.0 release predates this mathematical advance; no v3 release or new Lean certification is asserted.

## Historical intermediate spectral work (superseded by the all-N proof)

[ODD-N-SPECTRAL-GAP.md](ODD-N-SPECTRAL-GAP.md) supplies a supplementary paper proof for the exact instability count in Conjecture 4.6 for all odd N, using the positive bipartite Laplacian, a ground-state transform and a strictly positive Cauchy cross-block. It also reduces the even-N obstruction to the second eigenvalue of the reflection-even Hessian. The general even-N case is now addressed by the new all-N proof candidate. The new extension is not Lean verified and has not yet received independent priority or proof review. Its physical Jacobian is derived from Cartesian equations (1)-(2), reconciling the sign convention discrepancy in the printed complex equation (4). The supplement is newer than the v2.0.0 release.

## General confining traps

[GENERAL-CONFINING-POTENTIALS.md](GENERAL-CONFINING-POTENTIALS.md) gives a further mathematical corollary of force antimonotonicity: existence and uniqueness for arbitrary continuously differentiable, strictly convex coercive coordinate potentials, reflection symmetry under reflected potentials, and a global Lipschitz response bound under strong convexity. This supplement is not yet Lean formalized or independently priority-checked.

## Exact finite-range spectral certificates (December 2)

[EVEN-N-EXACT-CERTIFICATES.md](EVEN-N-EXACT-CERTIFICATES.md) and [verify_even_n_exact.py](verify_even_n_exact.py) establish a computer-assisted spectral-gap bound greater than 1.99 for every even N=4,6,...,128. The [untrusted rational witnesses](even-n-certificates.json) are verified using integer residual enclosures and exact Bareiss leading principal minors, with the already verified equilibrium theorem controlling the distance to the true equilibrium. All even N>=130 remain outside this particular finite-range certificate, now superseded for the all-N assertion by the analytic proof candidate. No new Lean spectral claim is made.

## Three-neighbour reduction and extended exact certificates (December 2)

[THREE-NEIGHBOUR-CRITERION.md](THREE-NEIGHBOUR-CRITERION.md) proves a fixed-size local lower bound for the adjacent Cauchy weights and an exact prefix-moment expression for the cut flux. A uniform Local-3 inequality at actual equilibria would close the all-dimensional even-N gap. [verify_even_n_local.py](verify_even_n_local.py) and [new witnesses](even-n-local-130-256.json) certify the weaker bound lambda_3(H)>1.1 for all even N=4,6,...,256 using only exact integer comparisons. The earlier >1.99 bound through N=128 is unchanged. General even N>=258 lies outside these historical certificates; the all-N analytic argument above now covers it. No new Lean spectral proof is claimed.

## Internal proof audit and new Lean work (December 2)

[PROOF-AUDIT.md](PROOF-AUDIT.md) records the internal mathematical review and formalization roadmap. The scalar inequality in the proof and v3 manuscript now uses a simpler exact Taylor comparison. [Spectral.lean](real-lean/Spectral.lean) contains 17 new spectral declarations, all compiled and audited successfully in [CI run 46858833959](https://github.com/vexpaer/justsomepaper/actions/runs/46858833959) at commit `5e148695c6e91989e356f2a83a6287a126ce327f`. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. The physical all-N 4.6 theorem remains unformalized end to end.

## Second-stage spectral formalization (December 2)

[CI run 46862114434](https://github.com/vexpaer/justsomepaper/actions/runs/46862114434), commit `c3c0e7b17ce435991808eb6d62953ebb39b83030`, successfully compiled and audited 18 additional declarations in [SpectralBridge.lean](real-lean/SpectralBridge.lean). All depend only on the standard Lean axioms. This brings the verified spectral declarations to 35 (55 audited real-model declarations including the original 20).

The checked results include the actual reciprocal-force derivative, the actual Hessian quadratic-form nonnegativity for every ordered configuration, the odd exponential and logarithmic series, and boundedness and summability of finite alternating exponential tails. The Hessian PSD proof uses the previously verified force antimonotonicity directly, independently of the Cauchy determinant argument.

Further source work is present in [EvenFold.lean](real-lean/EvenFold.lean), [CutSeries.lean](real-lean/CutSeries.lean), and [CutLoss.lean](real-lean/CutLoss.lean): actual even-coordinate folding, normalized cut series, adjacent equation subtraction and A<2, cross-cut flux and prefix moment, and logarithmic loss B. These 55 further declaration targets are **not yet counted as verified**; earlier CI attempts had elaboration errors, revised versions are in [CI](https://github.com/vexpaer/justsomepaper/actions/runs/46864078237). The actual Cauchy residue weight/flux identification, determinant/SOS comparison H>=G, parity/path spectral gaps, and physical Jacobian inertia/count remain to be formalized. No all-dimensional 4.6 Lean theorem or v3 release is asserted.

## Third-stage spectral formalization (December 2)

[CI 46871628648](https://github.com/vexpaer/justsomepaper/actions/runs/46871628648), commit `7215b1c7aed071ec3cdc357534802a1b6b3ca729`, successfully built the complete CutLoss module and checked all 90 spectral declarations against the standard axiom whitelist (110 total audited declarations including the original 20). A separate full staged audit of all 110 passed in [CI 46872028421](https://github.com/vexpaer/justsomepaper/actions/runs/46872028421). The actual even equilibrium now implies the exact series cut inequality, including the A<2, prefix-moment and logarithmic loss identities, without extra analytic assumptions.

[ResidueCut.lean](real-lean/ResidueCut.lean), [CauchyGram.lean](real-lean/CauchyGram.lean), and [CauchyFractions.lean](real-lean/CauchyFractions.lean) add respectively 8, 8, and 11 new declaration targets. They connect the series bound to the rational residues, prove strict signed Cauchy Gram positivity by a Möbius-coordinate power series, and prove barycentric partial-fraction identities and column orthogonality. These new modules are pending successful full compilation and axiom audit; earlier attempts had local elaboration errors, and revisions are in CI. [DETERMINANT-FREE-SOS.md](DETERMINANT-FREE-SOS.md) supplies a new paper proof of H>=G by matching quadratic-form coefficients, reducing the remaining Cauchy determinant calculus to partial fractions and scalar differentiation. The full all-N Conjecture 4.6 Lean theorem and v3 release remain unfinished.

## Fourth-stage spectral formalization (December 2)

The successful [CI 46874354118](https://github.com/vexpaer/justsomepaper/actions/runs/46874354118) at commit `9c86a58a6e631d569379dd68e0b55fba14156ce8` verified all 137 audited real-model declarations through ResidueCut, CauchyGram and CauchyFractions, including the actual even-equilibrium rational adjacent comparison `actual_even_adjacent_comparison`. The independent audits in [CI 46876209956](https://github.com/vexpaer/justsomepaper/actions/runs/46876209956) verified another 5 Cauchy coefficient lemmas and 5 weighted-path gap lemmas. [CI 46876651649](https://github.com/vexpaer/justsomepaper/actions/runs/46876651649) additionally verified all 9 interlaced-root residue sign/normalization lemmas. Thus **156 distinct real-model declarations are verified across these runs** (20 original plus 136 spectral declarations). The latter two overall workflows failed on other modules, so their successful staged audits do not certify the entire current tree.

The determinant-free approach now eliminates the second derivative entirely: `rowMoment_weighted_sum`, `rowMoment_diagonal`, and `mixedMoment_identity` recover the diagonal and mixed coefficients from the column partial-fraction sum and row/column Gram identities. All three are verified in [CauchyCoefficients.lean](real-lean/CauchyCoefficients.lean).

New source modules under separate CI checks:
- [CauchyOrthogonal.lean](real-lean/CauchyOrthogonal.lean): normalized square and augmented odd Cauchy matrices and row Gram identities (11 new targets);
- [CauchySOS.lean](real-lean/CauchySOS.lean): real-matrix Frobenius identity and scaling/quadratic equality modes (13 targets);
- [CauchyDifference.lean](real-lean/CauchyDifference.lean): determinant-free trace/difference-form expansion (10 targets);
- [CauchyEvenHessian.lean](real-lean/CauchyEvenHessian.lean): even two-charge Hessian comparison with actual interlaced polynomial residues, including `even_interlaced_hessian_lower` (12 targets).

These 46 targets are not counted as verified until their individual audits pass. The workflow now attempts all independent stage builds even after an unrelated failure and still fails overall if any required stage fails. The new square Hessian bridge is not yet connected end-to-end to the actual full-coordinate operator. The odd padded comparison, reflection compressions and actual spectral multiplicity count still need formalization. No `conjecture46_proved` declaration has been verified; no v3 release is claimed.

## Fifth-stage spectral formalization (December 2)

Three further independent audits succeeded: [CauchyOrthogonal, 11 declarations](https://github.com/vexpaer/justsomepaper/actions/runs/46877751460), [CauchySOS, 13 declarations](https://github.com/vexpaer/justsomepaper/actions/runs/46879674089), and [BlockSpectrum, 5 declarations](https://github.com/vexpaer/justsomepaper/actions/runs/46880356991). Together with the preceding 156, this certifies **185 distinct real-model declarations (20 original + 165 spectral)** across the staged audits. These workflows failed overall on unrelated pending modules; the current main branch is not certified by an all-green workflow.

The checked matrix results include the square and augmented odd Cauchy orthogonal transforms, the exact real-matrix Frobenius/skew-square identity, the symmetry of the scaling and even quadratic displacement modes, the block Jacobian characteristic polynomial identity `chi_J(z)=chi_(CB)(z^2)`, and similarity of the squared block to a symmetric matrix given an invertible symmetric square root of I+H. The latter characteristic polynomial identity retains algebraic multiplicities.

This stage added the following source bridges; they are **pending successful build and axiom audit**:
- [CauchyDifference.lean](real-lean/CauchyDifference.lean) and [CauchyEvenHessian.lean](real-lean/CauchyEvenHessian.lean): trace coefficient and even Hessian bridge (22 targets from previous stage);
- [CauchyOddHessian.lean](real-lean/CauchyOddHessian.lean): padded odd Hessian bridge (16 targets);
- [PhysicalCharge.lean](real-lean/PhysicalCharge.lean): explicit even/odd charge index partition of the original Hessian (9 targets);
- [PhysicalCauchy.lean](real-lean/PhysicalCauchy.lean): original-coordinate residue-energy comparison for both parities (2 targets);
- [GapTransfer.lean](real-lean/GapTransfer.lean): spectral-gap transfer between hyperplanes using a known nonpositive eigenmode (5 targets);
- [ActualPath.lean](real-lean/ActualPath.lean): actual equilibrium moment, positive conductances, exact path mode and gap (11 targets);
- [FullResidue.lean](real-lean/FullResidue.lean): identify full ordered-coordinate absolute polynomial residues with the folded rational residue used in the cut bound, and reflection invariance (11 targets);
- [MatrixInertia.lean](real-lean/MatrixInertia.lean): real quadratic-form congruence and Sylvester signature count via Mathlib (6 targets).

There are 82 pending declaration targets at this checkpoint, including 22 inherited from the previous stage. The CI-reported diagonal transpose issue in CauchySOS was fixed and audited. Trace coefficient elaboration and physical signed-interaction symmetry errors were patched in commit `fd9ff621a75cccb8de08437661d9facb940caade`; the hyperplane cross-term simplification error was patched in commit `c284b531f61a5866c57bbe528c1ce9123017c136`. The patched versions are undergoing CI. The local execution environment lacks Lean and cannot reach GitHub directly, so compilation evidence is obtained from GitHub Actions.

Remaining end-to-end dependencies: match the actual full residue energy to the graph Laplacian and its exact modes; prove the reflection compressions and transfer the odd/even gaps to the full Hessian; construct the positive square root and derive the precise signature counts from the actual Hessian gap; assemble the unconditional physical Jacobian characteristic polynomial factorization with N-2 positive squared roots, one negative squared root and one zero squared root. No final `conjecture46_proved` has been verified or asserted. Do not release v3 as fully Lean verified.


## All-N Conjecture 4.6 assembly checkpoint (December 2, 13:30 UTC)

**297 distinct real-model declarations have passed staged axiom audits** (20 from the completed Conjecture 4.5 proof and 277 additional spectral declarations). See [CI run 46889946178](https://github.com/vexpaer/justsomepaper/actions/runs/46889946178) and [CI run 46890462541](https://github.com/vexpaer/justsomepaper/actions/runs/46890462541). The staged audits passed despite the overall jobs failing on later modules. In particular the actual physical Cauchy comparison, residue graph, exact residue modes, matrix inertia and physical characteristic-polynomial factorization are now audited.

The unconditional all-N theorem has now been assembled in source: [Conjecture46.lean](real-lean/Conjecture46.lean), at commit [d9ef85b](https://github.com/vexpaer/justsomepaper/commit/d9ef85bb39cdb04e97cee3160650b0edbc501114). It states that for every equilibrium with N ≥ 3, the physical block Jacobian has characteristic polynomial `∏ i, (X^2 - C (a i))` with exactly N−2 positive, one negative and one zero squared-root parameter, counted with multiplicity. It does not assume the spectral gap as an additional hypothesis. Its proof and the supporting parity modules are **not yet kernel-certified**.

New proof modules: `ResidueGraph`, `ResidueModes`, `FinalInertia`, `PathQuadratic`, `EvenGraphGap`, `ParityGeometry`, `OddGraphGap`, `ParityTransfer`, and `Conjecture46`. The latter seven modules have 63 additional audit targets at this checkpoint. Fixes for the reported path and inertia elaboration errors are committed; their CI and downstream verification are still pending. The final theorem is explicitly included in the CI axiom whitelist audit: [assembly CI](https://github.com/vexpaer/justsomepaper/actions/runs/46892137474).

Status: **assembled proof candidate, verification in progress**, not a completed Lean formalization of 4.6. No v3.0.0 release or final verification claim is made. The formal spectral statement concerns the physical block Jacobian as defined in the real-coordinate model.


## Latest verified checkpoint (December 2, continued)

[CI run 46892757569](https://github.com/vexpaer/justsomepaper/actions/runs/46892757569) passed the five PathQuadratic and four FinalInertia declarations, increasing the verified distinct real-model total to **306**. The overall run failed on EvenGraphGap; three reported elaboration errors were patched in [cc02a90](https://github.com/vexpaer/justsomepaper/commit/cc02a90c435c6f9aaa1225265dd5801c6b09c4c8). Reflection geometry and odd graph compression have been decoupled from that dependency. [CartesianLinearization.lean](real-lean/CartesianLinearization.lean) adds four pending directional-derivative declarations connecting the normalized Cartesian ODE to the block model. This is not yet a verified Fréchet derivative or a verified end-to-end spectral theorem.

The [audit manifest](real-lean/audit-targets.json) preserves all 364 distinct declaration targets from the prior workflow. The [CI driver](real-lean/audit.py) builds in dependency order, audits successfully compiled modules in one Lean session, and requires every target and the full project build to pass. The allowed axioms remain unchanged. The CI caches pinned dependency artifacts, not this project's proof objects. There are **58 pending targets** at this checkpoint; the final `conjecture46_proved` theorem and v3 release remain pending.
