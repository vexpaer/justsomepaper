# Scope and targeted priority review — 2026-12-31

Provisional priority, not a certification of global first publication. The newly supported claims are the arbitrary-dimensional fully product-block-positive inertia law, its decomposable equivalence, local compression retaining both nonzero inertia counts, and bipartite saturation rigidity.

- [Sarbicki (2007/2008)](https://arxiv.org/abs/0711.1936): algebraic-geometric constraints on witness signatures, including negative-space dimension bounds and stronger conditions under assumptions on the kernel. The new argument is on the projected Segre image and handles arbitrary nullity; it does not claim novelty of the ambient maximal-negative bound.
- [Shen–Chen–Zhao (2020)](https://arxiv.org/abs/2007.13041): NPT inertia construction and qubit–qudit classification, explicit question following Lemma 13 whether every witness has at least three positive eigenvalues. The general criterion here includes that answer and substantially more.
- [Feng–Chen–Xu–Shen](https://arxiv.org/abs/2204.09252) and [Liang–Yan–Si–Chen (2024)](https://doi.org/10.1088/1751-8121/ad3056): two-qutrit single-partial-transpose inertia results; the latter excludes (4,1,4) and (3,2,4) for that subclass. These exclusions are not new within that subclass.
- [Chen–Jiang (2024/25)](https://doi.org/10.1088/1402-4896/ad94ae): decomposable witnesses for 2×n and 3×3, explicitly leaves possible nondecomposable inertia (2,3,3) in 2×4. Here that possibility is ruled out for all witnesses by r=3 implying rank ≤4.
- [Feng–Tao–Chen (2025/26)](https://doi.org/10.1142/S0217732325502347): local reduction to 2×2 for the special NPT inertia (1,mn−4,3), m=2,3. This is credited as a close special-case precursor; the present local compression works for all witnesses and all inertias.
- [Johnston (2013)](https://arxiv.org/abs/1305.0257) and [Johnston–Lovitz–Puzzuoli (2019)](https://arxiv.org/abs/1906.04517), Sec. 7: maximal-negative constructions in bipartite and fully product multipartite settings, respectively. Our decomposable realization derives from these prior theorems and spectral PSD adjustments.
- [Song–Chen (2025)](https://arxiv.org/abs/2508.11308): extremal numerical spectral properties, not a full discrete inertia classification.

Targeted searches for general block-positive inertia classifications, positive-eigenvalue bounds, projected Segre varieties and local compression found the above closest results, but no equivalent full law. A contradictory or earlier equivalent source should trigger reassessment. External peer review remains outstanding.


## January 1, 2027: generalized Schmidt-number witness signatures

[New supplement priority review](schmidt-number-inertia-hierarchy/PRIORITY.md). Sarbicki's prior maximum-negative and no-kernel-vector positive bound/diagonal construction, Johnston–Lovitz–Puzzuoli and classical Borel fixed-point theorem explicitly credited. Full arbitrary-nullity tradeoff at every k, rational exact-threshold realizations and fixed-rank projection minimization for invariant tensor cones are new supported claims; no corresponding complete hierarchy was located in targeted search.


[Tensor subspace variety inertia](tucker-subspace-inertia/PRIORITY.md): targeted priority review credits Ye–Lim, Lovitz–Johnston, and Landsberg–Manivel; no equivalent exact coupled-sign budgets found. Provisional only.


[Arbitrary-factor border-rank-two inertia](multipartite-border-rank-two-inertia/PRIORITY.md): credits Michałek–Oeding–Zwiernik, Alexandr–Kileel–Sturmfels, Lovitz–Johnston; no equivalent graph budget and coupled-sign law found in targeted searches. Provisional priority only.


[Border-rank-three minima](multipartite-border-rank-three-inertia/PRIORITY.md): credits the four-qubit secant defect, classic pentad, rank-three normal forms and generic entangled-subspace dimension. No equivalent first two rows or all-ambient witness rank classification found in targeted review. Provisional.

## January 1: border-rank-four minimum and first two rows

[Supplement PDF](multipartite-border-rank-four-inertia/paper.pdf) · [Audit](multipartite-border-rank-four-inertia/AUDIT.md). In arbitrary multipartite dimensions at level four, exact minimum non-PSD rank 25/27/29 or nonexistence; exact first two positive-count rows r=24,25 and complete laws on 3×3×3 and 2×2×2×4. 31,336 exhaustive core ranks, 30,823 box ranks, 323 one-face extensions; upper bounds analytic, including a new K6 double-anchor core. Explicit rational three-qutrit witness. No general higher secants, APPT–AS, numerical spectra, external review or new Lean. Six axes reviewed; provisional O/92 (21/25/18/15/8/5) retained, no new O project.

## January 1: border-rank-five first two rows

[Supplement PDF](multipartite-border-rank-five-inertia/paper.pdf) · [Audit](multipartite-border-rank-five-inertia/AUDIT.md). Universal minimum non-PSD rank 31, attained iff at least five active modes; no rank at most 32 with fewer modes. Exact first two positive rows r=30,31, and general O(k log k) upper construction for unrestricted-format minimum. Two finite fields independently reproduce the full 1,877,977 ordinary-core census; upper ranks analytic. No higher-row or full small-mode minimum classification, APPT–AS, external review or Lean. Six axes reviewed, O/92 provisional retained.

## January 1: superlinear asymptotic minimum rank

[Supplement PDF](asymptotic-minimum-rank/paper.pdf) · [Audit](asymptotic-minimum-rank/AUDIT.md). Superlinear universal minimum-rank lower bound: liminf R_k (ln ln k)^2/(k ln k) ≥ 1/2, valid across arbitrary tensor formats and factor counts, with explicit bound R_k>k ln k/[32(ln ln k)^2] for k≥exp(64). Together with prior O(k log k) upper construction this narrows the gap to two iterated logarithms. Uses the Borel coordinate-ideal criterion, low-incidence peeling, downward-family entropy bound and probabilistic product-coordinate tangent covering. 167 exact downset incidence checks, 15,030 finite cover inequalities and eight exact large-k certificates. No general exact asymptotic, numerical spectrum, APPT–AS, Lean or external review. O/92 provisional retained.

## January 1: exact unrestricted minimum at border rank six

[Supplement PDF](multipartite-border-rank-six-minimum/paper.pdf) · [Audit](multipartite-border-rank-six-minimum/AUDIT.md). Universal exact minimum non-PSD witness rank at border rank six is 43, necessarily one negative and 42 positive eigenvalues at minimum. Greedy basis deletion with arbitrary terminal chart, previous R4=25/R5=31 and graph rank reduce to six/seven category vertices. Independent exact primes 1000003 and 1000033 both certify 144,505 labeled six-cube ideals and 2,715,560 canonical seven-vertex minimal-incidence families, totaling 5,720,130 exact full-row-rank certificates. Analytic parameter-count upper construction; new hybrid recurrence bootstraps exact level six and known binary Segre generic rank for all higher levels, not exact higher minima. No Lean, APPT–AS, full numerical spectra or external review. Six axes reviewed, provisional O/92 retained.

## January 1: exact minima and first inertia rows at border ranks seven through nine

[Supplement PDF](multipartite-border-rank-seven-nine-minima/paper.pdf) · [Audit](multipartite-border-rank-seven-nine-minima/AUDIT.md). Exact unrestricted minimum ranks R7=50, R8=57, R9=64; exact minimum positive rows r=49,56,63 with maximal negative counts 15,8,1 respectively, all attainable iff at least six nontrivial factors. Level-ten minimum narrowed to 75≤R10≤81 via four greedy bases and Boolean hyperplane obstruction. Analytic proof using prior R6 certificate and CGG; no Lean or external review. Provisional O/92 retained after six-axis review.

## January 1: complete unrestricted border-rank-eight inertia envelope

[Supplement PDF](multipartite-border-rank-eight-envelope/paper.pdf) · [Audit](multipartite-border-rank-eight-envelope/AUDIT.md). January 1, 2027: Complete unrestricted border-rank-eight inertia envelope: Q8(r)=2^d−8(d+1) for r=8(d+1)+s, d≥6, 0≤s≤7, zero below r56; all intermediate counts, sharp ambient truncation with ≥d active factors and necessity for attaining the unrestricted maximum. Two-sided tangent/evaluation splitting (Abo–Ottaviani–Peterson credited), four exceptional eight-vertex tuples, 8,695,073 rank-certified branches and 168,599 direct rank tests with clean exact replay; entropy induction all rows. No exact all-budget smaller-factor law, numerical spectra, external review or Lean claim. Six axes reviewed, provisional O/92 retained.

## January 1: first six border-rank-nine inertia rows

[Supplement PDF](multipartite-border-rank-nine-first-six-rows/paper.pdf) · [Audit](multipartite-border-rank-nine-first-six-rows/AUDIT.md). Exact Q9(r)=1 at r=63–68, attainable iff at least six active factors and N≥r+1; zero below r63. Five newly closed rows, recursive incidence bounds, nine exceptional tuples, 31,191,821 two-field certified branches, 134,658 direct rank certificates and fourteen incidence exclusions; fresh independent core replay also passed. No claim for r≥69, full level-nine envelope, numerical spectra, external review or Lean. Provisional O/92 retained after six-axis review.

## January 1: complete unrestricted border-rank-nine inertia envelope

[Supplement PDF](multipartite-border-rank-nine-envelope/paper.pdf) · [Audit](multipartite-border-rank-nine-envelope/AUDIT.md). Exact Q9(r)=2^d−9(d+1), r=9(d+1)+s, d≥6, 0≤s≤8; zero below r63. All intermediate counts and sharp ambient truncation for ≥d active factors. Recursive strengthened incidence and exact finite rank inputs close all nine initial unrestricted rows, then entropy induction covers every later band. Six nontrivial factors necessary through r69, but not claimed at all later budgets. 179,122,691 new certified branches and 12,250 direct ranks in two fields; no Lean or external review. Provisional O/92 retained.

## January 1: complete border-rank-nine physical-factor threshold

[Supplement PDF](multipartite-border-rank-nine-factor-threshold/paper.pdf) · [Audit](multipartite-border-rank-nine-factor-threshold/AUDIT.md). January 1, 2027: Exact physical-factor threshold for the full border-rank-nine envelope. At r=9(d+1)+s, d≥6 and 0≤s<9, provided N≥r+Q9(r), attainment of Q9(r)=2^d−9(d+1) is possible iff at least d physical factors are nontrivial. The last first-band rows r70/71 are closed: six factors necessary and sufficient with sufficient ambient dimension. Nine residual compatible ideals settled via a three-dimensional polynomial interpolation kernel, common-factor and support-product obstruction (33 domain types, 20,880 exact two-field checks) and exact compatible-domain rank certificates. Prior higher-band factor gap supplies necessity. No exact later smaller-format maximum, numerical spectra, Lean or external review. O/92 retained.

## January 1: exact border-rank-ten minimum

[Supplement PDF](multipartite-border-rank-ten-minimum/paper.pdf) · [Audit](multipartite-border-rank-ten-minimum/AUDIT.md). January 1, 2027: Exact unrestricted minimum non-PSD witness rank at multipartite border rank ten is R10=81, closing prior 75≤R10≤81. Minimum positive inertia 80, with one negative attained at total rank81. All 21 residual larger-vertex cases are closed by the partial-jet factor obstruction and graph inequality; seven-category size80 ideal dominance fully certified in two fields, 23,676,502 rank-certified branches, 27 direct exact rescues, 8,100 high-vertex factor checks and 4,004 independent projected/direct rank comparisons. No exact general first positive-count row beyond the minimum, smaller-format classification, numerical spectra, Lean or external review. Provisional O/92 retained.

## January 2: complete border-rank-ten first inertia row

[Supplement PDF](multipartite-border-rank-ten-first-row/paper.pdf) · [Audit](multipartite-border-rank-ten-first-row/AUDIT.md). January 2, 2027: Complete first positive-count row at border rank ten. For r=80, N≥80, maximum negative multiplicity is 0 with at most five nontrivial factors, 16 with six and 48 with at least seven; every smaller count attainable. All size81 ideals with ≥8 occupied categories are dominant by exact 18-tuple closure (6,462 factor checks, 3,710 rank-certified link branches, 124 explicit support exceptions excluded analytically, 157,572 direct incremental/rollback rank checks). Higher rows, numerical spectra, Lean and external review remain open. Provisional O/92 retained after evidence review.

## January 2: complete unrestricted border-rank-ten through twelve envelopes

[Supplement PDF](multipartite-border-rank-ten-twelve-envelope/paper.pdf) · [Audit](multipartite-border-rank-ten-twelve-envelope/AUDIT.md). January 2, 2027: Complete unrestricted border-rank-ten through twelve envelopes, Q_k(r)=2^d−k(d+1) at r=k(d+1)+s, d≥7, 0≤s<k, zero below r=8k. All intermediate counts and sharp ambient truncation with ≥d active factors; full maximum iff ≥d with sufficient ambient dimension. Quantitative smaller-factor gaps. Exact minima R11=89, R12=97, R13=105, R14=113, R15=121, and exact first positive rows in every format through rank fifteen: at r=8k, q maxima 0, max(0,96−8k),128−8k for ≤5,6,≥7 active factors. Hamming tangent cover and first-vertex bound yield 130≤R16≤145. Exact initial-band incidence, 20 rank-twelve tuple closures via graph ranks and tangent-relation perturbation, two-field finite three-jet replay. No exact higher-row restricted-format envelope, level13+ unrestricted envelope, numerical spectra, Lean or external review. O/92 retained.

## January 2: complete unrestricted border-rank-thirteen inertia envelope

[Supplement PDF](multipartite-border-rank-thirteen-envelope/paper.pdf) · [Audit](multipartite-border-rank-thirteen-envelope/AUDIT.md). January 2, 2027: Complete level-13 unrestricted envelope Q13(r)=2^d−13(d+1) at r=13(d+1)+s, d≥7, 0≤s≤12; zero below r104. Every intermediate count and sharp ambient truncation with ≥d active factors; full attainment iff ≥d when ambient dimension permits. Fewer than d factors lose at least ceil((2^d−24(d+1))/(d+2)) negatives in d≥8 bands. All 38 unrestricted and 42 restricted initial tuples resolved: rank-three seven-vertex certificates, new four-sample tangent-relation separation (even kernel dimension 11), and two-link 5+4+4 interpolation. 48 exact runs, 63,030 rank-certified branches, 2,058 independent direct rank checks. No exact level14+ entire envelope, smaller-format higher rows, Lean or external review. Six axes reviewed; provisional O/92 retained.

## January 2: complete unrestricted border-rank-fourteen envelope

[Supplement PDF](multipartite-border-rank-fourteen-envelope/paper.pdf) · [Audit](multipartite-border-rank-fourteen-envelope/AUDIT.md). January 2, 2027: Complete unrestricted border-rank-fourteen envelope Q14(r)=2^d−14(d+1) at r=14(d+1)+s, d≥7, 0≤s≤13; zero below r112. Every intermediate count, sharp ambient truncation and exact physical-factor threshold. For d≥8, fewer than d factors force loss at least ceil((2^d−26(d+1))/(d+2)). Clean recursive incidence closes all but 58/65 initial tuples, then partial-rank tangent recovery with one/two extra variables and flexible three-layer corner interpolation close all. 74 runs across both primes, 919,666 rank-certified branches, 29,706 independent direct rank checks. No exact rank15+ complete envelope, smaller-format higher rows, Lean, or external review. Six axes reviewed; provisional O/92 retained.

## January 2: complete unrestricted border-rank-fifteen envelope

[Supplement PDF](multipartite-border-rank-fifteen-envelope/paper.pdf) · [Audit](multipartite-border-rank-fifteen-envelope/AUDIT.md). January 2, 2027: Complete unrestricted border-rank-fifteen envelope Q15(r)=2^d−15(d+1) at r=15(d+1)+s, d≥7, 0≤s≤14; zero below r120. All intermediate counts, sharp ambient truncation and exact physical-factor threshold; for d≥8, fewer than d factors force loss at least ceil((2^d−28(d+1))/(d+2)). Clean incidence ledger closes 144 unrestricted and 157 restricted initial residual tuples using colored dual-deletion partial jets, tangent-relation recovery, corner interpolation and the analytic six-jet sublemma. 48 exact runs; 100,052,067 certified branches, ten opposite-prime rescues and 10,875 independent direct rank comparisons. Complete unrestricted envelopes now extend through k15; no complete k16+ envelope, smaller-format higher rows, Lean or external review. Parent provisional O/92 retained.

## January 2: rank-sixteen minimum lower bound

[Paper](multipartite-border-rank-sixteen-minimum/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/AUDIT.md). January 2, 2027: Rank sixteen: all coordinate projections of size at most 136 are dominant, strengthening the unrestricted minimum non-PSD witness rank from 130≤R16≤145 to 137≤R16≤145. At least 136 positive eigenvalues required for any negative eigenvalue. Exact smaller-size deletion induction, opposite-side infinity lifts including an isolated-variable kernel perturbation, and a 102-column mixed zero-lift certificate close all 22 residuals through size136. Two-prime 10,755,583 rank-certified branches and 2,404 sparse independent direct rank checks, structural exceptions analytically handled. No exact R16, full sixteen-level envelope, arbitrary-level theorem, Lean or external review. Parent O/92 provisional retained.


## Rank sixteen: universal dominance through 141 (January 2, 2027)

[Supplement PDF](multipartite-border-rank-sixteen-minimum/through-141/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/through-141/AUDIT.md). January 2, 2027: Universal sixteen-jet dominance through size 141. All 90 residual tuples closed, including the final six eight-variable complete-pair cases (minimum incidences 38,39,40,45,46,47); 1,727,676 initial section profiles, overlapping four-coordinate fixed points and exact global type consistency, 7,828,353 six-variable ideals with 16,412 keyed degree multisets reproduced independently by nested five-variable folding. Four simultaneous link/deletion degree tests leave only 8 and 11 type multisets at t45 and t47; exact global face-vector and row moment consistency excludes all. Universal minimum non-PSD witness rank strengthens to 142≤R16≤145, at least 141 positive eigenvalues required. Full fresh archive replay passed. Exact R16 and complete level-sixteen envelope remain open; no Lean or external review. Originality remains provisional; parent six-axis O/92 (21/25/18/15/8/5) retained without separate O entry.


## Rank sixteen: residual size-142 dominance (January 2, 2027)

[Supplement PDF](multipartite-border-rank-sixteen-minimum/residual-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/residual-142/AUDIT.md). January 2, 2027: size-142 residual ledger 84/111 certified, 27 open. 31 inherited; 8 direct six-link charts, 18 higher-variable absent-direction and 7 net/pencil recoveries, 3 near-balanced seven-link partial charts, and 17 complete-pair/triple tuples. New exact dual-mask reconstruction at t33 gives 2,462 compatible representative ranks, two reverse checks, no failures; at t40 the sole global shape has no compatible actual pair. Both missing-pair subcases t46/47 with b7 closed by 74,906 and 76 exact representative checks, eight and one direct reverse comparisons. Fresh extracted core replay and independent nested-link replay passed. Universal 142≤R16≤145 unchanged; no exact minimum, entire level-sixteen envelope, Lean or external review. Parent O/92 retained.

## Rank sixteen: three further size-142 closures (January 2, 2027)

[Supplement PDF](multipartite-border-rank-sixteen-minimum/dual-mask-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/dual-mask-142/AUDIT.md). January 2, 2027: three further full size-142 tuples at t41, t43 and t54 (v8,b7) are closed; cumulative 87/111, 24 remain. t41 37 global choices, zero actual joins; t43 120 direct ranks; t54 missing-triple 199,790 actual representative ranks, full-triple 74,935 F256 ranks without fallback. Additional complete-three-face t52 subcase closed by dual-nullspace identity and stabilizer canonicalization: 22,622,970 representative ranks, 3,285,042 orbit-equivalent pairs and 11,047 independent cross-checks, no failures. Missing-triple t52 not closed here. Universal 142≤R16≤145 unchanged, no exact minimum or entire envelope, provisional parent O/92 unchanged; no Lean/external review.

[Supplement PDF](multipartite-border-rank-sixteen-minimum/hierarchical-five-link-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/hierarchical-five-link-142/AUDIT.md). January 2, 2027: the full size-142 minimum-incidence 32, nine-variable, five-link tuple is closed; cumulative 88/111, 23 remain. Hierarchical partial-jet certificates cover 71,513 canonical profiles and 30,646,547 distinguished-base refinements; exact degree compatibility leaves one type multiset and six labelled full-rank Jacobians, each independently full over GF(256) and prime 1000003. Universal 142≤R16≤145 unchanged; O/92 provisional retained, no full level-sixteen envelope, Lean or external review.

## Five size-142 six-link tuples

[Paper](multipartite-border-rank-sixteen-minimum/two-target-six-link-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/two-target-six-link-142/AUDIT.md). January 2, 2027: five complete size-142 eight-variable, six-active-link tuples at t=28,29,30,33,34, raising the ledger to 96/111, fifteen remain. The nonedge split I=C⊔xB⊔yL gives 46 size profiles: 23 single-target and 23 simultaneous dual-target. Independent per-point scales remove nested source/target cancellation; exact source/target pairing at two seeds gives 2,609,181 pair checks and 3,956,603,238 candidate triple checks, no unresolved compatible shapes. GF256 rank curves independently regenerated; all profile IDs covered, 522 independent single-target prime full-chart checks and 1,656 joint charts (276 sampled shapes). Universal 142≤R16≤145 and provisional O/92 unchanged; no exact minimum, Lean or external review.

## Two further six-link tuples

[Paper](multipartite-border-rank-sixteen-minimum/quotient-two-target-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/quotient-two-target-142/AUDIT.md). January 2, 2027: two further complete size-142 eight-variable six-link tuples t31 and t35, 98/111 complete and thirteen remain. Exact incremental target row relations, normalized-line indexing and quotient rank via the annihilator of the second projected row space certify all 20 profiles, 1,801,196 single and 3,463,906,425 joint candidate checks. 216 independent full single charts and 864 independent joint chart checks (144 sampled shapes, at least one full chart per shape). Universal 142≤R16≤145 and provisional O/92 unchanged; no Lean, external review or exact minimum.

## Two additional six-link tuples (t=36,41)

[Paper](multipartite-border-rank-sixteen-minimum/separated-point-two-target-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/separated-point-two-target-142/AUDIT.md). January 2, 2027: two additional complete size-142 eight-variable six-link tuples t36 and t41, 100/111 complete and eleven remain. Exact incremental and quotient rank with independent separated-point certification of profile (36,53,53); all 22 profiles, 7,360,236 single and 13,687,073,752 joint candidate checks. 300 independent full single charts and 864 independent joint chart checks (144 sampled shapes). Universal 142≤R16≤145 and provisional O/92 unchanged; no Lean, external review or exact minimum.

## Completion of the six-link family (t=37,42,43)

[Paper](multipartite-border-rank-sixteen-minimum/exterior-power-six-link-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/exterior-power-six-link-142/AUDIT.md). January 2, 2027: all remaining size-142 eight-variable six-link tuples t37,42,43 are closed. Full ledger 103/111, eight remain. Exact exterior-power universal pairing dimension test and source/target stabilizer orbit reduction settle 28 profiles, 12,391,175 single and 11,899,043,024 joint candidate checks; 239 source orbits independently audited, 73,650 determinant coordinates, 7,470 dimension-criterion comparisons, and 390+1,080 direct independent-prime chart checks. All six-link tuples closed. Universal 142≤R16≤145, parent provisional O/92 retained; no exact minimum, Lean or external review.

## Nine-variable six-link dominance (t=33)

[Paper](multipartite-border-rank-sixteen-minimum/nine-variable-six-link-142/paper.pdf) · [Audit](multipartite-border-rank-sixteen-minimum/nine-variable-six-link-142/AUDIT.md). January 2, 2027: remaining nine-variable six-link tuple (t,v,b)=(33,9,6) closed. All 1,906 profiles: 1,676 hierarchy, 226 distinguished-direction rank and exact degree compatibility, four direct. 10,309,428 incidence types, 5,396,992 search nodes, 40,422 exact full source partial-jet charts in each of two independent primes. 104/111 full size-142 tuples, seven remain. Universal 142≤R16≤145 and provisional O/92 unchanged; no exact minimum, Lean or external review.
