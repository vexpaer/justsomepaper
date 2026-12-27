**Current audit overrides the earlier priority assessment.** The printed field bound fails on an explicit half-period example. See [field audit](FIELD-AUDIT.md). The older searches below document the history of the draft and do not establish mathematical priority.

# Priority and Prior Work — Varying-Moduli Non-Split Semi-Elliptic and Weierstrass $\sigma$ Schanuel Conjectures

- **Status:** The archived transcendental-modulus proof claim is not established. The present source proves separate functional and finite-fiber results with narrower hypotheses.
- **Lean 4 status:** 未形式化 (unformalized; no Lean priority claim).
- **O.W.L. assessment:** `Pending` (awaiting independent O-gate scope, proof, and priority audit under `RATING_POLICY.md` v1.3).

## Primitive horizontal Tate grids (checked 2026-12-18)

The new result is an exact function-field rank statement for one algebraic non-torsion multisection at each torsion order, simultaneously across primitive vertical slopes and all horizontal phases. It uses the [theta logarithmic derivative](https://dlmf.nist.gov/20.5); [Waldschmidt's fixed-lattice comparison](https://arxiv.org/abs/2504.14041) and [Sprang's Poincaré-bundle work](https://arxiv.org/abs/1801.05677) are related prior context. The argument separates rational cyclotomic moments and excludes the raw quasi-period direction by Lambert-series Möbius inversion. No priority is claimed for theta distribution, numerical specialization or the archived field bound.

## Nonprimitive moving Tate slopes (checked 2026-12-18)

[DLMF's Weierstrass Fourier formulas](https://dlmf.nist.gov/23.8) and [Sprang's Kronecker distribution framework](https://doi.org/10.1017/fms.2019.29), Appendix A, supply the classical ingredients. The degree-two relation is an instance of distribution, not a new distribution identity. The present addition tests the entire finite moving character span by a rational residue matrix and proves that choosing a sufficiently high algebraic Legendre multisection preserves that rank. This limited search does not establish global priority or numerical independence.

## Complete functional Tate grid (checked 2026-12-18)

The stationary calculation uses the classical torsion Eisenstein forms and distribution (see [Sprang](https://doi.org/10.1017/fms.2019.29)), the full-level valence bound (via a product over cosets), and Okada's rational independence of primitive cotangents, stated in [Gun–Murty–Rath, Lemma 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C7A2402CD6F68686952B4867253F654D/S0008414X00007021a.pdf/on-a-conjecture-of-chowla-and-milnor.pdf). These classical inputs are not claimed as new. The contribution here is the exact rank in the manuscript's specified moving function-field model, including the stationary block and the horizontal moving pole. This is not a numerical transcendence result or an exhaustive priority claim.

## Historical Literature & Prior-Art Audit (2026-12-13)

1. **Bertolin (`arXiv:2509.08700v3`, June 2026; `arXiv:2604.24128v3`, July 2026; `arXiv:2609.15294v1`, Sept. 2026):** Formulates the Non-Split Semi-Elliptic Schanuel Conjecture (Conjs. 0.2, 0.5, 0.6) and the Weierstrass $\sigma$-Conjecture (Thm. 7.4), computes $\dim \mathcal{G}_{\mathrm{mot}}(M)$ for arbitrary 1-motives, and proves only CM algebraic-invariant cases.
2. **Local $p$-adic periods (`arXiv:2611.25399`, Nov. 19, 2026):** Treats only local $p$-adic periods of 1-motives, not complex transcendental-moduli $\sigma$-values.
3. **OpenAI Math (`Monodromy`, Dec. 11, 2026):** Establishes the general algebraic monodromy principle for periods and treats the exponential $\mathbb{G}_m^s$ case; does not construct the varying-moduli Poincaré biextension connection, non-abelian $\mathrm{SL}_2$-collapse for indefinite $H_\nu$, or Weierstrass $\sigma$ specialization.
4. **Companion manuscripts in this repository:**
   - `papers/non-split-semi-elliptic-schanuel/`: Fixed algebraic invariants $j(E) \in \overline{\mathbb{Q}}$ only (relies on Serre's open-image theorem over number fields).
   - `papers/varying-moduli-elliptic-schanuel/`: Split semi-elliptic case ($H_\nu = 0$, no $\sigma$-functions or non-split biextensions) for $j(E) \notin \overline{\mathbb{Q}}$.
   - **Distinct contribution here:** Removes the $g_2, g_3 \in \overline{\mathbb{Q}}$ restriction in the non-split / Weierstrass $\sigma$ setting via exact varying-moduli Maurer–Cartan cancellation along $d\lambda \neq 0$, $\mathrm{SL}_2$-invariant Lie collapse for arbitrary (including indefinite) symmetric $H_\nu$, non-CM integer subscheme descent over $Y(2)$, and non-isotrivial $2$-adic Kummer openness in $\mathrm{GL}_2 \ltimes U_M$.

## Fixed-curve torsion Serre factors (checked 2026-12-15)

The numerical theorem concerns raw Serre values at a fixed algebraic elliptic point, along a growing scalar orbit of torsion extension parameters. [Bertolin](https://arxiv.org/html/1905.07247) treats torsion extensions in the split motivic formulation, where the toric coordinate is retained. [Sprang](https://doi.org/10.1017/fms.2019.29) gives a general Poincaré-bundle distribution theorem. The present argument uses the completed zeta distribution, [Bogomolov's homotheties](https://www.mathnet.ru/eng/im1843), and [Wüstholz's analytic subgroup theorem](https://annals.math.princeton.edu/1989/129-3/p03) to establish exact multiplicative rank on the specific scalar orbit. It does not assert priority for distribution, torsion splitting or the full Schanuel/period conjecture. The separate algebraic-independence consequence uses the complex Schanuel inequality explicitly.

## Joint CM torsion multiplicative rank (checked 2026-12-15)

This result combines the classical inputs of [Nesterenko, Corollary 4](https://doi.org/10.1070/SM1996v187n09ABEH000158), [Baker](https://doi.org/10.1112/S0025579300003971), and [Wüstholz](https://annals.math.princeton.edu/1989/129-3/p03) with the [CM zero classification of Sebbar–Besrour](https://arxiv.org/abs/2611.14502). No priority is claimed for those inputs or for the general Schanuel conjecture. The theorem's bounded monomial-relation space is distinct from pointwise polynomial independence.

## Raw sigma in a CM isogeny tower (checked 2026-12-15)

Classical ingredients include the good-reduction formal group and height-two criterion (Silverman, Chapters IV–V), the cyclic kernel-sum identity used in isogeny computations, and the previously cited Baker, Wüstholz and Nesterenko results. The proof here combines the conductor-level inertia action and a strict kernel-sum trace defect to obtain unbounded multiplicative rank along one fixed tower. No priority is claimed for those ingredients, an exact polynomial-independence result, or the original Schanuel conjecture.

## Non-CM supersingular extensions (checked 2026-12-15)

The real-number-field existence input is [Elkies (1989)](https://www.numdam.org/item/CM_1989__72_2_165_0/), and the period-ratio input is [Schneider](https://doi.org/10.1007/BF01571618). These and the earlier local formal-group, isogeny and logarithm results are classical. The new scope here is the primitive-point-field inertia argument without CM and the uniform six-relation bound for the raw cyclic-tower sigma family. The theorem does not establish the original numerical Schanuel bound. The exact point-count examples show good supersingular reductions of a non-CM rational model, not that these particular primes avoid the finite auxiliary field exceptions.

## Simultaneous CM/non-CM towers (checked 2026-12-15)

Classical inputs are the same local formal-group, good reduction, and Baker/Wüstholz statements cited above. The additional scope is simultaneous isolation at disjoint supersingular primes without a nonisogeny or base-period-independence assumption, and a bounded deletion statement across all towers. The CM square-root character argument is classical. No claim is made about the unrestricted numerical period field or the general Schanuel conjecture.
`verify_joint_towers.py` checks square-root character orthogonality and illustrates good supersingular reduction at distinct rational primes; it does not certify that these primes meet the proof's additional finite-field-of-definition exclusions.

## Joint unbounded sigma and Serre towers (checked 2026-12-15)

The multiplication trace uses the same classical completed zeta distribution previously cited; the added claim is a single finite deletion budget uniform over growing Serre parameter orders and an explicit disjoint-prime Serre level family. No priority is asserted for the distribution identity, formal-group machinery or logarithm theorems. `verify_unbounded_joint_towers.py` replays the trace and horizontal defect analytically, not Galois theory or the Schanuel conjecture.

## Branching non-CM cyclic quotients

[Serre's adelic open-image theorem](https://wstein.org/sage_summer/bsd_comp/Serre-properties_galoisiennes_des_points_dordre_fini_des_courbes_elliptiques.pdf), the classical isogeny distribution relations, Schneider and Baker are inputs. The additional argument uses the complete permutation filtration by parent depth to separate a full finite-slope set of kernel sums, and then keeps the logarithm coefficient space at dimension six. This improves the preceding single-horizontal-quotient-per-level bound; it does not claim the underlying Galois theorem, elliptic identities, unrestricted Schanuel statement, or globally exhaustive novelty.

### Joint branching Serre and sigma extension (2026-12-15)

The contribution claimed for this subsection is the row-by-row exact Serre rank and its simultaneous use with the sigma values on the same non-CM isogeny branches, with no coprimality between their primes. The Weierstrass Fourier series and division identities, Serre open image, toric/elliptic analytic-subgroup separation and Baker's logarithm theorem remain cited inputs; none is a novelty claim. See also the [classical zeta expansion](https://dlmf.nist.gov/23.8.E2). The finite-slope rank theorem is not a resolution of the manuscript's general non-split Schanuel statement.

### Complete finite-slope trees (2026-12-15)

The added claims are complete-row Serre independence across all depths and a simultaneous terminal-row compression for the sigma exponents. The proof uses the classical Weierstrass Fourier expansion and the same adelic and transcendence inputs as the same-prime theorem; the fiber-shift separation and the resulting rank comparison are the new arguments in this section. Neither claim resolves the general pointwise conjecture. Priority is provisional.

For comparison, Kubert and Lang's [work on modular units and distribution relations](https://doi.org/10.1007/BFb0063941) concerns relations of normalized modular functions. Here the statement instead fixes an algebraic non-CM curve, uses arithmetic Galois separation of Serre exponents at distinct depths, and retains the base exponent triple for the raw sigma comparison.

### Horizontal generators in complete Serre trees (2026-12-15)

The added argument is the simultaneous Serre rank for all finite-slope rows plus a block of order √(p/log p) horizontal generators per depth, using the classical completed zeta expansion and Serre's open image theorem as above. The comparison between local diagonal units and harmonic control of the off-diagonal terms is new to this draft. No priority is asserted for the zeta identities, general logarithm theorems, or independence of normalized modular units. This is a fixed-curve multiplicative theorem with provisional priority.


### Full horizontal terminal rows (2026-12-15)

The cotangent partial fractions, Gauss-sum induction and lower bounds for Dirichlet L-values are classical. For the real-character bound see [Siegel (1935)](https://doi.org/10.4064/aa-1-1-83-86); for nonquadratic characters see [Mossinghoff–Starichkova–Trudgian](https://arxiv.org/abs/2107.09230). The contribution here is the uniform dominance comparison for the completed elliptic zeta row and its Galois use with all finite-slope rows at all depths, allowing full terminal horizontal rank or precise one-child deletion per parent across the levels. Priority remains provisional; the general Schanuel bound is not proved.

### Complete primitive Serre rows (2026-12-15)

The proof uses the classical finite Mackey formula, Dirichlet Gauss sums and the completed-zeta trace (a distribution identity), together with the earlier fixed-curve open-image argument. Related weight-one Eisenstein constructions appear in the [explicit-open-image paper of Zywina, §4.7](https://pi.math.cornell.edu/~zywina/papers/ExplicitOpenImage.pdf) and in the Khuri-Makdisi references in the manuscript. These precedents concern modular forms and classical distribution relations. The addition here is the uniform horizontal/adjacent comparison on every primitive-torsion conductor layer over the regular coefficient field, and its exact fixed-curve multiplicative rank, including the all-depth basis and joint finite-slope sigma bounds. No novelty is claimed for Mackey theory, the distribution identity, or the general analytic-subgroup theorem; priority of the combination remains provisional. This does not solve either general conjecture.

### All cyclic sigma quotients (2026-12-16)

The classical sigma duplication, quasiperiod and Legendre identities (DLMF §§23.2 and 23.10), algebraic quotient formulas, Schneider's period-ratio theorem and Baker's theorem are used as stated. The addition here is the all-line rational exponent comparison, including the non-finite-slope branches, its single common base triple across primes and depths, and the joint comparison with the complete primitive Serre basis. No global priority, algebraic independence, or resolution of the general field conjecture is asserted.


### Exact joint all-cyclic rank (2026-12-16)

The additional step is to apply Baker to a fixed finite logarithm coordinate space *before* varying the primes, then apply the earlier odd and cyclic Galois projections to algebraic coordinate equations. This removes the previously allowed six-direction loss in the non-CM all-cyclic comparison with the complete primitive Serre rows. Baker's linear independence theorem and the open-image theorem are classical; the scope claimed here is this application to the fixed-curve joint family, after a possibly larger finite set of exclusions. The base rank and the original Schanuel-type field bound remain outside the claim.
### Exact rank in prescribed odd-prime tails (2026-12-16)

The new scope is relative multiplicative rank for selected child fibers at fixed odd primes on a non-CM curve, including primes not covered by the earlier full-row large-prime theorem. The proof combines the classical [open-image theorem of Serre](https://wstein.org/sage_summer/bsd_comp/Serre-properties_galoisiennes_des_points_dordre_fini_des_courbes_elliptiques.pdf), Baker coordinates, separation of the congruence characters, and a fixed-prime horizontal pole estimate. No novelty is claimed for those classical theorems individually, for polynomial independence, or for the general period inequality. The finite verifier tests the character and translation computations rather than the arithmetic transcendence claim.

### Full fixed-prime cyclic tails (2026-12-16)

Theorem 2.29 strengthens the preceding selected-chain theorem to every cyclic kernel at sufficiently deep levels of any prescribed odd prime. It does not assume full mod-$p$ Galois image: the new step uses primitive characters of a middle congruence group, the extra diagonal separation at odd depth, and leading pole dominance over all other members of a lifted fiber. The argument uses the same classical Serre, Baker and Schneider inputs and the previously derived cyclic traces. The verifier checks finite identities only. No global priority, polynomial independence, or proof of the original conjecture is asserted.

### Joint Serre and σ tails at prescribed odd primes (2026-12-16)

Theorem 2.30 adds a middle-fiber Serre grid to the full σ tail of Theorem 2.29. Its new steps are the Weil-pairing cyclotomic twist of a completed-zeta Fourier row, separation by last scalar characters, and odd-depth separation of the remaining fibers. It uses the classical Weil pairing, Serre's open image, Baker and Schneider, and the earlier torsion and cyclic identities. No global priority, full small-prime primitive Serre rank, polynomial independence, or proof of the parent conjecture is asserted. The finite verifier checks the group actions and counts only.

### Full-exponent fixed-prime Serre growth (2026-12-16)

Theorem 2.31 uses pointwise-fixed torsion grids under a diagonal Galois element to transport nonvanishing between all central-character extensions of a primitive middle character. It enlarges the selected grid by $p^{m-b_p}$ per middle line, while preserving the exact joint rank with the cyclic sigma tails. The subgroup structure, Weil pairing and Baker theory are classical. The claim is an exact rank for this scalar class, not completeness of the entire primitive row or global priority for the method.

### Dyadic extension of the complete cyclic and selected joint tails (2026-12-16)

Theorems 2.29–2.31 now cover fixed dyadic as well as odd-prime tails. The parity-sensitive issue is the original lattice's half-period representatives, not the local character separation. Using the quotient lattice's own half-period triple and then changing rational quadratic coordinates removes that issue; the last scalar extension uses the cyclic principal subgroup of level at least two. The classical inputs remain Serre's open image, Baker, Schneider, and the Weierstrass duplication and multiplication identities. The extension does not establish the complete dyadic primitive Serre row, polynomial independence, or global priority.

### Complete primitive tails at fixed full-image primes (2026-12-16)

The new argument proves relative rank for every deep layer at fixed primes with full local Galois image. It replaces large-prime dominance by a uniform large-conductor/large-lift split and an exact conductor-p sawtooth–cotangent identity. The [Weierstrass Fourier expansion](https://dlmf.nist.gov/23.8), finite Mackey theory, the Dirichlet L-value estimates, and the analytic subgroup theorem and Baker theory are existing tools. Full image over the larger Baker coordinate field is an extra condition for the joint result, not a consequence of the general principal-congruence theorem. No claim about the remaining field bound or globally exhaustive priority is made.

### Determinant-square odd-prime refinement (2026-12-16)

The additional step is an index-two image descent for this Serre rank calculation, using the finite Mackey decomposition and cyclotomic conjugacy of nilpotent-orbit projectors on rational coefficient vectors. The nilpotent orbit structure and coefficient-field disjointness are standard tools, not priority claims. Scope remains fixed-prime, deep relative multiplicative rank; the general Schanuel-type statement is not proved. No exhaustive priority claim is made.

### Dyadic determinant-square descent (2026-12-16)

The contribution is the exact fixed-prime Serre relative rank under this index-four dyadic image condition, using a depth-dependent abelian congruence kernel and the restricted residue-strip calculation. The finite orbit classification and the Mackey formula are proof tools, not claims of first discovery. The joint result retains the stated larger-field independence hypothesis, and no priority claim about the original Schanuel bound is made.

## Mixed-prime rank scope (2026-12-17)

Theorem 2.35 extends the separate prime-power ranks to multiplicative rank on boxes of mixed cyclic isogeny quotients with fixed prescribed primes. Its classical inputs are the isogeny trace, CRT, the coprime Ramanujan sum, and Serre–Baker–Schneider as cited in the manuscript. The new comparison is the simultaneous primitive Fourier nonvanishing and resulting product rank, not a priority claim on those tools, half-period identities, polynomial independence, or the general conjecture. O.W.L. remains Pending.

### Composite primitive Serre tails

The new box result combines the manuscript's prime-power Mackey layers with a CRT calculation on the completed zeta profile. The crucial alternating factor is the aggregate square-free-conductor sawtooth phase; the prime-power cases alone do not supply it. Classical inputs are the [Weierstrass zeta Fourier series (DLMF §23.8)](https://dlmf.nist.gov/23.8), the finite Gauss-sum/cotangent identity, and the standard distribution relation. The proof establishes a relative multiplicative rank only under independent full local Galois images. No claim is made that algebraic independence, priority against all literature, arbitrary open images, or the main varying-moduli conjecture has been proved.

### Mixed determinant-square phases (2026-12-17)

Theorem 2.38 combines the fixed-prime Mackey calculations and the previous full-image composite calculation. The new step is summing CRT phases with local additive Fourier weights before estimating their modulus. Optional primes still contribute the earlier Euler factor; on a conductor prime the Gauss factor is supplied only by a restricted Fourier test. In the exceptional rational case the needed Galois conjugacy is on coefficient projectors at independent prime-power cyclotomic levels, not on the values or periods. This is an internal rank refinement; no global priority or general algebraic-independence claim. [Finite phase replay](verify_mixed_square_serre.py).

### Smooth-fiber / Tate joint construction (2026-12-17)

The new result is the joint functional independence of the raw and ordered Serre factors on a *single* family of `n` algebraic Legendre multisections, using distinct smooth exponent poles together with a Tate half-period character. Classical ingredients are the Legendre chord law, sigma/zeta quasi-periods and theta products (DLMF 23.8), and separation of distinct meromorphic exponent principal parts. This does not improve or establish fixed-number specialization claims, and does not use a period-orbit lifting assertion at transcendental points. Limited comparison against Waldschmidt's fixed-lattice elliptic-function treatment and existing local Tate results did not find this explicit common-family construction; no global priority is certified.

### Serre factors on the multiples of one moving point (2026-12-17)

[Waldschmidt's fixed-lattice functional independence framework](https://arxiv.org/abs/2504.14041) and [Sprang's Poincaré-bundle description](https://arxiv.org/abs/1801.05677) are related context; the theta addition and product formulas are classical. The new functional statement here uses one algebraic section over varying Legendre moduli, with the Serre parameter varying over the cyclic subgroup of that same section. Its exact finite rank follows from the residue, opposite-parity cusp filtrations, signed Vandermonde moment matrices, and explicit sigma identities. This is not a fixed-fiber theorem and no globally exhaustive priority claim is made.

### Mixed torsion-grid rank (2026-12-18)

The arbitrary-denominator grid result combines an explicit cusp valuation and signed Vandermonde computation with the preceding character formula; it also separates the raw sigma linear direction from all Serre factors by using the exact linear Laurent coefficient and the higher odd moments. The classical theta product and addition formulas are not new. Sprang (arXiv:1801.05677) supplies related Poincaré-bundle context, and Waldschmidt (arXiv:2504.14041) treats fixed-lattice functional independence. This is an exact function-field calculation at the varying Legendre cusp, not a claim about numerical specialization, the pending field inequality, or exhaustive priority.

### Independent directions in moving Tate grids (2026-12-24)

The [new supplement](multidirection-tate-rank/paper.pdf) separates the residues of multiple integral slope vectors by primitive elliptic divisor directions and gives exact joint character ranks after hierarchical Legendre specialization. The former full-grid and exponential-character lemmas are explicit inputs. Elliptic arrangement geometry (Moci–Pagaria–Pismataro–Vargas, 2026), torsion distribution (Sprang), Waldschmidt's functional Schanuel work, and Grabner's quasimodular vectors are credited. The exact rank-ten cusp example is computed from algebraic series, not numeric guessing. No priority claim regarding the classical tools, fixed-modulus arithmetic, or the archived false general inequality.


### Explicit multidirection cutoff
[Scoped supplement](explicit-multidirection-cutoff/PRIORITY.md): the classical pole/zero and valence bounds, and the prior multidirection character theorem, are credited. The new recursive analytic leading-order bounds give explicit multivariable sufficient height and finite Fourier truncation, not prescribed-modulus numerical arithmetic or a general conjecture repair.

December 25: [Three-prime box torsion](three-prime-box-torsion/PRIORITY.md) credits the former line-only result and classical graph/simplicial cohomology. The new theorem is a broader model-specific sharp threshold and common-slope lift; no universal prime-power or arithmetic priority claim.

December 25: [Prime-power two-prime torsion](two-prime-power-box-torsion/PRIORITY.md) distinguishes the classical two-laminar-family TU criterion from the model-specific sharp prime-power threshold and staircase realization of arbitrary Smith torsion. It improves the number of distinct primes from three to two when prime powers are allowed, preserving both former restricted thresholds. No exclusive priority, unrestricted-support or numerical transcendence claim.

December 25: [Sharp two-parameter torsion entropy](two-parameter-torsion-entropy/PRIORITY.md) credits the preceding packed-level theorem, classical graph cycle matrices and Sylvester–Hadamard bounds. New scope is uniform fixed-exponent two-factor CRT incidence maximum-order asymptotics and an unconditional logarithmic level lower bound, not general Schanuel, Tate–Shafarevich or arbitrary torsion realization at fixed primes.

December 25 [Exact Smith-group saturation](cycle-replay-saturation/PRIORITY.md) credits prior two-parameter bound and classical integral graph elimination and Sylvester matrices. New exact nonsingular-square saturation and sharp saturated coefficient; not arbitrary rectangular presentations or numerical transcendence.


December 25 [Cyclic Smith entropy and universal interval](sharp-cyclic-smith-entropy/PRIORITY.md) credits earlier grounded cycles, mixed Hadamard direct sums, sharp total-order upper, and classical integer elimination. New scope is sharp cyclic/maximum exponent/initial interval at fixed depth; no exclusive global priority or numerical claim.


December 25: [Finite abelian group rank entropy](abelian-smith-rank-entropy/PRIORITY.md) credits cyclic interval and total order bounds, and isolates independent reference segmentation.


December 26: [Localized reference rank entropy](localized-reference-rank-entropy/PRIORITY.md) credits prior rank entropy, grounded cycles and Sylvester arithmetic; the new contribution is the one-reference signed interval and localized shared-bank argument. Newman’s simplicial vertex metric distinguished. No numerical conjecture or exhaustive priority claim.


December 26: [Odd-prime saturation](odd-prime-rectangular-saturation/PRIORITY.md) credits Aliev–Averkov–De Loera–Oertel Theorem 1 and previous grounded-cycle replay. Improved sufficient threshold, not optimal minimum-level asymptotics or a new general lattice-sparsity theorem.


December 26: [Prime-primary entropy and near-full rank](prime-primary-smith-entropy/PRIORITY.md) credits Chandler–Sin–Xiang projective incidence Smith factors, prior cycle replay, uniform upper bound and cyclic initial interval. The distinct conclusion is the near-full generator rank with concentrated prime-primary factors at sharp entropy; no unrestricted numerical or exclusive priority claim.

December 26: [Multiscale primary Smith profiles](multiscale-primary-smith-profiles/PRIORITY.md) credits classical projective Smith factors, elementary unit-block elimination and the prior entropy/replay framework; the new result is the exact half-integer feasible profile region and entropy-sharp homocyclic branch, not numerical transcendence or exhaustive priority.

December 26: [Continuous primary tensor profiles](continuous-primary-tensor-profiles/PRIORITY.md) credits standard Kronecker unimodular equivalence, classical incidence Smith factors and existing chain/grid replay; new scope is sharp continuous real-scale feasibility for simultaneous reciprocal-integer prime ranks and composite homocyclicity, not numerical transcendence or exhaustive global priority.

December 26: [Exact finite sliding-window spectra](exact-sliding-window-smith-spectra/PRIORITY.md) credits the earlier corner, classical tensor Smith equivalence and Chandler–Sin–Xiang multiplicities. New integer inverse-path width/parity argument, exact convolution/reflection/extremal factors and unrestricted concentration; no general high-rank high-scale exact homocyclicity, numerical Schanuel or exhaustive priority claim.

December 26: [Mixed-scalar sliding-window forms](mixed-scalar-window-smith/PRIORITY.md) credits classical Smith/tensor equivalence and prior common-scalar window theorem. Distinct contribution is exact inverse-power Smith equivalence via prime-local gap elimination, including arbitrary scalar squares, strict lower centralizer blocks and commuting multipliers; no exhaustive global priority claim.

December 27: [Cubic monomial window Smith forms](cubic-window-smith/PRIORITY.md) credit the classical determinantal-divisor formula, the Noferini–Williams companion-ring theory, and the prior corner/parity results. The new scope is the monomial permutation gauge, exact interval criterion, safe multiplier residues, and one-pair correction at every prime; limited novelty search, no general numerical claim.

December 27: [Full-period sliding-window Smith forms](full-period-window-smith/PRIORITY.md) credit prior all-power orbit decomposition, classical Jacobi complementary minors and Smith theory; distinct new full-period trichotomy, decorated cycle formula and width-eight obstruction. Targeted search, no exhaustive priority or numerical Schanuel claim.


December 28: [Arbitrary-period sliding-window Smith forms](arbitrary-period-window-smith/PRIORITY.md) credits prior orbit reduction, classical companion-ring and weighted determinant theory. New weighted two-jump extraction for all periods, specialization of geometric Smith factors and an actual width-nine counterexample; no exhaustive priority or numerical repair.
