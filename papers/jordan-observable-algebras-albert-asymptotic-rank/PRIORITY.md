# Mathematical scope and closest references

Updated 2026-12-15. The 2026-12-15 strengthening consists of the full-coordinate traceless block restriction, the forced-fiber five-grade lower bound, and the exact subrank of explicit torus restrictions (and, by the later triality argument, of the whole Cartan cubic, but not the whole traceless Albert cubic). Classical Jordan models, their weight decompositions, and the general tight-support entropy theorem are not claimed as new. The Cartan and Albert numerical bounds are unchanged from the earlier repository version.

- [Strassen's tight-support theorem as stated and proved in modern form](https://arxiv.org/abs/1709.07851): used for uniform marginals and type lifting. The new distributions are for the specific retained Jordan weights.
- [OpenAI's Euclidean geometry of the asymptotic spectrum](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) and [Zhou's spectral geometry](https://arxiv.org/html/2611.38525v3): source for pair-label values and the spectral framework. The current classical lower bounds do not assert that the full Jordan tensors have tight scalar support.
- [Tomar, *Euclidean prices for tensors and graphs*, v5](https://hexagonmath.org/2612.00226v5): the balanced small-Coppersmith–Winograd/Dicke separations are prior work; the comparison is not a global originality claim.

The finite certificates test 173 strict thresholds using exact integer/rational arithmetic, 18,252 support/orbit identities, and 384 exact grade-block identities. The earlier nested exceptional witnesses were independently replayed with the existing script. No Lean or new release/deposit is attached.

Later audit: [Baez's octonions survey](https://math.ucr.edu/home/baez/octonions/octonions.pdf) and [Dray/Manogue's explicit E6 triality model](https://www.emis.de/journals/CMUC/pdf/cmuc1002/dray.pdf) give the triality structure. The added torus and uniform marginal calculation make the 27-site support tight explicitly; the exact rank is still unknown. The new exact script checks 112 full-dimension comparisons and 198/264 supported triples in the Cartan/traceless Albert uniform-marginal models. No claim that this is the first counterexample to the tight tensor conjecture.

## All-power stabilizer and grading audit

- [Garibaldi–Guralnick, Table B](https://arxiv.org/abs/1309.6611) already controls the common-leg cubic stabilizer in the 26-dimensional module. [Conner–Gesmundo–Landsberg–Ventura–Wang, §2](https://arxiv.org/abs/1811.05511) identify tightness with regular semisimple local stabilizers. The new argument here addresses independent leg actions, grouped powers and full-subrank tight degenerations, rather than claiming the one-copy common-leg stabilizer as new. Standard tensor scaling and Kempf–Ness are credited to [Bürgisser et al.](https://doi.org/10.4230/LIPIcs.ITCS.2018.24).
- [Draper Fontanals and Martín González](https://arxiv.org/abs/math/0703840) give the finite Albert grading. The full 650-triple support of the traceless cubic in the Pauli realization is verified here, and the coordinate restriction bound follows by applying the standard [tri-colored sum-free polynomial method](https://arxiv.org/abs/1607.00047). It is not an upper bound on ordinary subrank.
- The stabilizer check computes nullities 1, 52 and 54 over both 101 and 1009, the lower-dimensional symmetry actions supplying the characteristic-zero reverse bounds. The Pauli check evaluates all 17,576 ordered triples independently over fields of size 7 and 13. No global novelty claim for these particular combinations is made.

## The three rank-four identifications and classical stabilizers

The new uniform block calculation gives the trace cube as a three-by-three Jordan norm plus a quadratic form in the remaining column with the three-by-three matrix as its coefficient. Classical matrix identifications are not asserted to be first: see [Bradlow–Schaposnik, §4.2](https://doi.org/10.1186/s40687-016-0062-0) for determinant/Pfaffian relations in the low-rank isogeny and [Ferrara–Gimon–Kallosh, eq. (3.21)](https://arxiv.org/abs/hep-th/0606211) for the 27-dimensional Cartan cubic written as a symplectic trace. The determinant/alternating-volume and Pfaffian/exterior-multiplication rank bounds come from the earlier exterior-multiplication repository preprint, Theorem 3.1, and the Cartan bound is the existing result in this manuscript. The scope here is the explicit coordinate transport, the resulting Jordan subrank and rank statements, and the classical common-leg and grouped-power stabilizer classification. The new exact verification runs 165, 680 and 3,654 coefficient-determining evaluations; compare the earlier triality and stabilizer checks separately.

## The middle-grade improvement

The new bound uses the previously omitted (-2,0,2) block, proves exact mixed-trace asymptotic subrank even after deleting the diagonal in its arbitrary-matrix leg, and controls the full marginal fiber rather than chosen joint samples. It reuses the earlier rank-four Jordan and pair-label spectral bounds; neither those bounds nor general type lifting are a new claim here. The resulting real size-eleven super-flattening bound and sharpened size-twelve bound are relative to the preceding repository proof; this earlier certificate did not cover real sizes 3 or 5–10. The verifier checks exact support, weights and rational powers at both endpoints of each fiber.

## December 16: real size ten and the mixed-trace gap

The new grade-zero degeneration keeps both the traceless complex size-four Pfaffian block and an independent two-variable small Coppersmith–Winograd block. The Pfaffian estimate is rederived on the same balanced spectral point using the 3+3 exterior split; the earlier exterior-multiplication work and Tomar's bound for the Dicke tensor are prior ingredients, not new results. For the grade-two mixed trace block, the 3+1 split and full one-dimensional marginal fiber give spectral value **>10.30** versus exact asymptotic subrank **10**. Those auxiliary estimates certify real traceless size ten **>54.55>54** and sharpen sizes eleven and twelve to **>67.88** and **>81.40**. No assertion that size ten exceeds its full dimension 55, no exact rank claim, and no exhaustive priority claim. The new verifier checks the basis contractions, degeneration, and strict rational entropy endpoints.

## Uniform mixed trace extension

The two endpoints of the uniform seven-block marginal fiber give a rank–subrank separation for every mixed trace size a≥4; the size-five endpoint uses an independent rational witness. The matrix multiplication exponent and the upper and lower restrictions use ordinary block matrix contractions, not a new matrix multiplication lower bound. The larger-local-dimension threshold a≥308 is for the mixed trace family; it does not improve or replace the size-ten Jordan statement above. The exact rank is not determined.

## Exterior mixed trace and quaternionic sizes five and six

The exterior-product spectral bounds, cross-product identity in dimension three, and classical tight-support and matrix multiplication ingredients are prior components. The new calculation uses the full seven-grade marginal fiber for a uniform skew mixed-trace separation, then uses the exterior grade-two block with trace-compensated corners in the quaternionic Jordan tensor. It improves the quaternionic size-five and size-six certificates, not an exact rank, Lean verification, or an exhaustive priority claim.

## Smaller classical formats

The trace-compensated size-three complex refinement and the hyperbolic middle-space calculation use the manuscript’s existing spectral point and tight block lemma. The result improves certified lower bounds, not the finite-size separation range. The size-two symmetric mixed trace calculation closes the missing subrank case with an additional diagonal line; it does not extend the off-diagonal-only assertion. [The primary Euclidean tensor geometry paper](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) and standard tight-support extraction remain prior ingredients; exact ranks, unrestricted novelty and Lean verification are not claimed.

## Nested three-part lift for both mixed trace tensors

The preceding single-corner argument gave largest-flattening separation at a≥308. The new certificate uses a three-part tight decomposition with all-distinct and repeated-index blocks and separately derives the shared product bound with a nested three-part split. It controls the entire fiber via occurrence counts and diagonal grades, and lowers the threshold to a≥78 for both signs (>6098 versus 6084 at size 78). Standard tight-support lifting, matrix multiplication pair labels, and the symmetric/exterior product models are prior ingredients; this is a quantitative improvement, not a claim about exact rank or exhaustive global priority.

## Mixed-trace all-power stabilizers and degeneration scope

The matrix-rank stratification of form-leg slices isolates the Veronese or Grassmannian; their projective automorphisms are classical (in the exterior case, Chow 1949). The new tensor-specific input is to use the zero-product relation to force the two congruences to be inverse transposes, then exploit the repeated eigenvalues in the matrix leg. The tensor-product stabilizer criterion and standard tensor scaling are credited separately. The computation covers all positive powers of both indicated families and excludes semistable tight degenerations in the original unequal format, not arbitrary tight degenerations or new rank bounds. The finite audit checks characteristic-zero upper bounds via modular nullities and independently verifies marginal whitening by rational arithmetic. No exhaustive priority or Lean claim.

## Full mixed-trace symmetry and orbit rigidity

The underlying classification of diagram automorphisms and the exterior-square volume pairing are classical. The new calculation turns the full tensor stabilizer into a normalizer of its derived Lie algebra, identifies which diagram automorphisms survive on the form leg, and supplies the explicit Hodge involution on all three legs in the sole skew size-four case. The full component group and factor-multiset orbit invariant use the previous Lie-algebra and whitening results. The same-format example separates two polystable orbits of equal exact subrank; it does not compare their exact ranks, imply an obstruction to all smaller-format restrictions, or claim exhaustive global priority.

## Hybrid-product factor classification and antichains

The norm isometry group for the Cartan cubic is classical [Springer–Veldkamp, Theorem 7.3.2](https://doi.org/10.1007/978-3-662-12622-6); the projective automorphism theorem for the Pfaffian singular Grassmannian is [Chow 1949](https://doi.org/10.2307/1969351); the traceless 26-dimensional common-leg group and the other classical normalizer inputs are credited above. The ordinary polarized determinant factorization into two alternating volume tensors is explicit here and is not claimed new. The added result is the hybrid independent-leg component and orbit classification, using the expanded multiset after splitting the determinant, and the application to growing same-subrank antichains with a uniform rank gap and a restricted same-format catalyst exclusion. The spectral estimates used for determinant and Cartan are the existing estimates, not new one-copy rank values. The audit independently checks every determinant coefficient in the matrix-unit basis, twelve modular stabilizer/centroid nullities, and integer format and exponent checks. No exhaustive priority, Lean, exact-rank or unrestricted catalysis claim.

## Arbitrary concise catalysts

The new step is the centroid-amplified grouped Lie algebra and its semisimple quotient. The tensor then detects unequal Cartan multiplicities even when the catalyst has nonscalar or nilpotent centroid. The passage from critical representatives to closed special-linear orbits uses standard Kempf–Ness, as above; see also [Gour–Kraus–Wallach, Appendix A](https://arxiv.org/abs/1609.01327). No claim of general tensor cancellation or an obstruction to proper degeneration with a nonpolystable catalyst.

## Same-format obstruction even with unstable catalysts

[Kempf’s optimal-parabolic theorem](https://annals.math.princeton.edu/1978/108-2/p04) and the shifted GIT description of an optimal leading space ([Hoskins, Prop. 2.18 and projective references](https://doi.org/10.1093/qmath/hat046)) are standard prior inputs. The new combination uses irreducible leg stabilizers to lift the optimal filtration directly from an arbitrary common catalyst, then transfers the orbit-closure comparison to equivalence with the same polystable representative for the shifted action. The centroid Lie obstruction applies to this replacement whether or not it is ordinarily polystable. This proves the stated antichain obstruction even with unstable common catalysts at equal powers and in the same format; it is not a general cancellation theorem, smaller-format restriction bound, exact-rank or Lean result.

### Critical factors and centroid-profile catalysis obstruction (2026-12-17)

The new optimality argument uses Kempf's adapted parabolic and shifted Kempf–Ness (both prior), but no irreducible stabilizer hypothesis on the critical factor. The upper bound is the moment expectation at a common shifted representative, transported back by the closed weighted-flag incidence. The centroid algebra multiplies on concise products; coding its block dimensions in a polynomial ring gives exact cancellation of this invariant, not cancellation of tensor equivalence itself. This yields a superpolynomial block-profile antichain at dimension 9^k and a GHZ-padded unequal-copy obstruction. No exact rank, global priority guarantee, or Lean.

### Exact exchange of different semistable auxiliaries (2026-12-17)

[Catalysis for multipartite stochastic transformations](https://arxiv.org/abs/1003.3059) and [partial degeneration and aided rank](https://arxiv.org/abs/2212.14095) are related settings; we do not claim to replace their methods. Here the constrained exact same-format problem allows replacing the auxiliary by another of the same format. The new contribution is integral, leg-wise profile divisibility after taking the semistable quotient, and an Eisenstein subfamily giving the matching local cost even for unequal GHZ-padded powers. No claim for exchanged unstable auxiliaries, format-changing restrictions, approximation, or unrestricted priority.

### Exchanging unstable auxiliaries at fixed instability (2026-12-17)

[Kempf's optimal parabolic](https://annals.math.princeton.edu/1978/108-2/p04) and [the shifted quotient framework](https://arxiv.org/abs/1210.6811) are classical. Here the tensor-specific application lifts and compares the two optimal weighted flags, and carries the integral centroid profile divisibility to different unstable auxiliaries at equal instability. It gives the sharp cost for exact equivalence or mutual degeneration even without a semistability assumption on either auxiliary; only active ranks of the shifted representatives are forced to be divisible. A one-way degeneration that increases instability is not covered. No new asymptotic rate or general priority claim.

## Strict-increase boundary for the exchange theorem (December 18)

The prior border Waring rank-17 upper bound for the polarized determinant is [Conner–Gesmundo–Landsberg–Ventura, Thm. 1.3](https://arxiv.org/abs/1909.04785); representing a rank-bounded tensor as a restriction of a GHZ diagonal is standard. The new application combines an explicit six-term coordinate restriction with the Eisenstein profile construction and outputs a rank-one auxiliary in the unchanged declared format. This is a counterexample to extending the previous sharp fixed-instability lower bound to strict one-way jumps, not an optimal strict-jump cost or a statement for concise output auxiliaries. The support replay also bounds coordinate extraction only, not unrestricted determinant subrank.

## Many-copy strict-jump exchange (December 19)

Strassen's asymptotic-preorder duality is the source of the spectrum comparison and the subexponential overhead; see [Zhou, Section 2.1](https://arxiv.org/html/2611.38525v3#S2.SS1). The universal three-leg rank-format upper bound is due to [Alman–Michałek–Vassilevska Williams](https://hexagonmath.org/pdf/2611.01211v1). The new application is the exact directional diagonal cost for the specified determinant profiles, a strict improvement from a determinant input, and a guaranteed nontrivial exponent for unrestricted input auxiliaries. This is not a catalyst-return rate or an exact unrestricted cost. No earlier identical profile result was found in this check; no general priority over spectrum-based resource conversion is claimed.

## Graph-only consumed auxiliaries (December 18 UTC)

[Christandl–Vrana–Zuiddam](https://arxiv.org/abs/1609.07476) and [Vrana–Christandl](https://arxiv.org/abs/1603.03964) treat asymptotic conversion of entanglement and graph or hypergraph resources. [Zhou, Theorem 3.23 and the example after Theorem 3.24](https://arxiv.org/html/2611.38525v3#S3.SS5) supply the pointwise matching and median capacity formulas and the equilateral gap. The additional results here are a simultaneous optimal three-leg allocation valid for every spectral point, the resulting exact consumed-resource budget for a general conversion, and the upper bound and sharpness of the universal budget-expansion factor. This does not claim the Euclidean spectral construction, a prior result in a reversible LOCC model, or strictness for the specific determinant-profile pair.

## Higher-order simultaneous cubical overhead (December 18 UTC)

[Zhou](https://arxiv.org/abs/2611.38525) supplies spectral capacities, site averaging, and odd-order Euclidean configurations; [Vrana–Christandl](https://arxiv.org/abs/1603.03964) supply graph min-cut asymptotic subrank. The new comparison concerns the smallest common cubical dilation to convert with consumed graph resources, not the maximum asymptotic rank of an arbitrary or graph tensor of a fixed format. The two optimizations must not be interchanged. The exact even-order ratio follows by combining pointwise median bounds with one uniform edge allocation and permutation symmetrization; the odd upper uses midpoint convexity and parity. A weighted site distribution gives a budget-specific simultaneous rectangular bound, with the even cubical witness sharp over all rectangles.

## Three-direction median reduction (December 19 UTC)

The standard inputs are the CAT(0) tangent cone, first variation, and barycentric variance inequality; see [Alexander–Kapovitch–Petrunin](https://anton-petrunin.github.io/invitation/invitation-CAT.pdf) and [Izeki–Kondo–Nayatani](https://ems.press/content/serial-article-files/29632?nt=1). Hilbert contraction with fixed radii is related to the [Izeki–Nayatani invariant](https://doi.org/10.2996/kmj/1288962550), which concerns barycentric configurations. The present reduction permits a nonzero first-variation threshold from weight at a geometric median and keeps the same three direction weights and radial distances while contracting all off-apex distances. It treats the angular perimeter greater than 2π separately by a constrained circular resultant. No priority is claimed for the general variance or contraction framework, nor is the unrestricted odd-order benchmark settled.

## Sharp equal-direction-weight regimes (December 19 UTC)

The new exact regimes optimize the weighted median ratio from the Euclidean reduction, not the location of the Fermat point for a given triangle. The proof combines a rank-two Gram extremum, a triangle perimeter identity, and descent of an analytic symmetric germ through the cubic-root quotient. The geometric median framework and basic complex-analytic tools are standard. No claim is made for the general asymmetric case, an explicit size of the small-atom neighborhood, or the unrestricted odd-order constant.

The extended equal-direction branch holds on the entire normalized atom interval `[4/15,1]`, with the switch to the zero-radius boundary at `3/5`. A reflection inequality reduces the proof to exact Bernstein positivity at the endpoints plus a unimodal scalar bound. This is a restricted symmetric sector of the cited odd-order question, not a priority or solution claim for the full problem. [Exact endpoint verifier](verify_median_atom_bernstein.py).

The exact normalized equal-direction atom range now starts at 2/25 (besides the small neighborhood of zero). The perpendicular reflection correction and rational tensor-Bernstein certificate extend the previously published 4/15 threshold. Zhou’s unrestricted odd-order question remains open.

The remaining interval below normalized atom weight 2/25 now closes via a sharper rational perpendicular correction and an exact change of variables in the critical Bernstein box. This settles every equal-three-direction atom weight, not Zhou’s general odd-order question.

The high-atom formula and plateau now allow three unequal direction weights. They use a quartic area-defect inequality, not the equal-weight angular calculation. The original three-direction reduction and the distinct unrestricted Zhou question retain their prior attribution and scope.

For zero median mass the balanced Gram is fixed; the new result classifies the radial support by an explicit threshold on the three unequal weights and evaluates the isosceles case exactly. This uses a convex directional-derivative test, distinct from computation of a Fermat point for fixed sites. A sufficient positive-atom subregion follows, but arbitrary unequal positive atoms and the unrestricted Zhou problem remain open. [Reproducible zero-atom checks](verify_zero_median_atom.py).

The positive-atom collapse threshold is exact for an isosceles weight triple in Proposition 5.34. Optimizing over the opening of the equal pair and the angle of the heavy ray reduces every directional derivative to a concave cubic on the admissible interval; the endpoint condition becomes necessary and sufficient. This does not evaluate the noncollapsed branch of the restricted geometry or settle the parent Zhou question. [Threshold replay](verify_isosceles_atom_collapse.py).

Proposition 5.35 adds the exact local positive-radius branch past the isosceles transition. Its new ingredient is a strict directional localization inequality; the scalar minimization after localization is elementary. It does not give the full positive-radius interval or resolve the parent problem. [Independent local replay](verify_isosceles_local_continuation.py).

Proposition 5.36 evaluates a second exact boundary phase near the antipodal atom. A projection lower bound excludes separated angular profiles, and a boundary derivative proves the heavy ray vanishes on the remaining profiles. This gives an explicit left interval and a right neighborhood but not the intervening full-radii geometry. [Independent arithmetic and geometry replay](verify_second_isosceles_collapse.py).

Proposition 5.37 determines exactly the antipodal plateau for normalized heavy weights at least 47/25 and below 2. A triangle inequality reduces this to a quadratic form in the radial mass ratio; its coefficients are certified by Cauchy--Schwarz and a strictly negative rational discriminant. The full isosceles optimization and parent Zhou question are not settled. [Exact algebra replay](verify_isosceles_exact_antipodal_plateau.py).
