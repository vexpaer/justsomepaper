# Priority review — MathOverflow 327448

**Review date:** 2026-12-05  
**Mathematical priority:** 🟡 provisional first proof.  
**Lean priority:** ❌ no complete end-to-end formalization; no Lean-only first claim.

## Original problem and indexed status

[Eduardo Longa's MathOverflow question 327448](https://mathoverflow.net/questions/327448),
“Can this integral be made nonpositive?”, asks for an admissible pole and
orientation making a conformal boundary integral nonpositive.

The question appears in the MathOverflow [unanswered integration listing](https://mathoverflow.net/questions/tagged/integration?page=2&tab=unanswered)
and [unanswered minimal-surfaces listing](https://mathoverflow.net/questions/tagged/minimal-surfaces?sort=unanswered),
whose indexed snippets show zero answers. A separate [trending integration listing](https://mathoverflow.net/questions/tagged/integration?page=23&tab=trending)
reports three answers. These indexed answer counts conflict. The live question
and its answer contents could not be independently retrieved during this
review, so the status is not treated as conclusive and mathematical priority
remains provisional.

## Searches performed

- Exact MathOverflow identifier 327448, exact title, and the principal
  conformal-integral wording.
- Public web searches for the exact title, the singular kernel
  \((1-\langle p,q\rangle)^{-1}\), and the spherical boundary-integral
  formulation. No matching published proof of the stated geometric theorem
  was located.
- GitHub code searches for MO327448, mo327448 conformal integral, and
  AbelEnergyLowerBound SphereMeasureSpace. The first two returned no
  results; the exact-title search returned unrelated generic integration
  libraries.
- The current vexpaer/justsomepaper papers/ and formalizations/ indexes
  were checked; no earlier matching entry existed.
- The positive-definiteness argument for the zonal kernel is a direct
  geometric-series / sum-of-squares argument and belongs to the established
  theory of positive-definite kernels on spheres. No novelty is claimed for
  that general mechanism.

No equivalent published proof of the conformal boundary-integral theorem was
identified in the targeted searches. Because the MathOverflow index snapshots
disagree about the number of answers, this supports only a **provisional**
first-proof claim, not certified worldwide priority.

## Mathematical contribution

The manuscript proves the strict inequality for a positive-measure set of
admissible poles, for either orientation and every dimension \(d\geq2\),
without a minimality assumption. For \(d=2\), every admissible pole works.
For \(d\geq3\), it derives an exact averaged identity from the spherical
divergence formula and strict positive definiteness of
\((1-\langle p,q\rangle)^{-1}\) on centered domain indicators. It also gives
dipole/quadrupole lower bounds and the exact Clifford-torus integral
\(2\pi^2(1-\sqrt2)\).

The kernel positivity and the divergence theorem are standard tools; the
priority claim is limited to this application, its strict positive-measure
conclusion, and the stated all-dimensional strengthening.

## Lean audit and coverage boundary

The supplied MO327448_Lean_Source.zip contains no textual sorry, admit,
or custom axiom declaration, but that is not sufficient for theorem
coverage. Inspection of the actual declarations shows:

- SphereMeasureSpace is an abstract structure. It assumes integral
  linearity, Fubini, antipodal invariance, and kernel_zero_avg; no concrete
  sphere-measure instance is supplied.
- DomainPartition is only a zero/one-valued function with positive
  integrals. It is not constructed from an embedded hypersurface or its
  complementary regions.
- AbelEnergyLowerBound.partial_sum_le is supplied as a structure field.
  This is the key Abel / dominated-convergence lower bound used by the
  positivity argument; it is not proved in the package.
- mo_327448_resolution additionally takes a nonzero polynomial-moment
  hypothesis as input. The Stone–Weierstrass argument that supplies this
  moment is not formalized.
- The boundary integral is defined directly as a volume integral of
  sphereDiv; no geometric divergence theorem identifies it with the
  original boundary integral.

The package is therefore a conditional abstract algebraic skeleton, not an
end-to-end Lean proof of the MathOverflow result. It is excluded from both
papers/ as a formalization asset and formalizations/. No Lean-first claim
is made.

## Decision

Admit the corrected mathematical manuscript and numerical consistency script
to papers/ with a provisional mathematical-priority label. Do not import the
Lean ZIP or describe the result as Lean-verified. The original Drive package
is retained in the archive folder for provenance.
