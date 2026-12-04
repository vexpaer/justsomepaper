# Open Quantum Problem A12 — BosonSampling permanent algebra (Lean-only formalization)

**Mathematical priority: not first. Lean priority: 🟡 provisional first formalization of the all-dimension, arbitrary-commutative-ring subset-mixing and finite-difference statements.**

## Official problem status

[Open Quantum Problem A12](https://openquantumproblems.com/p/A12) asks for approximate average-case hardness of complex-Gaussian permanents, together with a robust reduction sufficient to establish approximate-sampling hardness for standard BosonSampling. The official entry remains **Sharp · Improved** and explicitly lists approximate average-case permanent hardness and the robust sampling reduction as open.

This repository entry is a scoped algebraic formalization. It does **not** prove the Permanent-of-Gaussians Conjecture (PGC), anticoncentration, approximate average-case #P-hardness, or the full A12 sampling theorem.

## Prior mathematics and related formalizations

The mathematical identities are established prior results:

- Lipton's random self-reducibility of the permanent and the Aaronson–Arkhipov worst-to-average framework predate this package. See [Aaronson–Arkhipov, The Computational Complexity of Linear Optics](https://arxiv.org/abs/1011.3245) and [average-case hardness notes](https://people.csail.mit.edu/madhu/ST05/scribe/lect13.pdf).
- Romanowicz and Grabowski's 2006 Mizar article [On the Permanent of a Matrix](https://doi.org/10.2478/v10037-006-0003-2) formalizes the permanent of an arbitrary-dimensional matrix over a field.
- Eriksson's 2026-11-25 Lean project [Exact-Q Valiant Coupling-Gadget Certificates...](https://airr.science/papers/ARR-2026-16BTPH7EP28MCT91/) already formalizes related permanent, characteristic-two, Ryser and BosonSampling results in fixed dimensions (notably 2, 3 and 4).
- [OpenAI Math's four-row permanent formalization](https://github.com/openai/math/tree/main/lean/OAI/Combinatorics/Permanent) is related prior Lean work, but addresses a different four-row robust inequality.

A targeted search found no equivalent Lean formalization of the specific **all-n, arbitrary-commutative-ring subset-mixing expansion and forward-difference self-reduction** proved here. The priority assessment is therefore provisional, not a claim of certified global precedence.

## Formalized scope

The standalone Lean 4.36.0 source defines a square-matrix permanent by recursive Laplace expansion and proves:

1. **Universal permanent algebra:** identity, row scaling, full-matrix scaling and row-0 additivity for every dimension and every type carrying the package's custom commutative-ring structure.
2. **Subset-mixing polynomial identity:** exact expansion of perm(A + t B) as a sum over row masks, with coefficient perm(mix(A,B,S)).
3. **Universal finite-difference annihilation:** the m-th forward difference annihilates x^d whenever d < m, and consequently the (n+1)-st forward difference of t ↦ perm(A+tB) vanishes.
4. **Mod-2 collapse:** perm(A) mod 2 = det(A) mod 2 for all integer matrices and all dimensions.
5. **Finite interferometer certificates:** exact Hong–Ou–Mandel and 4×4 Sylvester–Hadamard permanent/determinant values, plus the universal 2×2 Glynn identity over the custom ring structure.

The Lean source has 48 theorem declarations and includes explicit axiom-print checks for nine core declarations. Gemini reported a successful Lean 4.36.0 build with 0 sorry, 0 warnings, 0 custom axioms and 0 native_decide. The collection CI below replays the build, checks the named axiom footprints, and runs the independent Python verifier.

## Formalization boundaries

The following are **not** counted as Lean-verified results:

- The general binomial-coefficient closed form for fwdDiff m is not proved for arbitrary m; the source proves only the order-two instance fwdDiff_explicit_n1. The recursive annihilation theorem and the permanent self-reduction theorem are present.
- The universal Glynn identity is formalized for n=2. The Python script also checks n=3, but that is a finite numerical test, not a Lean theorem.
- The generic theorems quantify over the package's custom CRing structure. The supplied concrete instance is Int; the source does not supply explicit instances for Q, R, C, or finite fields.
- The Python verifier uses NumPy and finite random/small-dimensional checks. It is supplementary evidence, not a substitute for the general Lean proofs.

## Reproduction

From the project directory, run:

    cd lean
    lake build
    cd ..
    python3 -m pip install numpy
    python3 verify_A12_bosonsampling_permanent.py

CI: [A12 Lean build, axiom audit and automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/a12-bosonsampling-permanent-lean.yml).

## Original source artifacts

- [Original manuscript Google Doc](https://docs.google.com/document/d/1nyyP-zZbV_NeaoNdAxd14vA87OASoHZguLxcdTLr02U/edit)
- [Original Lean source Google Doc](https://docs.google.com/document/d/1RQC9q6I5TDe16V5lIrqMMqns9wXlHXpZ2KVnwOXI4L4/edit)
- [Original Python verifier in Drive](https://drive.google.com/file/d/173yQLn7jEvQpmAmkLAt6Ebkdg9JaN70O/view)

The source manuscript is preserved in paper/Manuscript.md; the original Lean and Python artifacts are retained in this directory.
