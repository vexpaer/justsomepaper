# Open Quantum Problem A13 — Random Circuit Sampling (Lean-only formalization)

**Mathematical priority: not first. Lean priority: 🟡 provisional first integrated A13-specific formalization found.**

This package formalizes selected algebraic identities used around random-circuit sampling (RCS). It is a Lean-only formalization entry: the mathematical statements are prior or elementary, and the official A13 problem remains open.

## Official problem status

The official [Open Quantum Problem A13](https://openquantumproblems.com/p/A13) is marked **Sharp · Open**. Its current statement fixes an n-qubit square-grid architecture with n³ layers cycling through the four horizontal/vertical even/odd matchings, independently Haar-random two-qubit gates, and gate precision 2⁻ⁿ³. It asks for a complexity-theoretic hardness conclusion for a classical sampler that achieves total-variation error 1/n on at least a 1−1/n fraction of circuits.

The working manuscript paraphrases a related average-case probability-estimation target using an additive error around 2⁻ⁿ/poly(n) and constant total-variation error. That paraphrase is not the exact current A13 benchmark. This package does not prove the required average-case hardness, anticoncentration, Stockmeyer reduction at the required scale, or the final sampling-hardness statement.

## Mathematical priority and prior work

**No new mathematical proof priority is claimed.**

- [Bouland–Fefferman–Nirkhe–Vazirani (2018/2019)](https://arxiv.org/abs/1803.04402) established the polynomial-interpolation / worst-to-average framework for exact RCS output probabilities.
- [Movassagh (2019/2020)](https://arxiv.org/abs/1909.06210) introduced the rational Cayley-path approach for RCS and its low-degree rational interpolation framework. The Cayley identities formalized here are algebraic restatements of that established construction.
- Matrix-product degree bounds and squared-amplitude degree doubling follow from ordinary polynomial closure under multiplication and finite sums.
- The forward-difference annihilation theorem is already formalized in Mathlib: [Mathlib/Algebra/Group/ForwardDiff.lean](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Algebra/Group/ForwardDiff.lean), including Polynomial.fwdDiff_iter_eq_zero_of_degree_lt and Polynomial.fwdDiff_iter_degree_add_one_eq_zero.
- The LXEB collision-variance identity is a direct expansion of pairwise squared differences; its integer lower bound and equality characterization are variance / Cauchy–Schwarz algebra.

## Lean priority

A targeted search of public GitHub code and the relevant Lean repositories found no equivalent integrated A13-specific formalization of the Cayley matrix identities, RCS circuit-degree package, and LXEB collision algebra. The searches included [lean-quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum), [Google DeepMind's formal quantum computation library](https://github.com/google-deepmind/formal-quantum-computation), Mathlib4, and this repository.

The Lean priority is therefore **🟡 provisional**, scoped to this integrated A13-specific package and especially its Cayley/RCS/LXEB formalization. It is not a claim that every lemma is formally new: Mathlib's forward-difference polynomial theorem is explicit prior Lean work. Global precedence is not certified.

## Formalized scope

The standalone Lean 4.36.0 source uses a small custom commutative-ring structure (CRing), its conjugation-compatible extension (StarCRing), the Gaussian-pair construction Gauss R, and finite matrices. It proves:

1. **Cayley algebra:** adjoint duality for the numerator and denominator, the identity A(t)B(t) = B(t)A(t) = I + t²H², and unitarity of the rational Cayley transform conditional on a supplied two-sided inverse of the denominator.
2. **Involutory cleared-denominator path:** for Hermitian H with H² = I, the polynomial representative Ũ(t) = (1−t²)I + 2itH has endpoints Ũ(0)=I, Ũ(1)=2iH and satisfies Ũ(t)†Ũ(t)=(1+t²)²I.
3. **Polynomial degree laws:** degree closure for sums, products and finite sums; an m-layer matrix-product entry bound; and degree doubling for the squared norm of an amplitude whose real and imaginary parts are polynomially bounded.
4. **Finite differences and LXEB:** a discrete Leibniz identity, annihilation of sufficiently high forward differences of the package's list-encoded polynomials, the exact pairwise collision-variance identity, and the integer-weight lower bound / equality characterization.
5. **Three concrete certificates:** a Pauli-X cleared-denominator identity at t=2, a two-layer degree-eight squared-amplitude polynomial with ninth forward difference zero, and a four-outcome uniform-versus-peaked collision-excess comparison.

The source has 97 theorem/lemma declarations, no sorry or axiom declarations, and 14 explicit #print axioms audits. Gemini reported a clean Lean 4.36.0 build; the repository CI below independently replays the build and named axiom checks. The independent Python verifier uses only the Python standard library and passed in the source review.

## Technical interpretation and formalization boundaries

- The polynomial representative Ũ(t) is **not itself unitary** except at special parameter values: its adjoint product is (1+t²)² I. For real t, dividing by 1+t² gives the normalized unitary path. The Lean theorem proves the cleared-denominator identity exactly.
- The two-layer certificate prob2LayerCayley is the squared norm of an entry of a product of these **unnormalized polynomial representatives**. Its degree-eight / ninth-difference result concerns a polynomial numerator-like quantity, not a normalized quantum output probability. The normalized probability contains the corresponding scalar denominator.
- The generic algebraic theorems quantify over the package's custom CRing / StarCRing structures. The supplied concrete base-ring instance is Int; the source does not provide concrete instances for Q, R, C, or finite fields.
- The LXEB lower bound and equality characterization are formalized over integer weights. Passing to rational probability vectors by denominator clearing is a mathematical corollary, not a separate Lean theorem in this file.
- The introductory Lean comment says “four” kernel certificates, but the source contains three cert_... theorem declarations. This README records the actual three.
- The conditional Cayley-transform theorem assumes a two-sided inverse for the denominator. The package does not prove the full complex-analytic invertibility statement for every Hermitian generator and real parameter.

No full A13 hardness result, approximate-sampling theorem, or new mathematical proof is claimed.

## Reproduction

~~~bash
cd lean
lake build
cd ..
python3 verify_A13_random_circuit_sampling.py
~~~

CI: [A13 Lean build, axiom audit, Python verification and automatic release](https://github.com/vexpaer/justsomepaper/actions/workflows/a13-random-circuit-sampling-lean.yml).

## Original source artifacts

- [Original manuscript Google Doc](https://docs.google.com/document/d/1vwEcvn4UJtnfnm1L5kC-n1Jn5aRbhxHksYmH7YAS5Yk/edit)
- [Original Lean source Google Doc](https://docs.google.com/document/d/1EE-v8I-gDRBEhJmaRYE9eCDNpuWVzzi_MTDTX2ajLr4/edit)
- [Original Python verifier in Drive](https://drive.google.com/file/d/1d-pkTNb3McWVcCEgOqc2opekF0EIpWRl/view)

The manuscript copy is retained in paper/Manuscript.md; the Lean source and Python verifier are preserved in this directory.

## O.W.L.

**🐇 D — 35/100 (provisional).** This score assesses the scoped formalization contribution only. The established mathematical results receive no new-proof credit.
