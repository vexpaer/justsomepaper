# A19 — Mahadev TCF Hadamard-decoding algebra

**Classification:** Lean-only formalization. Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first public formalization. The official Open Quantum Problem A19 remains open.

**Release:** [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/a19-mahadev-hadamard-decoding-v1.0.0) · **CI:** [passed](https://github.com/vexpaer/justsomepaper/actions/runs/47465838485)

## Scope

This project formalizes an arbitrary-width algebraic package associated with the TCF state-commitment and Hadamard-measurement part of Mahadev's classical-verification protocol:

- Pointwise Hadamard amplitude factorization and decoded squared-weight identities.
- Exact sums of the two decoded outcome weights and their parallelogram conservation identity.
- A deterministic decoding identity showing that a party who already knows the claw difference can choose the reported bit to force either decoded target.
- The equal-size split of the kernel and complement of a nonzero linear functional on \(\mathbb F_2^w\).
- The standard Pauli-X expectation identity and a natural-number power inequality.
- Three finite Lean certificates over Gaussian integers / finite bit strings.

## Priority and prior mathematics

**Mathematical proof priority: not first.** Mahadev's 2018 FOCS paper already gives the TCF commitment state, the result of applying Hadamards to the committed qubit and preimage register, and the decoding rule
\[
m=b'\oplus d\cdot(x_0\oplus x_1).
\]
See Mahadev, *Classical Verification of Quantum Computations*, FOCS 2018, Section II-A, equations (4)–(5), [arXiv:1804.01082](https://arxiv.org/abs/1804.01082), [FOCS PDF](https://ieee-focs.org/FOCS-2018-Papers/pdfs/59f259.pdf). The amplitude factorization follows by expanding that transform. The Pauli-X expectation identity and F₂ parity half-split are standard algebra.

**Lean priority: provisional.** Targeted public searches on 2026-12-05 covered Mahadev/Lean, exact theorem identifiers, and prominent Lean quantum-computation repositories. No equivalent public Lean artifact for this A19-specific arbitrary-width algebraic package was found. This is a provisional priority assessment, not proof of global absence.

## Formalization limits and audit corrections

- The Lean development defines a custom commutative ring and involutive StarCRing; it proves algebraic identities in that abstraction. It has no order or positivity axioms. Consequently, \(a^*a\) is an algebraic squared norm, not necessarily a nonnegative real probability in every admitted instance.
- The decoded weights are **cleared-denominator, unnormalized weights**. For a genuine normalized complex qubit state, the physical Hadamard outcome probabilities require the corresponding factor \(2^{-(w+1)}\). The file does not instantiate a concrete complex-number field or a Hilbert-space model; its concrete certificates use \(\mathbb Z[i]\).
- The theorem unbounded_prover_forge is a **constructive forgery identity**: if the prover already knows \(\Delta=x_0\oplus x_1\), it can choose \(b'=m^*\oplus d\cdot\Delta\) and force the decoded bit to equal \(m^*\). It is not an impossibility theorem or a proof of claw-freeness. Mahadev's security argument relies on a separate computational hardcore-bit property of the TCF family.
- The theorem soundness_pow_lt proves an elementary inequality for natural-number powers. It is not a protocol-level soundness proof.
- The Python script is an independent randomized / finite-instance sanity checker. It is not a proof assistant and does not replace the Lean kernel.
- The development does not formalize a TCF function family, trapdoor inversion, a prover strategy, an interactive verifier, LWE hardness, or the full information-theoretic soundness target in A19.

## Verification

The supplied Lean source reports Lean 4.36.0, 37 theorem declarations, no sorry, no warnings, no native_decide, and no custom axioms; the source includes #print axioms audits for the principal results. The supplied Python verifier was executed during intake and printed:

ALL A19 VERIFICATIONS PASSED.

The repository CI added for this entry independently rebuilds the Lean library, checks the named theorem axiom reports, and reruns the Python verifier.

## Files

- lean/A19_Classical_BQP_Verification.lean — supplied Lean source.
- lean/lakefile.toml, lean/lean-toolchain — reproducible Lean project metadata.
- verify_A19_classical_bqp_verification.py — supplied Python checker.
- paper/manuscript.md — text export of the supplied English manuscript.

## References

- Mahadev, U. (2018). *Classical Verification of Quantum Computations*. FOCS 2018. [arXiv:1804.01082](https://arxiv.org/abs/1804.01082).
- [Open Quantum Problems — A19](https://openquantumproblems.com/p/A19). The unrestricted, assumption-free single-prover question remains open.
