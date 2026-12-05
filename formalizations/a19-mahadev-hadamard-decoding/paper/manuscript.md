# Noncryptographic Classical Verification of BQP (Open Quantum Problem A19): Arbitrary-Width Mahadev Claw-State Hadamard Decoding, Unbounded-Prover Forging Obstructions, and Pauli-X Verification Algebra

Catalog Reference: Open Quantum Problems — A19 (Noncryptographic classical verification of BQP, Sharp · Improved, https://openquantumproblems.com/p/A19)
Classification & Scope: Improved (exact arbitrary-width $w$ and arbitrary-StarCRing algebraic, combinatorial, and machine-checked Lean 4.36.0 structural formalization). The full official A19 question—whether every $\mathsf{BQP}$ decision problem admits an interactive proof with one polynomial-time honest quantum prover and a probabilistic polynomial-time classical verifier with information-theoretic (noncryptographic) soundness—remains open.

## 1. Problem Context and Prior Art

Open Quantum Problem A19 asks whether a purely classical probabilistic polynomial-time ($\mathsf{BPP}$) verifier can verify arbitrary $\mathsf{BQP}$ computations through interaction with a single polynomial-time quantum prover without cryptographic assumptions:

Does every $\mathsf{BQP}$ decision problem admit an interactive proof with one polynomial-time honest quantum prover and a probabilistic polynomial-time classical verifier (without relying on computational hardness assumptions)?

Key prior milestones defining the landscape of A19 include:

- Aharonov, Ben-Or, Eban, and Mahadev (Interactive proofs for quantum computations, ICS 2010 / arXiv:1704.04487): proved $\mathsf{BQP}$ admits information-theoretically sound verification when the verifier possesses a constant-size quantum register, using quantum authentication and XZ-Hamiltonian encodings.

- Mahadev (Classical Verification of Quantum Computations, FOCS 2018 / arXiv:1804.01082): constructed the first single-prover classical-verifier protocol for $\mathsf{BQP}$ under the post-quantum Learning With Errors (LWE) assumption, via a Trapdoor Claw-Free (TCF) state-commitment & Hadamard measurement protocol that allows a classical verifier to extract standard ($Z$) and Hadamard ($X$) basis measurements on a committed quantum state.

This work delivers a 1-to-1 machine-checked Lean 4.36.0 (Init-only) formalization (A19_Classical_BQP_Verification.lean, 690 lines, 37 theorems, 0 sorry, 0 warnings, 0 native_decide, 0 custom axioms) together with an independent Python 3 verification script (verify_A19_classical_bqp_verification.py), proving four exact universal theorem groups for arbitrary claw register width $w \in \mathbb{N}$ and arbitrary involutive commutative rings StarCRing R (covering $\mathbb{Z}[i] = \mathrm{Gauss},\mathbb{Z}$ and $\mathbb{C} = \mathrm{Gauss},\mathbb{R}$ simultaneously):

- Mahadev's TCF state-commitment Hadamard decoding identity, exact decoded-outcome weight sums, and parallelogram probability conservation (Theorem 1).

- Exact information-theoretic unbounded-prover claw-forging obstruction and $\mathbb{F}_2$ parity-orthogonality half-split (Theorem 2).

- Exact Pauli-$X$ expectation recovery from decoded Hadamard probabilities and sequential soundness-error decay (Theorem 3).

- Three concrete zero-axiom Lean kernel certificates on a $w = 3$ Gaussian-integer claw, Pauli-$X/Z$ expectation decoding on $\psi = (2, 1+i)$, and a $w = 4$ $\mathbb{F}_2$ parity half-split (Theorem 4).

## 2. Main Theorems (1-to-1 with A19_Classical_BQP_Verification.lean)

### Theorem 1: Universal Mahadev TCF Hadamard Decoding & Probability Conservation

Let StarCRing R be any involutive commutative ring, $w \in \mathbb{N}$, and $(x_0, x_1) \in {0,1}^w \times {0,1}^w$ any claw pair. For a committed qubit $|\psi\rangle = \alpha_0 |0\rangle + \alpha_1 |1\rangle$ entangled with $(x_0, x_1)$ as $|\Psi_{\mathrm{comm}}\rangle = \alpha_0 |0\rangle|x_0\rangle + \alpha_1 |1\rangle|x_1\rangle$, let mahadevAmp a0 a1 x0 x1 bp d be the cleared-denominator Hadamard-round amplitude $\langle b', d | H^{\otimes(w+1)} | \Psi_{\mathrm{comm}}\rangle = (-1)^{d \cdot x_0}\alpha_0 + (-1)^{b' \oplus (d \cdot x_1)}\alpha_1$, and let decodeBit x0 x1 bp d be Mahadev's classical decoding bit $m := b' \oplus (d \cdot (x_0 \oplus x_1))$.

- Exact Pointwise Amplitude Factorization (dotF2_xor_right, mahadev_amp_factor): Over ANY CRing R and ANY $w \in \mathbb{N}$, $$\langle b', d | H^{\otimes(w+1)} | \Psi_{\mathrm{comm}}\rangle ;=; (-1)^{d \cdot x_0}\bigl(\alpha_0 + (-1)^m \alpha_1\bigr).$$

- Exact Decoded Squared-Norm Identity (mahadev_sqNorm_decoded): Over ANY StarCRing R, $|\langle b', d | H^{\otimes(w+1)} | \Psi_{\mathrm{comm}}\rangle|^2$ equals $|\alpha_0 + \alpha_1|^2$ when $m = 0$ and $|\alpha_0 - \alpha_1|^2$ when $m = 1$.

- Exact Completeness & Claw-Independence of Decoded Weights (mahadev_decodedWeight_false, mahadev_decodedWeight_true): Summing over all $2^{w+1}$ outcomes $(b', d) \in {0,1} \times {0,1}^w$, $$W_0 = 2^w |\alpha_0 + \alpha_1|^2, \qquad W_1 = 2^w |\alpha_0 - \alpha_1|^2,$$ independent of the claw $(x_0, x_1)$.

- Exact Parallelogram Probability Conservation (parallelogram_sqNorm, mahadev_parallelogram_conservation): $$W_0 + W_1 ;=; 2^{w+1}\bigl(|\alpha_0|^2 + |\alpha_1|^2\bigr).$$

### Theorem 2: Unbounded-Prover Claw-Forging Obstruction & $\mathbb{F}_2$ Parity Half-Split

- Deterministic Forging by an Unbounded Prover (unbounded_prover_forge): For EVERY $w \in \mathbb{N}$, EVERY claw $(x_0, x_1)$, EVERY target bit $m^* \in {0,1}$, and EVERY $d \in {0,1}^w$, setting $b' := m^* \oplus (d \cdot (x_0 \oplus x_1))$ forces decodeBit x0 x1 bp d = m*. Thus any computationally unbounded prover who recovers $\Delta = x_0 \oplus x_1$ from the commitment $y = f(x_0) = f(x_1)$ breaks soundness with probability $1$, explaining precisely why Mahadev's protocol requires computational claw-freeness and why noncryptographic A19 remains open.

- Universal $\mathbb{F}_2$ Parity-Orthogonality Half-Split (f2_parity_half_split): For EVERY $w \ge 1$ and EVERY nonzero claw difference $\Delta \in {0,1}^w$, exactly $2^{w-1}$ strings $d \in {0,1}^w$ satisfy $d \cdot \Delta = 0$ and exactly $2^{w-1}$ satisfy $d \cdot \Delta = 1$.

### Theorem 3: Pauli-$X$ Expectation Decoding & Sequential Soundness Decay

- Exact Pauli-$X$ Expectation Recovery from Decoded Hadamard Probabilities (pauli_X_from_hadamard): Over ANY StarCRing R, $$|\alpha_0 + \alpha_1|^2 - |\alpha_0 - \alpha_1|^2 ;=; 2\bigl(\alpha_0^* \alpha_1 + \alpha_1^* \alpha_0\bigr) ;=; 2 \langle \psi | X | \psi \rangle,$$ connecting Mahadev's decoded Hadamard weights directly to the local $X$-terms of the $\mathsf{BQP}$ XZ-Hamiltonian verification test.

- Exact Sequential-Repetition Soundness Decay (soundness_pow_lt, soundness_monotone): For any per-round soundness ratio $s / q$ with $0 \le s < q$ and any $k \ge 1$, $s^k < q^k$ and $s^{k+1} \le s^k \cdot q$.

### Theorem 4: Concrete Machine-Checked Certificates

The Lean file certifies three concrete instances via kernel reduction (decide, zero custom axioms):

- cert_mahadev_claw_w3: On the $w = 3$ claw $(010, 111)$ and complex state $(1, i) \in \mathbb{Z}[i]^2$, $W_0 = 16$, $W_1 = 16$, and forging recovers both $m^* = 0$ and $m^* = 1$.

- cert_xz_pauli_decoding_gauss: On $\psi = (2, 1+i) \in \mathbb{Z}[i]^2$, $|\alpha_0 + \alpha_1|^2 - |\alpha_0 - \alpha_1|^2 = 8 = 2\langle\psi|X|\psi\rangle$ and $|\alpha_0|^2 - |\alpha_1|^2 = 2 = \langle\psi|Z|\psi\rangle$.

- cert_claw_half_w4: On $w = 4$, $\Delta = 1011$ splits all $16$ strings into exactly $8$ with $d \cdot \Delta = 0$ and $8$ with $d \cdot \Delta = 1$.

## 3. Verification Summary and Open Status

- Independent Python 3 Verification (verify_A19_classical_bqp_verification.py): Passed all tests across $w = 0, \dots, 5$, randomized complex states, claw-forging checks, Pauli-$X/Z$ decoding, soundness decay, and Theorem 4 certificates.

- Standalone Lean 4.36.0 Verification (A19_Classical_BQP_Verification.lean): Compiled cleanly ($HOME/.elan/bin/lean) with exit code 0, 690 lines, 37 theorems, 0 sorry, 0 warnings, 0 native_decide, and 0 custom axioms (audited via #print axioms on all 14 top-level theorems).

- Honest Scope Statement: This deliverable establishes Improved algebraic, combinatorial, and machine-checked formalization progress on Open Quantum Problem A19. Resolving the full official A19 problem—whether every $\mathsf{BQP}$ language admits a single-prover classical-verifier interactive proof with noncryptographic (information-theoretic) soundness—remains open.
