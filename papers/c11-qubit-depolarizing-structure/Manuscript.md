Exact Algebraic, Choi–Jamiołkowski, Cloning-Threshold, and Repetition-Code Structures for the Qubit Depolarizing Channel (Open Quantum Problem C11)

Author: Ximing Wang

Catalogue Entry: C11 · Quantum capacity of the qubit depolarizing channel (Sharp · Improved, Quantum Channels & Shannon Theory)
Classification & Scope Notice: Improved (Algebraic & Quantum-Information Formalization Progress — Not a Complete Resolution of C11). Determining the exact unassisted memoryless quantum capacity $Q(\mathcal{D}q)$ or the exact positivity threshold $q* = \sup{q \in [0, 3/4] : Q(\mathcal{D}_q) > 0}$ remains open. This manuscript establishes and machine-verifies in standalone Init-only Lean 4.36.0 (C11_Qubit_Depolarizing_Capacity.lean, 749 lines, 37 theorems, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide) the exact $2 \times 2$ matrix Pauli–Kraus equivalence, semigroup contraction, Choi/partial-transpose entanglement-breaking and Bužek–Hillery cloning antidegradability thresholds, and universal $n$-qubit repetition-code syndrome parity algebra, paired with an independent Python 3 verification suite (verify_C11_depolarizing.py).


1. Background and 2026 State of the Art
The qubit depolarizing channel with total non-identity Pauli error probability $q \in [0, 3/4]$ (per-Pauli error probability $p = q/3$, identity probability $p_0 = 1 - q = 1 - 3p$) is defined by $$\mathcal{D}_q(\rho) = (1 - q)\rho + \frac{q}{3}(X\rho X + Y\rho Y + Z\rho Z) = \left(1 - \frac{4}{3}q\right)\rho + \frac{4}{3}q,\frac{I}{2}.$$ Determining $Q(\mathcal{D}q)$ and its zero-capacity threshold $q*$ is a central open problem in quantum Shannon theory:

Degenerate-code lower-bound ladder (per-Pauli $p = q/3$): Starting from the single-use hashing bound ($p \approx 0.063096$, $q \approx 0.189288$), degenerate repetition and concatenated codes pushed the achievable threshold through Shor & Smolin (arXiv:quant-ph/9604006, $0.063452$), DiVincenzo, Shor & Smolin (arXiv:quant-ph/9706061, $0.06352$), Smith & Smolin (arXiv:quant-ph/0604107, $0.063626$), Fern & Whaley (arXiv:0708.1597, $0.0637675$), and Agarwal et al. (arXiv:2605.09138, $0.064657$, $q \approx 0.19397$).
2026 certified and bosonic-limit lower bounds: Krohn-Grimberghe (arXiv:2608.15870) gave an exact-arithmetic certificate of positive coherent information for a 45-copy rank-2 input at $p = 0.064956$ ($q = 0.194868$); Ganesan (doi:10.5281/zenodo.23484691, arXiv:2610.35579v1) refined this to $p = 32483/500000 = 0.064966$ ($q = 0.194898$); and Ahmed et al. (arXiv:2609.39747v3) proved convergence of symmetric-subspace coherent information to a bosonic thermal attenuator, yielding the numerical lower bound $q_* \ge 0.2029161$.
Converse and antidegradability upper bound: Antidegradability (symmetric $1 \to 2$ cloning) forces $Q(\mathcal{D}q) = 0$ for all $q \in [1/4, 3/4]$, and Kondra et al. (arXiv:2608.01308v1) established exponential strong converses vanishing at $q = 1/4$. Whether $q* = 1/4$ remains open.


2. Main Formalized Theorems (1-to-1 with C11_Qubit_Depolarizing_Capacity.lean)
Theorem 1: Pauli–Kraus Equivalence, Semigroup Composition, and Purity Contraction
Over any commutative ring CRing R, define $2 \times 2$ matrix Pauli conjugations $I M I$, $X M X$, $Y M Y$ (realized with integer signs without requiring $\sqrt{-1}$), and $Z M Z$, together with $\mathcal{D}_{p_0, p}(M) = p_0 M + p(X M X + Y M Y + Z M Z)$.

Exact Pauli Twirl Identity (pauli_twirl_identity): $I M I + X M X + Y M Y + Z M Z = 2,\mathrm{Tr}(M),I_2$.
Exact Pauli-to-Depolarizing Equivalence (depol_eq_bloch_shrink): $$\mathcal{D}_{p_0, p}(M) = (p_0 - p) M + 2p,\mathrm{Tr}(M),I_2.$$
Exact Trace Scaling (depol_trace): $\mathrm{Tr}(\mathcal{D}_{p_0, p}(M)) = (p_0 + 3p),\mathrm{Tr}(M)$.
Exact Semigroup Composition (depolInt_comp, depol_comp_lambda, depol_comp_trace_scale): Composing $\mathcal{D}{p_0, p} \circ \mathcal{D}{q_0, q}$ yields $\mathcal{D}_{r_0, r}$ with $r_0 = p_0 q_0 + 3pq$, $r = p_0 q + p q_0 + 2pq$, multiplicative Bloch shrinking $r_0 - r = (p_0 - p)(q_0 - q)$, and multiplicative trace scale $r_0 + 3r = (p_0 + 3p)(q_0 + 3q)$.
Bloch Purity Contraction (bloch_purity_contraction): Whenever $|\lambda| \le S$, $\lambda^2(x^2 + y^2 + z^2) \le S^2(x^2 + y^2 + z^2)$.
Theorem 2: Exact Choi–Jamiołkowski Spectrum, Entanglement-Breaking Threshold ($q \ge 1/2$), and Cloning Antidegradability Threshold ($q \ge 1/4$)
Representing rational noise $q = q_{\mathrm{num}}/D$ ($D > 0$) on common denominator $3D$ via $p_0 = 3D - 3q_{\mathrm{num}}$, $p = q_{\mathrm{num}}$, and $\lambda = p_0 - p = 3D - 4q_{\mathrm{num}}$:

Choi Trace & Complete Positivity (choi_trace_conservation, choi_cp_iff, bloch_lambda_nonneg_iff): $p_0 + 3p = 3D$, $p_0, p \ge 0 \iff 0 \le q_{\mathrm{num}} \le D$, and $\lambda \ge 0 \iff 4q_{\mathrm{num}} \le 3D$ ($q \le 3/4$).
Exact Peres–Horodecki Partial-Transpose & Entanglement-Breaking Threshold (pt_trace_conservation, pt_ppt_iff_eb_threshold): On denominator $6D$, the partial transpose $J(\mathcal{D}_q)^\Gamma$ has symmetric-subspace eigenvalue $p_0 + p$ (multiplicity 3) and antisymmetric singlet eigenvalue $3p - p_0$ (multiplicity 1), with total trace $3(p_0 + p) + (3p - p_0) = 6D$, and $$J(\mathcal{D}q)^\Gamma \ge 0 \iff 3p - p_0 \ge 0 \iff D \le 2q{\mathrm{num}} \quad (q \ge 1/2).$$
Exact Bužek–Hillery $1 \to 2$ Symmetric-Cloning / Antidegradability Threshold (antidegradable_cloning_iff, buzek_hillery_exact_point): The Bloch contraction factor satisfies $\lambda = 1 - \frac{4}{3}q \le \frac{2}{3}$ if and only if $D \le 4q_{\mathrm{num}}$ ($q \ge 1/4$), with exact equality $\lambda = 2/3$ and universal cloning fidelity $F = (1 + \lambda)/2 = 5/6$ at $q = 1/4$.
Theorem 3: Universal $n$-Qubit Repetition-Code Pauli Syndrome & Phase-Parity Algebra
For any $n \in \mathbb{N}$ and bit-flip weight $k \in \mathbb{N}$, define recursively the exact sums $P_{\mathrm{even}}(n, k; p_0, p)$ and $P_{\mathrm{odd}}(n, k; p_0, p)$ of Pauli-string probabilities having $k$ bit-flips ($X$ or $Y$) and even vs. odd phase-flip parity ($Y$ or $Z$).

Exact Zero-Bit-Flip Phase-Parity Bias (rep_parity_diff_zero_flips): For all $n \in \mathbb{N}$, $$P_{\mathrm{even}}(n, 0) - P_{\mathrm{odd}}(n, 0) = (p_0 - p)^n.$$
Universal Phase-Parity Randomization under Any Bit-Flip (rep_parity_balanced_of_pos_flips): For every $n \in \mathbb{N}$ and every $k \ge 1$, $$P_{\mathrm{even}}(n, k) = P_{\mathrm{odd}}(n, k),$$ capturing algebraically why equal $X/Y$ error rates completely erase phase-parity bias on every nonzero bit-flip syndrome.
Exact Binomial Syndrome Weight & Total Probability Conservation (rep_syndrome_binomial, rep_total_prob_conservation): For all $k \le n$, $$P_{\mathrm{even}}(n, k) + P_{\mathrm{odd}}(n, k) = \binom{n}{k} (p_0 + p)^{n - k} (2p)^k, \qquad \sum_{k=0}^{n} \bigl(P_{\mathrm{even}}(n, k) + P_{\mathrm{odd}}(n, k)\bigr) = (p_0 + 3p)^n.$$
Theorem 4: Zero-Axiom Finite Certificates (decide)
cert_c11_threshold_ladder_2026: Machine-checks the strict monotone ordering of all 12 historical and 2026 C11 thresholds (from the 1996 hashing bound $0.189288$ through Ganesan's Oct 2026 certified $q = 3 \cdot 32483/500000 = 0.194898$ and Ahmed et al.'s Nov 2026 numerical $0.2029161$ up to $q_{\mathrm{AD}} = 1/4 < q_{\mathrm{EB}} = 1/2 < q_{\max} = 3/4$).
cert_c11_choi_pt_critical_points: Machine-checks exact Bloch shrinking and partial-transpose singlet eigenvalues at $q \in {0, 1/4, 1/2, 3/4}$.
cert_c11_rep_code_n3_parity: Machine-checks the complete $n = 3$ repetition-code syndrome table at $(p_0, p) = (3, 1)$, verifying $P_{\mathrm{even}}(3, 0) - P_{\mathrm{odd}}(3, 0) = 36 - 28 = 8 = (3 - 1)^3$, exact balance $48 = 48$, $24 = 24$, $4 = 4$ for $k = 1, 2, 3$, and total weight $216 = 6^3$.


3. Verification and Axiom Audit
Lean 4.36.0 ($HOME/.elan/bin/lean): C11_Qubit_Depolarizing_Capacity.lean compiles cleanly (exit code 0, 749 lines, 37 theorems, 0 sorry, 0 warnings, 0 native_decide). All 21 audited top-level theorems use only standard Lean core axioms, with pauli_twirl_identity, depol_eq_bloch_shrink, depol_trace, and all three certificates using no axioms.
Python 3 (verify_C11_depolarizing.py): Independently validates Theorems 1–4 across randomized $2 \times 2$ matrices, rational channel compositions, exhaustive $4^n$ Pauli-string enumerations for $n = 1, \dots, 6$, and numerical confirmation of the single-use hashing threshold.
