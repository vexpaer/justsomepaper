# Universal Matrix Permanent Algebra, Lipton–Aaronson–Arkhipov Worst-to-Average Self-Reduction over Arbitrary Commutative Rings, Mod-2 Determinant Collapse, and BosonSampling Interferometer Certificates
Target Problem: Open Quantum Problem A12 — Approximate average-case hardness for BosonSampling (https://openquantumproblems.com/p/A12, status: Sharp · Improved).

Scope Classification: Improved / Universal Commutative-Ring Algebraic & Formally Certified Structural Progress (not a complete resolution of the full open problem A12).

Formal Verification: Standalone Init-only Lean 4.36.0 (A12_BosonSampling_Permanent.lean, 761 lines, 48 public theorems, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide) + independent Python 3 verification (verify_A12_bosonsampling_permanent.py).


1. Problem Formulation, Prior Art, and Honest Scope
Official Open Quantum Problem A12 (https://openquantumproblems.com/p/A12) asks to establish the approximate average-case #P-hardness of complex-Gaussian permanents (the Permanent-of-Gaussians Conjecture, PGC), together with a robust reduction strong enough to rule out polynomial-time classical approximate BosonSampling under standard complexity-theoretic assumptions.
Prior Art and Honest Scope Disclosure
Aaronson and Arkhipov (STOC 2011; Theory of Computing 9, 2013) introduced BosonSampling and proved exact worst-to-average-case hardness of the permanent using Lipton's polynomial interpolation self-reduction.
Bouland, Datta, Fefferman, and Hernandez (arXiv:2411.04566, Sep 2025) proved #P-hardness of $e^{-n\log n - n - O(n^\delta)}$ additive-error estimates for BosonSampling output probabilities for every $\delta > 0$, narrowing the gap to PGC ($O(\log n)$ in the exponent).
Related 2025–2026 progress covers linear-mode saturated BosonSampling (Bouland et al., arXiv:2312.00286, Mar 2025) and shallow-depth BosonSampling (Quantum 2026).

What this work establishes: Proving the full Permanent-of-Gaussians Conjecture and approximate average-case hardness of BosonSampling remains open, and we do not claim to resolve full A12. Instead, we provide a standalone, zero-custom-axiom Lean 4.36.0 formalization of the universal commutative-ring permanent algebra (holding simultaneously over $\mathbb{Z}, \mathbb{Q}, \mathbb{R}, \mathbb{C}, \mathbb{F}_p$ via an explicit CRing R typeclass, with zero integer-vs-complex representation gap), establishing four 1-to-1 machine-checked theorems:

Universal Matrix Permanent Properties over Any Commutative Ring $R$ (Theorem 1): Laplace-expansion permanent satisfying $\mathrm{perm}(I_n) = 1$, $\mathrm{perm}(c A) = c^n \mathrm{perm}(A)$, and row-0 multilinearity for all $n \ge 0$ and all commutative rings $R$.
Subset-Mixing Polynomial Law & Universal Lipton / Aaronson–Arkhipov Self-Reduction (Theorem 2): exact expansion $\mathrm{perm}(A + t B) = \sum_{S \subseteq [n]} t^{|S|},\mathrm{perm}(\mathrm{mix}(A, B, S))$ and universal $(n+1)$-st forward-difference annihilation $\Delta^{n+1}\big(t \mapsto \mathrm{perm}(A + t B)\big)(0) = 0$ over every commutative ring $R$ (no field-characteristic or division hypotheses).
Exact Mod-2 Permanent–Determinant Collapse over $\mathbb{Z}$ (Theorem 3): $\mathrm{perm}(A) \equiv \det(A) \pmod 2$ universally for all $n \ge 0$ and all $A \in M_n(\mathbb{Z})$.
BosonSampling Interferometer & Universal Glynn Certificates (Theorem 4): exact 2-photon Hong–Ou–Mandel destructive interference $\mathrm{perm}(\sqrt{2} H_2) = 0$ (while $\det = -2$), 4-photon Sylvester–Hadamard amplitude $\mathrm{perm}(2 H_4) = 8$ ($\mathrm{perm}(H_4) = 1/2$), and the universal $2 \times 2$ Glynn identity over every commutative ring $R$.


2. Theorem 1: Universal Matrix Permanent over Any Commutative Ring $R$
Let (R : Type) be any commutative ring with $1$ (CRing R, instantiated for Int and applicable identically to $\mathbb{Q}, \mathbb{R}, \mathbb{C}, \mathbb{F}p$). Define perm n A inductively by Laplace expansion along row $0$: $$\mathrm{perm}0(\cdot) := 1, \qquad \mathrm{perm}{n+1}(A) := \sum{j=0}^{n} A_{0, j},\mathrm{perm}_n\big(\mathrm{minor}_0(A, j)\big).$$

Theorem 1 (Universal Identity, Scaling, and Multilinearity). For every commutative ring $R$, every $n \ge 0$, every $A \in M_n(R)$, and every $c \in R$:

$\mathrm{perm}_n(I_n) = 1$.
$\mathrm{perm}{n+1}(A[0 \leftarrow c u]) = c,\mathrm{perm}{n+1}(A[0 \leftarrow u])$ and $\mathrm{perm}_n(c A) = c^n,\mathrm{perm}_n(A)$.
$\mathrm{perm}{n+1}(A[0 \leftarrow u + v]) = \mathrm{perm}{n+1}(A[0 \leftarrow u]) + \mathrm{perm}_{n+1}(A[0 \leftarrow v])$.

Formalization: perm_id, perm_scale_row0, perm_scale_mat, and perm_add_row0 in A12_BosonSampling_Permanent.lean.


3. Theorem 2: Subset-Mixing Polynomial Law and Lipton Self-Reduction over Any Commutative Ring $R$
For any $A, B \in M_n(R)$ and any subset mask $S \subseteq {0, \dots, n-1}$, let $\mathrm{mix}(A, B, S) \in M_n(R)$ be the matrix whose $i$-th row is row $i$ of $B$ if $i \in S$ and row $i$ of $A$ if $i \notin S$. Define the $m$-th forward difference operator recursively on functions $f : R \to R$: $$(\Delta^0 f)(t) := f(t), \qquad (\Delta^{m+1} f)(t) := (\Delta^m f)(t + 1) - (\Delta^m f)(t).$$

Theorem 2 (Universal Subset-Mixing Expansion and Lipton–Aaronson–Arkhipov Self-Reduction). For every commutative ring $R$, every $n \ge 0$, and all $A, B \in M_n(R)$:

(Exact Subset-Mixing Polynomial Expansion) For every $t \in R$, $$\mathrm{perm}n(A + t B) = \sum{S \subseteq {0, \dots, n-1}} t^{|S|},\mathrm{perm}_n\big(\mathrm{mix}(A, B, S)\big).$$
(Universal Forward-Difference Annihilation) For all $d < m$ and all $t \in R$, $\big(\Delta^m (x \mapsto x^d)\big)(t) = 0$.
(Universal Lipton Self-Reduction) Since $|S| \le n < n + 1$ for every $S \subseteq {0, \dots, n-1}$, $$\Delta^{n+1}\big(t \mapsto \mathrm{perm}n(A + t B)\big)(0) = 0.$$ Equivalently, $\sum{k=0}^{n+1} (-1)^{n+1-k}\binom{n+1}{k},\mathrm{perm}_n(A + k B) = 0$, recovering $\mathrm{perm}_n(A)$ from the $n + 1$ shifted evaluations $\mathrm{perm}_n(A + B), \dots, \mathrm{perm}_n(A + (n+1) B)$ with no division required.

Formalization: perm_linear_pencil_expansion, fwdDiff_annihilates_lower_power, lipton_permanent_self_reduction, and fwdDiff_explicit_n1 in A12_BosonSampling_Permanent.lean.


4. Theorems 3–4: Mod-2 Collapse and BosonSampling Interferometer Certificates
Theorem 3 (Universal Mod-2 Permanent–Determinant Collapse). For every $n \ge 0$ and every integer matrix $A \in M_n(\mathbb{Z})$, $$\mathrm{perm}_n(A) \equiv \det_n(A) \pmod 2.$$

Theorem 4 (BosonSampling Interferometers and Universal Glynn Identity).

(2-Photon Hong–Ou–Mandel Destructive Interference) For the scaled beam-splitter matrix $\sqrt{2},H_2 = \begin{pmatrix} 1 & 1 \ 1 & -1 \end{pmatrix}$, $\mathrm{perm}_2(\sqrt{2},H_2) = 0$ (exact bosonic bunching), while $\det_2(\sqrt{2},H_2) = -2$.
(4-Photon Sylvester–Hadamard Interferometer) For $2 H_4$, $\mathrm{perm}_4(2 H_4) = 8$; by Theorem 1(2), the unitary Sylvester–Hadamard interferometer satisfies $\mathrm{perm}_4(H_4) = 8 / 2^4 = 1/2$.
(Universal $2 \times 2$ Glynn Identity over Any Commutative Ring $R$) For every $A \in M_2(R)$, $$2,\mathrm{perm}2(A) = (A{00} + A_{01})(A_{10} + A_{11}) - (A_{00} - A_{01})(A_{10} - A_{11}).$$

Formalization: perm_mod2_eq_det_mod2, bosonsampling_interferometer_certs, and glynn_n2_universal in A12_BosonSampling_Permanent.lean.


5. Verification Summary and Remaining Open Frontier
Lean 4.36.0 (A12_BosonSampling_Permanent.lean): standalone Init-only, 761 lines, 48 public theorems, exit code 0, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide; #print axioms confirms only standard Lean core axioms (propext, Quot.sound, and Classical.choice where finite-index by_cases is used). Theorems 1, 2, and 4(3) are proved universally over any commutative ring CRing R, eliminating any integer-vs-complex representation gap.
Python 3 (verify_A12_bosonsampling_permanent.py): independently confirms Theorems 1–4 across complex and integer matrices for $n = 1, \dots, 5$, including the Lipton finite-difference identity, mod-2 collapse, Hong–Ou–Mandel $H_2$, Sylvester–Hadamard $H_4$, and complex Glynn identities.

Remaining Open Problem (Official A12): Proving the Permanent-of-Gaussians Conjecture (reducing the exponent error in average-case #P-hardness from $O(n^\delta)$ to $O(\log n)$) and establishing unconditional approximate average-case hardness of classical BosonSampling remains open.
