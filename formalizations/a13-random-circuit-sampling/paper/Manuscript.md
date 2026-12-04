> Archived working manuscript copied from the supplied Drive document. It records scoped algebraic and formalization progress, not a novel mathematical proof. The priority review and technical corrections are documented in the parent README.

Approximate Hardness of Random-Circuit Sampling (Open Quantum Problem A13): Movassagh's Rational Cayley Path, Circuit-Amplitude Polynomial Degree Laws, Forward-Difference Annihilation, and LXEB Collision-Variance Algebra
Catalog Reference: Open Quantum Problems — A13 (Approximate hardness of random-circuit sampling, Sharp · Open, https://openquantumproblems.com/p/A13)
Classification & Scope: Improved (exact arbitrary-ring algebraic, polynomial-interpolation, and machine-checked Lean 4.36.0 structural formalization). The full official A13 question—proving robust approximate average-case hardness of 2D grid random-circuit sampling strong enough to rule out polynomial-time classical sampling up to constant total-variation error—remains open.
1. Problem Context and Prior Art
Open Quantum Problem A13 addresses the complexity-theoretic foundation of Random Circuit Sampling (RCS) quantum advantage proposals on 2D qubit grids:


Consider $n$ qubits on a square grid with polynomial-depth random two-qubit gates. Prove robust average-case hardness of approximating the output probabilities of random quantum circuits to additive error $2^{-n} / \mathrm{poly}(n)$ (sufficient, via Stockmeyer's algorithm and anti-concentration, to rule out efficient classical simulation unless the Polynomial Hierarchy collapses).


Landmark prior results establish the exact algebraic pipeline behind RCS hardness reductions:


* Bouland, Fefferman, Nirkhe, and Vazirani (On the complexity and verification of quantum random circuit sampling, Nature Physics 15, 2019, arXiv:1803.04402): introduced worst-to-average-case polynomial interpolation of RCS output probabilities via truncated gate perturbations.
* Movassagh (Cayley path and quantum computational supremacy, arXiv:1909.06210, 2019/2020): replaced truncated Taylor expansions with the rational Cayley path $f(t) = (I + i t H)(I - i t H)^{-1}$, which stays strictly unitary for every real $t$ while keeping circuit output probabilities as low-degree rational functions of $t$, substantially tightening the robustness threshold.


This work delivers a 1-to-1 machine-checked Lean 4.36.0 (Init-only) formalization (A13_Random_Circuit_Sampling.lean, 1,240 lines, 97 theorems, 0 sorry, 0 warnings, 0 native_decide, 0 custom axioms—using only [propext, Quot.sound]) together with an independent Python 3 verification suite (verify_A13_random_circuit_sampling.py), proving four exact universal theorem groups over arbitrary commutative rings CRing R and their complexifications Gauss R = R[i] ($\mathbb{Z}[i] \subset \mathbb{C}$ and $\mathbb{C} = \mathrm{Gauss},\mathbb{R}$):


1. Movassagh's Rational Cayley Path & Involutory Quadratic Unitary Path over any CRing R (Theorem 1).
2. Exact $m$-Layer Circuit-Amplitude & Output-Probability Polynomial Degree Laws over any CRing R (Theorem 2).
3. Universal $(D+1)$-th Forward-Difference Annihilation via the discrete Leibniz rule and Exact LXEB Collision-Variance & Uniformity Characterization (Theorem 3).
4. Three Concrete Zero-Axiom Lean Kernel Certificates on Pauli-$X$ Cayley unitarity at $t = 2$, 2-layer degree-$8$ circuit 9th forward-difference annihilation, and 2-qubit LXEB uniform vs. peaked collision excess (Theorem 4).
2. Main Theorems (1-to-1 with A13_Random_Circuit_Sampling.lean)
Theorem 1: Movassagh's Rational Cayley Path over Any Commutative Ring CRing R
Let CRing R be any commutative ring with unity, $\mathrm{Gauss},R = R[i]$ its complexification with conjugation star, and $H \in M_d(\mathrm{Gauss},R)$ any Hermitian matrix ($H^\dagger = H$). For any $t \in R$, define $A(t) = I_d + i t H$ and $B(t) = I_d - i t H$.


1. Adjoint Duality & Normal-Form Commutation (cayley_dag_num, cayley_dag_den, cayley_num_mul_den, cayley_comm): $$A(t)^\dagger = B(t), \qquad B(t)^\dagger = A(t), \qquad A(t) B(t) = B(t) A(t) = I_d + t^2 H^2.$$
2. Universal Cayley Transform Unitarity (cayley_transform_unitary): Whenever $C \in M_d(\mathrm{Gauss},R)$ is a two-sided inverse of $B(t)$ ($C B(t) = I_d = B(t) C$), the Cayley transform $U(t) = A(t) C = (I_d + i t H)(I_d - i t H)^{-1}$ is exact unitary: $U(t)^\dagger U(t) = I_d = U(t) U(t)^\dagger$.
3. Closed-Form Involutory Quadratic Cayley Path (cayleyInvolutory_zero, cayleyInvolutory_one, cayleyInvolutory_unitary): For any involutory Hermitian generator ($H^\dagger = H$ and $H^2 = I_d$, covering all Pauli gates, SWAP, CNOT, and reflections), define the cleared-denominator quadratic path $\tilde{U}(t) := (1 - t^2) I_d + 2 i t H$. Universally over ANY CRing R (zero divisions): $$\tilde{U}(0) = I_d, \qquad \tilde{U}(1) = 2 i H, \qquad \tilde{U}(t)^\dagger \tilde{U}(t) = (1 + t^2)^2 I_d.$$
Theorem 2: Exact Circuit-Amplitude & Output-Probability Polynomial Degree Laws
Over any CRing R, define Horner polynomial evaluation polyEval cs t and HasPolyDeg D f ($\exists,\text{cs},, |\text{cs}| \le D + 1 \wedge \forall t,, f(t) = \mathrm{polyEval}(\text{cs}, t)$), proved closed under addition (hasPolyDeg_add), multiplication (hasPolyDeg_mul, adding degrees $D_1 + D_2$), and finite sums (hasPolyDeg_finSum).


1. Universal $m$-Layer Circuit Degree Bound (circuitProd_poly_degree): If each of $m$ circuit layers $G_1(t), \dots, G_m(t) \in M_d(R)$ has every entry of degree $\le \delta$ in $t$, then EVERY entry of the layered circuit product $C(t) = G_1(t) \cdots G_m(t)$ has degree $\le m \cdot \delta$.
2. Output-Probability Degree Doubling Law (outputProb_poly_degree): For any complexified amplitude $\mathrm{amp} : R \to \mathrm{Gauss},R$ whose real and imaginary parts each have degree $\le D$ in $t$, the squared output probability $|\mathrm{amp}(t)|^2 = \mathrm{Re}(\mathrm{amp}(t))^2 + \mathrm{Im}(\mathrm{amp}(t))^2$ has degree $\le 2 D$ (giving degree $\le 4 m$ for an $m$-layer involutory Cayley circuit).
Theorem 3: Forward-Difference Annihilation & LXEB Collision-Variance Algebra
1. Discrete Leibniz Rule & Universal Forward-Difference Annihilation (fwdDiff_mul_id, fwdDiff_polyEval_zero, fwdDiff_of_hasPolyDeg): Over ANY CRing R, the $(m+1)$-th forward difference satisfies the exact discrete Leibniz identity $$\Delta^{m+1}\bigl(t \cdot g(t)\bigr)(x) ;=; x \cdot \Delta^{m+1} g(x) + (m + 1) \cdot \Delta^m g(x + 1),$$ which implies without binomial coefficients or divisions that for EVERY polynomial $f : R \to R$ of degree $\le D$ and every $m > D$, $$\Delta^m f(x) ;=; 0 \qquad \forall x \in R.$$ In particular, worst-case RCS output probabilities at $t = 0$ are algebraically determined by $D + 1$ shifted evaluations along the Cayley path.
2. Exact LXEB Collision-Variance Identity (collision_variance_identity): Over ANY CRing R, for any $N \in \mathbb{N}$ and any weight vector $w : \mathrm{Fin},N \to R$, $$2 N \sum_{x=0}^{N-1} w(x)^2 - 2 \left(\sum_{x=0}^{N-1} w(x)\right)^2 ;=; \sum_{x=0}^{N-1} \sum_{y=0}^{N-1} \bigl(w(x) - w(y)\bigr)^2.$$
3. Universal LXEB Cauchy–Schwarz Lower Bound & Uniformity Equivalence (xeb_collision_lower_bound, xeb_collision_eq_iff_uniform): Over $\mathbb{Z}$ (hence $\mathbb{Q}$ and cleared-denominator distributions), $$N \sum_{x=0}^{N-1} w(x)^2 ;\ge; \left(\sum_{x=0}^{N-1} w(x)\right)^2,$$ with equality if and only if $w(x) = w(y)$ for all $x, y$ (i.e., the linear cross-entropy score $F_{\mathrm{XEB}} = N \sum_x p(x)^2 - 1 \ge 0$ vanishes iff the output distribution is strictly uniform).
Theorem 4: Concrete Machine-Checked Certificates
The Lean file certifies three concrete instances via kernel reduction (decide, zero custom axioms):


* cert_cayley_pauliX_t2: At $t = 2$, the Pauli-$X$ Cayley gate $\tilde{U}_X(2) = -3 I_2 + 4 i X$ satisfies $\tilde{U}_X(2)^\dagger \tilde{U}_X(2) = 25 I_2 = (1 + 2^2)^2 I_2$.
* cert_cayley_2layer_degree8: For the 2-layer Cayley circuit $C(t) = \tilde{U}_Z(t) \tilde{U}X(t)$, the output probability $p(t) = |C(t){0,0}|^2$ satisfies $p(0) = 1$ and $\Delta^9 p(0) = 0$.
* cert_xeb_uniform_vs_peaked: On $n = 2$ qubits ($N = 4$), uniform $w = (1,1,1,1)$ has collision excess $0$, whereas non-uniform $w = (0,1,1,2)$ has collision excess $8 > 0$.
3. Verification Summary and Open Status
* Independent Python 3 Verification (verify_A13_random_circuit_sampling.py): Passed all randomized and exact checks for Theorems 1–4 (including 2-layer and 3-layer Cayley circuits).
* Standalone Lean 4.36.0 Verification (A13_Random_Circuit_Sampling.lean): Compiled cleanly ($HOME/.elan/bin/lean) with exit code 0, 1,240 lines, 97 theorems, 0 sorry, 0 warnings, 0 native_decide, and 0 custom axioms (audited via #print axioms on all 14 top-level theorems).
* Honest Scope Statement: This deliverable establishes Improved arbitrary-ring algebraic, polynomial-interpolation, and machine-checked formalization progress on Open Quantum Problem A13. The full official A13 problem—robust approximate average-case hardness of 2D random-circuit sampling up to inverse-exponential / total-variation error—remains open.