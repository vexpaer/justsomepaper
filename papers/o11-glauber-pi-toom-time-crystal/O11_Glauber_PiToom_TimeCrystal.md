Toom's Sparsity Condition and Absolute Stability for Periodically Forced Continuous-Time Glauber $\pi$-Toom Dynamics (Open Quantum Problem O11 — Official Intermediate Target)

Author: Ximing Wang

Target Problem: Open Quantum Problem O11 (Sharp Catalog: Rigorous absolutely stable time crystal in continuous-time open dynamics)
Scope & Resolution Status: Provisional proof candidate for the official no-inertia intermediate target of O11. The repository copy corrects the bad-clock probability factor and autocorrelation threshold identified in review. The full continuous-coordinate underdamped Floquet–Langevin model with inertia at fixed drive period τ as T → 0 remains open.


________________


Abstract
A discrete time crystal is absolutely stable if its subharmonic period-doubled order persists indefinitely in the thermodynamic limit and survives every sufficiently small local perturbation without symmetry or fine-tuning requirements. While Toom (1980) established absolute stability for discrete-time probabilistic cellular automata obeying a space-time error sparsity bound, extending this guarantee to continuous-time open dynamics remained open. In Open Quantum Problem O11, the explicitly designated intermediate target is to establish Toom's sparsity condition and absolute stability for a periodically forced continuous-time Glauber dynamics without inertia on $\mathbb{Z}^2$.


We construct a translation-invariant, finite-range, periodically forced continuous-time Glauber Markov jump process on $({\pm 1}^2)^{\mathbb{Z}^2}$ with strictly positive flip rates everywhere, implementing the two-dimensional $\pi$-Toom NEC anti-majority rule under arbitrary time-dependent local rate perturbations $|\delta c_x^\alpha|\leq\eta$. The intrinsic fault indicators are independent across site-cycle pairs and satisfy the corrected bound $p_{\mathrm{int}}\leq 2e^{-(\Gamma/2-\eta)\tau/2}+2(\Gamma e^{-2\beta\min(J,\Delta)}+2\eta)\tau$. A 3-to-1 hitting-set argument gives the sharper Toom sparsity parameter $\varepsilon=3p_{\mathrm{int}}^{1/3}$ when $p_{\mathrm{int}}\leq1/27$. Combining this with the staggered-gauge equivalence and an explanation-tree Peierls estimate yields persistent period-doubled magnetization and autocorrelation in the infinite-volume process for sufficiently large $\Gamma\tau$, low temperature, and small local rate perturbations. The Lean artifact formalizes selected algebraic and finite combinatorial lemmas only; it does not formalize the stochastic coupling, probability tail, explanation-tree argument, or end-to-end theorem. The Python checks and finite-torus Gillespie simulations are supporting diagnostics, not proofs of those probability estimates.


________________


1. Background and Model Definition
1.1 Context in Open Quantum Problem O11
Machado, Zhuang, Yao, and Zaletel (PRL 131, 180402, 2023) (see also Yao, Nayak, Balents, and Zaletel (2020)) mapped the two-dimensional $\pi$-Toom probabilistic cellular automaton to a continuous-time Floquet–Langevin Hamiltonian dynamics at temperature $T > 0$ and presented numerical evidence for a finite-temperature absolutely stable discrete time crystal, while leaving a rigorous proof of Toom's error sparsity condition open. Recent results address distinct settings: Drechsler, Oreg, and Aharonov (2026) study 4D toric-code quantum memories under Pauli noise, and Ogami and Tajima (2026) prove no-go theorems for undriven equilibrium open systems satisfying detailed balance. As stated on O11, proving Toom's sparsity condition and absolute stability for a periodically forced continuous-time Glauber dynamics without inertia is the central intermediate milestone toward the full Floquet–Langevin problem.
1.2 Periodically Forced Continuous-Time Glauber $\pi$-Toom Dynamics
Let $\Lambda = \mathbb{Z}^2$ (or a finite $L \times L$ periodic torus $\mathbb{Z}_L^2$, with all bounds uniform in $L$). Each lattice site $x \in \Lambda$ carries two Ising spins $\sigma_x = (a_x, b_x) \in {\pm 1}^2$: a primary spin $a_x$ and an auxiliary buffer spin $b_x$. For $x \in \Lambda$, denote the north–east–centre (NEC) neighborhood by $$\mathrm{NEC}(x) := {x,, x + e_1,, x + e_2},$$ and let $\mathrm{maj}(u, v, w) := \mathrm{sgn}(u + v + w) \in {\pm 1}$ for $u, v, w \in {\pm 1}$.


Fix drive period $\tau > 0$, attempt rate $\Gamma > 0$, inverse temperature $\beta = 1/T > 0$, ferromagnetic coupling $J > 0$, and double-well pinning barrier $\Delta > 0$. The unperturbed continuous-time Markov jump process on $({\pm 1}^2)^\Lambda$ has time-periodic local flip rates $c_x^\alpha(a, b; t) > 0$ ($\alpha \in {a, b}$) of period $\tau$:


* Half-period 1 ($t \in [(n-1)\tau,, (n-1)\tau + \tau/2)$, $n \in \mathbb{Z}{\ge 1}$): $$c_x^{b, 0}(a, b; t) = \frac{\Gamma}{1 + \exp!\big(2\beta J, b_x \cdot (-\mathrm{maj}(a{\mathrm{NEC}(x)}))\big)}, \qquad c_x^{a, 0}(a, b; t) = \Gamma e^{-2\beta \Delta}.$$
* Half-period 2 ($t \in [(n-1)\tau + \tau/2,, n\tau)$): $$c_x^{a, 0}(a, b; t) = \frac{\Gamma}{1 + \exp!\big(2\beta J, a_x b_x\big)}, \qquad c_x^{b, 0}(a, b; t) = \Gamma e^{-2\beta \Delta}.$$


Notice that every flip rate is strictly positive everywhere: there is no idealized zero-rate freezing of pinned spins, and the active sublattice relaxes according to exact finite-temperature Glauber dynamics toward its local effective field.


To capture absolute stability, we allow an arbitrary local perturbation $\delta c_x^\alpha(a, b; t)$ (of arbitrary finite interaction range $R$, not required to preserve $\mathbb{Z}2$ spin-flip symmetry, detailed balance, or time-translation periodicity $t \mapsto t + \tau$) such that the perturbed rates $c_x^\alpha = c_x^{\alpha, 0} + \delta c_x^\alpha$ remain nonnegative and satisfy $$\sup{x, \alpha, a, b, t} \big|\delta c_x^\alpha(a, b; t)\big| \le \eta.$$


________________


2. Main Theorem
For each space-time cell $(x, n) \in \Lambda \times \mathbb{Z}{\ge 1}$, define the stroboscopic $\pi$-Toom error event $$E{x, n} := \Big{ a_x(n\tau) \ne -\mathrm{maj}!\big(a_x((n-1)\tau),, a_{x+e_1}((n-1)\tau),, a_{x+e_2}((n-1)\tau)\big) \Big}.$$


Theorem 1 (Toom's Sparsity Condition and Absolute Stability for Continuous-Time Glauber $\pi$-Toom Dynamics). Set $$p_{\mathrm{int}}(\beta, \Gamma\tau, \eta) := 2 \exp!\left(-\frac{(\Gamma/2 - \eta)\tau}{2}\right) + 2\Big(\Gamma e^{-2\beta \min(J, \Delta)} + 2\eta\Big)\tau,$$ assuming $\eta < \Gamma/2$. Then:


1. (Toom's Sparsity Condition) For every finite subset $S \subset \Lambda \times \mathbb{Z}_{\ge 1}$ (uniformly in system size $L$ and in the infinite-volume limit $\Lambda = \mathbb{Z}^2$): $$\mathbb{P}!\left(\forall (x, n) \in S,; E_{x, n}\right) \le \min!\Big{\big(3, p_{\mathrm{int}}^{1/3}\big)^{|S|},; \big((3, p_{\mathrm{int}})^{1/7}\big)^{|S|}\Big}.$$
2. (Persistent Period-Doubled Order & Absolute Stability) Let $C_{\mathrm{Toom}}:=32\cdot48^4=169{,}869{,}312$. Whenever $\varepsilon:=3p_{\mathrm{int}}^{1/3}$ satisfies $C_{\mathrm{Toom}}\varepsilon<\frac15$ (for example, at $\Gamma\tau=320$, $\beta\min(J,\Delta)=45$, $\eta\leq10^{-35}$, the corrected bound gives $C_{\mathrm{Toom}}\varepsilon<2.17\times10^{-3}<1/100$), the infinite-volume dynamics initialized in all-$+1$ primary spins obeys $(-1)^N\mathbb E_+[a_0(N\tau)]\geq1-\frac{2C_{\mathrm{Toom}}\varepsilon}{1-C_{\mathrm{Toom}}\varepsilon}>0$ for all $N\geq1$. The symmetric mixture of all-$+1$ and all-$-1$ initial primary configurations obeys $(-1)^N\langle a_0(0)a_0(N\tau)\rangle\geq1-\frac{4C_{\mathrm{Toom}}\varepsilon}{1-C_{\mathrm{Toom}}\varepsilon}>0$. At $C_{\mathrm{Toom}}\varepsilon\leq1/100$, these bounds are $97/99$ and $95/99$, respectively. The perturbations covered are bounded time-dependent local rate perturbations; this does not claim stability under arbitrary local CPTP perturbations of a quantum channel.


________________


3. Harris Graphical Construction and Intrinsic Fault Domination
Because all perturbed rates are uniformly bounded above by $\Gamma + \eta$ and have finite range, the infinite-volume process on $\mathbb{Z}^2$ is uniquely constructed via the standard Harris graphical representation.


For each $(x, \alpha) \in \Lambda \times {a, b}$, notice that in the active half-period of $\alpha$:


* When $\alpha_x$ disagrees with its target spin, its flip rate is at least $$r_{\mathrm{good}} := \frac{\Gamma}{1 + e^{-2\beta J}} - \eta \ge \frac{\Gamma}{2} - \eta > 0.$$
* When $\alpha_x$ agrees with its target spin (or during its pinned half-period), its flip rate is at most $$r_{\mathrm{bad}} := \Gamma e^{-2\beta \min(J, \Delta)} + \eta.$$
* The residual difference between the actual downhill rate and $r_{\mathrm{good}}$ is at most $\Gamma/2 + 2\eta$, which only helps alignment when it occurs.


Attach to each $(x, \alpha) \in \Lambda \times {a, b}$ two mutually independent Poisson point processes on $[0, \infty)$:


* $\mathcal{P}x^{\alpha, \mathrm{good}}$ of rate $r{\mathrm{good}}$: upon ringing during the active half-period of $\alpha$, sets $\alpha_x$ to its current local target ($-\mathrm{maj}(a_{\mathrm{NEC}(x)})$ for $\alpha = b$; $b_x$ for $\alpha = a$).
* $\mathcal{P}x^{\alpha, \mathrm{bad}}$ of rate $r{\mathrm{bad}} + \eta = \Gamma e^{-2\beta \min(J, \Delta)} + 2\eta$: dominates all uphill thermal flips, all pinned-spin thermal escapes, and all perturbation-induced flips via standard thinning of independent Poisson processes.


For each space-time cell $(x, n) \in \Lambda \times \mathbb{Z}{\ge 1}$, define the intrinsic fault indicator $I{x, n} \in {0, 1}$ to be $1$ iff at least one of the following four local clock events occurs during cycle $n = [(n-1)\tau, n\tau)$:


1. $\mathcal{P}_x^{a, \mathrm{bad}}$ rings in $[(n-1)\tau, (n-1)\tau + \tau/2)$;
2. $\mathcal{P}_x^{b, \mathrm{good}}$ fails to ring in $[(n-1)\tau, (n-1)\tau + \tau/2)$, or $\mathcal{P}_x^{b, \mathrm{bad}}$ rings in $[(n-1)\tau, (n-1)\tau + \tau/2)$;
3. $\mathcal{P}_x^{b, \mathrm{bad}}$ rings in $[(n-1)\tau + \tau/2, n\tau)$;
4. $\mathcal{P}_x^{a, \mathrm{good}}$ fails to ring in $[(n-1)\tau + \tau/2, n\tau)$, or $\mathcal{P}_x^{a, \mathrm{bad}}$ rings in $[(n-1)\tau + \tau/2, n\tau)$.


Lemma 2 (Independence and Single-Cell Domination).


The random variables ${I_{x,n}}$ are mutually independent, with $\mathbb P(I_{x,n}=1)\leq 2e^{-r_{\mathrm{good}}\tau/2}+2(1-e^{-(r_{\mathrm{bad}}+\eta)\tau})\leq p_{\mathrm{int}}$, where $r_{\mathrm{bad}}+\eta=\Gamma e^{-2\beta\min(J,\Delta)}+2\eta$. The two bad-clock processes each contribute a total interval of length $\tau$ per cycle, across their two half-periods.
2. (Deterministic Harris Update) Pointwise on the probability space, if $I_{y, n} = 0$ for all $y \in \mathrm{NEC}(x)$, then $E_{x, n}$ does not occur: $a_x(n\tau) = -\mathrm{maj}(a_{\mathrm{NEC}(x)}((n-1)\tau))$. Equivalently, $$E_{x, n} \subseteq \bigcup_{y \in \mathrm{NEC}(x)} { I_{y, n} = 1 }.$$


Proof. Mutual independence follows because each indicator uses only the Poisson clocks at its own site during its own cycle. The two bad-clock processes each occupy two disjoint half-period intervals, whose combined length is $\tau$ per component; hence their joint bad-event probability is at most $2(1-e^{-(r_{\mathrm{bad}}+\eta)\tau})$. The two good-clock failure events contribute $2e^{-r_{\mathrm{good}}\tau/2}$. Using $1-e^{-u}\leq u$ gives the corrected upper bound $p_{\mathrm{int}}$. If all three NEC sites are fault-free, the pinned primary spins remain fixed during the first half, the auxiliary spin aligns at least once, the auxiliary spin remains fixed during the second half, and the primary spin aligns at least once. Thus the stroboscopic update is exactly the $\pi$-Toom rule.


________________


4. Combinatorial Proof of Toom's Sparsity Condition
Let $S \subset \Lambda \times \mathbb{Z}{\ge 1}$ be any finite set of space-time cells, and write $\mathrm{NEC}(x, n) := \mathrm{NEC}(x) \times {n}$. By Lemma 2(2), the event $\bigcap{c \in S} E_c$ implies that the random set of active intrinsic faults $H := {h \in \bigcup_{c \in S} \mathrm{NEC}(c) : I_h = 1}$ is a hitting set for ${\mathrm{NEC}(c) : c \in S}$.
4.1 Route A: Greedy 7-Packing Bound (Direct Independent Subfamily)
Lemma 3 (Greedy 7-Packing Theorem). Every finite set $S \subset \mathbb{Z}^2 \times \mathbb{Z}$ contains a subset $S' \subseteq S$ with $|S'| \ge |S|/7$ whose NEC neighborhoods ${\mathrm{NEC}(c) : c \in S'}$ are pairwise disjoint.


Proof. Two cells $c_1 = (x_1, y_1, t_1)$ and $c_2 = (x_2, y_2, t_2)$ satisfy $\mathrm{NEC}(c_1) \cap \mathrm{NEC}(c_2) \ne \emptyset$ iff $t_1 = t_2$ and $(x_2 - x_1, y_2 - y_1) \in {0, e_1, e_2} - {0, e_1, e_2} = {(0,0), (\pm 1, 0), (0, \pm 1), (1, -1), (-1, 1)}$, a set of exact cardinality $7$. Greedily selecting $c \in S$ and removing all at most $7$ conflicting cells in $S$ produces by induction a pairwise NEC-disjoint subset $S' \subseteq S$ with $7 |S'| \ge |S|$ (proved completely in Lean 4 theorems nec_conflict_bound_7 and greedy_seven_packing). $\square$


Because the events $\big{\bigcup_{h \in \mathrm{NEC}(c)} {I_h = 1}\big}{c \in S'}$ depend on pairwise disjoint sets of independent random variables, each with probability at most $3 p{\mathrm{int}}$, $$\mathbb{P}!\left(\forall c \in S,; E_c\right) \le (3 p_{\mathrm{int}})^{|S'|} \le \Big((3 p_{\mathrm{int}})^{1/7}\Big)^{|S|}.$$
4.2 Route B: Sharper 3-to-1 Hitting-Set Bound
Lemma 4 (3-to-1 Hitting-Set Lower Bound). For every finite $S \subset \mathbb{Z}^2 \times \mathbb{Z}$, if $H \subset \mathbb{Z}^2 \times \mathbb{Z}$ hits $\mathrm{NEC}(c)$ for every $c \in S$, then $3 |H| \ge |S|$.


Proof. Every $h = (x, y, t) \in H$ belongs to $\mathrm{NEC}(c)$ for at most three cells $c \in {(x, y, t),, (x - 1, y, t),, (x, y - 1, t)}$, so $S \subseteq \bigcup_{h \in H} \mathrm{NEC}^{-1}(h)$ has cardinality at most $3 |H|$ (proved completely in Lean 4 theorem nec_hitting_set_three_to_one). $\square$


For $m=|S|$, put $n=|U|\leq3m$, $k=\lceil m/3\rceil$, and $X=\sum_{h\in U}I_h$. The hitting-set lemma implies $X\geq k$ whenever all $E_c$ occur. If $p_{\mathrm{int}}\leq1/27$, the Chernoff bound gives $\mathbb P(X\geq k)\leq(e\,np_{\mathrm{int}}/k)^k\leq(9e p_{\mathrm{int}})^k\leq(9e p_{\mathrm{int}})^{m/3}\leq(3p_{\mathrm{int}}^{1/3})^m$, since $9e<27$. If $p_{\mathrm{int}}>1/27$, then $3p_{\mathrm{int}}^{1/3}>1$ and the same sparsity inequality is trivial.


________________


5. Staggered-Gauge Equivalence, Peierls Bound, and Persistent Period-Doubled Autocorrelation
Define the staggered primary spins $\tilde a_x(n) := (-1)^n a_x(n\tau) \in {\pm 1}$ for $n \ge 0$. Because $\mathrm{maj}(-u, -v, -w) = -\mathrm{maj}(u, v, w)$, the $\pi$-Toom update rule in original coordinates is identically equivalent to the standard NEC majority rule in staggered coordinates (formalized in Lean 4 theorem staggered_pi_toom_eq_nec_maj): $$a_x(n\tau) = -\mathrm{maj}!\big(a_{\mathrm{NEC}(x)}((n-1)\tau)\big) \iff \tilde a_x(n) = \mathrm{maj}!\big(\tilde a_{\mathrm{NEC}(x)}(n-1)\big).$$ In particular, $E_{x, n}$ coincides with the error event of the standard 2D NEC majority automaton for $\tilde a$.


Initialized in all-$+1$ primary spins, if the root itself is a noise point, count the singleton root as the $k=1$, zero-edge case. Otherwise Gács (2021, Lemma 2.3) gives an explanation tree rooted at $(0,N)$ with $k\geq1$ error vertices and at most $4(k-1)$ edges. For a graph of maximum degree $r=12$, the number of rooted plane tree shapes with $m$ edges is at most $4^m$, their embeddings with fixed root at most $r^m$, and binary fault labels at most $2^{m+1}$. Thus there are at most $2(8r)^m=2\cdot96^m$ labelled embedded trees for each $m$. Summing over $m\leq4(k-1)$ is bounded by $C_{\mathrm{Toom}}^k$ with $C_{\mathrm{Toom}}=2\cdot96^4=32\cdot48^4$. Applying Toom sparsity to the $k$ error vertices yields $\mathbb P(\tilde a_0(N)=-1)\leq\sum_{k\geq1}(C_{\mathrm{Toom}}\varepsilon)^k=C_{\mathrm{Toom}}\varepsilon/(1-C_{\mathrm{Toom}}\varepsilon)$. The autocorrelation lower bound is positive when $C_{\mathrm{Toom}}\varepsilon<1/5$; the magnetization bound alone only requires $<1/3$. The Peierls estimate is carried out directly on $\mathbb Z^2$; the finite-torus simulations are numerical diagnostics, and no uniform finite-torus Peierls bound is claimed here.


________________


6. Relation to the Full Underdamped Floquet–Langevin Problem (Scope Boundary)
In the continuous-coordinate underdamped Floquet–Langevin model of Machado, Zhuang, Yao, and Zaletel (2023), each site carries $(q_x^\alpha,p_x^\alpha)\in\mathbb R^2$ coupled to Langevin baths. The discrete-spin Harris domination above does not establish the required low-temperature error bound for this continuous-coordinate model. The separatrix discussion in the original draft is exploratory and is not a proved obstruction theorem; resolving the fixed-period, low-temperature error estimate remains open.


________________


7. Formal Verification and Direct Continuous-Time Simulation
1. Standalone Lean 4.36.0 formalization: the source reports a clean Init-only build with no sorry/admit/custom axioms. It proves the staggered-gauge identity, a finite Boolean good-ring abstraction, the 7-conflict/packing lemmas, the 3-to-1 hitting-set lemma, and a rational arithmetic implication. It does not formalize the actual stochastic Harris construction, independence or probability bounds, the Chernoff estimate, the explanation-tree count, or the main stability theorem.
2. Python verification: exhaustive finite checks of the staggered-gauge identity and Boolean update abstraction; 500 randomized finite-set checks; a floating-point parameter audit plus exact Fraction arithmetic for the final 97/99 and 95/99 conversions; and finite-size Gillespie simulations on a 16×16 torus. These are reproducibility and sanity checks, not a proof of the infinite-volume probability estimates.


________________


References
* Open Quantum Problem O11 (Rigorous absolutely stable time crystal in continuous-time open dynamics, Sharp Catalog).
* F. Machado, Q. Zhuang, N. Y. Yao, and M. P. Zaletel, Absolutely Stable Time Crystals at Finite Temperature, Phys. Rev. Lett. 131, 180402 (2023).
* P. Gács, A new version of Toom's proof, arXiv:2105.05968 (2021), streamlining A. L. Toom (1980) and P. Berman & J. Simon (1988).
* T. Rakovszky, S. Gopalakrishnan, and C. von Keyserlingk, Defining Stable Phases of Open Quantum Systems, Phys. Rev. X 14, 041031 (2024).

## Review corrections applied in this repository copy

- The intrinsic bad-clock event spans four half-cycle intervals: two bad-clock processes each run over both halves. The single-cell upper bound therefore uses $2(1-e^{-q_{\rm bad}\tau})\leq2q_{\rm bad}\tau$, not $q_{\rm bad}\tau$.
- The Chernoff tail is written with the standard bound $(e\mu/k)^k$.
- The autocorrelation positivity condition is $C_{\rm Toom}\varepsilon<1/5$; $1/3$ only suffices for the magnetization bound.
- The explanation-tree citation is Gács (2021), Lemma 2.3. The direct plane-tree overcount used for the displayed constant is included above.
- The proof claim is restricted to the infinite-volume no-inertia Glauber model. The full underdamped Floquet–Langevin O11 problem remains open.
