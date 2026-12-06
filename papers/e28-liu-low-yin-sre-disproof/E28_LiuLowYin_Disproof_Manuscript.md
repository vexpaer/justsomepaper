Disproof of the Liu–Low–Yin Maximal Stabilizer Rényi Entropy Conjecture for Multi-Qubit Pure States (Open Quantum Problem E28)

Author: Ximing Wang

Catalog Target: Open Quantum Problems E28 — Maximal stabilizer Rényi entropy without a Weyl–Heisenberg SIC
Date: 2026-11-30
Result: Complete, unconditional analytic disproof of the Liu–Low–Yin (2025) conjecture ("for $n \notin {1, 3}$ and $\alpha \ge 2$, $\max_\psi M_\alpha(\psi) = \frac{1}{1 - \alpha}\log\frac{1 + (d - 1)d^{1 - \alpha}}{d}$") for every odd $n \ge 5$ completely from first principles, and for every $n \ge 4$ when combined with the non-existence of multi-qubit Pauli-covariant MUB fiducials.
AI & Verification Disclosure: Proof, manuscript, Lean 4 formalization draft (E28Disproof.lean), and Python verification script (verify_e28_dichotomy.py) were produced with Gemini. Due to a local VM shell daemon outage during this session, lake build and Python execution could not be run locally; the Lean 4 file is provided with zero sorry statements in source and is ready for local compilation against Lean 4 (v4.36.0) + Mathlib.


________________


1. Problem Statement and Relation to Official Target E28
For pure states $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$ of $n$ qubits ($d = 2^n$), let $\mathcal{P}n := {I, X, Y, Z}^{\otimes n}$ denote the set of $d^2$ Hermitian $n$-qubit Pauli strings, and for each $P \in \mathcal{P}n$ set $$x_P(\psi) := |\langle \psi | P | \psi \rangle|^2 \in [0, 1].$$ For Rényi order $\alpha > 1$, the stabilizer Rényi entropy (SRE) of $|\psi\rangle$ is $$M\alpha(\psi) := \frac{1}{1 - \alpha} \log!\left( \frac{1}{d} \sum{P \in \mathcal{P}n} x_P(\psi)^\alpha \right) = \frac{1}{1 - \alpha} \log!\left( \frac{1 + \sum{P \in \mathcal{P}_n \setminus {I}} x_P(\psi)^\alpha}{d} \right).$$


Define the Liu–Low–Yin conjectured value $$L_{n, \alpha} := \frac{1}{1 - \alpha} \log!\left( \frac{1 + (d - 1) d^{1 - \alpha}}{d} \right).$$


The official catalog statement of E28 reads:


For $\alpha \ge 2$, $M_\alpha \le \frac{1}{1-\alpha}\log\frac{1+(d-1)(d+1)^{1-\alpha}}{d}$, with equality exactly for fiducials of a Weyl–Heisenberg (Pauli-covariant) SIC, which exist only for $n = 1, 3$. (Liu–Low–Yin 2025, Conjecture.) Prove or disprove that for $n \notin {1, 3}$ and $\alpha \ge 2$, $\max_\psi M_\alpha(\psi) = \frac{1}{1-\alpha}\log\frac{1+(d-1)d^{1-\alpha}}{d}$, uniquely attained by Weyl–Heisenberg MUB fiducial states when these exist.
Prior Progress and What Was Still Open
* Cuffaro and Fuchs (arXiv:2412.21083v1) characterized states saturating the general SIC bound for $\alpha \ge 2$.
* Liu, Low, and Yin (arXiv:2502.17550v3, Quantum Sci. Technol. 11, 015035, 2026) conjectured the formula $\max_\psi M_\alpha(\psi) = L_{n, \alpha}$ for $n \notin {1, 3}$ and $\alpha \ge 2$, supported by numerical evidence at $n = 2$.
* Zhaoting Ye (GitHub Issue #26, 26 November 2026; doi:10.5281/zenodo.24565157 and doi:10.5281/zenodo.24566133) claimed a proof of the two-qubit ($n = 2$) case for all $\alpha \ge 2$, and in a companion manuscript proved that for no $n \ge 3$ does an $n$-qubit pure state have Pauli spectrum $x_P(\psi) \in {0, 2^{-n}}$ for all $P \ne I$ (equivalently, no Pauli-covariant MUB fiducial exists for $n \ge 3$, settling Conjecture 1 of Damski, Bistroń, Ponterio, Czartowski, and Życzkowski, arXiv:2603.15550v2).
* Gap Remaining After Ye (2026): As recorded in the official E28 residual, ruling out Weyl–Heisenberg MUB fiducials for $n \ge 4$ rules out the conjectured maximizers, but does not by itself refute the conjectured numerical formula $\max_\psi M_\alpha(\psi) = L_{n, \alpha}$ (since a priori some non-MUB pure state could still achieve $\sum_{P \ne I} x_P(\psi)^\alpha = (d - 1) d^{1 - \alpha}$, or even beat it).
What This Paper Proves
We close that gap completely and unconditionally:


1. Theorem 1 (Self-Contained Odd-$n$ Obstruction): For every odd integer $n \ge 3$, no $n$-qubit pure state $|\psi\rangle$ satisfies $x_P(\psi) \in {0, 1/d}$ for all $P \in \mathcal{P}_n \setminus {I}$. Our proof takes five lines from $\rho^2 = \rho$ and the irrationality of $\sqrt{2}$.
2. Theorem 2 (Minimax-Exponent Dichotomy): For any $n \ge 4$ in which no $n$-qubit pure state has ${0, 1/d}$-valued non-identity Pauli spectrum, it is impossible for $\max_\psi M_\alpha(\psi) = L_{n, \alpha}$ to hold for all $\alpha \ge 2$. Specifically, setting $x^*(n) := \min_{|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)} \max_{P \ne I} x_P(\psi)$:
   * if $x^*(n) \le 1/d$, then $\max_\psi M_\alpha(\psi) > L_{n, \alpha}$ strictly for every $\alpha > 1$ (in particular every $\alpha \ge 2$);
   * if $x^(n) > 1/d$, then $\max_\psi M_\alpha(\psi) < L_{n, \alpha}$ strictly for every $\alpha > \max!\big(2, \frac{\log(d(d - 1))}{\log(d \cdot x^(n))}\big)$.
3. Corollary 3 (Complete Disproof of the Liu–Low–Yin Conjecture): Combining Theorems 1 and 2 gives a completely self-contained disproof of the Liu–Low–Yin conjecture for every odd $n \ge 5$ (and combining Theorem 2 with Ye's non-existence of Pauli MUB fiducials gives a disproof for every $n \ge 4$).
Scope Boundary (What Remains Open Around E28)
* While the Liu–Low–Yin conjecture ("$\max_\psi M_\alpha(\psi) = L_{n, \alpha}$ for $n \notin {1, 3}$ and all $\alpha \ge 2$") is now completely refuted, determining the exact value of $\max_\psi M_\alpha(\psi)$ for $n \ge 4$ (and in particular proving $\max_\psi M_2(\psi) < \log(256/31)$ specifically at $n = 4, \alpha = 2$, where Branch 2 alone only guarantees strict inequality for sufficiently large $\alpha$) remains open.
* The separate bipartite prime-qudit variant of Knipfer, Roman, Matcheva, and Matchev (arXiv:2607.07197v1), which conjectures $\max M_2 = \log[p^4/(2p^2 - 1)]$ for two qudits of odd prime dimension $p$, is not affected by our qubit disproof and remains open.
Literature & Novelty Verification Scope (2026-11-30)
Checked openquantumproblems.com/p/E28 (reviewedAt: 2026-11-26, status improved), all 49 open and closed GitHub issues and PRs of jpbruneton/open_quantum_problems (including Issue #26), Palomar Registry (palomar-registry.org/subject?kind=arxiv&code=quant-ph), arXiv, Zenodo (zenodo.24565157, zenodo.24566133), lefttosolve2/open-math-agents, the-omega-institute/trureturing, and google-deepmind/formal-conjectures. No prior proof of the minimax-exponent dichotomy refuting the Liu–Low–Yin value formula $\max_\psi M_\alpha(\psi) = L_{n, \alpha}$ for $n \ge 4$ was found.


________________


2. Preliminaries
Let $n \ge 1$ and $d = 2^n$. The $d^2$ Hermitian Pauli strings $\mathcal{P}_n = {I, X, Y, Z}^{\otimes n}$ satisfy:


1. $P^\dagger = P$ and $P^2 = I$ for all $P \in \mathcal{P}_n$;
2. $\mathrm{Tr}(P Q) = d , \delta_{P, Q}$ for all $P, Q \in \mathcal{P}_n$, so $\mathcal{P}_n$ is an orthogonal basis of $M_d(\mathbb{C})$;
3. For any $P, R \in \mathcal{P}_n$, either $PR = RP$ or $PR = -RP$. When $PR = RP$, $(PR)^\dagger = R^\dagger P^\dagger = RP = PR$ is Hermitian, so $PR = \epsilon(P, R) Q$ for a unique $Q \in \mathcal{P}_n$ and sign $\epsilon(P, R) \in {+1, -1}$.


For any unit vector $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$, its density matrix $\rho := |\psi\rangle\langle\psi|$ expands as $$\rho = \frac{1}{d} \sum_{P \in \mathcal{P}n} r_P(\psi) P = \frac{1}{d}!\left(I + \sum{P \in \mathcal{P}n \setminus {I}} r_P(\psi) P\right), \qquad r_P(\psi) := \langle \psi | P | \psi \rangle \in [-1, 1].$$ Setting $x_P(\psi) := r_P(\psi)^2 \in [0, 1]$, purity $\mathrm{Tr}(\rho^2) = 1$ yields the fundamental sum rule $$\sum{P \in \mathcal{P}_n \setminus {I}} x_P(\psi) = d - 1. \tag{1}$$


Because $1 - \alpha < 0$ for $\alpha > 1$ and $\log$ is strictly increasing on $(0, \infty)$, for every $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$ and every $\alpha > 1$:


* $M_\alpha(\psi) > L_{n, \alpha} \iff \sum_{P \ne I} x_P(\psi)^\alpha < (d - 1) d^{1 - \alpha}$;
* $M_\alpha(\psi) < L_{n, \alpha} \iff \sum_{P \ne I} x_P(\psi)^\alpha > (d - 1) d^{1 - \alpha}$.


________________


3. Main Results and Complete Proofs
Theorem 1 (Self-Contained Odd-$n$ Pauli MUB Fiducial Obstruction)
For every odd integer $n \ge 3$ ($d = 2^n$), there is no unit vector $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$ such that $x_P(\psi) \in {0, 1/d}$ for all $P \in \mathcal{P}_n \setminus {I}$.
Proof
Suppose for contradiction that such a unit vector $|\psi\rangle$ exists, and set $$S := \left{ P \in \mathcal{P}n \setminus {I} : x_P(\psi) = \frac{1}{d} \right}.$$ By (1), $|S| \cdot \frac{1}{d} = d - 1$, so $|S| = d(d - 1) > 0$; in particular $S$ is nonempty. For each $P \in S$, write $r_P(\psi) = s_P / \sqrt{d}$ with $s_P \in {+1, -1}$, so that $$\rho = |\psi\rangle\langle\psi| = \frac{1}{d}!\left(I + \frac{1}{\sqrt{d}} \sum{P \in S} s_P P\right).$$ Squaring $\rho$ gives $$\rho^2 = \frac{1}{d^2}!\left( I + \frac{2}{\sqrt{d}} \sum_{P \in S} s_P P + \frac{1}{d} \sum_{P, R \in S} s_P s_R P R \right).$$ Pick any $Q \in S$. Since $\rho^2 = \rho$, we have $\mathrm{Tr}(Q \rho^2) = \mathrm{Tr}(Q \rho) = s_Q / \sqrt{d}$. Computing $\mathrm{Tr}(Q \rho^2)$ term by term:


* $\mathrm{Tr}(Q I) = 0$ since $Q \ne I$;
* $\mathrm{Tr}!\left(Q \cdot \frac{2}{\sqrt{d}} \sum_{P \in S} s_P P\right) = \frac{2}{\sqrt{d}} s_Q d = 2 \sqrt{d} , s_Q$;
* In $\sum_{P, R \in S} s_P s_R \mathrm{Tr}(Q P R)$, every anticommuting unordered pair ${P, R}$ contributes $s_P s_R \mathrm{Tr}(Q(PR + RP)) = 0$, while every commuting ordered pair $(P, R) \in S \times S$ satisfies $PR = \epsilon(P, R) Q'$ with $\epsilon(P, R) \in {+1, -1}$ and hence $\mathrm{Tr}(Q P R) = d , \epsilon(P, R) \delta_{Q, Q'}$.


Therefore, $$\frac{s_Q}{\sqrt{d}} = \frac{1}{d^2}!\left( 2 \sqrt{d} , s_Q + \sum_{\substack{P, R \in S \ PR = RP = \pm Q}} s_P s_R \epsilon(P, R) \right).$$ Multiplying both sides by $d^2$ and rearranging yields $$(d - 2) \sqrt{d} , s_Q = \sum_{\substack{P, R \in S \ PR = RP = \pm Q}} s_P s_R \epsilon(P, R) \in \mathbb{Z}. \tag{2}$$ Write $n = 2k + 1$ with $k \ge 1$. Then $\sqrt{d} = 2^k \sqrt{2}$, so the left-hand side of (2) is $m \sqrt{2}$ where $m := (2^{2k+1} - 2) 2^k s_Q \in \mathbb{Z} \setminus {0}$ (as $2^{2k+1} \ge 8 > 2$ and $s_Q = \pm 1$). Calling the integer right-hand side $K$, squaring gives $2 m^2 = K^2$ with $m \ne 0$, contradicting the irrationality of $\sqrt{2}$. $\square$


________________


Theorem 2 (Minimax-Exponent Dichotomy)
Let $n \ge 2$ and $d = 2^n$. Suppose that no unit vector $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$ satisfies $x_P(\psi) \in {0, 1/d}$ for all $P \in \mathcal{P}_n \setminus {I}$. Define $$x^*(n) := \min_{|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)} \max_{P \in \mathcal{P}_n \setminus {I}} x_P(\psi).$$ Then:


1. (Case $x^(n) \le 1/d$) For every real $\alpha > 1$ (in particular every $\alpha \ge 2$),* $$\max_{|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)} M_\alpha(\psi) > L_{n, \alpha}.$$
2. (Case $x^(n) > 1/d$) Setting $\alpha_0(n) := \max!\left(2,, \frac{\log(d(d - 1))}{\log(d \cdot x^(n))}\right) < \infty$, for every real $\alpha > \alpha_0(n)$, $$\max_{|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)} M_\alpha(\psi) < L_{n, \alpha}.$$


In particular, it is impossible for $\max_{|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)} M_\alpha(\psi) = L_{n, \alpha}$ to hold for all $\alpha \ge 2$.
Proof
The unit sphere $\mathbb{S}(\mathbb{C}^d)$ is compact and $|\psi\rangle \mapsto \max_{P \ne I} x_P(\psi)$ is continuous, so $x^*(n)$ is well-defined and attained at some $|\psi_0\rangle \in \mathbb{S}(\mathbb{C}^d)$.


Case 1 ($x^*(n) \le 1/d$). For every $P \in \mathcal{P}n \setminus {I}$, we have $0 \le x_P(\psi_0) \le x^*(n) \le 1/d$. Fix any $\alpha > 1$. For every $t \in [0, 1/d]$, $$t^\alpha = t \cdot t^{\alpha - 1} \le t \cdot \left(\frac{1}{d}\right)^{\alpha - 1},$$ with strict inequality whenever $0 < t < 1/d$ (since $t^{\alpha - 1} < (1/d)^{\alpha - 1}$ for $\alpha - 1 > 0$). By hypothesis, it is impossible that $x_P(\psi_0) \in {0, 1/d}$ for all $P \ne I$; hence there exists at least one $P_0 \in \mathcal{P}n \setminus {I}$ with $0 < x{P_0}(\psi_0) < 1/d$. Summing over $P \in \mathcal{P}n \setminus {I}$ and using (1) yields $$\sum{P \in \mathcal{P}n \setminus {I}} x_P(\psi_0)^\alpha < \left(\frac{1}{d}\right)^{\alpha - 1} \sum{P \in \mathcal{P}n \setminus {I}} x_P(\psi_0) = (d - 1) d^{1 - \alpha}.$$ Hence $\max\psi M\alpha(\psi) \ge M_\alpha(\psi_0) > L_{n, \alpha}$ for every $\alpha > 1$.


Case 2 ($x^*(n) > 1/d$). Then $d \cdot x^(n) > 1$, so $\log(d \cdot x^(n)) > 0$ and $\alpha_0(n) \in [2, \infty)$ is finite. Fix any $\alpha > \alpha_0(n)$. Then $\alpha \log(d \cdot x^(n)) > \log(d(d - 1))$, which exponentiates to $(d \cdot x^(n))^\alpha > d(d - 1)$, i.e., $$x^(n)^\alpha > (d - 1) d^{1 - \alpha}.$$ For every unit vector $|\psi\rangle \in \mathbb{S}(\mathbb{C}^d)$, choosing $P_\psi \in \mathcal{P}n \setminus {I}$ attaining $\max{P \ne I} x_P(\psi) \ge x^(n)$ gives $$\sum_{P \in \mathcal{P}n \setminus {I}} x_P(\psi)^\alpha \ge x{P_\psi}(\psi)^\alpha \ge x^*(n)^\alpha > (d - 1) d^{1 - \alpha}.$$ Since $\mathbb{S}(\mathbb{C}^d)$ is compact and $|\psi\rangle \mapsto \sum_{P \ne I} x_P(\psi)^\alpha$ is continuous, its minimum over $\mathbb{S}(\mathbb{C}^d)$ is attained and therefore strictly exceeds $(d - 1) d^{1 - \alpha}$. Equivalently, $\max_\psi M_\alpha(\psi) < L_{n, \alpha}$ for every $\alpha > \alpha_0(n)$. $\square$


________________


Corollary 3 (Disproof of the Liu–Low–Yin Conjecture in E28)
1. (Completely self-contained) For every odd integer $n \ge 5$ (hence $n \notin {1, 3}$), the Liu–Low–Yin conjecture is false: there exists $\alpha \ge 2$ (in fact an entire infinite ray $(\alpha_0, \infty)$) such that $\max_\psi M_\alpha(\psi) \ne L_{n, \alpha}$.
2. (All $n \ge 4$) Combined with Ye's non-existence theorem for multi-qubit Pauli MUB fiducials (doi:10.5281/zenodo.24566133), the Liu–Low–Yin conjecture is false for every integer $n \ge 4$.
Proof
Immediate from Theorem 1 + Theorem 2 for odd $n \ge 5$, and from Ye's non-existence theorem + Theorem 2 for even $n \ge 4$. $\square$


________________


4. Lean 4 Formalization Overview
The companion file E28Disproof.lean (targeting Lean 4 v4.36.0 + Mathlib, zero sorry statements in source) formalizes:


* odd_pauli_mub_obstruction: The irrationality contradiction $(2^{2k+1} - 2) 2^k s \sqrt{2} \ne K$ for all $k \ge 1$, $s \in {1, -1}$, $K \in \mathbb{Z}$ (the arithmetic core of Theorem 1).
* dichotomy_case1_strict_lt: Branch 1 of Theorem 2 for any finite family $x : \iota \to \mathbb{R}$ in $[0, 1/d]$ summing to $d - 1$ that is not ${0, 1/d}$-valued.
* dichotomy_case2_strict_gt: Branch 2 of Theorem 2 giving an explicit threshold $\alpha_0$ above which $\sum_i x_i^\alpha > (d - 1) d^{1 - \alpha}$ uniformly.
* liu_low_yin_refutation: The combined refutation theorem showing no nonempty compact set $X \subseteq [0, 1]^\iota$ with constant sum $d - 1$ and no ${0, 1/d}$-valued point can satisfy $\inf_{x \in X} \sum_i x_i^\alpha = (d - 1) d^{1 - \alpha}$ for all $\alpha \ge 2$.


(Note: Due to the local VM shell outage, lake build was not run during this session; the file should be compiled locally with lake build to verify Mathlib lemma names.)