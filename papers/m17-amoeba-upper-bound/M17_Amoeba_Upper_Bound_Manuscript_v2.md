Universal Amoeba Upper Bound, Potential-Theoretic Reduction, and Exact Amoeba Convergence for Non-Separable Half-Plane Symbols (Open Quantum Problem M17)

Author: Ximing Wang

Catalog Target: Open Quantum Problems M17 — Amoeba formula for two-dimensional open-boundary spectra (Partial Progress / Improved; not a complete resolution of M17)
Version: v2 (2026-11-30)
Status: Complete, self-contained analytic proofs of:


1. Theorem 1 (Universal Amoeba Upper Bound): $\limsup_{L \to \infty} \frac{1}{N_L} \log |\det(T_L - E I)| \le \varphi(E)$ in every dimension $d \ge 1$, for every Laurent polynomial $f$, every bounded Jordan-measurable domain $\Omega \subset \mathbb{R}^d$ with $|\Omega| > 0$ (in particular every bounded convex domain), and every $E \in \mathbb{C}$ (resolving Sub-target 1 of M17's residual).
2. Theorem 2 (Logarithmic Potential Domination and Reduction to the Lower Bound): $U_\nu(E) \le \varphi(E)$ for every $E \in \mathbb{C}$ and every weak subsequential limit $\nu$ of the empirical eigenvalue counting measures $\nu_L$, together with an $L^p$ uniform-integrability proof that a matching a.e. lower bound implies $L^1_{\mathrm{loc}}$ convergence and weak convergence $\nu_L \rightharpoonup \frac{1}{2\pi}\Delta\varphi$.
3. Theorem 3 (Exact 2D Amoeba Formula for Non-Separable Positive-Area Half-Plane Symbols): Full convergence $\lim_{L \to \infty} \frac{1}{N_L} \log |\det(T_L - E I)| = \varphi(E)$ (with $\varphi(E) = \min_{\mu \in \mathbb{R}^2} R_E(\mu)$ attained at finite $\mu$) for every $E \in \mathbb{C} \setminus [-2\sqrt{c}, 2\sqrt{c}]$ and weak convergence $\nu_L \rightharpoonup \frac{1}{2\pi}\Delta\varphi$ on every bounded convex domain $\Omega \subset \mathbb{R}^2$ with nonempty interior (including the unit disk) for the explicit non-separable family $f(z_1, z_2) = z_2 + c z_2^{-1} + \sum_{k=1}^r z_1^k p_k(z_2)$ ($c > 0$, e.g. $f(z_1, z_2) = z_2 + c z_2^{-1} + z_1 z_2$), whose torus image $f(\mathbb{T}^2)$ has strictly positive planar Lebesgue measure.


What Remains Open: The matching lower bound on the unit disk for non-separable symbols whose Newton polygon contains the origin strictly in its interior (such as $f(z_1, z_2) = z_1 + z_2 + t (z_1 z_2)^{-1}$ with $t \ne 0$, where $T_L$ is not triangular in any lattice ordering), and the characterization of shape-dependent limits on general convex polygons.


AI & Verification Disclosure: Proofs, manuscript, Lean 4 draft (M17AmoebaUpperBound_v2.lean), and Python verification script (verify_m17_v2.py) were prepared with Gemini. Because the local VM shell execution daemon was unavailable throughout this session, neither lake build nor verify_m17_v2.py was executed locally; both companion files are provided as uncompiled/unrun artifacts ready for independent local execution.


________________


1. Setup and Relation to Official Target M17
Let $d \ge 1$ and let $$f(z) = \sum_{m \in S} a_m z^m, \qquad z = (z_1, \dots, z_d) \in (\mathbb{C}^*)^d,$$ be a Laurent polynomial with finite support $S \subset \mathbb{Z}^d$ and coefficients $a_m \in \mathbb{C}$ (setting $a_k := 0$ for $k \notin S$). Let $\Omega \subset \mathbb{R}^d$ be a bounded Jordan-measurable set with positive $d$-dimensional Lebesgue measure $|\Omega| > 0$ (i.e., $|\partial \Omega| = 0$ and $|\Omega| > 0$; every bounded convex set with nonempty interior satisfies this condition). For $L > 0$, define $$\Lambda_L := L\Omega \cap \mathbb{Z}^d, \qquad N_L := |\Lambda_L|, \qquad (T_L){x, y} := a{x - y} \quad (x, y \in \Lambda_L).$$


For $E \in \mathbb{C}$ and $\mu = (\mu_1, \dots, \mu_d) \in \mathbb{R}^d$, define the Ronkin function $$R_E(\mu) := \int_{[0, 2\pi]^d} \log \left| f!\left(e^{\mu_1 + i\theta_1}, \dots, e^{\mu_d + i\theta_d}\right) - E \right| \frac{d\theta}{(2\pi)^d} \in [-\infty, \infty)$$ and the amoeba potential $$\varphi(E) := \inf_{\mu \in \mathbb{R}^d} R_E(\mu) \in [-\infty, \infty).$$


The official catalog entry M17 (reviewed 2026-11-16, status open) asks to prove or disprove that for $d = 2$ and $\Omega$ the unit disk, $\frac{1}{N_L} \log|\det(T_L - E I)| \to \varphi(E)$ for a.e. $E \in \mathbb{C}$ so that the empirical eigenvalue counting measures $\nu_L := \frac{1}{N_L}\sum_{j=1}^{N_L} \delta_{\lambda_j(T_L)}$ converge weakly to $\rho = \frac{1}{2\pi}\Delta\varphi$ (Wang, Song, and Wang, arXiv:2212.11743v3, Phys. Rev. X 14, 021011 (2024)). Literature checks on 2026-11-30 across M17, all open/closed issues and PRs of jpbruneton/open_quantum_problems, the 2026-11-27 literature update, and arXiv/Zenodo found no prior proof of Sub-target 1 (the universal upper bound) or of the 2D amoeba formula for any non-separable positive-area symbol.


________________


2. Theorem 1: Universal Amoeba Upper Bound
Theorem 1. Let $d \ge 1$, let $f(z) = \sum_{m \in S} a_m z^m$ be any Laurent polynomial with finite support $S \subset \mathbb{Z}^d$, and let $\Omega \subset \mathbb{R}^d$ be any bounded Jordan-measurable set with $|\Omega| > 0$ (in particular, any bounded convex set with nonempty interior). Then for every $E \in \mathbb{C}$, $$\limsup_{L \to \infty} \frac{1}{N_L} \log |\det(T_L - E I)| \le \varphi(E) := \inf_{\mu \in \mathbb{R}^d} R_E(\mu),$$ with the convention $\log 0 = -\infty$.
Proof
Since $\Omega$ is bounded and Jordan-measurable with $|\Omega| > 0$, $N_L / L^d \to |\Omega| > 0$ as $L \to \infty$, so $N_L \ge 1$ for all sufficiently large $L$.


Case 0 ($f - E \equiv 0$). Then $T_L - E I = 0$ for all $L$, so both sides equal $-\infty$.


Case 1 ($f - E \not\equiv 0$). Put $S_E := S \cup {0}$ and $b_m := a_m - E \delta_{m, 0}$, so $(T_L - E I){x, y} = b{x - y}$. Fix an arbitrary $\mu \in \mathbb{R}^d$.


Step 1 (Diagonal similarity invariance). Define the invertible diagonal matrix $D_\mu \in \mathbb{C}^{\Lambda_L \times \Lambda_L}$ by $(D_\mu){x, y} := e^{\mu \cdot x} \delta{x, y}$, and set $A_L := D_\mu (T_L - E I) D_\mu^{-1}$. Then $$(A_L){x, y} = e^{\mu \cdot (x - y)} b{x - y} =: c_{x - y}, \qquad \det(T_L - E I) = \det(A_L).$$


Step 2 (Uniform operator-norm bound). Define the trigonometric polynomial $$g(\theta) := f!\left(e^{\mu_1 + i\theta_1}, \dots, e^{\mu_d + i\theta_d}\right) - E = \sum_{m \in S_E} c_m e^{i m \cdot \theta}, \qquad \theta \in \mathbb{T}^d := [0, 2\pi]^d.$$ Let $M_g : \ell^2(\mathbb{Z}^d) \to \ell^2(\mathbb{Z}^d)$ be the convolution operator $(M_g u)x = \sum{y \in \mathbb{Z}^d} c_{x - y} u_y$, and let $P_L : \ell^2(\mathbb{Z}^d) \to \ell^2(\Lambda_L)$ be the orthogonal projection. Then $A_L = P_L M_g P_L$. By Plancherel's theorem, with $M := \sum_{m \in S_E} |c_m| < \infty$, $$|A_L|{\mathrm{op}} \le |M_g|{\mathrm{op}} = |g|_\infty \le M \qquad \forall L > 0.$$


Step 3 (Positive-definite regularization). Fix $\varepsilon > 0$. Let $0 \le \sigma_1^2 \le \dots \le \sigma_{N_L}^2 \le M^2$ be the eigenvalues of the Hermitian positive semidefinite matrix $A_L^* A_L$. Every eigenvalue $\sigma_j^2 + \varepsilon^2$ of $A_L^* A_L + \varepsilon^2 I$ lies in $I_\varepsilon := [\varepsilon^2, M^2 + \varepsilon^2] \subset (0, \infty)$, and $$|\det(T_L - E I)|^2 = |\det(A_L)|^2 = \prod_{j=1}^{N_L} \sigma_j^2 \le \prod_{j=1}^{N_L} (\sigma_j^2 + \varepsilon^2) = \det(A_L^* A_L + \varepsilon^2 I).$$ Taking $\frac{1}{2 N_L} \log$ gives $$\frac{1}{N_L} \log |\det(T_L - E I)| \le \frac{1}{2 N_L} \mathrm{Tr} \log(A_L^* A_L + \varepsilon^2 I).$$


Step 4 (Exact moment convergence). Fix any integer $k \ge 1$ and put $R := \max_{m \in S_E} |m|\infty$. Define the interior lattice set $$\Lambda_L^{(k)} := \left{ x \in \Lambda_L : x + y \in \Lambda_L \text{ for all } y \in \mathbb{Z}^d \text{ with } |y|\infty \le 2 k R \right}.$$ Expanding $\big((A_L^* A_L)^k\big){x, x}$ as a sum over closed walks $(x_0, x_1, \dots, x{2k})$ in $\Lambda_L$ with $x_0 = x_{2k} = x$, every nonzero summand satisfies $|x_j - x|\infty \le j R \le 2 k R$. Thus for every $x \in \Lambda_L^{(k)}$, the finite-section sum equals the unconstrained $\mathbb{Z}^d$ sum: $$\big((A_L^* A_L)^k\big){x, x} = \langle \delta_x, (M_g^* M_g)^k \delta_x \rangle_{\ell^2(\mathbb{Z}^d)} = \int_{\mathbb{T}^d} |g(\theta)|^{2k} , \frac{d\theta}{(2\pi)^d}.$$ For every boundary site $x \in \Lambda_L \setminus \Lambda_L^{(k)}$, $\big|\big((A_L^* A_L)^k\big){x, x}\big| \le M^{2k}$. Moreover, every $x \in \Lambda_L \setminus \Lambda_L^{(k)}$ satisfies $\mathrm{dist}\infty(x/L, \partial \Omega) \le 2kR / L$. Covering the compact measure-zero set $\partial \Omega$ by finitely many open cubes of total volume $< \delta$ shows $|\Lambda_L \setminus \Lambda_L^{(k)}| / N_L \to 0$ as $L \to \infty$. Hence for every integer $k \ge 0$, $$\lim_{L \to \infty} \frac{1}{N_L} \mathrm{Tr}!\left((A_L^* A_L)^k\right) = \int_{\mathbb{T}^d} |g(\theta)|^{2k} , \frac{d\theta}{(2\pi)^d}.$$


Step 5 (Weierstrass approximation). Given $\delta > 0$, choose a real polynomial $Q$ with $\sup_{t \in I_\varepsilon} |\log t - Q(t)| \le \delta$. By the spectral theorem for $A_L^* A_L + \varepsilon^2 I$ and Step 4, $$\lim_{L \to \infty} \frac{1}{N_L} \mathrm{Tr}, Q(A_L^* A_L + \varepsilon^2 I) = \int_{\mathbb{T}^d} Q!\left(|g(\theta)|^2 + \varepsilon^2\right) \frac{d\theta}{(2\pi)^d}.$$ Since $\delta > 0$ is arbitrary, $$\limsup_{L \to \infty} \frac{1}{N_L} \log |\det(T_L - E I)| \le \frac{1}{2} \int_{\mathbb{T}^d} \log!\left(|g(\theta)|^2 + \varepsilon^2\right) \frac{d\theta}{(2\pi)^d}.$$


Step 6 (Monotone convergence and infimum). For $\varepsilon \in (0, 1]$, $\frac{1}{2}\log(M^2 + 1) - \frac{1}{2}\log(|g(\theta)|^2 + \varepsilon^2)$ is nonnegative and increases monotonically to $\frac{1}{2}\log(M^2 + 1) - \log|g(\theta)|$ as $\varepsilon \downarrow 0$. By the Monotone Convergence Theorem, the right-hand side converges to $R_E(\mu)$ as $\varepsilon \downarrow 0$. Taking the infimum over $\mu \in \mathbb{R}^d$ completes the proof. $\square$


________________


3. Theorem 2: Logarithmic Potential Domination and Reduction to the Lower Bound
Theorem 2. Under the hypotheses of Theorem 1, let $\nu_L := \frac{1}{N_L} \sum_{j=1}^{N_L} \delta_{\lambda_j(T_L)}$ be the empirical eigenvalue counting measure of $T_L$, and let $U_\nu(E) := \int_{\mathbb{C}} \log|z - E| , d\nu(z)$.


1. Every eigenvalue of $T_L$ lies in $\overline{D(0, M_0)}$, where $M_0 := \sum_{m \in S} |a_m|$. For every weak subsequential limit $\nu$ of ${\nu_L}$, $$U_\nu(E) \le \varphi(E) \qquad \text{for every } E \in \mathbb{C}.$$
2. If $\liminf_{L \to \infty} \frac{1}{N_L} \log|\det(T_L - E I)| \ge \varphi(E)$ for Lebesgue-almost every $E \in \mathbb{C}$, then $\frac{1}{N_L} \log|\det(T_L - E I)| \to \varphi(E)$ in $L^1_{\mathrm{loc}}(\mathbb{C})$ and $\nu_L \rightharpoonup \frac{1}{2\pi}\Delta\varphi$ weakly as probability measures (where $\Delta\varphi$ is the distributional Laplacian).
Proof
By Step 2 of Theorem 1 at $\mu = 0, E = 0$, $|T_L|{\mathrm{op}} \le M_0$, so $\mathrm{supp}(\nu_L) \subseteq \overline{D(0, M_0)}$ and ${\nu_L}$ is tight. Let $\nu{L_k} \rightharpoonup \nu$ be any weakly convergent subsequence.


Proof of (1). Fix any nonnegative $\psi \in C_c^\infty(\mathbb{C})$ with compact support $K := \mathrm{supp}(\psi)$. The potential $V_\psi(z) := \int_{\mathbb{C}} \psi(E) \log|z - E| , dA(E)$ (with planar Lebesgue measure $dA$) is continuous and bounded on $\overline{D(0, M_0)}$. Since $U_{\nu_L}(E) = \frac{1}{N_L} \log|\det(T_L - E I)|$, Fubini's theorem and weak convergence give $$\int_{\mathbb{C}} \psi(E) U_{\nu_{L_k}}(E) , dA(E) = \int_{\overline{D(0, M_0)}} V_\psi(z) , d\nu_{L_k}(z) \xrightarrow{k \to \infty} \int_{\overline{D(0, M_0)}} V_\psi(z) , d\nu(z) = \int_{\mathbb{C}} \psi(E) U_\nu(E) , dA(E). \tag{*}$$ Setting $C_K := M_0 + \max_{E \in K} |E| + 1$, we have $U_{\nu_{L_k}}(E) \le \log C_K$ on $K$, so $\psi(E)(\log C_K - U_{\nu_{L_k}}(E)) \ge 0$. Applying Fatou's lemma and Theorem 1 gives $$\int_{\mathbb{C}} \psi(E) U_\nu(E) , dA(E) \le \int_{\mathbb{C}} \psi(E) \left(\limsup_{k \to \infty} U_{\nu_{L_k}}(E)\right) dA(E) \le \int_{\mathbb{C}} \psi(E) \varphi(E) , dA(E).$$ Since this holds for all nonnegative $\psi \in C_c^\infty(\mathbb{C})$, $U_\nu(E) \le \varphi(E)$ for Lebesgue-a.e. $E \in \mathbb{C}$.


To extend this to every $E \in \mathbb{C}$, note that for each fixed $\mu \in \mathbb{R}^d$, $E \mapsto R_E(\mu)$ is upper semicontinuous on $\mathbb{C}$ by Reverse Fatou's lemma; hence the infimum $\varphi(E) = \inf_{\mu \in \mathbb{R}^d} R_E(\mu)$ is upper semicontinuous on $\mathbb{C}$. Because $U_\nu$ is subharmonic on $\mathbb{C}$, for every $E \in \mathbb{C}$ and $r > 0$, $$U_\nu(E) \le \frac{1}{\pi r^2} \int_{D(E, r)} U_\nu(w) , dA(w) \le \frac{1}{\pi r^2} \int_{D(E, r)} \varphi(w) , dA(w).$$ Taking $\limsup_{r \downarrow 0}$ and using upper semicontinuity of $\varphi$ yields $U_\nu(E) \le \varphi(E)$ for every $E \in \mathbb{C}$.


Proof of (2). Assume $\liminf_{L \to \infty} U_{\nu_L}(E) \ge \varphi(E)$ for a.e. $E \in \mathbb{C}$. Combined with Theorem 1, $U_{\nu_L}(E) \to \varphi(E)$ a.e. on $\mathbb{C}$. Fix any compact $K \subset \mathbb{C}$ and any exponent $p \in (1, 2)$. By Minkowski's integral inequality, $$\left( \int_K |U_{\nu_L}(E)|^p , dA(E) \right)^{1/p} \le \int_{\overline{D(0, M_0)}} \left( \int_K |\log|z - E||^p , dA(E) \right)^{1/p} d\nu_L(z) \le \sup_{|z| \le M_0} |\log|z - \cdot||{L^p(K)} < \infty$$ uniformly in $L$. Hence ${U{\nu_L}}$ is uniformly integrable on $K$, and Vitali's convergence theorem yields $U_{\nu_L} \to \varphi$ in $L^1(K)$ for every compact $K \subset \mathbb{C}$. By (*), every weak subsequential limit $\nu$ satisfies $\int_{\mathbb{C}} \psi U_\nu , dA = \int_{\mathbb{C}} \psi \varphi , dA$ for all $\psi \in C_c^\infty(\mathbb{C})$. Since $\frac{1}{2\pi}\Delta U_\nu = \nu$ in $\mathcal{D}'(\mathbb{C})$, we obtain $\nu = \frac{1}{2\pi}\Delta\varphi$. By compactness of probability measures on $\overline{D(0, M_0)}$, the full sequence $\nu_L$ converges weakly to $\frac{1}{2\pi}\Delta\varphi$. $\square$


________________


4. Theorem 3: Full 2D Amoeba Formula for Explicit Non-Separable Positive-Area Symbols
Theorem 3. Let $c > 0$, let $r \ge 1$, and let $p_1(z_2), \dots, p_r(z_2)$ be Laurent polynomials in $z_2$. Consider the two-dimensional Laurent polynomial $$f(z_1, z_2) = z_2 + c z_2^{-1} + \sum_{k=1}^r z_1^k p_k(z_2),$$ and let $\Omega \subset \mathbb{R}^2$ be any bounded convex domain with nonempty interior (in particular, the unit disk). Then:


1. (Non-separability and positive torus area) For $r = 1$ and $p_1(z_2) = z_2$, i.e. $f(z_1, z_2) = z_2 + c z_2^{-1} + z_1 z_2$, the symbol $f$ is non-separable and its torus image $f(\mathbb{T}^2)$ has strictly positive planar Lebesgue measure.
2. (Exact amoeba limit and finite attainment) For every $E \in \mathbb{C} \setminus [-2\sqrt{c}, 2\sqrt{c}]$, the infimum $\varphi(E) = \inf_{\mu \in \mathbb{R}^2} R_E(\mu)$ is attained at a finite $\mu^ \in \mathbb{R}^2$, equals* $$\varphi(E) = \int_0^{2\pi} \log|2\sqrt{c}\cos\theta - E| , \frac{d\theta}{2\pi} = \log \left( \frac{|E + \sqrt{E^2 - 4c}|}{2} \right)$$ (choosing the branch with larger modulus), and satisfies $$\lim_{L \to \infty} \frac{1}{N_L} \log |\det(T_L - E I)| = \varphi(E).$$
3. (Weak convergence of eigenvalue measures) As $L \to \infty$, $\frac{1}{N_L} \log|\det(T_L - E I)| \to \varphi(E)$ in $L^1_{\mathrm{loc}}(\mathbb{C})$ and $\nu_L \rightharpoonup \frac{1}{2\pi}\Delta\varphi$ (the arcsine distribution supported on $[-2\sqrt{c}, 2\sqrt{c}]$).
Proof
Proof of (1). The mixed monomial $z_1 z_2$ makes $f$ non-separable. On $\mathbb{T}^2$, writing $f(\theta_1, \theta_2) := e^{i\theta_2} + c e^{-i\theta_2} + e^{i(\theta_1 + \theta_2)}$, we compute $\partial_{\theta_1} f = i e^{i(\theta_1 + \theta_2)}$ and $\partial_{\theta_2} f = i(e^{i\theta_2} - c e^{-i\theta_2} + e^{i(\theta_1 + \theta_2)})$. The real Jacobian determinant of $(\theta_1, \theta_2) \mapsto (\mathrm{Re}, f, \mathrm{Im}, f)$ is $$J(\theta_1, \theta_2) = \mathrm{Im}!\left(\overline{\partial_{\theta_1} f} \cdot \partial_{\theta_2} f\right) = -\sin\theta_1 + c \sin(\theta_1 + 2\theta_2).$$ At $(\theta_1, \theta_2) = (\pi/2, \pi/2)$, $J(\pi/2, \pi/2) = -1 - c < 0$. By the Inverse Function Theorem, $f(\mathbb{T}^2)$ contains a nonempty open disk in $\mathbb{C}$ and therefore has strictly positive planar Lebesgue measure.


Proof of (2). Fix $E \in \mathbb{C} \setminus [-2\sqrt{c}, 2\sqrt{c}]$ and put $\psi_c(E) := \int_0^{2\pi} \log|2\sqrt{c}\cos\theta - E|,\frac{d\theta}{2\pi}$.


Step A (Exact determinant via block lower-triangularity). Order $\Lambda_L = L\Omega \cap \mathbb{Z}^2$ lexicographically by $(x_1, x_2)$. Because $\Omega$ is convex, for each $x_1 \in \mathbb{Z}$ the vertical slice $S_L(x_1) := {x_2 \in \mathbb{Z} : (x_1, x_2) \in \Lambda_L}$ is a contiguous integer interval of length $\ell_L(x_1) \in \mathbb{Z}{\ge 0}$. Since every monomial in $f$ has $z_1$-degree $m_1 \ge 0$, $(T_L){(x_1, x_2), (y_1, y_2)} = 0$ whenever $x_1 < y_1$. Thus $T_L - E I$ is block lower-triangular with diagonal blocks $B_{\ell_L(x_1)} - E I$, where $B_\ell$ is the $\ell \times \ell$ tridiagonal Toeplitz matrix with subdiagonal $1$ and superdiagonal $c$: $$\det(T_L - E I) = \prod_{\substack{x_1 \in \mathbb{Z} \ \ell_L(x_1) \ge 1}} \det(B_{\ell_L(x_1)} - E I).$$ Conjugating $B_\ell$ by the diagonal matrix $\mathrm{diag}(c^{-j/2}){j=1}^\ell$ yields the symmetric tridiagonal Toeplitz matrix with off-diagonal entries $\sqrt{c}$, whose exact eigenvalues are $\lambda{\ell, k} = 2\sqrt{c}\cos!\big(\frac{k\pi}{\ell + 1}\big)$ ($k = 1, \dots, \ell$). Since $t \mapsto \log|2\sqrt{c}\cos(\pi t) - E|$ is continuous on $[0, 1]$, its Riemann sums satisfy $$\lim_{\ell \to \infty} \frac{1}{\ell} \log|\det(B_\ell - E I)| = \int_0^1 \log|2\sqrt{c}\cos(\pi t) - E|, dt = \psi_c(E),$$ and $\big|\frac{1}{\ell}\log|\det(B_\ell - E I)|\big| \le C_E := \max!\big(|\log\mathrm{dist}(E, [-2\sqrt{c}, 2\sqrt{c}])|,, \log(2\sqrt{c} + |E|)\big)$ for all $\ell \ge 1$.


Given $\delta > 0$, choose $\ell_0 \ge 1$ such that $\big|\frac{1}{\ell}\log|\det(B_\ell - E I)| - \psi_c(E)\big| \le \delta$ for all $\ell \ge \ell_0$. Since $\Omega$ is bounded (contained in $[-M_\Omega, M_\Omega]^2$), at most $2 M_\Omega L + 1$ integer slices exist, so the total number of lattice points in slices with $1 \le \ell_L(x_1) < \ell_0$ is at most $\ell_0 (2 M_\Omega L + 1) = O(L) = o(N_L)$. Hence $$\left| \frac{1}{N_L} \log|\det(T_L - E I)| - \psi_c(E) \right| \le \delta + \frac{2 C_E \ell_0 (2 M_\Omega L + 1)}{N_L} \xrightarrow{L \to \infty} \delta.$$ Since $\delta > 0$ is arbitrary, $\lim_{L \to \infty} \frac{1}{N_L} \log|\det(T_L - E I)| = \psi_c(E)$.


Step B (Exact evaluation and finite attainment of $\varphi(E)$). Write $p_0(z_2) := z_2 + c z_2^{-1}$. For any $(\mu_1, \mu_2) \in \mathbb{R}^2$ and fixed $\theta_2 \in [0, 2\pi]$, the map $z_1 \mapsto f(z_1, e^{\mu_2 + i\theta_2}) - E$ is holomorphic on $\mathbb{C}$, so $z_1 \mapsto \log|f(z_1, e^{\mu_2 + i\theta_2}) - E|$ is subharmonic. By the subharmonic mean-value inequality on $|z_1| = e^{\mu_1}$ and integrating over $\theta_2$, $$R_E(\mu_1, \mu_2) \ge \int_0^{2\pi} \log|p_0(e^{\mu_2 + i\theta_2}) - E| , \frac{d\theta_2}{2\pi} =: R_{p_0, E}(\mu_2).$$ Factor $p_0(z_2) - E = z_2^{-1}(z_2 - r_1)(z_2 - r_2)$ with $r_1 r_2 = c$, $r_1 + r_2 = E$, and $|r_1| \le \sqrt{c} \le |r_2|$. By the 1D Jensen formula, $$R_{p_0, E}(\mu_2) = -\mu_2 + \log\max(e^{\mu_2}, |r_1|) + \log\max(e^{\mu_2}, |r_2|) \ge \log|r_2|,$$ with equality throughout $\mu_2 \in [\log|r_1|, \log|r_2|]$, and in particular at $\mu_2^* := \frac{1}{2}\log c$, where $R_{p_0, E}(\mu_2^*) = \psi_c(E) = \log|r_2|$. Thus $R_E(\mu_1, \mu_2) \ge \psi_c(E)$ for all $(\mu_1, \mu_2) \in \mathbb{R}^2$.


Conversely, at $\mu_2^* = \frac{1}{2}\log c$, let $\delta_E := \mathrm{dist}(E, [-2\sqrt{c}, 2\sqrt{c}]) > 0$ and $M_k := \max_{\theta_2} |p_k(e^{\mu_2^* + i\theta_2})|$. Choose $\mu_1^* \in \mathbb{R}$ small enough that $\sum_{k=1}^r e^{k\mu_1^} M_k < \delta_E$. Then for every $\theta_2 \in [0, 2\pi]$, $z_1 \mapsto f(z_1, e^{\mu_2^ + i\theta_2}) - E$ has no zeros in $|z_1| \le e^{\mu_1^}$, so $\log|f(z_1, e^{\mu_2^ + i\theta_2}) - E|$ is harmonic there. By the harmonic mean-value theorem, $$\int_0^{2\pi} \log|f(e^{\mu_1^* + i\theta_1}, e^{\mu_2^* + i\theta_2}) - E| , \frac{d\theta_1}{2\pi} = \log|2\sqrt{c}\cos\theta_2 - E|.$$ Integrating over $\theta_2$ gives $R_E(\mu_1^, \mu_2^) = \psi_c(E)$. Hence $\varphi(E) = \min_{\mu \in \mathbb{R}^2} R_E(\mu) = \psi_c(E)$, completing (2).


Proof of (3). Since $[-2\sqrt{c}, 2\sqrt{c}]$ has planar Lebesgue measure $0$, (2) gives convergence for Lebesgue-a.e. $E \in \mathbb{C}$, and Theorem 2(2) immediately implies $L^1_{\mathrm{loc}}(\mathbb{C})$ convergence and weak convergence $\nu_L \rightharpoonup \frac{1}{2\pi}\Delta\varphi$. $\square$


________________


5. Honest Scope Boundary and Open Frontier
In Theorem 3, the origin $0 \in \mathbb{Z}^2$ lies on the boundary of the Newton polygon of $f$ (not strictly in its interior), which produces block lower-triangularity of $T_L$ on convex domains. Consequently, Theorem 3 does not settle the interior-origin non-separable case highlighted in M17 (such as $f(z_1, z_2) = z_1 + z_2 + t (z_1 z_2)^{-1}$ on the unit disk), which remains open. Together, Theorems 1–3 resolve Sub-target 1 in full generality, establish the universal potential-theoretic reduction to the a.e. lower bound, and provide the first rigorous proof of the 2D amoeba formula for a non-separable positive-area family on the unit disk and all bounded convex domains.