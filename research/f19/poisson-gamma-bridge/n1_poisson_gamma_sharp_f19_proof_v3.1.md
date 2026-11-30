# Sharp Constant-One Local Advance for Open Quantum Problem F19 on All Displaced Degree-1 States (v3.1 — Frozen n=1 Manuscript + Revised Section 6 Roadmap)


**Status:** Manuscript proof complete — Sharp constant-one local advance — Lean formalization pending.
**Target repository location (after Lean 4 compilation & review):** `justsomepaper/research/f19/poisson-gamma-bridge/`
**References:**
- C. N. Gagatsos, *Wigner negativity costs phase-space area: A conjectured refinement of the Lieb–Solovej inequality at Rényi order one half*, [arXiv:2611.30969](https://arxiv.org/abs/2611.30969) (Conjecture 1, Eq. (7), Proposition 1).
- Open Quantum Problems official page: [https://openquantumproblems.com/p/F19](https://openquantumproblems.com/p/F19).


**Scope Boundary:** This work establishes a sharp constant-1 local result for all displaced degree-1 pure states $\hat D(\alpha)(c_0|0\rangle + c_1|1\rangle)$ and all density operators supported on $\hat D(\alpha)\operatorname{span}\{|0\rangle,|1\rangle\}$. No priority claim or Lean verification claim is made at this stage. General F19, the intermediate two-level window $2 \le n \le 45$, arbitrary finite Fock polynomials, general coherent superpositions, and general pure states remain **open**. Frozen phase-invariant baselines (`vexpaer/f19-wigner-phase-area`, `justsomepaper/papers/f19`) and v4.1 Final Candidate modules remain untouched.


*(Note: Sections 1–5 are identical to frozen v3; only Section 6 is revised in v3.1 to give exact unnormalized $n=2$ functionals, distinguish the unnormalized vs. normalized $s\to\infty$ gaps, and refine the Lean 4 implementation & audit checklist.)*


---


## 1. Target Family and Distinction from v4.1


We consider the full degree-1 vacuum–single-photon coherent superposition family under arbitrary Weyl displacement:
$$\psi \;=\; \hat D(\alpha)\bigl(c_0 |0\rangle + c_1 |1\rangle\bigr) \in \mathcal{H} = \ell^2(\mathbb{N}, \mathbb{C}), \qquad c_0, c_1 \in \mathbb{C},\quad |c_0|^2 + |c_1|^2 = 1,\quad \alpha \in \mathbb{C}.$$


- Unlike v4.1's squeezed single-photon family $\hat D(\alpha)\psi_{1,r}$, an undisplaced superposition $c_0|0\rangle + c_1|1\rangle$ with $c_0 c_1 \ne 0$ has no quarter-turn ($\theta \mapsto \theta + \pi/2$) symmetry and mixes even ($|0\rangle$) and odd ($|1\rangle$) parity sectors via a coherent cross-term $2\sqrt{2}\operatorname{Re}(\bar c_1 c_0 (x+ip))$.
- Unlike v4.1's high-order two-level family ($n \ge 46$), the $n=1$ diagonal gap $B_1 - A_1 = \frac{\pi}{2} - (4e^{-1/2}-1) \approx 0.1447$ is too tight for decoupled angular bounds, and concavity of $\sqrt{\cdot}$ prevents invoking the phase-invariant diagonal theorem after dephasing.


---


## 2. Exact Operator-Level Reduction and Finiteness Lemma


By Weyl displacement covariance of $\|W_\psi\|_1$ and $B(\psi)$ (and explicit Wigner integrability for two-level states of all $n \in \mathbb{N}$), we reduce without loss of generality to $\phi = c_0|0\rangle + c_1|1\rangle$:
- If $c_1 = 0$, $\phi = c_0|0\rangle$ is a coherent state with $\|W_\phi\|_1 = 1 = B(\phi)$.
- If $c_0 = 0$, $\phi = c_1|1\rangle$ has $\|W_\phi\|_1 = A_1 = 4e^{-1/2} - 1 < \frac{\pi}{2} = B(\phi)$.
- Assume $c_0 \ne 0$ and $c_1 \ne 0$, and set $s := |c_0|/|c_1| > 0$.


Using the exact $n=1$ operator Wigner formula ($L_1(2(x^2+p^2)) = 1 - 2(x^2+p^2)$, $2\alpha(x,p) = \sqrt{2}(x+ip)$):
$$W_\phi(x,p) = \frac{1}{\pi}e^{-(x^2+p^2)}\Bigl(|c_0|^2 + |c_1|^2\bigl(2(x^2+p^2)-1\bigr) + 2\sqrt{2}\operatorname{Re}\bigl(\bar c_1 c_0 (x+ip)\bigr)\Bigr).$$
An area-preserving phase-space rotation absorbs $\arg(\bar c_1 c_0)$ into the $x$-axis. Dividing both $\|W_\phi\|_1$ and $B(\phi) = H(\phi)^2$ by $|c_1|^2 > 0$, the inequality $\|W_\phi\|_1 < B(\phi)$ is **exact and equivalent** to $A(s) < H(s)^2$ ($\forall s > 0$), where in Bargmann coordinates $(u,v) = (x/\sqrt{2}, p/\sqrt{2})$ ($\mathrm{d}x\,\mathrm{d}p = 2\,\mathrm{d}u\,\mathrm{d}v$):
$$H(s) = \frac{1}{2\pi}\iint_{\mathbb{R}^2} e^{-(u^2+v^2)/2}\sqrt{(u + s)^2 + v^2}\,\mathrm{d}u\,\mathrm{d}v,$$
$$A(s) = \frac{2}{\pi}\iint_{\mathbb{R}^2} e^{-2(u^2+v^2)}\bigl|s^2 + 4(u^2+v^2) - 1 + 4su\bigr|\,\mathrm{d}u\,\mathrm{d}v.$$


**Exact completion of the square:** $s^2 + 4(u^2+v^2) - 1 + 4su = (2u + s)^2 + (2v)^2 - 1$. Setting $(X, Y) = (2u + s, 2v)$ in $A(s)$ (Jacobian $1/4$) and $(X, Y) = (u + s, v)$ in $H(s)$ places both integrals on the **same** 2D Gaussian vector $(X, Y) \sim \mathcal{N}((s, 0), I_2)$ with $R := \sqrt{X^2 + Y^2}$:
$$A(s) \;=\; \mathbb{E}\bigl[\,|R^2 - 1|\,\bigr], \qquad H(s) \;=\; \mathbb{E}[R].$$


### Lemma 2.1 (Explicit Finiteness Bounds)
For every $s \ge 0$, since $\mathbb{E}[R^2] = \mathbb{E}[X^2] + \mathbb{E}[Y^2] = (s^2 + 1) + 1 = s^2 + 2$:
$$A(s) \;=\; \mathbb{E}\bigl[\,|R^2 - 1|\,\bigr] \;\le\; \mathbb{E}[R^2] + 1 \;=\; s^2 + 3 \;<\; \infty,$$
$$H(s)^2 \;=\; (\mathbb{E}[R])^2 \;\le\; \mathbb{E}[R^2] \;=\; s^2 + 2 \;<\; \infty$$
(by Cauchy–Schwarz / Jensen's inequality).


---


## 3. Exact Poisson–Gamma Expansion, Common-Basis Reduction, and Absolute Summability


Set $\mu := s^2 / 2 \ge 0$ and $p_k(\mu) := e^{-\mu}\frac{\mu^k}{k!}$. By the polar Bessel identity
$$\frac{1}{2\pi}\int_0^{2\pi} e^{s r\cos\theta}\,\mathrm{d}\theta = \sum_{k=0}^\infty \frac{\mu^k}{k!}\frac{(r^2/2)^k}{k!}$$
and $t = r^2 / 2$, Tonelli's theorem gives:
$$A(s) = \sum_{k=0}^\infty p_k(\mu)\,a_k, \qquad H(s) = \sum_{k=0}^\infty p_k(\mu)\,b_k,$$
where
$$a_k := \frac{1}{k!}\int_0^\infty t^k e^{-t}|2t - 1|\,\mathrm{d}t = 2k + 1 + r_k, \qquad r_k := \frac{2}{k!}\int_0^{1/2} t^k e^{-t}(1 - 2t)\,\mathrm{d}t,$$
$$b_k := \frac{1}{k!}\int_0^\infty t^k e^{-t}\sqrt{2t}\,\mathrm{d}t = \frac{\sqrt{2}\,\Gamma(k + \tfrac{3}{2})}{k!}.$$


**Common-basis Cauchy product:** Multiplying $A(s)$ by $1 = e^{-\mu}e^\mu = \sum_{i=0}^\infty e^{-\mu}\frac{\mu^i}{i!}$ and squaring $H(s)$ (both nonnegative and finite by Lemma 2.1) yields, with weights $q_m(\mu) := e^{-2\mu}\frac{(2\mu)^m}{m!}$:
$$H(s)^2 \;=\; \sum_{m=0}^\infty q_m(\mu)\,C_m, \qquad A(s) \;=\; \sum_{m=0}^\infty q_m(\mu)\,D_m,$$
where
$$C_m := \frac{1}{2^m}\sum_{k=0}^m \binom{m}{k}\,b_k\,b_{m-k}, \qquad D_m := \frac{1}{2^m}\sum_{j=0}^m \binom{m}{j}\,a_j = m + 1 + E_m, \qquad E_m := \frac{1}{2^m}\sum_{j=0}^m \binom{m}{j}\,r_j.$$


**Absolute summability of termwise differences:** Since $q_m(\mu) \ge 0$, $C_m \ge 0$, and $D_m \ge 0$, Lemma 2.1 immediately gives
$$\sum_{m=0}^\infty q_m(\mu)\,|C_m - D_m| \;\le\; \sum_{m=0}^\infty q_m(\mu)\,C_m + \sum_{m=0}^\infty q_m(\mu)\,D_m \;=\; H(s)^2 + A(s) \;\le\; 2s^2 + 5 \;<\; \infty,$$
justifying termwise subtraction (`Summable` / `tsum_sub`). For **every** $\mu \ge 0$ (including $s = \mu = 0$, where $q_0(0) = 1$ and $q_m(0) = 0$ for $m \ge 1$), we have $q_m(\mu) \ge 0$ for all $m \in \mathbb{N}$ and $q_0(\mu) = e^{-2\mu} > 0$. Consequently, proving $C_m > D_m$ for all $m \in \mathbb{N}$ implies
$$H(s)^2 - A(s) \;=\; \sum_{m=0}^\infty q_m(\mu)(C_m - D_m) \;\ge\; q_0(\mu)(C_0 - D_0) \;>\; 0 \qquad (\forall s \ge 0).$$


---


## 4. Complete Self-Contained Proof of $C_m > D_m$ with Exact Rational Certificates


### Explicit Analytic Constant Bounds Used Below
1. **$\pi > \frac{157}{50}$** (so $b_0^2 = \frac{\pi}{2} > \frac{157}{100}$).
2. **$e^{-1/2} < \frac{5}{8}$** (since $e > 2.71 > \frac{64}{25} = (\frac{8}{5})^2$, hence $4e^{-1/2} - 1 < \frac{3}{2}$ and $r_0 = 4e^{-1/2} - 2 < \frac{1}{2}$).


### Lemma 4.1 (Self-Contained Gamma Ratio Lower Bound via Monotonicity and Asymptotic Lower Bound)
For every $k \in \mathbb{N}$,
$$b_k^2 \;=\; 2\left(\frac{\Gamma(k + \tfrac{3}{2})}{\Gamma(k + 1)}\right)^2 \;\ge\; 2k + \frac{3}{2}.$$
*Proof.* Set $g_k := \frac{b_k^2}{2k + 3/2}$. From the Gamma recurrence $b_{k+1} = \frac{k + 3/2}{k + 1}\,b_k = \frac{2k+3}{2(k+1)}\,b_k$, direct expansion gives
$$\frac{g_{k+1}}{g_k} \;=\; \frac{(2k+3)^2(4k+3)}{4(k+1)^2(4k+7)} \;=\; \frac{16k^3 + 60k^2 + 72k + 27}{16k^3 + 60k^2 + 72k + 28} \;<\; 1 \qquad (\forall k \in \mathbb{N}),$$
so $(g_k)_{k\ge 0}$ is strictly decreasing (with $g_0 = \frac{\pi/2}{3/2} = \frac{\pi}{3} > 1$). On the other hand, applying Cauchy–Schwarz to $\Gamma(N + 2) = \int_0^\infty t^{(N+1/2)/2} t^{(N+3/2)/2} e^{-t}\,\mathrm{d}t$ yields
$$\Gamma(N + 2)^2 \;\le\; \Gamma\!\left(N + \tfrac{3}{2}\right)\Gamma\!\left(N + \tfrac{5}{2}\right) \;=\; \left(N + \tfrac{3}{2}\right)\Gamma\!\left(N + \tfrac{3}{2}\right)^2,$$
whence $b_N^2 = 2\bigl(\frac{\Gamma(N+3/2)}{\Gamma(N+1)}\bigr)^2 \ge \frac{2(N+1)^2}{N + 3/2} = \frac{4(N+1)^2}{2N+3}$, and therefore
$$g_N \;\ge\; \frac{4(N+1)^2}{(2N+3)(2N + \tfrac{3}{2})} \;\xrightarrow{N\to\infty}\; 1.$$
By monotonicity of $(g_k)$, every fixed $k \in \mathbb{N}$ satisfies $g_k \ge \lim_{N\to\infty} \frac{4(N+1)^2}{(2N+3)(2N+3/2)} = 1$, i.e., $b_k^2 \ge 2k + \frac{3}{2}$. $\square$


### Lemma 4.2 (Upper Bound on $r_k$ and $E_m$)
For all $k \ge 0$, using $e^{-t} \le 1$ on $[0, 1/2]$,
$$r_k \;\le\; \frac{2}{k!}\int_0^{1/2} t^k(1 - 2t)\,\mathrm{d}t \;=\; \frac{1}{2^k\,(k+2)!}.$$
Thus $r_0 < \frac{1}{2}$, $r_1 \le \frac{1}{12}$, $r_2 \le \frac{1}{96}$, $r_3 \le \frac{1}{960}$, and $r_j \le \frac{1}{24\cdot 2^j}$ for all $j \ge 2$. Hence for all $m \ge 1$,
$$E_m \;<\; \frac{1}{2^m}\left(\frac{1}{2} + \frac{m}{12} + \frac{1}{24}\sum_{j=0}^m \binom{m}{j}2^{-j}\right) \;=\; \frac{6 + m}{12\cdot 2^m} + \frac{1}{24}\left(\frac{3}{4}\right)^m \;=\; \frac{(6+m)\cdot 2^{m+1} + 3^m}{24\cdot 4^m} \;=:\; U_m.$$


### Lemma 4.3 (Cubic Square-Root Lower Bound & Binomial Central Moments)
1. For all $t \in [0, 1]$, $\sqrt{1 - t} \ge 1 - \frac{t}{2} - \frac{t^2}{8} - \frac{3}{8}t^3$, since $h(t) := 1 - \frac{t}{2} - \frac{t^2}{8} - \frac{3}{8}t^3 \ge 0$ on $[0,1]$ and $(1 - t) - h(t)^2 = \frac{t^3}{64}(1-t)(40 + 15t + 9t^2) \ge 0$.
2. For $X \sim \operatorname{Binomial}(m, 1/2)$ and $\delta := X - m/2$:
   $$\mathbb{E}[\delta^2] = \frac{m}{4}, \qquad \mathbb{E}[\delta^4] = \frac{m(3m - 2)}{16}, \qquad \mathbb{E}[\delta^6] = \frac{m(15m^2 - 30m + 16)}{64}.$$
3. For every $m \ge 1$, with $M := m + \frac{3}{2}$ and $t := 4\delta^2 / M^2 \in [0, 1)$, applying Lemma 4.1 ($b_X b_{m-X} \ge M\sqrt{1 - t}$) and parts (1)–(2) yields
   $$C_m - (m + 1) \;\ge\; L_m \;:=\; \frac{24m^4 - 128m^3 + 1362m^2 + 300m + 243}{2\,(2m + 3)^5}.$$


### Theorem 4.4 (Termwise Exact Rational Certificates: $C_m > D_m$ for All $m \in \mathbb{N}$)
1. **Exact rational certificates for $m \in \{0, 1, 2, 3\}$** (using $b_0^2 = \frac{\pi}{2} > \frac{157}{100}$, $b_1 = \frac{3}{2}b_0$, $b_2 = \frac{15}{8}b_0$, $b_3 = \frac{35}{16}b_0$, and $e^{-1/2} < \frac{5}{8}$):
   | $m$ | Lower bound on $C_m$ | Upper bound on $D_m$ | Exact integer cross-multiplication |
   |---|---|---|---|
   | $0$ | $\frac{\pi}{2} > \frac{157}{100}$ | $4e^{-1/2}-1 < \frac{3}{2}$ | $157 \times 2 = 314 > 300 = 3 \times 100$ |
   | $1$ | $\frac{3\pi}{4} > \frac{471}{200}$ | $2 + \frac{1/2+1/12}{2} = \frac{55}{24}$ | $471 \times 24 = 11{,}304 > 11{,}000 = 55 \times 200$ |
   | $2$ | $\frac{33\pi}{32} > \frac{5181}{1600}$ | $3 + \frac{1/2+2/12+1/96}{4} = \frac{1217}{384}$ | $5181 \times 384 = 1{,}989{,}504 > 1{,}947{,}200 = 1217 \times 1600$ |
   | $3$ | $\frac{85\pi}{64} > \frac{2669}{640}$ | $4 + \frac{1/2+3/12+3/96+1/960}{8} = \frac{31471}{7680}$ | $2669 \times 12 = 32{,}028 > 31{,}471$ (after dividing by $640$) |


2. **Exact rational certificates for $m \in \{4, 5, 6, 7, 8\}$** (verifying $L_m > U_m$ directly):
   | $m$ | Exact $L_m$ | Exact $U_m$ | Exact integer cross-multiplication ($L_m > U_m$) |
   |---|---|---|---|
   | $4$ | $\frac{21{,}187}{322{,}102}$ | $\frac{401}{6{,}144}$ | $21{,}187 \times 6{,}144 = 130{,}172{,}928 > 129{,}162{,}902 = 401 \times 322{,}102$ |
   | $5$ | $\frac{34{,}793}{742{,}586}$ | $\frac{947}{24{,}576}$ | $34{,}793 \times 24{,}576 = 855{,}072{,}768 > 703{,}228{,}942 = 947 \times 742{,}586$ |
   | $6$ | $\frac{54{,}531}{1{,}518{,}750}$ | $\frac{755}{32{,}768}$ | $54{,}531 \times 32{,}768 = 1{,}786{,}871{,}808 > 1{,}146{,}656{,}250 = 755 \times 1{,}518{,}750$ |
   | $7$ | $\frac{82{,}801}{2{,}839{,}714}$ | $\frac{5{,}515}{393{,}216}$ | $82{,}801 \times 393{,}216 = 32{,}558{,}678{,}016 > 15{,}661{,}022{,}710 = 5{,}515 \times 2{,}839{,}714$ |
   | $8$ | $\frac{122{,}579}{4{,}952{,}198}$ | $\frac{13{,}729}{1{,}572{,}864}$ | $122{,}579 \times 1{,}572{,}864 = 192{,}800{,}096{,}256 > 67{,}988{,}726{,}342 = 13{,}729 \times 4{,}952{,}198$ |


3. **Uniform proof for all $m \ge 9$:**
   - Since $12m^4 - 128m^3 + 1362m^2 = 2m^2(6m^2 - 64m + 681) \ge 0$ for all $m \in \mathbb{R}$ (discriminant $64^2 - 4\cdot 6\cdot 681 = -12{,}248 < 0$), the numerator of $L_m$ strictly exceeds $12m^4$.
   - For all $m \ge 6$, $2m + 3 \le \frac{5}{2}m$, hence $2(2m+3)^5 \le \frac{3125}{16}m^5$, giving $L_m > \frac{192}{3125\,m}$.
   - For all $m \ge 9$, $\frac{6+m}{12}(\frac{2}{3})^m$ decreases strictly, so $\frac{6+m}{12}(\frac{2}{3})^m \le \frac{15}{12}(\frac{2}{3})^9 = \frac{640}{19{,}683} < \frac{1}{30}$, giving $U_m < (\frac{1}{30} + \frac{1}{24})(\frac{3}{4})^m = \frac{3}{40}(\frac{3}{4})^m$.
   - Since $m(\frac{3}{4})^m$ decreases strictly for $m \ge 9$, for all $m \ge 9$:
     $$m\,U_m \;<\; \frac{3}{40}\cdot 9\left(\frac{3}{4}\right)^9 \;=\; \frac{531{,}441}{10{,}485{,}760} \;<\; \frac{192}{3{,}125} \;<\; m\,L_m,$$
     verified by $531{,}441 \times 3{,}125 = 1{,}660{,}753{,}125 < 2{,}013{,}265{,}920 = 192 \times 10{,}485{,}760$.


Hence $C_m > D_m$ for every $m \in \mathbb{N}$, proving $A(s) < H(s)^2$ for all $s \ge 0$, and therefore $\|W_{\hat D(\alpha)(c_0|0\rangle + c_1|1\rangle)}\|_1 < B(\hat D(\alpha)(c_0|0\rangle + c_1|1\rangle))$ whenever $c_1 \ne 0$. $\square$


---


## 5. Mixed-State Extension on $\hat D(\alpha)\operatorname{span}\{|0\rangle, |1\rangle\}$ (Manuscript-Level)


Using the convexity/concavity reduction from Gagatsos ([arXiv:2611.30969](https://arxiv.org/abs/2611.30969), Proposition 1)—proved directly below via Cauchy–Schwarz—Theorem 4.4 extends to all density operators supported on $\hat D(\alpha)\operatorname{span}\{|0\rangle, |1\rangle\}$:


### Corollary 5.1 (All Density Operators on Displaced $\operatorname{span}\{|0\rangle, |1\rangle\}$)
Let $\rho$ be any density operator supported on $\operatorname{span}\{|0\rangle, |1\rangle\}$ (pure or mixed), and let $\alpha \in \mathbb{C}$ be any fixed displacement, setting $\rho_\alpha := \hat D(\alpha)\rho\hat D(\alpha)^\dagger$. Then:
$$\|W_{\rho_\alpha}\|_{L^1(\mathbb{R}^2)} \;\le\; B(\rho_\alpha) \;<\; \infty,$$
with **equality if and only if** $\rho = |0\rangle\langle 0|$ (equivalently, $\rho_\alpha = |\alpha\rangle\langle\alpha|$ is a pure coherent state).


*Proof.* By spectral decomposition in $\operatorname{span}\{|0\rangle, |1\rangle\}$, write $\rho = \lambda_1 |\psi_1\rangle\langle\psi_1| + \lambda_2 |\psi_2\rangle\langle\psi_2|$ with $\lambda_1, \lambda_2 \ge 0$, $\lambda_1 + \lambda_2 = 1$, and orthonormal $|\psi_1\rangle, |\psi_2\rangle \in \operatorname{span}\{|0\rangle, |1\rangle\}$.
- **Finiteness of $B(\rho)$:** Pointwise subadditivity $\sqrt{\lambda_1 Q_{\psi_1} + \lambda_2 Q_{\psi_2}} \le \sqrt{\lambda_1}\sqrt{Q_{\psi_1}} + \sqrt{\lambda_2}\sqrt{Q_{\psi_2}}$ integrates to $\sqrt{B(\rho)} \le \sqrt{\lambda_1}\sqrt{B(\psi_1)} + \sqrt{\lambda_2}\sqrt{B(\psi_2)} < \infty$ (since $B(\psi_j) < \infty$ by Lemma 2.1).
- **Direct Cauchy–Schwarz concavity of $B$:** Set $f_j := \sqrt{\lambda_j Q_{\psi_j}} \ge 0$ and $a_j := \int_{\mathbb{R}^2} f_j \ge 0$ ($j = 1, 2$), so $Q_\rho = f_1^2 + f_2^2$ and $a_1^2 + a_2^2 = 8\pi(\lambda_1 B(\psi_1) + \lambda_2 B(\psi_2)) > 0$. Pointwise Cauchy–Schwarz gives $(a_1^2 + a_2^2)^{1/2}(f_1^2 + f_2^2)^{1/2} \ge a_1 f_1 + a_2 f_2$; integrating over $\mathbb{R}^2$, squaring, and dividing by $8\pi(a_1^2 + a_2^2)$ gives
  $$B(\rho) \;=\; \frac{1}{8\pi}\left(\int_{\mathbb{R}^2}\sqrt{Q_\rho}\right)^2 \;\ge\; \frac{a_1^2 + a_2^2}{8\pi} \;=\; \lambda_1 B(\psi_1) + \lambda_2 B(\psi_2).$$
- **Inequality and equality characterization:** Combining displacement covariance, convexity of $\|\cdot\|_{L^1(\mathbb{R}^2)}$, the concavity bound above, and Theorem 4.4 yields
  $$\|W_{\rho_\alpha}\|_1 = \|W_\rho\|_1 \;\le\; \lambda_1\|W_{\psi_1}\|_1 + \lambda_2\|W_{\psi_2}\|_1 \;\le\; \lambda_1 B(\psi_1) + \lambda_2 B(\psi_2) \;\le\; B(\rho) = B(\rho_\alpha) < \infty.$$
  - If $\rho$ is genuinely mixed ($\lambda_1 > 0$ and $\lambda_2 > 0$), orthogonality $\langle\psi_1|\psi_2\rangle = 0$ ensures that at least one eigenstate $|\psi_j\rangle$ has a nonzero $|1\rangle$-component, so $\|W_{\psi_j}\|_1 < B(\psi_j)$ by Theorem 4.4, yielding strict inequality $\|W_{\rho_\alpha}\|_1 < B(\rho_\alpha)$.
  - If $\rho = |\psi_1\rangle\langle\psi_1|$ is pure ($\lambda_1 = 1, \lambda_2 = 0$), Theorem 4.4 gives equality if and only if $|\psi_1\rangle \propto |0\rangle$, i.e., $\rho = |0\rangle\langle 0|$ and $\rho_\alpha = |\alpha\rangle\langle\alpha|$. $\square$


---


## 6. Refined Lean 4 Formalization Plan & Next Milestone ($n = 2$)


1. **Sub-Layered Lean 4 Implementation & Verification Checklist** (standalone new module `F19/OperatorDegreeOne.lean`, without modifying any frozen v3.2 or v4.1 modules; Lean scope labeled separately from the frozen phase-invariant baseline):
   - **Layer A1:** Gamma recurrence, strict monotonicity of $g_k$, Cauchy–Schwarz asymptotic bound $\implies b_k^2 \ge 2k + \frac{3}{2}$.
   - **Layer A2:** Exact binomial 2/4/6 central moments and cubic square-root lower bound $\sqrt{1-t} \ge 1 - \frac{t}{2} - \frac{t^2}{8} - \frac{3}{8}t^3$.
   - **Layer A3:** Exact rational certificates ($m = 0\dots 8$) and uniform $m \ge 9$ tail bound $\implies C_m > D_m$ ($\forall m \in \mathbb{N}$).
   - **Layer B1:** Non-central 2D Gaussian polar reduction.
   - **Layer B2:** Polar Bessel series expansion and Poisson–Gamma integral identities.
   - **Layer B3:** Infinite Cauchy product, absolute summability ($\sum q_m|C_m-D_m| \le 2s^2+5$), and strict inequality $A(s) < H(s)^2$.
   - **Layer C:** Direct connection to real quantum operator definitions (`wignerW`, `husimiQ`, `weylDisplacement`) without passing Layer B as an unproven assumption.
   - **Layer D:** Mixed-state corollary, displacement covariance, and equality characterization.
   - **Acceptance checklist:** Pinned Lean/Mathlib/commit, genuine `cache_get.log` and `lake_build.log` from a clean build, zero `sorry`/`admit`, all new modules imported by the headline theorems, and separate `#print axioms` audits on the pure-state, mixed-state, and equality theorems.


2. **Next Milestone — Vacuum–Two-Photon Family $\operatorname{span}\{|0\rangle, |2\rangle\}$:**
   For the normalized state $\hat\phi_s := (s|0\rangle + |2\rangle)/\sqrt{1+s^2}$ ($s \ge 0$), using the unified radial variable $t := |z|^2 = \frac{1}{2}(x^2 + p^2) = \frac{1}{2}r^2$ ($\mathrm{d}x\,\mathrm{d}p = \mathrm{d}t\,\mathrm{d}\theta$), define the **exact unnormalized functionals**:
   $$A_2(s) \;:=\; \frac{1}{\pi}\int_0^\infty e^{-2t}\int_0^{2\pi}\bigl|s^2 + 1 - 8t + 8t^2 + 4\sqrt{2}\,s t\cos(2\theta)\bigr|\,\mathrm{d}\theta\,\mathrm{d}t,$$
   $$H_2(s) \;:=\; \frac{1}{4\pi}\int_0^\infty e^{-t/2}\int_0^{2\pi}\left|s + \frac{t}{\sqrt{2}}e^{2i\theta}\right|\mathrm{d}\theta\,\mathrm{d}t.$$
   Then $\|W_{\hat\phi_s}\|_{L^1(\mathbb{R}^2)} = \frac{A_2(s)}{1+s^2}$ and $B(\hat\phi_s) = \frac{H_2(s)^2}{1+s^2}$ (verified at $s=0$: $H_2(0)^2 = 2 = B_2$; as $s\to\infty$: $H_2(s) \sim s$), so the sharp F19 target inequality is **exact**:
   $$A_2(s) \;<\; H_2(s)^2 \qquad (\forall s \ge 0).$$
   - **Unnormalized vs. normalized $s \to \infty$ gap:** As $s \to \infty$, $H_2(s)^2 = s^2 + 2 + O(s^{-2})$ while $A_2(s) = s^2 + 1 + O(s e^{-s/(2\sqrt{2})})$, so the **unnormalized gap** satisfies $H_2(s)^2 - A_2(s) \to 1 > 0$, whereas the **normalized gap** $B(\hat\phi_s) - \|W_{\hat\phi_s}\|_1 = \frac{H_2(s)^2 - A_2(s)}{1+s^2} \sim \frac{1}{s^2} \to 0$.
   - **Three-regime strategy** (developed in the companion note `n2_tail_and_small_s_lemmas.md`):
     - Regime III ($s \ge 12$, including $s \ge 20$): closed analytically via the elementary tail bound $H_2(s)^2 - A_2(s) \ge 1 - 2e^{-v}(1+v+v^2/2) - (4v+8)e^{-v/2}$ ($v = s/\sqrt{2}$).
     - Regime I ($0 \le s \le \frac{1}{8}$): closed analytically via $H_2(s) \ge H_2(0) = \sqrt{2}$ and $A_2(s) \le A_2(0) + s^2 + \frac{4\sqrt{2}}{\pi}s$.
     - Regime II ($s \in [\frac{1}{8}, 12]$): open bounded window to be closed via $A_2(s) = 2\int_0^\infty e^{-2t}J(s^2+1-8t+8t^2, 4\sqrt{2}\,st)\,\mathrm{d}t$ and positive-coefficient series lower bounds on $F(u)$ / certified interval arithmetic.